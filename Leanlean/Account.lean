import Leanlean.Permission

/-! # Layer 5: keeping account of permissions

A permission has nothing in it, so there's nothing for a machine to compute. But what a function does with its permissions says
exactly what happens to memory: `Ptr.write` stores a byte, `Ptr.readIn` loads one, and `cut`, `join` and `as` change only who may use which
box. A call to another function does whatever that one promises.

So the compiler goes through a function and keeps an account: what has been loaded and stored so far, and which permissions are there now,
each with its piece of memory. A permission that's used up is crossed off. Looking at something crosses nothing off, and that's all that
lending is here. It's the same if another function does the looking: it's back before anything else happens, and then its loan is over. What was
lent to the function itself isn't a line in the account at all: there are rules for looking at it, and no others. The rules below are the only ways to change the account, and `Account.right` proves that the account is never wrong about memory.

That's why the compiler doesn't need the use-it-once check: using something a second time would mean using a line that's crossed
off.

Nothing in this file is about a particular chip.
-/

namespace Leanlean.Compile

/-! ## Storing some bytes -/

/-- One byte that gets stored, and where. -/
abbrev Store := Word × Byte

/-- **Math:** m[a₁ ↦ v₁][a₂ ↦ v₂]…

**English:** the memory after these stores, one after the other. -/
def put (m : Mem) (ws : List Store) : Mem := ws.foldl (fun m w a => if a = w.1 then w.2 else m a) m

theorem put_append (m : Mem) (ws vs : List Store) : put m (ws ++ vs) = put (put m ws) vs := List.foldl_append ..

/-- What a box holds after some stores depends only on what it held before, and only if none of them went there. -/
theorem put_same {m m' : Mem} {a : Word} (ws : List Store) (h : m a = m' a) : put m ws a = put m' ws a := by
  induction ws generalizing m m' with
  | nil => exact h
  | cons w ws ih => exact ih (by dsimp only; rw [h])

theorem put_other (m : Mem) {a : Word} {ws : List Store} (h : ∀ w ∈ ws, w.1 ≠ a) : put m ws a = m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ fun v hv => h v (.tail _ hv)).trans (ite_eq_right (Ne.symm (h w (.head _))))

/-! ## The account -/

/-- Something that a function does with memory: it got this byte from there, it put this byte there, or it called another function. That one got
`gave` to keep and `lent` to look at, and gave `back` back. -/
inductive Act where
  | got (a : Word) (v : Byte)
  | put (a : Word) (v : Byte)
  | called (gave lent back : Piece)

/-- **Math:** a relation between the memory m before and the memory m' after.
- got: m' = m
- put: m' = m[a ↦ v]
- called: m'(b) = m(b) for every b ∉ dom(gave), and back ⊆ m'

**English:** what an act can do to memory. For a call that's only what the other function promises: nothing changes apart from what it was given to
keep, and what it gives back is there. If it doesn't give everything back, nobody knows what's in the rest. -/
def Act.Does (m : Mem) : Act → Mem → Prop
  | .got _ _, m' => m' = m
  | .put a v, m' => m' = fun b => if b = a then v else m b
  | .called gave _ back, m' => (∀ b, ¬ gave.Has b → m' b = m b) ∧ back.In m'

/-- **English:** in this memory, that's true: a byte that it got is really there, and so is everything that it hands to another function. -/
def Act.Right (m : Mem) : Act → Prop
  | .got a v => m a = v
  | .put _ _ => True
  | .called gave lent _ => gave.In m ∧ lent.In m

/-- **English:** do all that, one after the other, and memory can be `m'` in the end. -/
def After (m : Mem) : List Act → Mem → Prop
  | [], m' => m' = m
  | a :: as, m' => ∃ u, a.Does m u ∧ After u as m'

/-- **English:** start with this memory and do all that. Then each act is true at its moment. -/
def AllTrue (m : Mem) : List Act → Prop
  | [] => True
  | a :: as => a.Right m ∧ ∀ u, a.Does m u → AllTrue u as

theorem after_append {m m' : Mem} {as bs : List Act} : After m (as ++ bs) m' ↔ ∃ u, After m as u ∧ After u bs m' := by
  induction as generalizing m with
  | nil => simp [After]
  | cons a as ih =>
    simp only [List.cons_append, After, ih]
    exact ⟨fun ⟨u, h, v, h', h''⟩ => ⟨v, ⟨u, h, h'⟩, h''⟩, fun ⟨v, ⟨u, h, h'⟩, h''⟩ => ⟨u, h, v, h', h''⟩⟩

theorem allTrue_append {m : Mem} {as bs : List Act} : AllTrue m (as ++ bs) ↔ AllTrue m as ∧ ∀ u, After m as u → AllTrue u bs := by
  induction as generalizing m with
  | nil => simp [After, AllTrue]
  | cons a as ih =>
    simp only [List.cons_append, After, AllTrue, ih]
    exact ⟨fun ⟨h, f⟩ => ⟨⟨h, fun u hu => (f u hu).1⟩, fun v ⟨u, hu, hv⟩ => (f u hu).2 v hv⟩,
      fun ⟨⟨h, f⟩, g⟩ => ⟨h, fun u hu => ⟨f u hu, fun v hv => g v ⟨u, hu, hv⟩⟩⟩⟩

theorem after_one {m m' : Mem} {a : Act} : After m [a] m' ↔ a.Does m m' := by
  simp only [After]; exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- **English:** an act keeps to these pieces. It changes only what's in `start`, and looks only at that and at `lent`. What another function gives
back is part of what it got, and nobody hands over the same box twice. -/
def Act.Within (start lent : Piece) : Act → Prop
  | .got a _ => start.Has a ∨ lent.Has a
  | .put a _ => start.Has a
  | .called gave look back => (∀ a, gave.Has a → start.Has a) ∧ (∀ a, look.Has a → start.Has a ∨ lent.Has a) ∧
      (∀ a, back.Has a → gave.Has a) ∧ gave.Apart look

theorem after_rest {start lent : Piece} {as : List Act} (h : ∀ a ∈ as, a.Within start lent) {m m' : Mem} (after : After m as m') (b : Word)
    (hb : ¬ start.Has b) : m' b = m b := by
  induction as generalizing m with
  | nil => rw [show m' = m from after]
  | cons a as ih =>
    obtain ⟨u, does, after⟩ := after
    refine (ih (fun a ha => h a (.tail _ ha)) after).trans ?_
    have w := h a (.head _)
    cases a with
    | got => rw [show u = m from does]
    | put a v => rw [show u = _ from does]; exact ite_eq_right fun e : b = a => hb (by rw [e]; exact w)
    | called => exact does.1 b fun h => hb (w.1 b h)

/-! For computers where a function can't call another one yet, all of that comes down to a list of stores. -/

def Act.IsCall : Act → Prop
  | .called .. => True
  | _ => False

/-- What gets stored on the way. -/
def stored : List Act → List Store
  | [] => []
  | .put a v :: as => (a, v) :: stored as
  | _ :: as => stored as

theorem stored_append (as bs : List Act) : stored (as ++ bs) = stored as ++ stored bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [stored, ih]

theorem mem_stored {as : List Act} {v : Store} (h : v ∈ stored as) : .put v.1 v.2 ∈ as := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    cases a with
    | put => exact (List.mem_cons.1 h).elim (fun e => e ▸ .head _) fun h => .tail _ (ih h)
    | _ => exact .tail _ (ih h)

theorem after_stored {as : List Act} (h : ∀ a ∈ as, ¬ a.IsCall) (m : Mem) : After m as (put m (stored as)) := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    have ih := ih fun a ha => h a (.tail _ ha)
    cases a with
    | got => exact ⟨m, rfl, ih m⟩
    | put a v => exact ⟨_, rfl, ih _⟩
    | called => exact (h _ (.head _) trivial).elim

/-- **Math:** Account(c₀, l, as, [c₁, c₂, …]): start with the piece c₀ to keep and the piece l on loan, and do as. Then every cᵢ that isn't
crossed off is in memory, and no two of them share a box.

**English:** `as` is what has been done, and `held` is which permissions there are. `none` stands for one that's used up. -/
inductive Account (start lent : Piece) : List Act → List (Option (Erased Piece)) → Prop where
  /-- It starts with one permission, for all the memory that came with the argument. -/
  | begin : Account start lent [] [some (.mk start)]
  | cut {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c))
      (a : Erased Piece) (part : a.out.PartOf c.out) :
      Account start lent ws (held.set i none ++ [some a, some (.mk (c.out.without a.out))])
  | join {ws held} (h : Account start lent ws held) (i j : Nat) (ne : i ≠ j) {a b : Erased Piece}
      (hi : held[i]? = some (some a)) (hj : held[j]? = some (some b)) :
      Account start lent ws ((held.set i none).set j none ++ [some (.mk (a.out.join b.out))])
  | as {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c))
      (d : Erased Piece) (same : c.out = d.out) : Account start lent ws (held.set i none ++ [some d])
  | write {ws held} (h : Account start lent ws held) (i : Nat) (p : Ptr UInt8) {x : UInt8}
      (hi : held[i]? = some (some (.mk (p.holds x)))) (y : UInt8) :
      Account start lent (ws ++ [.put p.addr y.toBitVec]) (held.set i none ++ [some (.mk (p.holds (Erased.mk y).out))])
  /-- Look at a part of what you have. You still have it. -/
  | look {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c)) (p : Ptr UInt8)
      (x : Erased UInt8) (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.got p.addr x.out.toBitVec]) held
  /-- Look at a part of what you were lent. There's no rule for doing anything else with it. -/
  | lookLent {ws held} (h : Account start lent ws held) {c : Erased Piece} (all : c.out = lent) (p : Ptr UInt8) (x : Erased UInt8)
      (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.got p.addr x.out.toBitVec]) held
  /-- Call a function that gets no memory to keep. It may be lent nothing, all that's in one line of the account, or what the function itself was
  lent. The loan is over when it comes back, so nothing is crossed off. -/
  | call {ws held} (h : Account start lent ws held) (look : Piece)
      (may : look = .empty ∨ look = lent ∨ ∃ (i : Nat) (c : Erased Piece), held[i]? = some (some c) ∧ look = c.out) :
      Account start lent (ws ++ [.called .empty look .empty]) held
  /-- Call a function and hand it a permission to keep. What comes back is a new line. -/
  | give {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c)) (gave back : Piece)
      (is : gave = c.out) (part : ∀ a, back.Has a → gave.Has a) :
      Account start lent (ws ++ [.called gave .empty back]) (held.set i none ++ [some (.mk back)])

namespace Account

theorem holds_byte (p : Ptr UInt8) (x : UInt8) (a : Word) : p.holds x a = if a = p.addr then some x.toBitVec else none := by
  have : (a - p.addr).toNat < 1 ↔ a = p.addr := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := a.isLt; have := p.addr.isLt; rw [BitVec.toNat_sub] at h; omega
    · rintro rfl; simp
  by_cases h : a = p.addr
  · rw [ite_eq_left h]; exact dite_eq_left (this.2 h)
  · rw [ite_eq_right h]; exact dite_eq_right fun h' => h (this.1 h')

/-- Looking something up after a line was crossed off and others were added: it was there before, or it's one of the new ones. -/
theorem lookup {held : List (Option (Erased Piece))} {i j : Nat} {more : List (Option (Erased Piece))} {c : Erased Piece}
    (h : (held.set i none ++ more)[j]? = some (some c)) :
    (j ≠ i ∧ j < held.length ∧ held[j]? = some (some c)) ∨ (held.length ≤ j ∧ more[j - held.length]? = some (some c)) := by
  by_cases hj : j < held.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_set] at h
    split at h
    · split at h <;> cases h
    · exact .inl ⟨by omega, hj, h⟩
  · rw [List.getElem?_append_right (by simpa using hj)] at h
    exact .inr ⟨by omega, by simpa using h⟩

/-- What `right` says about an account. -/
structure Right (start lent : Piece) (ws : List Act) (held : List (Option (Erased Piece))) : Prop where
  /-- It changed only what was there at the start, and looked only at that and at what's on loan. -/
  within : ∀ w ∈ ws, w.Within start lent
  /-- What it got is what was in memory at that moment, if nothing on loan is also the function's own. -/
  gets : (∀ a, start.Has a → ¬ lent.Has a) → ∀ m, start.In m → lent.In m → AllTrue m ws
  /-- No permission is for a box that wasn't there at the start. -/
  part : ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → ∀ a, c.out.Has a → start.Has a
  /-- No two permissions share a box. -/
  apart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → held[i]? = some (some c) → held[j]? = some (some d) → c.out.Apart d.out
  /-- What a permission says is what's in memory, once all of that is done. -/
  true_ : ∀ m m', start.In m → After m ws m' → ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → c.out.In m'

/-- One line is crossed off, and new ones are added that share its boxes among them. Nothing happens to memory. -/
theorem Right.change {start lent : Piece} {ws : List Act} {held more : List (Option (Erased Piece))} (r : Right start lent ws held)
    (old : Word → Prop) (gone : List Nat) (left : List (Option (Erased Piece)))
    (keep : ∀ (j : Nat) (c : Erased Piece), (left ++ more)[j]? = some (some c) →
      (j < held.length ∧ j ∉ gone ∧ held[j]? = some (some c)) ∨ (held.length ≤ j ∧ more[j - held.length]? = some (some c)))
    (was : ∀ a, old a → start.Has a)
    (others : ∀ (j : Nat) (c : Erased Piece), j ∉ gone → held[j]? = some (some c) → ∀ a, old a → ¬ c.out.Has a)
    (new : ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → ∀ a, c.out.Has a → old a)
    (newApart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → more[i]? = some (some c) → more[j]? = some (some d) → c.out.Apart d.out)
    (newTrue : ∀ m m', start.In m → After m ws m' → ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → c.out.In m') :
    Right start lent ws (left ++ more) where
  within := r.within
  gets := r.gets
  part i c hi a ha := by
    rcases keep i c hi with ⟨_, _, h⟩ | ⟨_, h⟩
    · exact r.part i c h a ha
    · exact was a (new _ c h a ha)
  apart i j c d ne hi hj := by
    rcases keep i c hi with ⟨li, gi, hi⟩ | ⟨li, hi⟩ <;> rcases keep j d hj with ⟨lj, gj, hj⟩ | ⟨lj, hj⟩
    · exact r.apart i j c d ne hi hj
    · intro a
      refine Classical.or_iff_not_imp_right.2 fun ha => Classical.not_not.1 ?_
      exact others i c gi hi a (new _ d hj a ha)
    · intro a
      refine Classical.or_iff_not_imp_left.2 fun ha => Classical.not_not.1 ?_
      exact others j d gj hj a (new _ c hi a ha)
    · exact newApart _ _ c d (by omega) hi hj
  true_ m m' hm after i c hi := by
    rcases keep i c hi with ⟨_, _, h⟩ | ⟨_, h⟩
    · exact r.true_ m m' hm after i c h
    · exact newTrue m m' hm after _ c h

theorem Right.others {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held) {i : Nat}
    {c : Erased Piece} (hi : held[i]? = some (some c)) (j : Nat) (d : Erased Piece) (ne : j ≠ i)
    (hj : held[j]? = some (some d)) (a : Word) (ha : c.out.Has a) : ¬ d.out.Has a := by
  rcases r.apart j i d c ne hj hi a with h | h
  · exact fun h' => h' h
  · exact absurd h ha

/-- What's on loan isn't ours to change, so it's still as it was. -/
theorem Right.lent_still {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held)
    (loan : ∀ a, start.Has a → ¬ lent.Has a) {m m' : Mem} (hl : lent.In m) (after : After m ws m') : lent.In m' := fun a v hv =>
  (after_rest r.within after a fun h => loan a h (by rw [Piece.Has, hv]; nofun)).trans (hl a v hv)

/-- Something happens that changes no memory, like looking at a byte. -/
theorem Right.quiet {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held) {w : Act}
    (within : w.Within start lent) (same : ∀ m m', w.Does m m' → m' = m)
    (is : (∀ a, start.Has a → ¬ lent.Has a) → ∀ m m', start.In m → lent.In m → After m ws m' → w.Right m') : Right start lent (ws ++ [w]) held where
  within v hv := (List.mem_append.1 hv).elim (r.within v) fun h => List.mem_singleton.1 h ▸ within
  gets loan m hm hl := allTrue_append.2 ⟨r.gets loan m hm hl, fun m' after => ⟨is loan m m' hm hl after, fun _ _ => trivial⟩⟩
  part := r.part
  apart := r.apart
  true_ m m' hm after i c hi := by
    obtain ⟨u, after, one⟩ := after_append.1 after
    rw [same _ _ (after_one.1 one)]; exact r.true_ m u hm after i c hi

/-- A permission is used up for something that changes only its own boxes, and there's a new one for some of them. -/
theorem Right.swap {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held) {w : Act} {i : Nat}
    {c d : Erased Piece} (hi : held[i]? = some (some c)) (within : w.Within start lent)
    (is : ∀ m m', start.In m → After m ws m' → w.Right m') (part : ∀ a, d.out.Has a → c.out.Has a)
    (others : ∀ m m', w.Does m m' → ∀ a, ¬ c.out.Has a → m' a = m a) (now : ∀ m m', w.Does m m' → d.out.In m') :
    Right start lent (ws ++ [w]) (held.set i none ++ [some d]) where
  within v hv := (List.mem_append.1 hv).elim (r.within v) fun h => List.mem_singleton.1 h ▸ within
  gets loan m hm hl := allTrue_append.2 ⟨r.gets loan m hm hl, fun m' after => ⟨is m m' hm after, fun _ _ => trivial⟩⟩
  part j e hj a ha := by
    rcases lookup hj with ⟨_, _, hj⟩ | ⟨_, hj⟩
    · exact r.part j e hj a ha
    · generalize j - held.length = k at hj
      match k, hj with | 0, hj => cases hj; exact r.part i c hi a (part a ha)
  apart j k e f ne hj hk := by
    have off (j : Nat) (e : Erased Piece) (nj : j ≠ i) (hj : held[j]? = some (some e)) (a : Word) : e.out a = none ∨ d.out a = none := by
      refine Classical.or_iff_not_imp_right.2 fun h => Classical.not_not.1 fun h' => ?_
      exact r.others hi j e nj hj a (part a h) h'
    rcases lookup hj with ⟨nj, lj, hj⟩ | ⟨lj, hj⟩ <;> rcases lookup hk with ⟨nk, lk, hk⟩ | ⟨lk, hk⟩
    · exact r.apart j k e f ne hj hk
    · generalize k - held.length = n at hk
      match n, hk with | 0, hk => cases hk; exact off j e nj hj
    · generalize j - held.length = n at hj
      match n, hj with | 0, hj => cases hj; exact fun a => (off k f nk hk a).symm
    · have ha : j - held.length = 0 := by have := (List.getElem?_eq_some_iff.1 hj).1; simp at this; omega
      have hb : k - held.length = 0 := by have := (List.getElem?_eq_some_iff.1 hk).1; simp at this; omega
      omega
  true_ m m' hm after j e hj := by
    obtain ⟨u, after, one⟩ := after_append.1 after
    have does := after_one.1 one
    rcases lookup hj with ⟨nj, _, hj⟩ | ⟨_, hj⟩
    · intro a v hv
      exact (others u m' does a fun h => r.others hi j e nj hj a h (by rw [Piece.Has, hv]; nofun)).trans (r.true_ m u hm after j e hj a v hv)
    · generalize j - held.length = k at hj
      match k, hj with | 0, hj => cases hj; exact now u m' does

theorem at_byte {p : Ptr UInt8} {x : UInt8} {c : Piece} (part : (p.holds x).PartOf c) : c p.addr = some x.toBitVec :=
  part _ _ (by simp [holds_byte])

end Account

open Account in
/-- **The account is right.** Whatever a function does with its permissions, this holds at every point. -/
theorem Account.right {start lent : Piece} {ws : List Act}
    {held : List (Option (Erased Piece))} (h : Account start lent ws held) :
    Right start lent ws held := by
  induction h with
  | begin =>
    refine ⟨nofun, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
    · intro i c hi a ha
      match i, hi with | 0, hi => cases hi; simpa using ha
    · intro i j c d ne hi hj
      match i, j, hi, hj with | 0, 0, _, _ => exact absurd rfl ne
    · intro m m' hm after i c hi
      match i, hi with | 0, hi => cases hi; rw [show m' = m from after]; simpa using hm
  | @cut ws held _ i c hi a part r =>
    refine r.change c.out.Has [i] _ (fun j d h => ?_) (r.part i c hi)
      (fun j d g hj b hb => r.others hi j d (by simpa using g) hj b hb) ?_ ?_ ?_
    · rcases lookup h with ⟨ne, l, h⟩ | h
      · exact .inl ⟨l, by simpa using ne, h⟩
      · exact .inr h
    · intro j d hj b hb
      match j, hj with
      | 0, hj =>
        cases hj; cases e : a.out b with
        | none => exact absurd e hb
        | some v => exact fun h => by rw [part b v e] at h; cases h
      | 1, hj => cases hj; intro h; apply hb; simp [Piece.without, h]
    · intro j k d e ne hj hk
      match j, k, hj, hk with
      | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl ne
      | 0, 1, hj, hk => cases hj; cases hk; simpa using Piece.apart_without c.out a.out
      | 1, 0, hj, hk => cases hj; cases hk; simpa using (Piece.apart_without c.out a.out).symm
    · intro m m' hm after j d hj b v hb
      have old := r.true_ m m' hm after i c hi
      match j, hj with
      | 0, hj => cases hj; exact old b v (part b v hb)
      | 1, hj =>
        cases hj; refine old b v ?_
        simp only [Erased.out_mk, Piece.without] at hb; split at hb
        · cases hb
        · exact hb
  | @join ws held _ i j ne a b hi hj r =>
    refine r.change (fun x => a.out.Has x ∨ b.out.Has x) [i, j] _ (fun k d h => ?_) ?_ ?_ ?_ ?_ ?_
    · rcases lookup h with ⟨nj, l, h⟩ | ⟨l, h⟩
      · rw [List.getElem?_set] at h
        split at h
        · split at h <;> cases h
        · exact .inl ⟨by simpa using l, by simp; omega, h⟩
      · exact .inr ⟨by simpa using l, by simpa using h⟩
    · rintro x (h | h)
      · exact r.part i a hi x h
      · exact r.part j b hj x h
    · intro k d g hk x h
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at g
      rcases h with h | h
      · exact r.others hi k d g.1 hk x h
      · exact r.others hj k d g.2 hk x h
    · intro k d hk x hx
      match k, hk with
      | 0, hk =>
        cases hk; refine Classical.or_iff_not_imp_left.2 fun h => ?_
        have h := Classical.not_not.1 h
        simpa [Piece.Has, Piece.join, h] using hx
    · intro k l d e ne hk hl
      match k, l, hk, hl with | 0, 0, _, _ => exact absurd rfl ne
    · intro m m' hm after k d hk x v hx
      match k, hk with
      | 0, hk =>
        cases hk
        simp only [Erased.out_mk, Piece.join] at hx
        cases e : a.out x with
        | none => rw [e] at hx; exact r.true_ m m' hm after j b hj x v hx
        | some u => rw [e] at hx; cases hx; exact r.true_ m m' hm after i a hi x _ e
  | @as ws held _ i c hi d same r =>
    refine r.change c.out.Has [i] _ (fun j d h => ?_) (r.part i c hi)
      (fun j d g hj b hb => r.others hi j d (by simpa using g) hj b hb) ?_ ?_ ?_
    · rcases lookup h with ⟨ne, l, h⟩ | h
      · exact .inl ⟨l, by simpa using ne, h⟩
      · exact .inr h
    · intro j e hj b hb
      match j, hj with | 0, hj => cases hj; exact same ▸ hb
    · intro j k e f ne hj hk
      match j, k, hj, hk with | 0, 0, _, _ => exact absurd rfl ne
    · intro m m' hm after j e hj
      match j, hj with | 0, hj => cases hj; exact same ▸ r.true_ m m' hm after i c hi
  | @write ws held _ i p x hi y r =>
    have has {v : UInt8} (b : Word) : (Erased.mk (p.holds v)).out.Has b ↔ b = p.addr := by
      simp only [Erased.out_mk, Piece.Has, holds_byte]; split <;> simp [*]
    refine r.swap hi (r.part i _ hi _ ((has _).2 rfl)) (fun _ _ _ _ => trivial) (fun a ha => (has a).2 ((has a).1 ha)) ?_ ?_
    · rintro m _ rfl a ha; exact ite_eq_right fun e => ha ((has a).2 e)
    · rintro m _ rfl a v hv
      have e := (has a).1 (by rw [Piece.Has, hv]; nofun)
      subst e
      simp only [Erased.out_mk, holds_byte, ite_true, Option.some.injEq] at hv
      exact (ite_eq_left rfl).trans hv
  | @look ws held _ i c hi p x part r =>
    have there := at_byte part
    exact r.quiet (.inl (r.part i c hi _ (by rw [Piece.Has, there]; nofun))) (fun _ _ h => h) fun _ m m' hm _ after =>
      r.true_ m m' hm after i c hi _ _ there
  | @lookLent ws held _ c all p x part r =>
    subst all
    have there := at_byte part
    exact r.quiet (.inr (by rw [Piece.Has, there]; nofun)) (fun _ _ h => h) fun loan m m' _ hl after => r.lent_still loan hl after _ _ there
  | @call ws held _ look may r =>
    refine r.quiet ⟨fun a h => absurd rfl h, fun a ha => ?_, fun a h => absurd rfl h, fun _ => .inl rfl⟩
      (fun m m' h => funext fun a => h.1 a fun h => h rfl) fun loan m m' hm hl after => ⟨nofun, ?_⟩
    · rcases may with rfl | rfl | ⟨i, c, hi, rfl⟩
      · exact absurd rfl ha
      · exact .inr ha
      · exact .inl (r.part i c hi a ha)
    · rcases may with rfl | rfl | ⟨i, c, hi, rfl⟩
      · nofun
      · exact r.lent_still loan hl after
      · exact r.true_ m m' hm after i c hi
  | @give ws held _ i c hi gave back is part r =>
    subst is
    refine r.swap hi ⟨r.part i c hi, fun a h => absurd rfl h, part, fun _ => .inr rfl⟩ (fun m m' hm after => ⟨r.true_ m m' hm after i c hi, nofun⟩)
      (fun a ha => part a (by simpa using ha)) (fun m m' h => h.1) fun m m' h => by simpa using h.2

/-! Three ways to call a function that gets nothing to keep, for the command in `Compile.lean`: lend it nothing, what's in line `i`, or what the
function itself was lent. -/

theorem Account.callPlain {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (h : Account start lent ws held) :
    Account start lent (ws ++ [.called .empty .empty .empty]) held := h.call _ (.inl rfl)

theorem Account.callLending {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (h : Account start lent ws held) (i : Nat)
    {c : Erased Piece} (hi : held[i]? = some (some c)) (look : Piece) (is : look = c.out) : Account start lent (ws ++ [.called .empty look .empty]) held :=
  h.call _ (.inr (.inr ⟨i, c, hi, is⟩))

theorem Account.callLendingOn {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (h : Account start lent ws held) :
    Account start lent (ws ++ [.called .empty lent .empty]) held := h.call _ (.inr (.inl rfl))

end Leanlean.Compile
