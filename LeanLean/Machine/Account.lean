import LeanLean.Machine.Permission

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

namespace LeanLean.Compile

variable {bits : Nat}

-- When a function works with eight bytes at once, the lowest one comes first. A chip that does it the other way around has to turn them.
attribute [local instance] lowestFirst

/-! ## Storing some bytes -/

/-- One byte that gets stored, and where. -/
abbrev Store (bits : Nat) := Address bits × Byte

/-- **Math:** m[a₁ ↦ v₁][a₂ ↦ v₂]…

**English:** the memory after these stores, one after the other. -/
def put (m : Mem bits) (ws : List (Store bits)) : Mem bits := ws.foldl (fun m w a => if a = w.1 then w.2 else m a) m

theorem put_append (m : Mem bits) (ws vs : List (Store bits)) : put m (ws ++ vs) = put (put m ws) vs := List.foldl_append ..

/-- What a box holds after some stores depends only on what it held before, and only if none of them went there. -/
theorem put_same {m m' : Mem bits} {a : Address bits} (ws : List (Store bits)) (h : m a = m' a) : put m ws a = put m' ws a := by
  induction ws generalizing m m' with
  | nil => exact h
  | cons w ws ih => exact ih (by dsimp only; rw [h])

theorem put_other (m : Mem bits) {a : Address bits} {ws : List (Store bits)} (h : ∀ w ∈ ws, w.1 ≠ a) : put m ws a = m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ fun v hv => h v (.tail _ hv)).trans (ite_eq_right (Ne.symm (h w (.head _))))

/-! ## The account -/

/-- Something that a function does with memory: it got this byte from there, it put this byte there, the same with eight bytes that make up a number, or it called another function. That one got
`gave` to keep and each piece in `lent` to look at, and gave `back` back. -/
inductive Act (bits : Nat) where
  | got (a : Address bits) (v : Byte)
  | put (a : Address bits) (v : Byte)
  | gotWord (a : Address bits) (w : Word)
  | putWord (a : Address bits) (w : Word)
  | called (gave : Piece bits) (lent : List (Piece bits)) (back : Piece bits)

/-- **Math:** a relation between the memory m before and the memory m' after.
- got: m' = m
- put: m' = m[a ↦ v]
- gotWord: m' = m
- putWord: m' = m[a + k ↦ byte k of w] for k from 0 to 7
- called: m'(b) = m(b) for every b ∉ dom(gave), and back ⊆ m'

**English:** what an act can do to memory. For a call that's only what the other function promises: nothing changes apart from what it was given to
keep, and what it gives back is there. If it doesn't give everything back, nobody knows what's in the rest. -/
def Act.Does (m : Mem bits) : Act bits → Mem bits → Prop
  | .got _ _, m' => m' = m
  | .put a v, m' => m' = fun b => if b = a then v else m b
  | .gotWord _ _, m' => m' = m
  | .putWord a w, m' => m' = fun b => if (b - a).toNat < 8 then w.extractLsb' (8 * (b - a).toNat) 8 else m b
  | .called gave _ back, m' => (∀ b, ¬ gave.Has b → m' b = m b) ∧ back.In m'

/-- **English:** in this memory, that's true: a byte that it got is really there, and so is everything that it hands to another function. -/
def Act.Right (m : Mem bits) : Act bits → Prop
  | .got a v => m a = v
  | .put _ _ => True
  | .gotWord a w => ∀ b, row a 8 b → m b = w.extractLsb' (8 * (b - a).toNat) 8
  | .putWord _ _ => True
  | .called gave lent _ => gave.In m ∧ ∀ l ∈ lent, l.In m

/-- **English:** do all that, one after the other, and memory can be `m'` in the end. -/
def After (m : Mem bits) : List (Act bits) → Mem bits → Prop
  | [], m' => m' = m
  | a :: as, m' => ∃ u, a.Does m u ∧ After u as m'

/-- **English:** start with this memory and do all that. Then each act is true at its moment. -/
def AllTrue (m : Mem bits) : List (Act bits) → Prop
  | [] => True
  | a :: as => a.Right m ∧ ∀ u, a.Does m u → AllTrue u as

theorem after_append {m m' : Mem bits} {as bs : List (Act bits)} : After m (as ++ bs) m' ↔ ∃ u, After m as u ∧ After u bs m' := by
  induction as generalizing m with
  | nil => simp [After]
  | cons a as ih =>
    simp only [List.cons_append, After, ih]
    exact ⟨fun ⟨u, h, v, h', h''⟩ => ⟨v, ⟨u, h, h'⟩, h''⟩, fun ⟨v, ⟨u, h, h'⟩, h''⟩ => ⟨u, h, v, h', h''⟩⟩

theorem allTrue_append {m : Mem bits} {as bs : List (Act bits)} : AllTrue m (as ++ bs) ↔ AllTrue m as ∧ ∀ u, After m as u → AllTrue u bs := by
  induction as generalizing m with
  | nil => simp [After, AllTrue]
  | cons a as ih =>
    simp only [List.cons_append, After, AllTrue, ih]
    exact ⟨fun ⟨h, f⟩ => ⟨⟨h, fun u hu => (f u hu).1⟩, fun v ⟨u, hu, hv⟩ => (f u hu).2 v hv⟩,
      fun ⟨⟨h, f⟩, g⟩ => ⟨h, fun u hu => ⟨f u hu, fun v hv => g v ⟨u, hu, hv⟩⟩⟩⟩

theorem after_one {m m' : Mem bits} {a : Act bits} : After m [a] m' ↔ a.Does m m' := by
  simp only [After]; exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

/-- **English:** this box is in one of the pieces. -/
def Among (ls : List (Piece bits)) (a : Address bits) : Prop := ∃ l ∈ ls, l.Has a

/-- **English:** an act keeps to these pieces. It changes only what's in `start`, and looks only at that and at `lent`. What another function gives
back is part of what it got, and nobody hands over the same box twice. -/
def Act.Within (start : Piece bits) (lent : List (Piece bits)) : Act bits → Prop
  | .got a _ => start.Has a ∨ Among lent a
  | .put a _ => start.Has a
  | .gotWord a _ => ∀ b, row a 8 b → start.Has b ∨ Among lent b
  | .putWord a _ => ∀ b, row a 8 b → start.Has b
  | .called gave look back => (∀ a, gave.Has a → start.Has a) ∧ (∀ a, Among look a → start.Has a ∨ Among lent a) ∧
      (∀ a, back.Has a → gave.Has a) ∧ ∀ a, gave.Has a → ¬ Among look a

theorem after_rest {start : Piece bits} {lent : List (Piece bits)} {as : List (Act bits)} (h : ∀ a ∈ as, a.Within start lent) {m m' : Mem bits} (after : After m as m') (b : Address bits)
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
    | gotWord => rw [show u = m from does]
    | putWord a v => rw [show u = _ from does]; exact ite_eq_right fun e => hb (w b e)
    | called => exact does.1 b fun h => hb (w.1 b h)

/-- Something that a function can lend to another one: something that it was lent itself, or what's in a line of the account.

**Math:** l ∈ loans, or l = cᵢ for an i that isn't crossed off -/
def CanLend (loans : List (Piece bits)) (held : List (Option (Erased (Piece bits)))) (l : Piece bits) : Prop :=
  l ∈ loans ∨ ∃ (i : Nat) (c : Erased (Piece bits)), held[i]? = some (some c) ∧ l = c.out

/-- **Math:** Account(c₀, ls, as, [c₁, c₂, …]): start with the piece c₀ to keep and the pieces ls on loan, and do as. Then every cᵢ that isn't
crossed off is in memory, and no two of them share a box.

**English:** `as` is what has been done, and `held` is which permissions there are. `none` stands for one that's used up. -/
inductive Account (start : Piece bits) (lent : List (Piece bits)) : List (Act bits) → List (Option (Erased (Piece bits))) → Prop where
  /-- It starts with one permission, for all the memory that came with the argument. -/
  | begin : Account start lent [] [some (.mk start)]
  | cut {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c))
      (a : Erased (Piece bits)) (part : a.out.PartOf c.out) :
      Account start lent ws (held.set i none ++ [some a, some (.mk (c.out.without a.out))])
  | join {ws held} (h : Account start lent ws held) (i j : Nat) (ne : i ≠ j) {a b : Erased (Piece bits)}
      (hi : held[i]? = some (some a)) (hj : held[j]? = some (some b)) :
      Account start lent ws ((held.set i none).set j none ++ [some (.mk (a.out.join b.out))])
  | as {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c))
      (d : Erased (Piece bits)) (same : c.out = d.out) : Account start lent ws (held.set i none ++ [some d])
  | write {ws held} (h : Account start lent ws held) (i : Nat) (p : Ptr UInt8 bits) {x : UInt8}
      (hi : held[i]? = some (some (.mk (p.holds x)))) (y : UInt8) :
      Account start lent (ws ++ [.put p.addr y.toBitVec]) (held.set i none ++ [some (.mk (p.holds (Erased.mk y).out))])
  | writeWord {ws held} (h : Account start lent ws held) (i : Nat) (p : Ptr UInt64 bits) {x : UInt64}
      (hi : held[i]? = some (some (.mk (p.holds x)))) (y : UInt64) :
      Account start lent (ws ++ [.putWord p.addr y.toBitVec]) (held.set i none ++ [some (.mk (p.holds (Erased.mk y).out))])
  /-- Look at a part of what you have. You still have it. -/
  | look {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) (p : Ptr UInt8 bits)
      (x : Erased UInt8) (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.got p.addr x.out.toBitVec]) held
  /-- Look at a part of something that you were lent. There's no rule for doing anything else with it, apart from lending it on. -/
  | lookLent {ws held} (h : Account start lent ws held) {c : Erased (Piece bits)} (loan : c.out ∈ lent) (p : Ptr UInt8 bits) (x : Erased UInt8)
      (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.got p.addr x.out.toBitVec]) held
  | lookWord {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) (p : Ptr UInt64 bits)
      (x : Erased UInt64) (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.gotWord p.addr x.out.toBitVec]) held
  | lookLentWord {ws held} (h : Account start lent ws held) {c : Erased (Piece bits)} (loan : c.out ∈ lent) (p : Ptr UInt64 bits) (x : Erased UInt64)
      (part : (p.holds x.out).PartOf c.out) : Account start lent (ws ++ [.gotWord p.addr x.out.toBitVec]) held
  /-- Call a function that gets no memory to keep. It may be lent things. The loans are over when it comes back, so nothing is crossed off. -/
  | call {ws held} (h : Account start lent ws held) (looks : List (Piece bits)) (can : ∀ l ∈ looks, CanLend lent held l) :
      Account start lent (ws ++ [.called .empty looks .empty]) held
  /-- Call a function and hand it a permission to keep. What comes back is a new line. It may be lent other things at the same time. -/
  | give {ws held} (h : Account start lent ws held) (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) (gave back : Piece bits)
      (is : gave = c.out) (part : ∀ a, back.Has a → gave.Has a) (looks : List (Piece bits)) (can : ∀ l ∈ looks, CanLend lent (held.set i none) l) :
      Account start lent (ws ++ [.called gave looks back]) (held.set i none ++ [some (.mk back)])

namespace Account

theorem holds_byte (p : Ptr UInt8 bits) (x : UInt8) (a : Address bits) : p.holds x a = if a = p.addr then some x.toBitVec else none := by
  have : (a - p.addr).toNat < 1 ↔ a = p.addr := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := a.isLt; have := p.addr.isLt; have := Address.sub_either a p.addr; omega
    · rintro rfl; simp
  by_cases h : a = p.addr
  · rw [ite_eq_left h]; exact dite_eq_left (this.2 h)
  · rw [ite_eq_right h]; exact dite_eq_right fun h' => h (this.1 h')

/-- Looking something up after a line was crossed off and others were added: it was there before, or it's one of the new ones. -/
theorem lookup {held : List (Option (Erased (Piece bits)))} {i j : Nat} {more : List (Option (Erased (Piece bits)))} {c : Erased (Piece bits)}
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
structure Right (start : Piece bits) (lent : List (Piece bits)) (ws : List (Act bits)) (held : List (Option (Erased (Piece bits)))) : Prop where
  /-- It changed only what was there at the start, and looked only at that and at what's on loan, if nothing on loan is also the function's own. -/
  within : (∀ a, start.Has a → ¬ Among lent a) → ∀ w ∈ ws, w.Within start lent
  /-- What it got is what was in memory at that moment. -/
  gets : (∀ a, start.Has a → ¬ Among lent a) → ∀ m, start.In m → (∀ l ∈ lent, l.In m) → AllTrue m ws
  /-- No permission is for a box that wasn't there at the start. -/
  part : ∀ (i : Nat) (c : Erased (Piece bits)), held[i]? = some (some c) → ∀ a, c.out.Has a → start.Has a
  /-- No two permissions share a box. -/
  apart : ∀ (i j : Nat) (c d : Erased (Piece bits)), i ≠ j → held[i]? = some (some c) → held[j]? = some (some d) → c.out.Apart d.out
  /-- What a permission says is what's in memory, once all of that is done. -/
  true_ : ∀ m m', start.In m → After m ws m' → ∀ (i : Nat) (c : Erased (Piece bits)), held[i]? = some (some c) → c.out.In m'

/-- One line is crossed off, and new ones are added that share its boxes among them. Nothing happens to memory. -/
theorem Right.change {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held more : List (Option (Erased (Piece bits)))} (r : Right start lent ws held)
    (old : Address bits → Prop) (gone : List Nat) (left : List (Option (Erased (Piece bits))))
    (keep : ∀ (j : Nat) (c : Erased (Piece bits)), (left ++ more)[j]? = some (some c) →
      (j < held.length ∧ j ∉ gone ∧ held[j]? = some (some c)) ∨ (held.length ≤ j ∧ more[j - held.length]? = some (some c)))
    (was : ∀ a, old a → start.Has a)
    (others : ∀ (j : Nat) (c : Erased (Piece bits)), j ∉ gone → held[j]? = some (some c) → ∀ a, old a → ¬ c.out.Has a)
    (new : ∀ (j : Nat) (c : Erased (Piece bits)), more[j]? = some (some c) → ∀ a, c.out.Has a → old a)
    (newApart : ∀ (i j : Nat) (c d : Erased (Piece bits)), i ≠ j → more[i]? = some (some c) → more[j]? = some (some d) → c.out.Apart d.out)
    (newTrue : ∀ m m', start.In m → After m ws m' → ∀ (j : Nat) (c : Erased (Piece bits)), more[j]? = some (some c) → c.out.In m') :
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

theorem Right.others {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (r : Right start lent ws held) {i : Nat}
    {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) (j : Nat) (d : Erased (Piece bits)) (ne : j ≠ i)
    (hj : held[j]? = some (some d)) (a : Address bits) (ha : c.out.Has a) : ¬ d.out.Has a := by
  rcases r.apart j i d c ne hj hi a with h | h
  · exact fun h' => h' h
  · exact absurd h ha

/-- **Math:** if the account is right and no box of the function's own is on loan, then every loan l is in memory after the run just as before

**English:** memory that a function was only lent is the same when it comes back.

**Goal:** Lean marks what a function may only look at with `@&`, and its source is full of that. Whoever hands something over that way goes on using it, so it has to be the same afterwards.

**If:**
- `r`: the account of what the function did is right.
- `loan`: nothing that's lent is also the function's own.
- `hl`: the loans are in memory when the function starts.
- `after`: memory `m'` is what's there after all that it did.
- `a`: this is one of the loans.

**Proof:** the account of all that the function did. What was lent isn't a line in there, so there's no permission for it. And whoever calls makes sure of one thing: nothing that's lent is also the
function's own.
- `Compile.Act.Within`: everything that the function changed was its own.
  Why: that's part of what the account says when it's right: each store, and each box that went to another function, was in memory that the function got to keep.
- `Compile.after_rest`: so any box that isn't its own stays as it was.
  Why: go through what it did, one thing after the other. Looking changes nothing. Storing changes only its own boxes. And another function changes only what it was given.
- `end`: a box that was lent isn't its own, so it's one of those.
  Why: that's what the caller made sure of.

So after the call, every box on loan has the byte that it had before. The compiler's proof goes by this wherever a function hands on what it was lent, and the promise says it to the caller. -/
theorem Right.lent_still {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (r : Right start lent ws held)
    (loan : ∀ a, start.Has a → ¬ Among lent a) {m m' : Mem bits} (hl : ∀ l ∈ lent, l.In m) (after : After m ws m') : ∀ l ∈ lent, l.In m' := fun l hl' a v hv =>
  (after_rest (r.within loan) after a fun h => loan a h ⟨l, hl', by rw [Piece.Has, hv]; nofun⟩).trans (hl l hl' a v hv)

/-- Something happens that changes no memory, like looking at a byte. -/
theorem Right.quiet {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (r : Right start lent ws held) {w : Act bits}
    (within : (∀ a, start.Has a → ¬ Among lent a) → w.Within start lent) (same : ∀ m m', w.Does m m' → m' = m)
    (is : (∀ a, start.Has a → ¬ Among lent a) → ∀ m m', start.In m → (∀ l ∈ lent, l.In m) → After m ws m' → w.Right m') : Right start lent (ws ++ [w]) held where
  within loan v hv := (List.mem_append.1 hv).elim (r.within loan v) fun h => List.mem_singleton.1 h ▸ within loan
  gets loan m hm hl := allTrue_append.2 ⟨r.gets loan m hm hl, fun m' after => ⟨is loan m m' hm hl after, fun _ _ => trivial⟩⟩
  part := r.part
  apart := r.apart
  true_ m m' hm after i c hi := by
    obtain ⟨u, after, one⟩ := after_append.1 after
    rw [same _ _ (after_one.1 one)]; exact r.true_ m u hm after i c hi

/-- A permission is used up for something that changes only its own boxes, and there's a new one for some of them. -/
theorem Right.swap {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (r : Right start lent ws held) {w : Act bits} {i : Nat}
    {c d : Erased (Piece bits)} (hi : held[i]? = some (some c)) (within : (∀ a, start.Has a → ¬ Among lent a) → w.Within start lent)
    (is : (∀ a, start.Has a → ¬ Among lent a) → ∀ m m', start.In m → (∀ l ∈ lent, l.In m) → After m ws m' → w.Right m') (part : ∀ a, d.out.Has a → c.out.Has a)
    (others : ∀ m m', w.Does m m' → ∀ a, ¬ c.out.Has a → m' a = m a) (now : ∀ m m', w.Does m m' → d.out.In m') :
    Right start lent (ws ++ [w]) (held.set i none ++ [some d]) where
  within loan v hv := (List.mem_append.1 hv).elim (r.within loan v) fun h => List.mem_singleton.1 h ▸ within loan
  gets loan m hm hl := allTrue_append.2 ⟨r.gets loan m hm hl, fun m' after => ⟨is loan m m' hm hl after, fun _ _ => trivial⟩⟩
  part j e hj a ha := by
    rcases lookup hj with ⟨_, _, hj⟩ | ⟨_, hj⟩
    · exact r.part j e hj a ha
    · generalize j - held.length = k at hj
      match k, hj with | 0, hj => cases hj; exact r.part i c hi a (part a ha)
  apart j k e f ne hj hk := by
    have off (j : Nat) (e : Erased (Piece bits)) (nj : j ≠ i) (hj : held[j]? = some (some e)) (a : Address bits) : e.out a = none ∨ d.out a = none := by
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

theorem holds_word (p : Ptr UInt64 bits) (x : UInt64) (a : Address bits) :
    p.holds x a = if (a - p.addr).toNat < 8 then some (x.toBitVec.extractLsb' (8 * (a - p.addr).toNat) 8) else none := by
  by_cases h : (a - p.addr).toNat < 8
  · rw [ite_eq_left h]; exact dite_eq_left h
  · rw [ite_eq_right h]; exact dite_eq_right h

theorem at_word {p : Ptr UInt64 bits} {x : UInt64} {c : Piece bits} (part : (p.holds x).PartOf c) {b : Address bits} (h : row p.addr 8 b) :
    c b = some (x.toBitVec.extractLsb' (8 * (b - p.addr).toNat) 8) := part _ _ (by rw [holds_word]; exact ite_eq_left h)

theorem at_byte {p : Ptr UInt8 bits} {x : UInt8} {c : Piece bits} (part : (p.holds x).PartOf c) : c p.addr = some x.toBitVec :=
  part _ _ (by simp [holds_byte])

end Account

open Account in
/-- **The account is right.** Whatever a function does with its permissions, this holds at every point.

**Math:** if ws, held is an account that begins with start and lent, then it's right

**English:** the compiler keeps an account of permissions while it goes through a function. Each line says who may use which boxes, and what's in them. This is why the account is never wrong about the
real memory.

**Goal:** each function in Lean's source that changes memory gets such an account from the compiler. Because it's never wrong, nobody has to look for a function that writes where it shouldn't.

**If:**
- `h`: somebody kept this account by the rules, from the start on.

**Proof:** the account starts with one line, for the memory that came with the argument. After that, only a few things can happen: cut a permission in two, join two, see one as something else, load,
store, or call another function. Each of them has a rule for which line gets crossed off and which one is new.
- `Compile.Account.Right`: write down what “right” means.
  Why: no line is about a box that wasn't there at the start. No two lines share a box. What a line says is what's in memory. And everything that the function did, it did in its own boxes, or it only
  looked at what was lent.
- `begin`: at the start, the account is right.
  Why: there's only one line, for all the memory that came in, and nothing has happened yet.
  - `part`: every box in the first line was there at the start.
    Why: it's the line for just those boxes.
  - `true_`: and it says what's in memory.
    Why: nothing has happened yet.
- `cut`: cutting a permission in two keeps it right.
  Why: no byte changes. The old line gets crossed off, and the new ones share its boxes among them. So nobody gets a box that they didn't have, and no box is in two lines.
  - `keep`: the other lines are as they were.
    Why: only one gets crossed off, and the new ones come at the end.
  - `new`: each new line has only boxes of the old one.
    Why: one is a piece of it, and the other one is what's left.
  - `newApart`: the two new ones share no box.
    Why: what's left is everything but the first piece.
  - `newTrue`: and both say what's in memory.
    Why: the old line did, and they say the same about each box.
- `join`: joining two keeps it right.
  Why: it's the same the other way around. The new line has the boxes of the two old ones, and no byte changes.
  - `keep`: the other lines are as they were.
    Why: two get crossed off, and the new one comes at the end.
  - `was`: every box in the new line was there at the start.
    Why: it was in one of the two old ones.
  - `others`: no other line has one of those boxes.
    Why: no other line shared a box with the two old ones.
  - `new`: the new line has only boxes of the two old ones.
    Why: that's what joining means.
  - `newTrue`: and it says what's in memory.
    Why: each of the two did.
- `as`: seeing a permission as something else keeps it right.
  Why: the new line has the same boxes and says the same about them.
  - `keep`: the other lines are as they were.
    Why: one gets crossed off, and the new one comes at the end.
  - `newTrue`: the new line says what's in memory.
    Why: it says the same as the old one.
- `write`, `writeWord`: storing keeps it right.
  Why: the line for those boxes gets crossed off, and a new one says what's there now. Only those boxes change. All the other lines are about other boxes, so they still say the truth.
  - `has`: the new line is about just the boxes that the code wrote to.
    Why: it's the same place as before, with another number.
  - `now`: and it says what's there now.
    Why: that's what storing does.
- `look`, `lookLent`, `lookWord`, `lookLentWord`: looking keeps it right.
  Why: no byte changes and no line gets crossed off. What the function gets is what the line says, and that's what's in memory.
  - `there`: the byte in memory is the one that the line says.
    Why: the account was right until now.
  - `end`: so everything is as it was.
    Why: looking changes nothing.
- `call`: calling a function that only looks keeps it right.
  Why: it owns nothing that came from here, so no byte of ours changes.
  - `within`: it only looks at what the caller may look at.
    Why: each thing that it's lent is a line in the account or was on loan already.
  - `is`: and what it looks at is there.
    Why: the account says so, and what's on loan never changes.
- `give`: calling one that changes something keeps it right too.
  Why: the line for what it got is crossed off, and a new one says what came back. All the other lines are about other boxes.
  - `other`: what it's lent isn't in the line that it got.
    Why: it's in another line, or it was on loan already.
  - `within`: it only gets what the caller has.
    Why: each line is about boxes that were there at the start.
  - `is`: and what it gets is what the lines say.
    Why: the account was right until now.

Whatever a function does with its permissions, the account knows what's in memory, and nobody uses a box that isn't theirs. That's why a permission has nothing in it when the program runs. The account
was only needed for the proof. -/
theorem Account.right {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)}
    {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held) :
    Right start lent ws held := by
  induction h with
  | begin =>
    refine ⟨fun _ => nofun, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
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
    have has {v : UInt8} (b : Address bits) : (Erased.mk (p.holds v)).out.Has b ↔ b = p.addr := by
      simp only [Erased.out_mk, Piece.Has, holds_byte]; split <;> simp [*]
    refine r.swap hi (fun _ => r.part i _ hi _ ((has _).2 rfl)) (fun _ _ _ _ _ _ => trivial) (fun a ha => (has a).2 ((has a).1 ha)) ?_ ?_
    · rintro m _ rfl a ha; exact ite_eq_right fun e => ha ((has a).2 e)
    · rintro m _ rfl a v hv
      have e := (has a).1 (by rw [Piece.Has, hv]; nofun)
      subst e
      simp only [Erased.out_mk, holds_byte, ite_true, Option.some.injEq] at hv
      exact (ite_eq_left rfl).trans hv
  | @writeWord ws held _ i p x hi y r =>
    have has {v : UInt64} (b : Address bits) : (Erased.mk (p.holds v)).out.Has b ↔ row p.addr 8 b := by
      simp only [Erased.out_mk, Piece.Has, holds_word]
      by_cases h : (b - p.addr).toNat < 8
      · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => nofun⟩
      · rw [ite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
    refine r.swap hi (fun _ b hb => r.part i _ hi _ ((has _).2 hb)) (fun _ _ _ _ _ _ => trivial) (fun a ha => (has a).2 ((has a).1 ha)) ?_ ?_
    · rintro m _ rfl a ha; exact ite_eq_right fun e => ha ((has a).2 e)
    · rintro m _ rfl a v hv
      have e := (has a).1 (by rw [Piece.Has, hv]; nofun)
      simp only [Erased.out_mk, holds_word, show (a - p.addr).toNat < 8 from e, ite_true, Option.some.injEq] at hv
      exact (ite_eq_left (show (a - p.addr).toNat < 8 from e)).trans hv
  | @lookWord ws held _ i c hi p x part r =>
    exact r.quiet (fun _ b hb => .inl (r.part i c hi _ (by rw [Piece.Has, at_word part hb]; nofun))) (fun _ _ h => h) fun _ m m' hm _ after b hb =>
      r.true_ m m' hm after i c hi _ _ (at_word part hb)
  | @lookLentWord ws held _ c there p x part r =>
    exact r.quiet (fun _ b hb => .inr ⟨_, there, by rw [Piece.Has, at_word part hb]; nofun⟩) (fun _ _ h => h) fun loan m m' _ hl after b hb =>
      r.lent_still loan hl after _ there _ _ (at_word part hb)
  | @look ws held _ i c hi p x part r =>
    have there := at_byte part
    exact r.quiet (fun _ => .inl (r.part i c hi _ (by rw [Piece.Has, there]; nofun))) (fun _ _ h => h) fun _ m m' hm _ after =>
      r.true_ m m' hm after i c hi _ _ there
  | @lookLent ws held _ c there p x part r =>
    have at_ := at_byte part
    exact r.quiet (fun _ => .inr ⟨_, there, by rw [Piece.Has, at_]; nofun⟩) (fun _ _ h => h) fun loan m m' _ hl after =>
      r.lent_still loan hl after _ there _ _ at_
  | @call ws held _ looks can r =>
    refine r.quiet (fun _ => ⟨fun a h => absurd rfl h, fun a ⟨l, hl, ha⟩ => ?_, fun a h => absurd rfl h, fun _ h => absurd rfl h⟩)
      (fun m m' h => funext fun a => h.1 a fun h => h rfl) fun loan m m' hm hl after => ⟨nofun, fun l h => ?_⟩
    · rcases can l hl with h | ⟨i, c, hi, rfl⟩
      · exact .inr ⟨l, h, ha⟩
      · exact .inl (r.part i c hi a ha)
    · rcases can l h with h | ⟨i, c, hi, rfl⟩
      · exact r.lent_still loan hl after l h
      · exact r.true_ m m' hm after i c hi
  | @give ws held _ i c hi gave back is part looks can r =>
    subst is
    -- Whatever else gets lent isn't on the line that's handed over.
    have other {l : Piece bits} (h : l ∈ looks) : l ∈ lent ∨ ∃ (j : Nat) (d : Erased (Piece bits)), j ≠ i ∧ held[j]? = some (some d) ∧ l = d.out := by
      refine (can l h).imp id ?_
      rintro ⟨j, d, hj, rfl⟩
      rw [List.getElem?_set] at hj
      split at hj
      · split at hj <;> cases hj
      · exact ⟨j, d, by omega, hj, rfl⟩
    refine r.swap hi (fun loan => ⟨r.part i c hi, fun a ⟨l, hl, ha⟩ => ?_, part, fun a ha ⟨l, hl, ha'⟩ => ?_⟩)
      (fun loan m m' hm hl after => ⟨r.true_ m m' hm after i c hi, fun l h => ?_⟩) (fun a ha => part a (by simpa using ha)) (fun m m' h => h.1)
      fun m m' h => by simpa using h.2
    · rcases other hl with h | ⟨j, d, -, hj, rfl⟩
      · exact .inr ⟨l, h, ha⟩
      · exact .inl (r.part j d hj a ha)
    · rcases other hl with h | ⟨j, d, ne, hj, rfl⟩
      · exact loan a (r.part i c hi a ha) ⟨l, h, ha'⟩
      · exact r.others hi j d ne hj a ha ha'
    · rcases other h with h | ⟨j, d, -, hj, rfl⟩
      · exact r.lent_still loan hl after l h
      · exact r.true_ m m' hm after j d hj

/-! Ways to say that something can be lent, for the command in `Compiler/Compile.lean`. -/

theorem CanLend.line {loans : List (Piece bits)} {held : List (Option (Erased (Piece bits)))} (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) (l : Piece bits)
    (is : l = c.out) : CanLend loans held l := .inr ⟨i, c, hi, is⟩

theorem CanLend.loan {loans : List (Piece bits)} {held : List (Option (Erased (Piece bits)))} (i : Nat) (l : Piece bits) (is : loans[i]? = some l) : CanLend loans held l :=
  .inl (List.mem_of_getElem? is)

theorem CanLend.none {loans : List (Piece bits)} {held : List (Option (Erased (Piece bits)))} : ∀ l ∈ ([] : List (Piece bits)), CanLend loans held l := nofun

theorem CanLend.more {loans looks : List (Piece bits)} {held : List (Option (Erased (Piece bits)))} {l : Piece bits} (first : CanLend loans held l)
    (rest : ∀ l ∈ looks, CanLend loans held l) : ∀ k ∈ l :: looks, CanLend loans held k := by
  intro k hk; rcases List.mem_cons.1 hk with rfl | hk
  · exact first
  · exact rest k hk

/-! ## Nothing gets lost

`Account.right` says that nobody ends up with a box that wasn't there at the start. This is the other way around: no box disappears, unless some other function kept it. -/

/-- **English:** whatever another function got to keep, it gave all of it back. -/
def Act.GivesBack : Act bits → Prop
  | .called gave _ back => ∀ a, gave.Has a → back.Has a
  | _ => True

theorem gives_nil : ∀ a ∈ ([] : List (Act bits)), a.GivesBack := nofun
theorem gives_more {a : Act bits} {as : List (Act bits)} (h : a.GivesBack) (rest : ∀ a ∈ as, a.GivesBack) : ∀ b ∈ a :: as, b.GivesBack := by
  intro b hb; rcases List.mem_cons.1 hb with rfl | hb
  · exact h
  · exact rest b hb
theorem gives_empty (looks : List (Piece bits)) (back : Piece bits) : (Act.called .empty looks back).GivesBack := fun _ h => absurd rfl h

/-- **Math:** a ∈ dom(cᵢ) for some i that isn't crossed off -/
def Kept (held : List (Option (Erased (Piece bits)))) (a : Address bits) : Prop := ∃ (i : Nat) (c : Erased (Piece bits)), held[i]? = some (some c) ∧ c.out.Has a

/-- A line was crossed off, and what was on it is on the new lines. -/
theorem Kept.change {held more : List (Option (Erased (Piece bits)))} {i : Nat} {c : Erased (Piece bits)} {a : Address bits} (hi : held[i]? = some (some c)) (k : Kept held a)
    (new : c.out.Has a → Kept more a) : Kept (held.set i none ++ more) a := by
  obtain ⟨j, d, hj, ha⟩ := k
  by_cases e : j = i
  · subst e; cases hi.symm.trans hj
    obtain ⟨k, e, hk, h⟩ := new ha
    exact ⟨held.length + k, e, by rw [List.getElem?_append_right (by simp)]; simpa using hk, h⟩
  · have l : j < held.length := (List.getElem?_eq_some_iff.1 hj).1
    exact ⟨j, d, by rw [List.getElem?_append_left (by simpa using l), List.getElem?_set_ne (by omega)]; exact hj, ha⟩

theorem Kept.one {c : Erased (Piece bits)} {a : Address bits} (h : c.out.Has a) : Kept [some c] a := ⟨0, c, rfl, h⟩

/-- **English:** every box that was there at the start is on some line, as long as the other functions gave back what they got. -/
theorem Account.keeps {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held)
    (back : ∀ w ∈ ws, w.GivesBack) {a : Address bits} (ha : start.Has a) : Kept held a := by
  induction h with
  | begin => exact .one (by rw [Erased.out_mk]; exact ha)
  | cut _ i hi b part ih =>
    refine (ih back).change hi fun h => ?_
    by_cases hb : b.out.Has a
    · exact ⟨0, _, rfl, hb⟩
    · refine ⟨1, _, rfl, ?_⟩
      have := Classical.not_not.1 hb
      simpa [Piece.Has, Piece.without, this] using h
  | @join ws held _ i j ne b c hi hj ih =>
    have k := (ih back).change (more := [some b]) hi .one
    obtain ⟨n, d, hn, h⟩ := k
    have l : i < held.length := (List.getElem?_eq_some_iff.1 hi).1
    have l' : j < held.length := (List.getElem?_eq_some_iff.1 hj).1
    have both (h : b.out.Has a ∨ c.out.Has a) : Kept (((held.set i none).set j none) ++ [some (.mk (b.out.join c.out))]) a := by
      refine ⟨held.length, .mk (b.out.join c.out), by rw [List.getElem?_append_right (by simp)]; simp, ?_⟩
      simp only [Erased.out_mk, Piece.Has, Piece.join]
      cases e : b.out a with
      | some v => simp
      | none => rcases h with h | h
                · exact absurd e h
                · simpa [Piece.Has] using h
    rcases Account.lookup hn with ⟨ni, ln, hn⟩ | ⟨ln, hn⟩
    · by_cases e : n = j
      · subst e; cases hj.symm.trans hn; exact both (.inr h)
      · refine ⟨n, d, ?_, h⟩
        rw [List.getElem?_append_left (by simpa using ln), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hn
    · generalize n - held.length = m at hn
      match m, hn with | 0, hn => cases hn; exact both (.inl h)
  | as _ i hi d same ih => exact (ih back).change hi fun h => .one (same ▸ h)
  | write _ i p hi y ih =>
    exact (ih fun w hw => back w (List.mem_append_left _ hw)).change hi fun h => .one fun h' => by
      rw [Erased.out_mk] at h h'; exact h ((p.same_boxes _ _ a).1 h')
  | writeWord _ i p hi y ih =>
    exact (ih fun w hw => back w (List.mem_append_left _ hw)).change hi fun h => .one fun h' => by
      rw [Erased.out_mk] at h h'; exact h ((p.same_boxes _ _ a).1 h')
  | look _ _ _ _ _ _ ih | lookLent _ _ _ _ _ ih | lookWord _ _ _ _ _ _ ih | lookLentWord _ _ _ _ _ ih | call _ _ _ ih =>
    exact ih fun w hw => back w (List.mem_append_left _ hw)
  | give _ i hi gave b is part looks can ih =>
    refine (ih fun w hw => back w (List.mem_append_left _ hw)).change hi fun h => .one ?_
    rw [Erased.out_mk]; exact back _ (List.mem_append_right _ (.head _)) a (by rw [is]; exact h)

/-- **English:** at the end there's only one line left, and that's the memory of the answer. So everything is in there. -/
theorem Account.all_kept {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held)
    (back : ∀ w ∈ ws, w.GivesBack) (i : Nat) {last : Erased (Piece bits)} (hi : held[i]? = some (some last)) (only : (held.zipIdx.all fun (o, j) => o.isNone || j == i) = true)
    {y : Piece bits} (memory : y = last.out) (a : Address bits) (ha : start.Has a) : y.Has a := by
  obtain ⟨j, c, hj, k⟩ := h.keeps back ha
  have := List.all_eq_true.1 only (some c, j) (by rw [List.mem_zipIdx_iff_getElem?]; exact hj)
  obtain rfl : j = i := by simpa using this
  cases hi.symm.trans hj; exact memory ▸ k

/-- **English:** whatever a function has was there at the start. -/
theorem Account.mine {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held)
    (i : Nat) {c : Erased (Piece bits)} (hi : held[i]? = some (some c)) {a : Piece bits} (ha : a = c.out) (x : Address bits) (hx : a.Has x) : start.Has x :=
  h.right.part i c hi x (ha ▸ hx)

/-- **English:** two things that a function has at the same time share no box. -/
theorem Account.are_apart {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held)
    (i j : Nat) (ne : i ≠ j) {c d : Erased (Piece bits)} (hi : held[i]? = some (some c)) (hj : held[j]? = some (some d)) {a b : Piece bits} (ha : a = c.out) (hb : b = d.out) : a.Apart b :=
  ha ▸ hb ▸ h.right.apart i j c d ne hi hj

end LeanLean.Compile
