import Leanlean.Permission

/-! # Layer 5: keeping account of permissions

A permission has nothing in it, so there's nothing for a machine to compute. But what a function does with its permissions says
exactly what happens to memory: `Ptr.write` stores a byte, `Ptr.readIn` loads one, and `cut`, `join` and `as` change only who may use which
box.

So the compiler goes through a function and keeps an account: what has been loaded and stored so far, and which permissions are there now,
each with its piece of memory. A permission that's used up is crossed off. Looking at something crosses nothing off, and that's all that
lending is here. What was lent to the function itself isn't a line in the account at all: there's a rule for looking at it, and no other. The
rules below are the only ways to change the account, and `Account.right` proves that the account is never wrong about memory.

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

/-- Something that a function does with memory: it got this byte from there, or it put this byte there. -/
inductive Act where
  | got (a : Word) (v : Byte)
  | put (a : Word) (v : Byte)

/-- What gets stored on the way. -/
def stored : List Act → List Store
  | [] => []
  | .got .. :: as => stored as
  | .put a v :: as => (a, v) :: stored as

theorem stored_append (as bs : List Act) : stored (as ++ bs) = stored as ++ stored bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [stored, ih]

/-- **English:** start with this memory and do all that. Then every `got` really gets the byte that it says. -/
def GetsRight (m : Mem) : List Act → Prop
  | [] => True
  | .got a v :: as => m a = v ∧ GetsRight m as
  | .put a v :: as => GetsRight (put m [(a, v)]) as

theorem getsRight_append (m : Mem) (as bs : List Act) : GetsRight m (as ++ bs) ↔ GetsRight m as ∧ GetsRight (put m (stored as)) bs := by
  induction as generalizing m with
  | nil => simp [GetsRight, stored, put]
  | cons a as ih =>
    cases a with
    | got => simp only [List.cons_append, GetsRight, ih, stored, and_assoc]
    | put a v => simp only [List.cons_append, GetsRight, ih, stored]; rw [← put_append]; rfl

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
  /-- Every store went to a box that was there at the start. -/
  inside : ∀ w ∈ stored ws, start.Has w.1
  /-- It looked only at what was there at the start, and at what's on loan. -/
  seen : ∀ a v, Act.got a v ∈ ws → start.Has a ∨ lent.Has a
  /-- What it got is what was in memory at that moment, if nothing on loan is also the function's own. -/
  gets : (∀ a, start.Has a → ¬ lent.Has a) → ∀ m, start.In m → lent.In m → GetsRight m ws
  /-- No permission is for a box that wasn't there at the start. -/
  part : ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → ∀ a, c.out.Has a → start.Has a
  /-- No two permissions share a box. -/
  apart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → held[i]? = some (some c) → held[j]? = some (some d) → c.out.Apart d.out
  /-- What a permission says is what's in memory, once the stores are done. -/
  true_ : ∀ m, start.In m → ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → c.out.In (put m (stored ws))

/-- One line is crossed off, and new ones are added that share its boxes among them. Nothing is stored. -/
theorem Right.change {start lent : Piece} {ws : List Act} {held more : List (Option (Erased Piece))} (r : Right start lent ws held)
    (old : Word → Prop) (gone : List Nat) (left : List (Option (Erased Piece)))
    (keep : ∀ (j : Nat) (c : Erased Piece), (left ++ more)[j]? = some (some c) →
      (j < held.length ∧ j ∉ gone ∧ held[j]? = some (some c)) ∨ (held.length ≤ j ∧ more[j - held.length]? = some (some c)))
    (was : ∀ a, old a → start.Has a)
    (others : ∀ (j : Nat) (c : Erased Piece), j ∉ gone → held[j]? = some (some c) → ∀ a, old a → ¬ c.out.Has a)
    (new : ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → ∀ a, c.out.Has a → old a)
    (newApart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → more[i]? = some (some c) → more[j]? = some (some d) → c.out.Apart d.out)
    (newTrue : ∀ m, start.In m → ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → c.out.In (put m (stored ws))) :
    Right start lent ws (left ++ more) where
  inside := r.inside
  seen := r.seen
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
  true_ m hm i c hi := by
    rcases keep i c hi with ⟨_, _, h⟩ | ⟨_, h⟩
    · exact r.true_ m hm i c h
    · exact newTrue m hm _ c h

theorem Right.others {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held) {i : Nat}
    {c : Erased Piece} (hi : held[i]? = some (some c)) (j : Nat) (d : Erased Piece) (ne : j ≠ i)
    (hj : held[j]? = some (some d)) (a : Word) (ha : c.out.Has a) : ¬ d.out.Has a := by
  rcases r.apart j i d c ne hj hi a with h | h
  · exact fun h' => h' h
  · exact absurd h ha

/-- Looking at a byte changes nothing. -/
theorem Right.got {start lent : Piece} {ws : List Act} {held : List (Option (Erased Piece))} (r : Right start lent ws held) {c : Piece}
    {p : Ptr UInt8} {x : UInt8} (has : c.Has p.addr → start.Has p.addr ∨ lent.Has p.addr) (there : c.Has p.addr)
    (is : (∀ a, start.Has a → ¬ lent.Has a) → ∀ m, start.In m → lent.In m → put m (stored ws) p.addr = x.toBitVec) : Right start lent (ws ++ [.got p.addr x.toBitVec]) held where
  inside w hw := r.inside w (by simpa [stored_append, stored] using hw)
  seen a v h := by
    rcases List.mem_append.1 h with h | h
    · exact r.seen a v h
    · cases List.mem_singleton.1 h; exact has there
  gets loan m hm hl := (getsRight_append ..).2 ⟨r.gets loan m hm hl, is loan m hm hl, trivial⟩
  part := r.part
  apart := r.apart
  true_ m hm i c hi := by rw [stored_append]; simpa [stored] using r.true_ m hm i c hi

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
    refine ⟨nofun, nofun, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
    · intro i c hi a ha
      match i, hi with | 0, hi => cases hi; simpa using ha
    · intro i j c d ne hi hj
      match i, j, hi, hj with | 0, 0, _, _ => exact absurd rfl ne
    · intro m hm i c hi
      match i, hi with | 0, hi => cases hi; simpa [put, stored] using hm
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
    · intro m hm j d hj b v hb
      have old := r.true_ m hm i c hi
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
    · intro m hm k d hk x v hx
      match k, hk with
      | 0, hk =>
        cases hk
        simp only [Erased.out_mk, Piece.join] at hx
        cases e : a.out x with
        | none => rw [e] at hx; exact r.true_ m hm j b hj x v hx
        | some u => rw [e] at hx; cases hx; exact r.true_ m hm i a hi x _ e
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
    · intro m hm j e hj
      match j, hj with | 0, hj => cases hj; exact same ▸ r.true_ m hm i c hi
  | @write ws held _ i p x hi y r =>
    have here : start.Has p.addr := r.part i _ hi _ (by simp [Piece.Has, holds_byte])
    have boxes (b : Word) (hb : (p.holds y).Has b) : b = p.addr := by
      apply Classical.byContradiction; intro ne; exact hb (by simp [holds_byte, ne])
    have off (j : Nat) (d : Erased Piece) (ne : j ≠ i) (hj : held[j]? = some (some d)) : ¬ d.out.Has p.addr :=
      r.others hi j d ne hj p.addr (by simp [Piece.Has, holds_byte])
    constructor
    · intro w hw
      rw [stored_append] at hw
      rcases List.mem_append.1 hw with h | h
      · exact r.inside w h
      · cases List.mem_singleton.1 h; exact here
    · intro a v h
      rcases List.mem_append.1 h with h | h
      · exact r.seen a v h
      · simp at h
    · intro loan m hm hl; exact (getsRight_append ..).2 ⟨r.gets loan m hm hl, trivial⟩
    · intro j d hj b hb
      rcases lookup hj with ⟨_, _, h⟩ | ⟨_, h⟩
      · exact r.part j d h b hb
      · generalize j - held.length = k at h
        match k, h with | 0, h => cases h; rw [boxes b (by simpa using hb)]; exact here
    · intro j k d e ne hj hk b
      rcases lookup hj with ⟨nj, lj, hj⟩ | ⟨lj, hj⟩ <;> rcases lookup hk with ⟨nk, lk, hk⟩ | ⟨lk, hk⟩
      · exact r.apart j k d e ne hj hk b
      · generalize k - held.length = l at hk
        match l, hk with
        | 0, hk =>
          cases hk; by_cases h : b = p.addr
          · subst h; exact .inl (Classical.not_not.1 (off j d nj hj))
          · exact .inr (by simp [holds_byte, h])
      · generalize j - held.length = l at hj
        match l, hj with
        | 0, hj =>
          cases hj; by_cases h : b = p.addr
          · subst h; exact .inr (Classical.not_not.1 (off k e nk hk))
          · exact .inl (by simp [holds_byte, h])
      · have h1 : j - held.length = 0 := by
          have := (List.getElem?_eq_some_iff.1 hj).1; simp at this; omega
        have h2 : k - held.length = 0 := by
          have := (List.getElem?_eq_some_iff.1 hk).1; simp at this; omega
        omega
    · intro m hm j d hj b v hb
      rw [stored_append, put_append]
      rcases lookup hj with ⟨nj, _, hj⟩ | ⟨_, hj⟩
      · have : b ≠ p.addr := by rintro rfl; exact off j d nj hj (by rw [Piece.Has, hb]; nofun)
        exact (ite_eq_right this).trans (r.true_ m hm j d hj b v hb)
      · generalize j - held.length = k at hj
        match k, hj with
        | 0, hj =>
          cases hj
          have e := boxes b (by simp only [Erased.out_mk] at hb; rw [Piece.Has, hb]; nofun)
          subst e
          simp only [Erased.out_mk, holds_byte, ite_true, Option.some.injEq] at hb
          exact (ite_eq_left rfl).trans hb
  | @look ws held _ i c hi p x part r =>
    have there := at_byte part
    exact r.got (fun h => .inl (r.part i c hi _ h)) (by rw [Piece.Has, there]; nofun) fun _ m hm _ => r.true_ m hm i c hi _ _ there
  | @lookLent ws held _ c all p x part r =>
    subst all
    have there := at_byte part
    have has : c.out.Has p.addr := by rw [Piece.Has, there]; nofun
    -- What's on loan isn't ours to change, so it's still as it was.
    exact r.got .inr has fun loan m _ hl => (put_other _ fun w hw e => loan _ (r.inside w hw) (e ▸ has)).trans (hl _ _ there)

end Leanlean.Compile
