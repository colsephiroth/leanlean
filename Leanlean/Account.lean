import Leanlean.Straight

/-! # Layer 5: keeping account of permissions

A permission has nothing in it, so there's nothing for a machine to compute. But what a function does with its permissions says
exactly what happens to memory: `Ptr.write` stores a byte, and `cut`, `join` and `as` change only who may use which box.

So the compiler goes through a function and keeps an account: what has been stored so far, and which permissions are there now,
each with its piece of memory. A permission that's used up is crossed off. The rules below are the only ways to change the
account, and `Account.right` proves that the account is never wrong about memory.

That's why the compiler doesn't need the use-it-once check: using something a second time would mean using a line that's crossed
off.
-/

namespace Leanlean.Compile

/-- **Math:** Account(c₀, ws, [c₁, c₂, …]): start with the piece c₀ and do the stores ws. Then every cᵢ that isn't crossed off
is in memory, and no two of them share a box.

**English:** `ws` is what has been stored, and `held` is which permissions there are. `none` stands for one that's used up. -/
inductive Account (start : Piece) : List Store → List (Option (Erased Piece)) → Prop where
  /-- It starts with one permission, for all the memory that came with the argument. -/
  | begin : Account start [] [some (.mk start)]
  | cut {ws held} (h : Account start ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c))
      (a : Erased Piece) (part : a.out.PartOf c.out) :
      Account start ws (held.set i none ++ [some a, some (.mk (c.out.without a.out))])
  | join {ws held} (h : Account start ws held) (i j : Nat) (ne : i ≠ j) {a b : Erased Piece}
      (hi : held[i]? = some (some a)) (hj : held[j]? = some (some b)) :
      Account start ws ((held.set i none).set j none ++ [some (.mk (a.out.join b.out))])
  | as {ws held} (h : Account start ws held) (i : Nat) {c : Erased Piece} (hi : held[i]? = some (some c))
      (d : Erased Piece) (same : c.out = d.out) : Account start ws (held.set i none ++ [some d])
  | write {ws held} (h : Account start ws held) (i : Nat) (p : Ptr UInt8) {x : UInt8}
      (hi : held[i]? = some (some (.mk (p.holds x)))) (y : UInt8) :
      Account start (ws ++ [(p.addr, y.toBitVec)]) (held.set i none ++ [some (.mk (p.holds (Erased.mk y).out))])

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
structure Right (start : Piece) (ws : List Store) (held : List (Option (Erased Piece))) : Prop where
  /-- Every store went to a box that was there at the start. -/
  inside : ∀ w ∈ ws, start.Has w.1
  /-- No permission is for a box that wasn't there at the start. -/
  part : ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → ∀ a, c.out.Has a → start.Has a
  /-- No two permissions share a box. -/
  apart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → held[i]? = some (some c) → held[j]? = some (some d) → c.out.Apart d.out
  /-- What a permission says is what's in memory, once the stores are done. -/
  true_ : ∀ m, start.In m → ∀ (i : Nat) (c : Erased Piece), held[i]? = some (some c) → c.out.In (put m ws)

/-- One line is crossed off, and new ones are added that share its boxes among them. Nothing is stored. -/
theorem Right.change {start : Piece} {ws : List Store} {held more : List (Option (Erased Piece))} (r : Right start ws held)
    (old : Word → Prop) (gone : List Nat) (left : List (Option (Erased Piece)))
    (keep : ∀ (j : Nat) (c : Erased Piece), (left ++ more)[j]? = some (some c) →
      (j < held.length ∧ j ∉ gone ∧ held[j]? = some (some c)) ∨ (held.length ≤ j ∧ more[j - held.length]? = some (some c)))
    (was : ∀ a, old a → start.Has a)
    (others : ∀ (j : Nat) (c : Erased Piece), j ∉ gone → held[j]? = some (some c) → ∀ a, old a → ¬ c.out.Has a)
    (new : ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → ∀ a, c.out.Has a → old a)
    (newApart : ∀ (i j : Nat) (c d : Erased Piece), i ≠ j → more[i]? = some (some c) → more[j]? = some (some d) → c.out.Apart d.out)
    (newTrue : ∀ m, start.In m → ∀ (j : Nat) (c : Erased Piece), more[j]? = some (some c) → c.out.In (put m ws)) :
    Right start ws (left ++ more) where
  inside := r.inside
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

theorem Right.others {start : Piece} {ws : List Store} {held : List (Option (Erased Piece))} (r : Right start ws held) {i : Nat}
    {c : Erased Piece} (hi : held[i]? = some (some c)) (j : Nat) (d : Erased Piece) (ne : j ≠ i)
    (hj : held[j]? = some (some d)) (a : Word) (ha : c.out.Has a) : ¬ d.out.Has a := by
  rcases r.apart j i d c ne hj hi a with h | h
  · exact fun h' => h' h
  · exact absurd h ha

end Account

open Account in
/-- **The account is right.** Whatever a function does with its permissions, this holds at every point. -/
theorem Account.right {start : Piece} {ws : List Store} {held : List (Option (Erased Piece))} (h : Account start ws held) :
    Right start ws held := by
  induction h with
  | begin =>
    refine ⟨nofun, ?_, ?_, ?_⟩
    · intro i c hi a ha
      match i, hi with | 0, hi => cases hi; simpa using ha
    · intro i j c d ne hi hj
      match i, j, hi, hj with | 0, 0, _, _ => exact absurd rfl ne
    · intro m hm i c hi
      match i, hi with | 0, hi => cases hi; simpa [put] using hm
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
      rcases List.mem_append.1 hw with h | h
      · exact r.inside w h
      · cases List.mem_singleton.1 h; exact here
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
      rw [put_append]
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

end Leanlean.Compile
