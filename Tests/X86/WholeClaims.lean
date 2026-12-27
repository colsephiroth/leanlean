import Tests.X86.WholeMore

/-! What a claim about `Int`s looks like, and how much memory they need: nothing at all, as long as each one fits in 32 bits. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

theorem turn_compiled (p : Place) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made p) :: others)) :
    Makes linux Place.turn.code leanCounts desk (desk, w, P) p.turn others P (Place.turn.room p) 336 := Place.turn.compiled p desk w others P h

/-- A small one needs no block. -/
theorem small_free {a most k : Nat} {i : Int} (h : -2 ^ 31 ≤ i ∧ i < 2 ^ 31) : intNeed 2147483648 a most i k = 0 := by unfold intNeed; exact ite_eq_left (by omega)
theorem small_yes {i : Int} (h : -2 ^ 31 ≤ i ∧ i < 2 ^ 31) : intSmall i = true := decide_eq_true (by omega)

/-- **Math:** if −2³¹ < y < 2³¹, then room(turn, (x, y)) = 24. That's the cell for the new point. -/
theorem turn_small (p : Place) (small : -2 ^ 31 < p.y ∧ p.y < 2 ^ 31) : Place.turn.room p = 24 := by
  obtain ⟨x, y⟩ := p
  show intMinus.room y + 24 = 24
  have yes : intSmall y = true := small_yes (by simp only at small; omega)
  have is : -y = _ := congrFun int_minus y
  rw [intMinus, ite_eq_left yes] at is
  rw [intMinus.room, dite_eq_left yes, ← UInt64.wrappingSub_eq, ← is, small_free (by simp only at small; omega)]

/-- **Math:** if a < 2³¹ and b < 2³¹, then room(difference, a, b) = 0. -/
theorem difference_small (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) : difference.room a b = 0 := by
  have yes : intSmall (.ofNat a) = true ∧ intSmall (.ofNat b) = true := ⟨small_yes (by simp; omega), small_yes (by simp; omega)⟩
  have is : (a : Int) - b = _ := congrFun (congrFun int_sub (.ofNat a)) (.ofNat b)
  rw [intSub, ite_eq_left yes] at is
  rw [difference.room, intSub.room, dite_eq_left yes, ← UInt64.wrappingSub_eq, ← is, small_free (i := (a : Int) - b) (by omega),
    small_free (i := .ofNat a) (by simp; omega), small_free (i := .ofNat b) (by simp; omega)]

end Tests.Making
