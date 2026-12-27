import Tests.X86.WholeMore

/-! What a claim about `Int`s looks like, and how much memory they need: nothing at all, as long as each one fits in a word. Otherwise no memory is ever enough, and the function says that it ran out. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

theorem turn_compiled (p : Place) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made p) :: others)) :
    Makes linux Place.turn.code leanCounts desk (desk, w, P) p.turn others P (Place.turn.room p) 240 := Place.turn.compiled p desk w others P h

/-- **Math:** if −2³¹ < y < 2³¹, then room(turn, (x, y)) = 24. That's the cell for the new point. -/
theorem turn_small (p : Place) (small : -2 ^ 31 < p.y ∧ p.y < 2 ^ 31) : Place.turn.room p = 24 := by
  obtain ⟨x, y⟩ := p
  show intMinus.room y + 24 = 24
  unfold intMinus.room
  cases y <;> grind [intPart, intNeg]

/-- **Math:** if a < 2³¹ and b < 2³¹, then room(difference, a, b) = 0. -/
theorem difference_small (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) : difference.room a b = 0 := by
  unfold difference.room intSub.room
  grind [intPart, intNeg]

end Tests.Making
