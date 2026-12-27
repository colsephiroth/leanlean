import Tests.X86.Making

/-! What a claim about numbers of any size looks like, and how much memory they need. A function that only meets small numbers needs no more than before. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

theorem add_compiled (xs : List Nat) (k : Nat) (desk v w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value v (made xs) :: .value w (made k) :: others)) :
    Makes linux add.code leanCounts desk (desk, v, w, P) (add xs k) others P (add.room xs k) 544 := add.compiled xs k desk v w others P h

theorem add_turn (xs out : List Nat) : add.making_reverseAux.room xs out = 24 * xs.length := by
  induction xs generalizing out with
  | nil => exact add.making_reverseAux.room.does [] out
  | cons x xs ih => rw [add.making_reverseAux.room.does]; simp only [ih, List.length_cons]; omega
theorem add_loop (k : Nat) (xs out : List Nat) (small : ∀ x ∈ xs, x + k < 2 ^ 63) : add.making_loop.room k xs out = 48 * xs.length + 24 * out.length := by
  induction xs generalizing out with
  | nil => exact (add.making_loop.room.does k [] out).trans ((add_turn out []).trans (by simp))
  | cons x xs ih =>
    rw [add.making_loop.room.does]
    simp only [ih _ fun x h => small x (.tail _ h), numberNeed, ite_eq_left (small x (.head _)), List.length_cons]
    omega
/-- **Math:** if x + k < 2⁶³ for all x ∈ xs, then room(add, xs, k) = 48 · |xs|. -/
theorem add_small (xs : List Nat) (k : Nat) (small : ∀ x ∈ xs, x + k < 2 ^ 63) : add.room xs k = 48 * xs.length := add_loop k xs [] small

end Tests.Making
