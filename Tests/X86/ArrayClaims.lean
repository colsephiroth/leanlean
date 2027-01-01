import Tests.X86.Arrays
import Tests.X86.ArrayLoops
import Tests.Arm.ArrayLoops

/-! What the claims about functions that make and change arrays look like, how much memory they need, and what `compile_def` says no to. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- However long the array is, sorting it needs the same stack. -/
theorem sort_compiled (xs : Array Nat) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux sort.code leanCounts desk (desk, w, P) (sort xs) others P (sort.room xs) 528 := sort.compiled xs desk w others P h

/-- **Math:** the code gives back ((x₁, k), (x₂, k + 1), …, (xₙ, k + n − 1))

**English:** that's Lean's own `zipIdx`, and not only our loop. -/
theorem numbered_compiled (xs : Array Nat) (k : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made k) :: others)) :
    Makes linux numbered.code leanCounts desk (desk, w, v, P) (xs.zipIdx k) others P (numbered.room xs k) 560 := numbered.compiled xs k desk w v others P h
/-- The same on Arm. -/
theorem numbered_compiled_arm (xs : Array Nat) (k : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made k) :: others)) :
    Makes Arm.bare numbered.arm.code leanCounts desk (desk, w, v, P) (xs.zipIdx k) others P (numbered.arm.room xs k) 848 := numbered.arm.compiled xs k desk w v others P h

/-- The number comes second, it starts at `k`, and nothing gets lost at either end. -/
example : numbered #[5, 6, 7] 3 = #[(5, 3), (6, 4), (7, 5)] ∧ numbered #[] 3 = #[] ∧ byPlace #[5, 6, 7] = #[5, 7, 9] := by decide +kernel

/-- **Math:** for i ≤ n, the code gives back (x₁, …, xᵢ, x, xᵢ₊₁, …, xₙ), and otherwise xs

**English:** that's Lean's own `insertIdxIfInBounds`, and not only our loop. -/
theorem squeezeIn_compiled (xs : Array Nat) (i x : Nat) (desk w v u : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made i) :: .value u (made x) :: others)) :
    Makes linux squeezeIn.code leanCounts desk (desk, w, v, u, P) (xs.insertIdxIfInBounds i x) others P (squeezeIn.room xs i x) 384 := squeezeIn.compiled xs i x desk w v u others P h
/-- The same on Arm. -/
theorem squeezeIn_compiled_arm (xs : Array Nat) (i x : Nat) (desk w v u : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made i) :: .value u (made x) :: others)) :
    Makes Arm.bare squeezeIn.arm.code leanCounts desk (desk, w, v, u, P) (xs.insertIdxIfInBounds i x) others P (squeezeIn.arm.room xs i x) 480 := squeezeIn.arm.compiled xs i x desk w v u others P h

/-- In front, in the middle, at the end, and behind the end, where there's no such place. -/
example : squeezeIn #[5, 6] 0 9 = #[9, 5, 6] ∧ squeezeIn #[5, 6] 1 9 = #[5, 9, 6] ∧ squeezeIn #[5, 6] 2 9 = #[5, 6, 9] ∧ squeezeIn #[5, 6] 3 9 = #[5, 6] := by decide +kernel

/-! ## How much memory -/

/-- A push may need one new block. -/
theorem oneMore_room (xs : Array Nat) (x : Nat) : oneMore.room xs x = rowNeed 24 (xs.size + 1) := rfl

/-- That's at most twice as much as the array takes, and at least 32. -/
theorem rowNeed_most (k : Nat) : rowNeed 24 k ≤ 32 + 2 * (24 + 8 * k) := by
  obtain ⟨j, j5, e, least⟩ := rowRoom_power (24 + 8 * k)
  rw [rowNeed, e]
  by_cases big : j = 5
  · subst big; omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := least i (by omega) (by omega); rw [Nat.pow_succ]; omega

/-! ## The sort is right

The compiler says that the machine code gives back `sort xs`. That `sort xs` has the same things in it is ordinary math about an ordinary function. -/

theorem sink_same (xs : Array Nat) (i : Nat) : (sink xs i).Perm xs := by
  fun_induction sink xs i with
  | case1 xs i h less ih => exact ih.trans (Array.swap_perm ..)
  | case2 | case3 => exact .refl _
theorem sort_same (xs : Array Nat) : (sort xs).Perm xs := by
  unfold sort
  suffices ∀ n i (ys : Array Nat), (sortFrom ys n i).Perm ys from this ..
  intro n i ys
  fun_induction sortFrom ys n i with
  | case1 ys i h ih => exact ih.trans (sink_same ..)
  | case2 => exact .refl _

end Tests.Making
