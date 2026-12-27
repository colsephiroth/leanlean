import Tests.X86.Arrays
import Tests.X86.ArrayLoops

/-! What the claims about functions that make and change arrays look like, how much memory they need, and what `compile_def` says no to. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- However long the array is, sorting it needs the same stack. -/
theorem sort_compiled (xs : Array Nat) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux sort.code leanCounts desk (desk, w, P) (sort xs) others P (sort.room xs) 1000 := sort.compiled xs desk w others P h

/-! ## How much memory -/

/-- A push may need one new block. -/
theorem oneMore_room (xs : Array Nat) (x : Nat) : oneMore.room xs x = rowNeed 24 (xs.size + 1) := rfl

/-- That's at most twice as much as the array takes, and at least 32. -/
theorem rowNeed_most (k : Nat) : rowNeed 24 k ≤ 32 + 2 * (24 + 8 * k) := by
  unfold rowNeed rowRoom; have := Nat.nextPowerOfTwo_le_two_mul (24 + 8 * k); omega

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

/-! ## What it says no to -/

def madeUp (xs : Array Nat) (i : Nat) : Array Nat := #[xs[i]!]
#guard_msgs in
compile_def madeUp

def takeApart (xs : Array Nat) : Array Nat := match xs with | ⟨l⟩ => ⟨0 :: l⟩
#guard_msgs in
compile_def takeApart

def inOrder (xs : Array Nat) : Array Nat := xs.qsort
#guard_msgs in
compile_def inOrder

end Tests.Making
