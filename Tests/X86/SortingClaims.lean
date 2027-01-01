import Tests.X86.Sorting
import Tests.Arm.Sorting

/-! What the claims about Lean's own `qsort` look like. It calls itself twice, so it looks on the way how much of the stack is left. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** let s = max(192, spare). For every array xs, the code comes back with at most s boxes of stack, and it gives xs.qsort(<), or 0 if memory or the stack didn't reach

**English:** that's Lean's own `qsort`, and not only our loop. `spare` is how much of the stack it may use, and that's written in the note on the desk. -/
theorem ranked_compiled (xs : Array Nat) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    Makes linux ranked.code leanCounts desk (desk, w, P) (xs.qsort (· < ·)) (.note spare :: others) P (ranked.room xs spare) (max 192 spare.toNat) := ranked.compiled xs desk w spare others P h small
/-- The same on Arm. -/
theorem ranked_compiled_arm (xs : Array Nat) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    Makes Arm.bare ranked.arm.code leanCounts desk (desk, w, P) (xs.qsort (· < ·)) (.note spare :: others) P (ranked.arm.room xs spare) (max 208 spare.toNat) := ranked.arm.compiled xs desk w spare others P h small

/-- Any two places, and any way to compare, also one that makes no sense as an order. What the code works with is the plain loop, and that's the same function. -/
example (xs : Array Nat) (lt : Nat → Nat → Bool) (i j : Nat) : xs.qsort lt i j = sortPart lt xs i j := qsort_way ..

end Tests.Making
