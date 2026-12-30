import Tests.WhichWay
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/WhichWay.lean` as x86-64 machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def isBig
compile_def factorialBy
compile_def manyWays
compile_def isThere
compile_def howOften

compile_def twice
compile_def twice at any size
compile_def commonOf
compile_def commonOf at any size

/-! ## One Lean function, two promises -/

/-- Seven bytes: `mov rax, rdi`, `add rax, rdi` and `ret`. The claim asks for numbers that fit. -/
theorem twice_fits (n : Nat) (n_fits : n < 2 ^ 64) (answer_fits : twice n < 2 ^ 64) : Returns linux twice.code n (twice n) := twice.compiled n n_fits answer_fits
example : twice.code.length = 7 := by decide +kernel

/-- This one asks for nothing, and it's for every number. -/
theorem twice_any (n : Nat) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) :
    Makes linux twice.any.code leanCounts desk (desk, w, P) (twice n) others P (twice.any.room n) 480 := twice.any.compiled n desk w others P h

/-- As long as the answer is small, it takes no memory. -/
theorem twice_small (n : Nat) (small : n + n < 2 ^ 63) : twice.any.room n = 0 := by
  have h : n + n < 9223372036854775808 := small
  simp [twice.any.room, numberNeed, h]

/-- A function that makes values has only one version, and that's for any size. -/
def justOne (n : Nat) : List Nat := [n]
/--
error: In 'Tests.Making.justOne', numbers can be of any size already. It's enough to say: compile_def Tests.Making.justOne
-/
#guard_msgs in
compile_def justOne at any size

end Tests.Making
