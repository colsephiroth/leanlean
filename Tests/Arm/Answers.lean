import Tests.Answers
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Answers.lean` as Arm machine code. -/

namespace Tests.Making

compile_def sumOf for arm
compile_def productOf for arm
compile_def largestOf for arm
compile_def fromDigits for arm
compile_def lengths for arm
compile_def factorialIn for arm

end Tests.Making
