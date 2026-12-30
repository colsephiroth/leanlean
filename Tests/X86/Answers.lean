import Tests.Answers
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Answers.lean` as x86-64 machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def sumOf
compile_def productOf
compile_def largestOf
compile_def fromDigits
compile_def lengths
compile_def factorialIn

end Tests.Making
