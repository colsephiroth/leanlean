import Tests.Answers
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The functions from `Tests/Answers.lean` as x86-64 machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def sumOf
compile_def productOf
compile_def largestOf
compile_def fromDigits
compile_def lengths
compile_def factorialIn

end Tests.Making
