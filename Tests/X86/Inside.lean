import Tests.Inside
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Inside.lean` as x86-64 machine code. -/

namespace Tests.Refs

compile_def takeOut
compile_def takeTwo
compile_def asValue
compile_def orStart
compile_def always
compile_def ask
compile_def takeInCore
compile_def tick
compile_def waiting
compile_def noMarks
compile_def whatIsIn
compile_def fiveOrLess
compile_def swapMarks

end Tests.Refs
