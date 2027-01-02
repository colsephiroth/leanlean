import Tests.AnySize
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Functions from `Tests/AnySize.lean` that go through a loop with numbers of any size, or make them from smaller ones, as x86-64 machine code. -/

namespace Tests.Making

compile_def fibs
compile_def factorials
compile_def fromWord
compile_def plusLarge
compile_def lastDigit

end Tests.Making
