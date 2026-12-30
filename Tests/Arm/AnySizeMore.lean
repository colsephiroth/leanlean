import Tests.AnySize
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/AnySize.lean` that go through a loop with numbers of any size, or make them from smaller ones, as Arm machine code. -/

namespace Tests.Making

compile_def fibs for arm
compile_def factorials for arm
compile_def fromWord for arm
compile_def plusLarge for arm
compile_def lastDigit for arm

end Tests.Making
