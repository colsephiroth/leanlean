import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Making.lean` that call other ones on the way, as Arm machine code. -/

namespace Tests.Making

compile_def twoOf for arm
compile_def between for arm
compile_def copies for arm
compile_def threeOf for arm
compile_def fourMore for arm
compile_def fourOf for arm

end Tests.Making
