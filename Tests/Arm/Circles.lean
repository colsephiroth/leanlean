import Tests.Circles
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Circles.lean` as Arm machine code. -/

namespace Tests.Making

compile_def stepsFrom for arm
compile_def cubed for arm
compile_def orZero for arm
compile_def firstItem for arm
compile_def sizeIfOther for arm

end Tests.Making
