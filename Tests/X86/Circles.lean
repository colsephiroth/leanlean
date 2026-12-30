import Tests.Circles
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Circles.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def stepsFrom
compile_def cubed
compile_def orZero
compile_def firstItem
compile_def sizeIfOther

end Tests.Making
