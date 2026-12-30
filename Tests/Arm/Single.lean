import Tests.Single
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Single.lean` as Arm machine code. -/

namespace Tests.Making

compile_def further for arm
compile_def atStart for arm
compile_def atEnd for arm
compile_def firstList for arm
compile_def Shelf.put for arm
compile_def turnFront for arm

end Tests.Making
