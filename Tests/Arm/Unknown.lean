import Tests.Unknown
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Unknown.lean` as Arm machine code. -/

namespace Tests.Making

compile_def joinFloats for arm
compile_def pick for arm
compile_def Job.add for arm
compile_def Job.title for arm
compile_def nameOr for arm

end Tests.Making
