import Tests.Refs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Refs.lean` as Arm machine code. -/

namespace Tests.Refs

compile_def push for arm
compile_def fresh for arm
compile_def pushBoth for arm
compile_def exchange for arm
compile_def addAll for arm
compile_def keepLast for arm
compile_def orNothing for arm
compile_def own for arm
compile_def behind for arm
compile_def counted for arm

end Tests.Refs
