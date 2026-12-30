import Tests.WithIO
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/WithIO.lean` as Arm machine code. -/

namespace Tests.Making

compile_def notZero for arm
compile_def bothOf for arm
compile_def orJustZero for arm
compile_def firstOf for arm
compile_def needSome for arm
compile_def withMore for arm
compile_def keepAll for arm
compile_def outside for arm

end Tests.Making
