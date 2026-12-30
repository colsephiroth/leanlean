import Tests.WithIO
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/WithIO.lean` as Arm machine code. -/

namespace Tests.Making

compile_def halvesOf for arm
compile_def allNotZero for arm
compile_def beforeZero for arm
compile_def arrayNotZero for arm

end Tests.Making
