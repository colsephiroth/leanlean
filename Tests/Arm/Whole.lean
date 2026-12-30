import Tests.Whole
import LeanLean.Programs.Pool.WholeArm

/-! Functions from `Tests/Whole.lean` that work out and compare `Int`s, as Arm machine code. -/

namespace Tests.Making

compile_def intWork for arm
compile_def intShare for arm
compile_def intAsk for arm
compile_def intSum for arm
compile_def intInsert for arm

end Tests.Making
