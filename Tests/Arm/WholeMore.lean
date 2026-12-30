import Tests.Whole
import LeanLean.Programs.Pool.WholeArm

/-! Functions from `Tests/Whole.lean` that keep `Int`s in lists, structures and arrays, or come from natural numbers, as Arm machine code. -/

namespace Tests.Making

compile_def sizes for arm
compile_def signs for arm
compile_def difference for arm
compile_def farAway for arm
compile_def Place.turn for arm
compile_def upBy for arm

end Tests.Making
