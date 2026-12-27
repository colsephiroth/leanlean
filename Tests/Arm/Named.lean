import Tests.Named
import LeanLean.Making
import LeanLean.Pool.Arm

/-! Functions from `Tests/Named.lean` as Arm machine code. -/

namespace Tests.Making

compile_def Day.name for arm
compile_def freeDays for arm
compile_def orFriday for arm
compile_def newTask for arm
compile_def Task.turn for arm
compile_def Task.late for arm
compile_def Mark.day for arm

end Tests.Making
