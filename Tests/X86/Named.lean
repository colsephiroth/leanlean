import Tests.Named
import LeanLean.Making
import LeanLean.Pool.Code

/-! Functions from `Tests/Named.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def Day.name
compile_def freeDays
compile_def orFriday
compile_def newTask
compile_def Task.turn
compile_def Task.late
compile_def Mark.day

end Tests.Making
