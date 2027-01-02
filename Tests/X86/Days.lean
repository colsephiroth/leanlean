import Tests.Days
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Functions from `Tests/Days.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def Day.name
compile_def freeDays
compile_def orFriday
compile_def newTask
compile_def Task.turn
compile_def Task.late
compile_def Mark.day

end Tests.Making
