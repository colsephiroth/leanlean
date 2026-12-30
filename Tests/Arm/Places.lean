import Tests.Places
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Places.lean` as Arm machine code. -/

namespace Tests.Making

compile_def wholeText for arm
compile_def atItsEnd for arm
compile_def upToThere for arm
compile_def fromThere for arm
compile_def stretch? for arm
compile_def other? for arm
compile_def EvenOdd.count for arm

end Tests.Making
