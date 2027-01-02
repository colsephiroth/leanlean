import Tests.Places
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Functions from `Tests/Places.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def wholeText
compile_def atItsEnd
compile_def upToThere
compile_def fromThere
compile_def stretch?
compile_def other?
compile_def EvenOdd.count

end Tests.Making
