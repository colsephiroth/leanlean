import Tests.LettersLook
import LeanLean.Programs.Rows

/-! The functions from `Tests/LettersLook.lean`, as Arm machine code. -/

namespace Tests.FromLean

compile_def capital for arm
compile_def plainLetter for arm
compile_def between for arm
compile_def bytesOf for arm
compile_def further for arm
compile_def mix for arm
compile_def turn for arm
compile_def small for arm

end Tests.FromLean

namespace Tests.Rows

compile_def letterAt for arm
compile_def nextPlace for arm
compile_def startsWithA for arm
compile_def readNumber for arm

end Tests.Rows
