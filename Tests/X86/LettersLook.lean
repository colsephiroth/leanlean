import Tests.LettersLook
import LeanLean.Programs.Rows
import LeanLean.Compiler.X86.Functions

/-! The functions from `Tests/LettersLook.lean`, as x86-64 machine code. -/

namespace Tests.FromLean

compile_def capital
compile_def plainLetter
compile_def between
compile_def bytesOf
compile_def further
compile_def mix
compile_def turn
compile_def small

end Tests.FromLean

namespace Tests.Rows

compile_def letterAt
compile_def nextPlace
compile_def startsWithA
compile_def readNumber

end Tests.Rows
