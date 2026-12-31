import Tests.Letters
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Letters.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def lettersFrom
compile_def putLetters
compile_def asText
compile_def widths
compile_def louder
compile_def codes
compile_def fromCodes
compile_def digitsIn
compile_def quoted
compile_def firsts
compile_def letterThere
compile_def letterOrA
compile_def placeAfter
compile_def otherIds
compile_def oneUp
compile_def smallOnes
compile_def signsIn
compile_def startsWith
compile_def monthOf

end Tests.Making
