import Tests.Letters
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Letters.lean` as Arm machine code. -/

namespace Tests.Making

compile_def lettersFrom for arm
compile_def putLetters for arm
compile_def asText for arm
compile_def widths for arm
compile_def louder for arm
compile_def codes for arm
compile_def fromCodes for arm
compile_def digitsIn for arm
compile_def quoted for arm
compile_def firsts for arm
compile_def letterThere for arm
compile_def letterOrA for arm
compile_def placeAfter for arm
compile_def otherIds for arm
compile_def oneUp for arm
compile_def smallOnes for arm
compile_def signsIn for arm
compile_def startsWith for arm
compile_def monthOf for arm

end Tests.Making
