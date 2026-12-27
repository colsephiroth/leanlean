import Tests.Letters
import LeanLean.Making
import LeanLean.Pool.Arm

/-! Functions from `Tests/Letters.lean` as Arm machine code. -/

namespace Tests.Making

compile_def lettersFrom for arm
compile_def putLetters for arm
compile_def louder for arm
compile_def codes for arm
compile_def fromCodes for arm
compile_def digitsIn for arm
compile_def quoted for arm
compile_def firsts for arm
compile_def letterThere for arm
compile_def otherIds for arm

end Tests.Making
