import Tests.Ending
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! More functions from `Tests/Ending.lean` as Arm machine code. -/

namespace Tests.Ending

compile_def nextPrime for arm
compile_def outOfBoth for arm
compile_def outOfThree for arm
compile_def untilInside for arm
compile_def merge for arm
compile_def turned for arm
compile_def path for arm
compile_def countDown for arm
compile_def halve for arm
compile_def countIO for arm
compile_def both for arm
compile_def firstUpTo for arm

end Tests.Ending
