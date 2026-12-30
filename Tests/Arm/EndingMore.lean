import Tests.Ending
import LeanLean.Making
import LeanLean.Pool.Arm

/-! More functions from `Tests/Ending.lean` as Arm machine code. -/

namespace Tests.Ending

compile_def nextPrime for arm
compile_def merge for arm
compile_def turned for arm
compile_def path for arm
compile_def countDown for arm
compile_def halve for arm
compile_def countIO for arm
compile_def both for arm

end Tests.Ending
