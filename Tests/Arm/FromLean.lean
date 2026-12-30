import Tests.FromLean
import LeanLean.Compiler.Compile
import LeanLean.Machine.Arm.Target

/-! The functions from `Tests/FromLean.lean`, as Arm machine code. -/

namespace Tests.FromLean

compile_def inAddress for arm
compile_def atMostNine for arm
compile_def sameNumber for arm
compile_def smaller for arm
compile_def exclusive for arm
compile_def order for arm
compile_def isBefore for arm
compile_def isSame for arm
compile_def inAndOut for arm
compile_def powerOfTwo for arm
compile_def salted for arm
compile_def topBit for arm

end Tests.FromLean
