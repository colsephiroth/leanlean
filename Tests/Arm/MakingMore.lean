import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The bigger functions from `Tests/Making.lean`: two lists at once, and trees. They have a file of their own, so that both can be built at the same time. -/

namespace Tests.Making
open LeanLean LeanLean.Arm

compile_def zip for arm
compile_def merge for arm
compile_def insert for arm
compile_def mirror for arm
compile_def toList for arm

end Tests.Making
