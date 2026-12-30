import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions with small numbers from `Tests/Making.lean`. -/

namespace Tests.Making
open LeanLean LeanLean.Arm

compile_def low for arm
compile_def flips for arm
compile_def cap for arm
compile_def less for arm

end Tests.Making
