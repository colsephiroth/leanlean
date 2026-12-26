import Tests.Making
import LeanLean.Making
import LeanLean.Pool.Arm

/-! The functions from `Tests/Making.lean`, as machine code for Arm. -/

namespace Tests.Making
open LeanLean LeanLean.Arm

compile_def halve for arm
compile_def half for arm
compile_def add for arm
compile_def join for arm
compile_def backwards for arm
compile_def above for arm
compile_def copies for arm
compile_def pair for arm
compile_def head for arm
compile_def swap for arm
compile_def far for arm

end Tests.Making
