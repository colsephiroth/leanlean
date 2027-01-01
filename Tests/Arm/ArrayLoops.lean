import Tests.Arrays
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Loops over arrays: the functions from `Tests/Arrays.lean`, as machine code. -/

namespace Tests.Making
open LeanLean LeanLean.Arm

compile_def halves for arm
compile_def numbered for arm
compile_def byPlace for arm
compile_def squeezeIn for arm
compile_def behind for arm
compile_def turned for arm
compile_def big for arm
compile_def countTo for arm
compile_def toArray for arm
compile_def fromArray for arm
compile_def withSum for arm
compile_def before for arm
compile_def whereIs for arm
compile_def doubles for arm
compile_def after for arm
compile_def sort for arm

end Tests.Making
