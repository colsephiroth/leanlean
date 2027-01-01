import Tests.Arrays
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Loops over arrays: the functions from `Tests/Arrays.lean`, as machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def halves
compile_def numbered
compile_def byPlace
compile_def squeezeIn
compile_def behind
compile_def turned
compile_def big
compile_def countTo
compile_def toArray
compile_def fromArray
compile_def withSum
compile_def before
compile_def whereIs
compile_def doubles
compile_def after
compile_def sort

end Tests.Making
