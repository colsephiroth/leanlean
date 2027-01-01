import Tests.Arrays
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Lean's own `qsort`: the functions from `Tests/Arrays.lean` as x86-64 machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def ranked
compile_def rankedPart

end Tests.Making
