import Tests.Arrays
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Lean's own `qsort`: the functions from `Tests/Arrays.lean` as Arm machine code. -/

namespace Tests.Making
open LeanLean LeanLean.Arm

compile_def ranked for arm
compile_def rankedPart for arm

end Tests.Making
