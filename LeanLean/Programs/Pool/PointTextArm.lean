import LeanLean.Compiler.Making
import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.Arm

/-! # Layer 5: a `Float` as text, as machine code for Arm

The same function as in `PointText.lean`, for the other chip. -/

namespace LeanLean

compile_def Point.written for arm trusting Point.letterOf

end LeanLean
