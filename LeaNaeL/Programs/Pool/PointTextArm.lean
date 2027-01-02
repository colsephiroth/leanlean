import LeaNaeL.Compiler.Making
import LeaNaeL.Compiler.LeansPoints
import LeaNaeL.Programs.Pool.Arm

/-! # Layer 5: a `Float` as text, as machine code for Arm

The same function as in `PointText.lean`, for the other chip. -/

namespace LeaNaeL

compile_def Point.written for arm trusting Point.letterOf

end LeaNaeL
