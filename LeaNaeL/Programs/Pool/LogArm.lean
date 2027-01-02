import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! # Layer 5: how many digits a number has, as Arm machine code

The same functions as in `Log.lean`, for the other chip. -/

namespace LeaNaeL.Point

compile_def digits for arm
compile_def logOf for arm

end LeaNaeL.Point
