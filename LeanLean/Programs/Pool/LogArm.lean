import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! # Layer 5: how many digits a number has, as Arm machine code

The same functions as in `Log.lean`, for the other chip. -/

namespace LeanLean.Point

compile_def digits for arm
compile_def logOf for arm

end LeanLean.Point
