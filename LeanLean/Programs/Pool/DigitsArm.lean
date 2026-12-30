import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! # Layer 5: a number of any size as text, as machine code for Arm

The same function as in `Digits.lean`, for the other chip. -/

namespace LeanLean

compile_def bigText for arm

end LeanLean
