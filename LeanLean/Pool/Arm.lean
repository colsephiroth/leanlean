import LeanLean.Pool.Ready

/-! # Layer 5: making values and cleaning up, as machine code for Arm

The same functions as in `Pool/Code.lean`, for the other chip. -/

namespace LeanLean

set_option maxRecDepth 4000 in
compile_pool leanCounts for arm

end LeanLean
