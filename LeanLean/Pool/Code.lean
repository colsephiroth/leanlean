import LeanLean.Pool.Ready

/-! # Layer 5: making values and cleaning up, as machine code

The functions of `Pool.lean`, `LetGo.lean` and `Cells.lean` for Lean's own way to lay out values. They are ordinary Lean, and they're compiled like anybody else's, so nothing
here has to be trusted. Every function that makes values calls these. -/

namespace LeanLean

compile_pool leanCounts

end LeanLean
