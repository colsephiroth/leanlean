import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! # Layer 5: how many digits a number has, as machine code

`Nat.log2 n` calls this. It's compiled once here, so that not everybody has to do it again. -/

namespace LeanLean.Point

compile_def digits
compile_def logOf

end LeanLean.Point
