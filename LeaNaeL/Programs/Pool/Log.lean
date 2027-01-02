import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! # Layer 5: how many digits a number has, as machine code

`Nat.log2 n` calls this. It's compiled once here, so that not everybody has to do it again. -/

namespace LeaNaeL.Point

compile_def digits
compile_def logOf

end LeaNaeL.Point
