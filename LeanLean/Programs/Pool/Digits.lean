import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! # Layer 5: a number of any size as text, as machine code

`toString n` calls this. It's compiled once here, so that not everybody has to do it again. -/

namespace LeanLean

compile_def bigText

end LeanLean
