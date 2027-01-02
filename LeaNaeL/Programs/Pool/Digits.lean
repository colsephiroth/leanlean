import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! # Layer 5: a number of any size as text, as machine code

`toString n` calls this. It's compiled once here, so that not everybody has to do it again. -/

namespace LeaNaeL

compile_def bigText

end LeaNaeL
