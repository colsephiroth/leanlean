import LeanLean.Compiler.LeansPoints

/-! # Layer 5: `floor`, `ceil` and `round`, as machine code

`x.floor` calls `Point.floor`, and the same goes for the other two. They only need registers. They're compiled once here, so that not everybody has to do it again. -/

namespace LeanLean.Point

compile_def floor
compile_def ceil
compile_def round
compile_def floor for arm
compile_def ceil for arm
compile_def round for arm

end LeanLean.Point
