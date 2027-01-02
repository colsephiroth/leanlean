import LeanLean.Compiler.Making
import LeanLean.Programs.Points
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.Log

/-! # Layer 5: a whole number of any size as a `Float`, as machine code

`n.toFloat` calls `Point.whole` if nobody knows that n fits in a register, and `1.5e300` with numbers that aren't written out calls `Point.decimal`. They're compiled once here, so that not everybody has to do
it again. -/

namespace LeanLean.Point

compile_def ends
compile_def cutAt
compile_def more
compile_def marked
compile_def less
compile_def placed
compile_def exponent
compile_def withExponent
compile_def fitted
compile_def tenTimes
compile_def zeros
compile_def divided
compile_def tooSmall
compile_def scientific
compile_def fromBits
compile_def smallWhole
compile_def whole
compile_def turned
compile_def signed
compile_def tenTo
compile_def quick
compile_def decimal

end LeanLean.Point
