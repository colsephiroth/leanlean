import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.PointWholeArm

/-! # Layer 5: the text of a `Float`, as machine code for Arm

The same functions as in `PointText.lean`, for the other chip. -/

namespace LeanLean.Point

compile_def nearestTo for arm
compile_def digitsOf for arm
compile_def millionths for arm
compile_def zerosBefore for arm
compile_def withPoint for arm
compile_def textOf for arm
compile_def text for arm

end LeanLean.Point
