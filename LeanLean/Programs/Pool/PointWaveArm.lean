import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.PointWholeArm

/-! # Layer 5: sine and cosine, as machine code for Arm

The same functions as in `PointWave.lean`, for the other chip. -/

namespace LeanLean.Point

compile_def twoOverPi for arm
compile_def digitsFrom for arm
compile_def times for arm
compile_def angle for arm
compile_def fromOne for arm
compile_def shared for arm
compile_def series for arm
compile_def ofAngle for arm
compile_def withSign for arm
compile_def atPart for arm
compile_def closer for arm
compile_def howAt for arm
compile_def fromEnd for arm
compile_def atTurn for arm
compile_def without for arm
compile_def behindPoint for arm
compile_def turnsOf for arm
compile_def atTurns for arm
compile_def wave for arm
compile_def sin for arm
compile_def cos for arm

end LeanLean.Point
