import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.PointWhole

/-! # Layer 5: sine and cosine, as machine code

`x.sin` and `x.cos` call these. They work with whole numbers of up to 400 bits, so they need a pool. They're compiled once here, so that not everybody has to do it again. -/

namespace LeanLean.Point

compile_def twoOverPi
compile_def digitsFrom
compile_def times
compile_def angle
compile_def fromOne
compile_def shared
compile_def series
compile_def ofAngle
compile_def withSign
compile_def atPart
compile_def closer
compile_def howAt
compile_def fromEnd
compile_def atTurn
compile_def without
compile_def behindPoint
compile_def turnsOf
compile_def atTurns
compile_def wave
compile_def sin
compile_def cos

end LeanLean.Point
