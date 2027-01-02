import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.PointWhole

/-! # Layer 5: sine, cosine and the text of a `Float`, as machine code

`x.sin`, `x.cos` and `toString x` call these. They work with whole numbers of any size, so they need a pool. They're compiled once here, so that not everybody has to do it again. -/

namespace LeanLean.Point

compile_def nearestTo
compile_def digitsOf
compile_def millionths
compile_def zerosBefore
compile_def withPoint
compile_def textOf
compile_def text

compile_def twoOverPi
compile_def digitsFrom
compile_def times
compile_def halfPi
compile_def fromOne
compile_def shared
compile_def series
compile_def ofAngle
compile_def withSign
compile_def atTurn
compile_def without
compile_def behindPoint
compile_def wave
compile_def sin
compile_def cos

end LeanLean.Point
