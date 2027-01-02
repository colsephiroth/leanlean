import LeaNaeL.Compiler.LeansPoints
import LeaNaeL.Programs.Pool.PointWhole

/-! # Layer 5: the text of a `Float`, as machine code

`toString x` calls these. They work with whole numbers of any size, so they need a pool. They're compiled once here, so that not everybody has to do it again. -/

namespace LeaNaeL.Point

compile_def nearestTo
compile_def digitsOf
compile_def millionths
compile_def zerosBefore
compile_def withPoint
compile_def textOf
compile_def text

end LeaNaeL.Point
