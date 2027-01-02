import LeanLean.Programs.Pool.LogArm
import LeanLean.Runtime.Alloc.PointWhole

/-! # Layer 5: the bits of a `Float` out of a whole number of any size, as machine code for Arm

The same functions as in `PointWhole.lean`, for the other chip. It's only some of them, because the rest calculates with a `Float`. -/

namespace LeanLean.Point

compile_def cutAt for arm
compile_def ends for arm
compile_def more for arm
compile_def marked for arm
compile_def less for arm
compile_def placed for arm
compile_def exponent for arm
compile_def withExponent for arm
compile_def fitted for arm
compile_def zeros for arm

end LeanLean.Point
