import LeanLean.Making
import LeanLean.Pool.Arm

/-! # Layer 5: adding, subtracting and multiplying `Int`s, as Arm code

The functions of `Whole.lean`. A program that adds two `Int`s calls these, so that nobody has to compile them again. -/

namespace LeanLean

compile_def intAdd for arm
compile_def intSub for arm
compile_def intMul for arm
compile_def intMinus for arm

end LeanLean
