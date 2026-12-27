import LeanLean.Making
import LeanLean.Pool.Code

/-! # Layer 5: adding, subtracting and multiplying `Int`s, as machine code

The functions of `Whole.lean`. A program that adds two `Int`s calls these, so that nobody has to compile them again. -/

namespace LeanLean

compile_def intAdd
compile_def intSub
compile_def intMul
compile_def intMinus

end LeanLean
