import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.IntsArm

/-! # Layer 5: adding, multiplying and dividing `Int`s, as Arm code

The functions of `Whole.lean`. A program that adds two `Int`s calls these, so that nobody has to compile them again. -/

namespace LeaNaeL

compile_def intPlus for arm
compile_def intTimes for arm
compile_def intParts for arm
compile_def intPartsUp for arm
compile_def intGap for arm
compile_def intAdd for arm
compile_def intSub for arm
compile_def intMul for arm
compile_def intMinus for arm
compile_def signedDiv for arm
compile_def signedMod for arm
compile_def intDiv for arm
compile_def intMod for arm

end LeaNaeL
