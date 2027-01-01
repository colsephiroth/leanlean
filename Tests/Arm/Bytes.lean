import Tests.Bytes
import Tests.Arm.New
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Bytes.lean` as Arm machine code. -/

namespace Tests.Making.Bytes

compile_def three for arm
compile_def noBytesAtAll for arm
compile_def header for arm
compile_def fromList for arm
compile_def fill for arm
compile_def lowBytes for arm
compile_def eightOf for arm
compile_def setThere for arm
compile_def setMaybe for arm
compile_def beside for arm
compile_def glue for arm
compile_def twice for arm
compile_def between for arm
compile_def halves for arm
compile_def backwards for arm
compile_def sizeIn for arm
compile_def byteMaybe for arm
compile_def sumBytes for arm
compile_def spelled for arm
compile_def line for arm
compile_def byteOfText for arm
compile_def countByte for arm
compile_def hidden for arm
compile_def tally for arm

end Tests.Making.Bytes
