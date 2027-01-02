import Tests.Dividing
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The functions from `Tests/Dividing.lean` as Arm machine code. -/

namespace Tests.Making

compile_def shared for arm
compile_def commonest for arm
compile_def digitsOf for arm
compile_def power for arm
compile_def shifted for arm
compile_def farDown for arm
compile_def nearPowers for arm
compile_def bitsOfBoth for arm
compile_def lowest for arm

end Tests.Making
