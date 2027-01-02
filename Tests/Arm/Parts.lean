import Tests.Parts
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! Functions from `Tests/Parts.lean` as Arm machine code. -/

namespace Tests.Making

compile_def eachAlone for arm
compile_def months for arm
compile_def inSixteens for arm
compile_def stepsDown for arm
compile_def sorted for arm

end Tests.Making
