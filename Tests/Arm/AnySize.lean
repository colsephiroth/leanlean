import Tests.AnySize
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! Functions from `Tests/AnySize.lean` that ask about numbers of any size, and work with them, as Arm machine code. -/

namespace Tests.Making

compile_def workOut for arm
compile_def ask for arm
compile_def askSmall for arm
compile_def inOrder for arm

end Tests.Making
