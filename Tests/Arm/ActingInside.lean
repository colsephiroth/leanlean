import Tests.Acting
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The functions from `Tests/Acting.lean` in Lean's own monads, as machine code for Arm. -/

namespace Tests.Acting

compile_def onEach for arm
compile_def oneAfterTheOther for arm
compile_def inCore for arm
compile_def inMeta for arm
compile_def ifInClasses for arm
compile_def inClasses for arm

end Tests.Acting
