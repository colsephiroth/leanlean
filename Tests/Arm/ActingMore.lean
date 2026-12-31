import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Acting.lean` that make new ones and that work in Lean's own monads, as machine code for Arm. -/

namespace Tests.Acting

compile_def nested for arm
compile_def nest for arm
compile_def onEach for arm
compile_def oneAfterTheOther for arm

end Tests.Acting
