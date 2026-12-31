import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Acting.lean` as machine code for Arm. -/

namespace Tests.Acting

compile_def feed for arm
compile_def between for arm
compile_def again for arm
compile_def skip for arm
compile_def forEach for arm
compile_def tryBoth for arm
compile_def oneThenOther for arm
compile_def total for arm
compile_def nested for arm
compile_def nest for arm
compile_def bump for arm
compile_def double for arm
compile_def once for arm
compile_def keep for arm
compile_def onEach for arm
compile_def orElse for arm

end Tests.Acting
