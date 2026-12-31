import Tests.Inside
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Inside.lean` as Arm machine code. -/

namespace Tests.Refs

compile_def takeOut for arm
compile_def takeTwo for arm
compile_def asValue for arm
compile_def orStart for arm
compile_def always for arm
compile_def ask for arm
compile_def takeInCore for arm
compile_def tick for arm
compile_def waiting for arm
compile_def noMarks for arm
compile_def whatIsIn for arm
compile_def fiveOrLess for arm
compile_def swapMarks for arm

end Tests.Refs
