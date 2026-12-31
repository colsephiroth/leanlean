import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Acting.lean` that make a new one for each round, as machine code for Arm. -/

namespace Tests.Acting

compile_def nested for arm
compile_def nest for arm

end Tests.Acting
