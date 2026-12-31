import Tests.Acting
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Acting.lean` that make a new one for each round, and the ones with `foldlM`, as machine code for Arm. -/

namespace Tests.Acting

compile_def nested for arm
compile_def nest for arm
compile_def foldList for arm
compile_def foldArray for arm
compile_def tally for arm

end Tests.Acting
