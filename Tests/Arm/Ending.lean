import Tests.Ending
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Ending.lean` as Arm machine code. -/

namespace Tests.Ending

compile_def steps for arm
compile_def gcd for arm
compile_def triangle for arm
compile_def waysOut for arm
compile_def stepsFrom for arm
compile_def halfOfEven for arm
compile_def stepsBig for arm
compile_def digits for arm
compile_def allBelow for arm
compile_def shrink for arm
compile_def firstSpace for arm

end Tests.Ending
