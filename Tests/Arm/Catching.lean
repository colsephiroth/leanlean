import Tests.Making
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The functions from `Tests/Making.lean` that catch an error. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.Arm

compile_def orNothing for arm
compile_def orSame for arm
compile_def firstTwice for arm
compile_def fourTimes for arm
compile_def both for arm

end Tests.Making
