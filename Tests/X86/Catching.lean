import Tests.Making
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The functions from `Tests/Making.lean` that catch an error. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def orNothing
compile_def orSame
compile_def firstTwice
compile_def fourTimes
compile_def both

end Tests.Making
