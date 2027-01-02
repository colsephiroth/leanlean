import Tests.MakingMany
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The functions from `Tests/MakingMany.lean`, as machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def eightNumbers
compile_def joinSeven
compile_def weave
compile_def keepsMany
compile_def Big.turn
compile_def nineIn

end Tests.Making

namespace Tests.Fresh
open LeaNaeL LeaNaeL.X86

compile_def threeKept

end Tests.Fresh
