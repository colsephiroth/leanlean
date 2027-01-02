import Tests.MakingMany
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The functions from `Tests/MakingMany.lean`, as machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.Arm

compile_def eightNumbers for arm
compile_def joinSeven for arm
compile_def weave for arm
compile_def keepsMany for arm
compile_def Big.turn for arm
compile_def nineIn for arm

end Tests.Making

namespace Tests.Fresh
open LeaNaeL LeaNaeL.Arm

compile_def threeKept for arm

end Tests.Fresh
