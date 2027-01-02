import Tests.Fresh
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The rest of the functions from `Tests/Fresh.lean`, as machine code for Arm: the ones that take longest. -/

namespace Tests.Fresh
open LeaNaeL LeaNaeL.Arm

compile_def plus for arm
compile_def chained for arm
compile_def again for arm
compile_def deeper for arm
compile_def addEach for arm
compile_def shiftEach for arm

end Tests.Fresh
