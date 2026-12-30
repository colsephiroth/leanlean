import Tests.Fresh
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The rest of the functions from `Tests/Fresh.lean`, as machine code for Arm: the ones that take longest. -/

namespace Tests.Fresh
open LeanLean LeanLean.Arm

compile_def plus for arm
compile_def chained for arm
compile_def again for arm
compile_def deeper for arm
compile_def addEach for arm
compile_def shiftEach for arm

end Tests.Fresh
