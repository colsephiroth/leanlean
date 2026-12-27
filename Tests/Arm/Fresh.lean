import Tests.Fresh
import LeanLean.Making
import LeanLean.Pool.Arm

/-! The functions from `Tests/Fresh.lean`, as machine code for Arm. -/

namespace Tests.Fresh
open LeanLean LeanLean.Arm

compile_def adders for arm
compile_def scaled for arm
compile_def before for arm
compile_def oneOf for arm
compile_def plain for arm
compile_def plus for arm
compile_def chained for arm
compile_def after for arm
compile_def callEach for arm
compile_def addEach for arm
compile_def shiftEach for arm
compile_def addToAll for arm

end Tests.Fresh
