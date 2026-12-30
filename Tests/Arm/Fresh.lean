import Tests.Fresh
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Some of the functions from `Tests/Fresh.lean`, as machine code for Arm. The others are in `FreshMore.lean`, so that the computer can do both at once. -/

namespace Tests.Fresh
open LeanLean LeanLean.Arm

compile_def adders for arm
compile_def scaled for arm
compile_def before for arm
compile_def oneOf for arm
compile_def below for arm
compile_def listFirst for arm
compile_def listLast for arm
compile_def plain for arm
compile_def after for arm
compile_def callEach for arm
compile_def addToAll for arm

end Tests.Fresh
