import Tests.Handed
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Handed.lean`, as machine code for Arm. -/

namespace Tests.Handed
open LeanLean LeanLean.Arm

compile_def twice for arm
compile_def andThen for arm
compile_def either for arm
compile_def chosen for arm
compile_def both for arm
compile_def times for arm
compile_def table for arm
compile_def firstFrom for arm
compile_def leavesNone for arm
compile_def maps for arm
compile_def keepIf for arm
compile_def fromLeft for arm
compile_def fromRight for arm
compile_def keepIfArray for arm
compile_def callEach for arm
compile_def everywhere for arm
compile_def keepTwo for arm
compile_def oneEach for arm
compile_def orThisOne for arm
compile_def inFront for arm
compile_def behind for arm
compile_def capped for arm
compile_def fallback for arm

end Tests.Handed
