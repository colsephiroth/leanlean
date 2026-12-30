import Tests.Bang
import LeanLean.Programs.Rows
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Bang.lean`, as machine code for Arm. The strict mode of the lint is on in this package, and it has nothing to say here, because `Tests/Bang.lean` has switched it off for these. -/

namespace Tests.Rows.Bang
open LeanLean Compile LeanLean.Arm

compile_def at_ for arm
compile_def last for arm
compile_def byte for arm
compile_def byteToo for arm
compile_def sum for arm

end Tests.Rows.Bang

namespace Tests.Making.Bang
open LeanLean LeanLean.Arm

compile_def at_ for arm
compile_def name for arm
compile_def last for arm
compile_def head for arm
compile_def rest for arm
compile_def nth for arm
compile_def inside for arm
compile_def cell for arm
compile_def set for arm
compile_def never for arm
compile_def says for arm
compile_def more for arm
compile_def function for arm
compile_def entry for arm
compile_def grade for arm
compile_def orFail for arm

end Tests.Making.Bang
