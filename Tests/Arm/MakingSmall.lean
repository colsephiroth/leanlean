import Tests.Making
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! The functions with small numbers from `Tests/Making.lean`. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.Arm

compile_def low for arm
compile_def flips for arm
compile_def cap for arm
compile_def less for arm

end Tests.Making
