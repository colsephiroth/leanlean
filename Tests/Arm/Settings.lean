import Tests.Settings
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Settings.lean`, as machine code for Arm. -/

namespace Tests.Settings

compile_def deeper for arm
compile_def noNames for arm
compile_def turned for arm
compile_def ask for arm
compile_def withKey for arm
compile_def inMode for arm
compile_def switchOff for arm
compile_def swapped for arm
compile_def later for arm
compile_def fresh for arm
compile_def answers for arm
compile_def which for arm

end Tests.Settings
