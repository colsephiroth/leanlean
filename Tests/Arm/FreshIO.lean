import Tests.FreshIO
import LeanLean.Making
import LeanLean.Pool.Arm

/-! Functions from `Tests/FreshIO.lean` as Arm machine code. -/

namespace Tests.Fresh

compile_def actions for arm
compile_def later for arm
compile_def halfAll for arm
compile_def halfFirst for arm

end Tests.Fresh
