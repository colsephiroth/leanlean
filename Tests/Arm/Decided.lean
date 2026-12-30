import Tests.Decided
import LeanLean.Compiler.Making
import LeanLean.Programs.Rows
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Decided.lean` as Arm machine code. For one that answers `Decidable p`, it's the code of `f.decided`, which gives the `Bool`. -/

namespace Tests.Values

compile_def instDecidableEqShape.decEq for arm
compile_def Shape.same for arm
compile_def Shape.which for arm
compile_def nothingIn for arm
compile_def sameMaybe for arm
compile_def inOrder for arm
compile_def smallAlone for arm

end Tests.Values

namespace Tests.Making

compile_def instDecidableEqChain.decEq for arm
compile_def samePair for arm
compile_def oneIfOther for arm
compile_def dropSame for arm
compile_def oneIfSame for arm
compile_def oneIfEqual for arm

end Tests.Making
