import Tests.Decided
import LeanLean.Making
import LeanLean.Rows
import LeanLean.Pool.Code

/-! Functions from `Tests/Decided.lean` as x86-64 machine code. For one that answers `Decidable p`, it's the code of `f.decided`, which gives the `Bool`. -/

namespace Tests.Values

compile_def instDecidableEqShape.decEq
compile_def Shape.same
compile_def Shape.which
compile_def nothingIn
compile_def sameMaybe
compile_def inOrder
compile_def smallAlone
compile_def samePair

end Tests.Values

namespace Tests.Making

compile_def instDecidableEqChain.decEq
compile_def oneIfOther
compile_def dropSame
compile_def oneIfSame
compile_def oneIfEqual

end Tests.Making
