import Tests.Exprs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.Ints
import LeanLean.Programs.Pool.Whole

/-! The functions from `Tests/Exprs.lean`, as x86-64 machine code, and some from Lean itself. Nothing about those was changed. -/

namespace Tests.Exprs
compile_def isHave
compile_def hasFVar
compile_def bothData
compile_def hashOf
compile_def ups
compile_def hashes
compile_def remember
compile_def firstWith
end Tests.Exprs

compile_def Lean.Expr.isHaveEx
compile_def Lean.Expr.getAppFn
compile_def Lean.Expr.getAppNumArgs
compile_def Lean.Expr.hasMVar
compile_def Lean.Expr.looseBVarRange
compile_def Lean.Expr.getNumHeadForalls
compile_def Lean.Expr.isConstOf
compile_def Lean.Name.getPrefix
compile_def Lean.Name.isAnonymous
compile_def Lean.Level.isNeverZero

namespace Tests.Exprs
open LeanLean Compile LeanLean.X86 Lean

/-- **Math:** for every name n that's in memory, hashOf.code comes back with n.hash. If n has parts, then the eight boxes behind the two links say that number.

**English:** `n.hash` is Lean's own function here, and nothing in this claim says how Lean works it out. -/
theorem hashOf_compiled (n : Name) (n_at : At leanLayout n) : Returns linux hashOf.code n_at n.hash := hashOf.compiled n n_at
/-- What a name is made of. The number comes first, and `leanLayout` puts it behind the links. -/
theorem name_made (p : Name) (s : String) : made (Name.str p s) = .cell 1 [.inside 8 (Name.str p s).hash.toNat, .linked (made p), .linked (made s)] := rfl

end Tests.Exprs
