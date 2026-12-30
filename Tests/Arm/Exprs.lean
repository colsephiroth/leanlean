import Tests.Exprs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm
import LeanLean.Programs.Pool.IntsArm
import LeanLean.Programs.Pool.WholeArm

/-! The functions from `Tests/Exprs.lean`, as Arm machine code, and some from Lean itself. Nothing about those was changed. -/

namespace Tests.Exprs
compile_def isHave for arm
compile_def hasFVar for arm
compile_def bothData for arm
compile_def hashOf for arm
compile_def ups for arm
compile_def hashes for arm
compile_def remember for arm
compile_def firstWith for arm
end Tests.Exprs

compile_def Lean.Expr.isHaveEx for arm
compile_def Lean.Expr.getAppFn for arm
compile_def Lean.Expr.getAppNumArgs for arm
compile_def Lean.Expr.hasMVar for arm
compile_def Lean.Expr.looseBVarRange for arm
compile_def Lean.Expr.getNumHeadForalls for arm
compile_def Lean.Expr.isConstOf for arm
compile_def Lean.Name.getPrefix for arm
compile_def Lean.Name.isAnonymous for arm
compile_def Lean.Level.isNeverZero for arm
