import Tests.Algebra
import LeanLean.Making
import LeanLean.Pool.Arm
import LeanLean.Pool.IntsArm
import LeanLean.Pool.WholeArm

/-! The algebra behind `grind` from `Tests/Algebra.lean`, as Arm machine code. This is Lean's own function, and nothing about it was changed. -/

namespace Tests.Making
compile_def flattened for arm
compile_def raised for arm
compile_def build for arm
end Tests.Making

compile_def Lean.Grind.CommRing.Expr.toPoly for arm
