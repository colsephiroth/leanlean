import LeanLean.Compiler.Making
import LeanLean.Compiler.LeansPoints
import LeanLean.Programs.Pool.Code

/-! # Layer 5: a `Float` as text, as machine code

`toString x` calls this. It makes the string, and asks for one letter at a time. Which letters those are is C in Lean too, so the claim names our C for that: `Point.letterOf`. -/

namespace LeanLean

compile_def Point.written trusting Point.letterOf

end LeanLean
