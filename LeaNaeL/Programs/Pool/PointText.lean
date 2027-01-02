import LeaNaeL.Compiler.Making
import LeaNaeL.Compiler.LeansPoints
import LeaNaeL.Programs.Pool.Code

/-! # Layer 5: a `Float` as text, as machine code

`toString x` calls this. It makes the string, and asks for one letter at a time. Which letters those are is C in Lean too, so the claim names our C for that: `Point.letterOf`. -/

namespace LeaNaeL

compile_def Point.written trusting Point.letterOf

end LeaNaeL
