import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions with small numbers from `Tests/Making.lean`. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def low
compile_def flips
compile_def cap
compile_def less

end Tests.Making
