import Tests.MakingMany
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/MakingMany.lean`, as machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def eightNumbers
compile_def joinSeven
compile_def weave
compile_def keepsMany
compile_def Big.turn
compile_def nineIn

end Tests.Making

namespace Tests.Fresh
open LeanLean LeanLean.X86

compile_def threeKept

end Tests.Fresh
