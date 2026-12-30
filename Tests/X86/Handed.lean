import Tests.Handed
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Handed.lean`, as machine code. -/

namespace Tests.Handed
open LeanLean LeanLean.X86

compile_def twice
compile_def andThen
compile_def either
compile_def chosen
compile_def both
compile_def times
compile_def table
compile_def firstFrom
compile_def leavesNone
compile_def maps
compile_def keepIf
compile_def fromLeft
compile_def fromRight
compile_def keepIfArray
compile_def callEach
compile_def everywhere
compile_def keepTwo
compile_def oneEach
compile_def orThisOne
compile_def inFront
compile_def behind
compile_def capped
compile_def fallback

end Tests.Handed
