import Tests.Fresh
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The rest of the functions from `Tests/Fresh.lean`, as machine code: the ones that take longest. -/

namespace Tests.Fresh
open LeanLean LeanLean.X86

compile_def plus
compile_def chained
compile_def again
compile_def deeper
compile_def addEach
compile_def shiftEach

end Tests.Fresh
