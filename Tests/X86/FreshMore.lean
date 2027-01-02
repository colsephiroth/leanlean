import Tests.Fresh
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The rest of the functions from `Tests/Fresh.lean`, as machine code: the ones that take longest. -/

namespace Tests.Fresh
open LeaNaeL LeaNaeL.X86

compile_def plus
compile_def chained
compile_def again
compile_def deeper
compile_def addEach
compile_def shiftEach

end Tests.Fresh
