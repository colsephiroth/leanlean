import Tests.Fresh
import LeanLean.Making
import LeanLean.Pool.Code

/-! The functions from `Tests/Fresh.lean`, as machine code. -/

namespace Tests.Fresh
open LeanLean LeanLean.X86

compile_def adders
compile_def scaled
compile_def before
compile_def oneOf
compile_def plain
compile_def plus
compile_def chained
compile_def after
compile_def callEach
compile_def addEach
compile_def shiftEach
compile_def addToAll

end Tests.Fresh
