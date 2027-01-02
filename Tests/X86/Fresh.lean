import Tests.Fresh
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Some of the functions from `Tests/Fresh.lean`, as machine code. The others are in `FreshMore.lean`, so that the computer can do both at once. -/

namespace Tests.Fresh
open LeaNaeL LeaNaeL.X86

compile_def adders
compile_def scaled
compile_def before
compile_def oneOf
compile_def below
compile_def listFirst
compile_def listLast
compile_def plain
compile_def after
compile_def callEach
compile_def addToAll

end Tests.Fresh
