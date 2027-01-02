import Tests.Arrays
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! One step at a time with an array: the functions from `Tests/Arrays.lean`, as machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def oneMore
compile_def oneLess
compile_def three
compile_def setAt
compile_def exchange
compile_def lookUp
compile_def lastOne
compile_def inRow
compile_def Pile.put
compile_def bump

end Tests.Making
