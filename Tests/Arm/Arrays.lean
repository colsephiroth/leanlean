import Tests.Arrays
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Arm

/-! One step at a time with an array: the functions from `Tests/Arrays.lean`, as machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.Arm

compile_def oneMore for arm
compile_def oneLess for arm
compile_def three for arm
compile_def setAt for arm
compile_def exchange for arm
compile_def lookUp for arm
compile_def lastOne for arm
compile_def inRow for arm
compile_def Pile.put for arm
compile_def bump for arm

end Tests.Making
