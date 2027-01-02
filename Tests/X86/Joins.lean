import Tests.Joins
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! Functions from `Tests/Joins.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def countedUp
compile_def wordsIn
compile_def accented
compile_def thatStartWith
compile_def turnedAround
compile_def sameBothWays
compile_def placesAlike

end Tests.Making
