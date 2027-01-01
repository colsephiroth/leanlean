import Tests.Joins
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Joins.lean` as Arm machine code. -/

namespace Tests.Making

compile_def countedUp for arm
compile_def wordsIn for arm
compile_def accented for arm
compile_def thatStartWith for arm
compile_def turnedAround for arm
compile_def sameBothWays for arm
compile_def placesAlike for arm

end Tests.Making
