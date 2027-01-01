import Tests.Maps
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Maps.lean` as Arm machine code. The ones that put something in a map take longest, so they're in `MapsInsert.lean`. -/

namespace Tests
compile_def mapPlace for arm
compile_def wideWork for arm
compile_def wideMoves for arm
compile_def eitherWay for arm
compile_def cutUp for arm
compile_def fromSmall for arm
end Tests

namespace Tests.Making
compile_def emptyMap for arm
compile_def lookIn for arm
compile_def isIn for arm
compile_def dropFrom for arm
compile_def listed for arm
compile_def atPlace for arm
compile_def putAt for arm
compile_def keepPlace for arm
compile_def showPlace for arm
compile_def keepBoth for arm
end Tests.Making
