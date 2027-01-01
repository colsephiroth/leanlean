import Tests.Maps
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Maps.lean` as x86-64 machine code. The ones that put something in a map take longest, so they're in `MapsInsert.lean`. -/

namespace Tests
compile_def mapPlace
compile_def wideWork
compile_def wideMoves
compile_def eitherWay
compile_def cutUp
compile_def fromSmall
end Tests

namespace Tests.Making
compile_def emptyMap
compile_def lookIn
compile_def isIn
compile_def dropFrom
compile_def listed
compile_def atPlace
compile_def putAt
compile_def keepPlace
compile_def showPlace
compile_def keepBoth
end Tests.Making
