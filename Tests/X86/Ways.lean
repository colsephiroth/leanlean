import Tests.Ways
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Ways.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def startWith
compile_def inFrontOfIt
compile_def nones
compile_def through
compile_def stillToCome
compile_def farBelow
compile_def onward
compile_def bySize

end Tests.Making

namespace Tests.FromLean

compile_def oneMore
compile_def isThree
compile_def plusDefault
compile_def Notes.third

end Tests.FromLean

namespace Tests.Fresh

compile_def hashFrom
compile_def plusOrTimes
compile_def between

end Tests.Fresh
