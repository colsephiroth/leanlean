import Tests.Ways
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Ways.lean` as Arm machine code. -/

namespace Tests.Making

compile_def startWith for arm
compile_def inFrontOfIt for arm
compile_def nones for arm
compile_def through for arm
compile_def stillToCome for arm
compile_def farBelow for arm
compile_def onward for arm
compile_def bySize for arm

end Tests.Making

namespace Tests.FromLean

compile_def oneMore for arm
compile_def isThree for arm
compile_def plusDefault for arm
compile_def Notes.third for arm

end Tests.FromLean

namespace Tests.Fresh

compile_def hashFrom for arm
compile_def plusOrTimes for arm
compile_def between for arm

end Tests.Fresh
