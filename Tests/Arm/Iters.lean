import Tests.Iters
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Iters.lean` as Arm machine code. -/

namespace Tests.Making

compile_def firstTo for arm
compile_def threes for arm
compile_def smallDivisors for arm
compile_def noDivisors for arm
compile_def addAll for arm
compile_def fewOf for arm
compile_def restOf for arm
compile_def fromLarge for arm
compile_def paired for arm
compile_def anyThree for arm
compile_def partSum for arm
compile_def weighted for arm
compile_def countA for arm
compile_def untilSpace for arm
compile_def anyDigit for arm
compile_def onlyA for arm
compile_def hasSpace for arm
compile_def pieces for arm
compile_def number? for arm

end Tests.Making
