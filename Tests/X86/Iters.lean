import Tests.Iters
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Iters.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def firstTo
compile_def threes
compile_def smallDivisors
compile_def noDivisors
compile_def addAll
compile_def fewOf
compile_def restOf
compile_def fromLarge
compile_def paired
compile_def anyThree
compile_def partSum
compile_def weighted
compile_def countA
compile_def untilSpace
compile_def anyDigit
compile_def onlyA
compile_def hasSpace
compile_def pieces
compile_def number?

end Tests.Making
