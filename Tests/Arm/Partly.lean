import Tests.Partly
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Partly.lean` as Arm machine code. -/

namespace Tests.Partly

compile_def gcd for arm
compile_def gcds for arm
compile_def ackermann for arm
compile_def nextWithout for arm
compile_def turnedOn for arm
compile_def steps for arm
compile_def digits for arm
compile_def grow for arm
compile_def inOrder for arm
compile_def treeOf for arm
compile_def sort for arm
compile_def toRight for arm
compile_def halves for arm
compile_def sumBelow for arm
compile_def firstAbove for arm
compile_def isUp for arm
compile_def dealt for arm

end Tests.Partly
