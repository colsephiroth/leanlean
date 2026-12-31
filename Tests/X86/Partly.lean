import Tests.Partly
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Partly.lean` as x86-64 machine code. -/

namespace Tests.Partly

compile_def gcd
compile_def gcds
compile_def ackermann
compile_def nextWithout
compile_def turnedOn
compile_def steps
compile_def digits
compile_def grow
compile_def inOrder
compile_def treeOf
compile_def sort
compile_def toRight
compile_def halves
compile_def sumBelow
compile_def firstAbove
compile_def isUp
compile_def dealt

end Tests.Partly
