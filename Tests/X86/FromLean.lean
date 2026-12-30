import Tests.FromLean
import LeanLean.Compiler.Compile
import LeanLean.Machine.X86.Target

/-! The functions from `Tests/FromLean.lean`, as x86-64 machine code. -/

namespace Tests.FromLean

compile_def inAddress
compile_def atMostNine
compile_def sameNumber
compile_def smaller
compile_def exclusive
compile_def order
compile_def isBefore
compile_def isSame
compile_def inAndOut
compile_def powerOfTwo
compile_def salted
compile_def topBit

end Tests.FromLean
