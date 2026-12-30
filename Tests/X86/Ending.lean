import Tests.Ending
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Ending.lean` as x86-64 machine code. -/

namespace Tests.Ending

compile_def steps
compile_def gcd
compile_def triangle
compile_def waysOut
compile_def stepsFrom
compile_def halfOfEven
compile_def stepsBig
compile_def digits
compile_def allBelow
compile_def shrink
compile_def firstSpace

end Tests.Ending
