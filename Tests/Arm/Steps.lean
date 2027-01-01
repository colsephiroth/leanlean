import Tests.Steps
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Loops that count in bigger steps: the functions from `Tests/Steps.lean` as Arm machine code. -/

namespace Tests
open LeanLean

compile_def everyOther for arm
compile_def sumInSteps for arm
compile_def howManySteps for arm
compile_def everyThird for arm
compile_def everySoMany for arm

compile_def Making.evens for arm
compile_def Making.evensInRow for arm
compile_def Making.inSteps for arm
compile_def Making.eachThird for arm
compile_def Making.eachSoMany for arm

compile_def Refs.pushEvens for arm
compile_def Refs.pushSteps for arm
compile_def Refs.pushEach for arm
compile_def Refs.pushItems for arm

end Tests
