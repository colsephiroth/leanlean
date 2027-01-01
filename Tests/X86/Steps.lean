import Tests.Steps
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Loops that count in bigger steps: the functions from `Tests/Steps.lean` as x86-64 machine code. -/

namespace Tests
open LeanLean

compile_def everyOther
compile_def sumInSteps
compile_def howManySteps
compile_def everyThird
compile_def everySoMany

compile_def Making.evens
compile_def Making.evensInRow
compile_def Making.inSteps
compile_def Making.eachThird
compile_def Making.eachSoMany

compile_def Refs.pushEvens
compile_def Refs.pushSteps
compile_def Refs.pushEach
compile_def Refs.pushItems

end Tests
