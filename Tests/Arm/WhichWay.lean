import Tests.WhichWay
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/WhichWay.lean` as Arm machine code. -/

namespace Tests.Making

compile_def isBig for arm
compile_def factorialBy for arm
compile_def manyWays for arm
compile_def isThere for arm
compile_def howOften for arm

compile_def twice for arm
compile_def twice at any size for arm
compile_def commonOf for arm
compile_def commonOf at any size for arm

end Tests.Making
