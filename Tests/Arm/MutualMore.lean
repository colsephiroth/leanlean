import Tests.Mutual
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Mutual.lean` as Arm machine code: the ones that nobody proved to end. -/

namespace Tests.Mutual

compile_def female for arm
compile_def male for arm
compile_def couple for arm
compile_def read for arm
compile_def readAll for arm
compile_def write for arm
compile_def writeAll for arm
compile_def tidy for arm
compile_def sums for arm
compile_def nested for arm
compile_def addUp for arm

end Tests.Mutual
