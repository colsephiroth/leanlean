import Tests.Mutual
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Mutual.lean` as x86-64 machine code: the ones that nobody proved to end. -/

namespace Tests.Mutual

compile_def female
compile_def male
compile_def couple
compile_def read
compile_def readAll
compile_def write
compile_def writeAll
compile_def tidy
compile_def sums
compile_def nested
compile_def addUp

end Tests.Mutual
