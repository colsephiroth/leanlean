import Tests.WithIO
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/WithIO.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def notZero
compile_def bothOf
compile_def orJustZero
compile_def firstOf
compile_def needSome
compile_def withMore
compile_def keepAll
compile_def outside

end Tests.Making
