import Tests.WithIO
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/WithIO.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def halvesOf
compile_def allNotZero
compile_def beforeZero
compile_def arrayNotZero

end Tests.Making
