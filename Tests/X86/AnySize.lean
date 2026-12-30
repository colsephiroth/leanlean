import Tests.AnySize
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/AnySize.lean` that ask about numbers of any size, and work with them, as x86-64 machine code. -/

namespace Tests.Making

compile_def workOut
compile_def ask
compile_def askSmall
compile_def inOrder

end Tests.Making
