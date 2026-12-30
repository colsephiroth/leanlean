import Tests.Making
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! Functions from `Tests/Making.lean` that call other ones on the way, as x86-64 machine code. -/

namespace Tests.Making

compile_def twoOf
compile_def between
compile_def copies
compile_def threeOf
compile_def fourMore
compile_def fourOf

end Tests.Making
