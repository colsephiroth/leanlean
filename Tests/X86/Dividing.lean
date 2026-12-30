import Tests.Dividing
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Dividing.lean` as x86-64 machine code. -/

namespace Tests.Making

compile_def shared
compile_def commonest
compile_def digitsOf
compile_def power
compile_def shifted
compile_def farDown
compile_def nearPowers
compile_def bitsOfBoth
compile_def lowest

end Tests.Making
