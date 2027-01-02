import Tests.Making
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The bigger functions from `Tests/Making.lean`: two lists at once, and trees. They have a file of their own, so that both can be built at the same time. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def zip
compile_def merge
compile_def insert
compile_def mirror
compile_def toList

end Tests.Making
