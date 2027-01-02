import Tests.Making
import LeaNaeL.Compiler.Making
import LeaNaeL.Programs.Pool.Code

/-! The functions from `Tests/Making.lean`, as machine code. -/

namespace Tests.Making
open LeaNaeL LeaNaeL.X86

compile_def halve
compile_def half
compile_def add
compile_def join
compile_def backwards
compile_def above
compile_def pair
compile_def head
compile_def swap
compile_def far

end Tests.Making
