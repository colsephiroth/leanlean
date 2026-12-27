import Tests.Making
import LeanLean.Making
import LeanLean.Pool.Code

/-! The functions from `Tests/Making.lean`, as machine code. -/

namespace Tests.Making
open LeanLean LeanLean.X86

compile_def halve
compile_def half
compile_def add
compile_def join
compile_def backwards
compile_def above
compile_def copies
compile_def pair
compile_def head
compile_def swap
compile_def far

end Tests.Making

theorem Tests.another_way : 1 + 1 = 2 := by decide
