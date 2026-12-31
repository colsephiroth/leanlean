import Tests.Mutual
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Heap.Code

/-! Functions from `Tests/Mutual.lean` as x86-64 machine code: functions that call each other, for which Lean knows that they end. -/

namespace Tests.Mutual

compile_def even
compile_def odd
compile_def evens
compile_def mix
compile_def first
compile_def second
compile_def third
compile_def left
compile_def right
compile_def everyOther
compile_def theOthers
compile_def Rose.total
compile_def totals
compile_def Rose.turned
compile_def allTurned
compile_def Term.text
compile_def Args.text
compile_def there
compile_def back
compile_def holdSmall
compile_def holdLarge

end Tests.Mutual
