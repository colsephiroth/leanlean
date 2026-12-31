import Tests.Mutual
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm
import LeanLean.Programs.Heap.Arm

/-! Functions from `Tests/Mutual.lean` as Arm machine code: functions that call each other, for which Lean knows that they end. -/

namespace Tests.Mutual

compile_def even for arm
compile_def odd for arm
compile_def evens for arm
compile_def mix for arm
compile_def first for arm
compile_def second for arm
compile_def third for arm
compile_def left for arm
compile_def right for arm
compile_def everyOther for arm
compile_def theOthers for arm
compile_def Rose.total for arm
compile_def totals for arm
compile_def Rose.turned for arm
compile_def allTurned for arm
compile_def Term.text for arm
compile_def Args.text for arm
compile_def there for arm
compile_def back for arm
compile_def holdSmall for arm
compile_def holdLarge for arm

end Tests.Mutual
