/-! # Layer 4: how often something may be used

Every type answers two questions: may you copy it, and may you forget it? Both answers are yes unless the type says no, so
all of today's Lean stays as it is.

|                  | may forget it               | must use it                             |
| ---------------- | --------------------------- | --------------------------------------- |
| may copy it      | normal: any number of times | `NoDrop`: at least once                 |
| may not copy it  | `NoCopy`: at most once      | `NoCopy` and `NoDrop`: exactly once     |

Lean itself lets you copy and forget everything. The use-it-once check in `Once.lean` reads these marks. A type that has a marked
one inside counts as marked too, so a list of things that may not be copied can't be copied either.
-/

namespace LeanLean

/-- **Math:** there's no map α → α × α that sends a to (a, a), as far as programs go

**English:** this may not be copied. -/
class NoCopy (α : Type)

/-- **Math:** there's no map α → 1, as far as programs go

**English:** this may not be forgotten. -/
class NoDrop (α : Type)

end LeanLean
