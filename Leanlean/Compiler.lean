/-! # Layer 5: what the compiler owes for each function

There is no compiler yet. This only says what it will have to prove.
-/

namespace Leanlean

/-- How a run ends. -/
inductive Outcome (α : Type) where
  | ok (answer : α)
  | outOfMemory

/-- **Math:** for every x, run(x) ∈ {f(x), out of memory}

**English:** the machine code gives the same answer as your function. The one other thing that can happen is that memory runs
out, and then it says so. `run` stands for running the compiled code. -/
def CompiledRight {α β : Type} (run : α → Outcome β) (f : α → β) : Prop :=
  ∀ x, run x = .ok (f x) ∨ run x = .outOfMemory

end Leanlean
