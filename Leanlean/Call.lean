import Leanlean.Safe
import Leanlean.Permission

/-! # Layer 5: what it means that machine code computes a function

This is the claim, and it's what a person should read. How the compiler proves it is in other files, and nobody has to look at those.

The claim is the same for every kind of computer. What's different is said in a `Target`: read `X86.linux` in `X86/Target.lean` for a normal
PC or server with Linux, or `Arm.bare` in `Arm/Target.lean`.
-/

namespace Leanlean

/-- A kind of computer to make code for: the chip, and the rules that programs on it follow when they call each other.

**Math:** a hardware h, a map pc : Core → Word, two lists of maps Core → Word (where numbers go in and come out), a condition on how a
call begins, a relation between states and addresses, and a relation between two cores

**English:**
- `chip`: what the chip does.
- `pc`: where the next instruction is.
- `argument`: the registers that a function finds its argument in, in order.
- `answer`: the registers that it leaves its answer in, in order.
- `called`: what else is true when code at `place` has just been called and has to go on at `back` in the end.
- `slip`: the boxes that say where to go back to, if that's in memory. The caller lends those.
- `kept`: what a function has to leave as it was, from the first core to the last. -/
structure Target where
  chip     : Hardware Empty
  pc       : chip.Core → Word
  argument : List (chip.Core → Word)
  answer   : List (chip.Core → Word)
  called   : (code : List Byte) → (place back : Word) → chip.S → Prop
  slip     : chip.Core → Word → Prop
  kept     : chip.Core → chip.Core → Prop

/-- **Math:** (r₀(s), r₁(s), …) = words(v), memory(v) ⊆ mem and lent(v) ⊆ mem

**English:** the state has the value `v`: its numbers are in these registers, and its memory has in it what it should. If there are more
numbers than registers, then no state has it. -/
structure Holds {α : Type} [Passed α] {T : Target} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words v).length), registers[i]?.map (· s.1) = some (Passed.words v)[i]
  memory : (Passed.memory v).In s.2
  lent   : (Passed.lent v).In s.2

/-- Somebody calls the code, the way every program on this kind of computer calls a function.

The code sits somewhere in memory, and the core has the argument. The place to go back to is outside the code. The memory that the function
gets to change is apart from the code, from what the function is only lent, and from the slip that says where to go back to: what somebody may
write to, nobody else may look at. Everything else can be anything: the other registers, the rest of the memory, where the code is, and where
the argument's memory is. A function may even be lent its own code to read. -/
structure Call (T : Target) {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : T.chip.S) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ (Passed.lent x).Has a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back

/-- **Math:** back(s) means pc(s) = back

**English:** the core is back at whoever called. This is the only thing that counts as a proper end. -/
def Target.BackAt (T : Target) (back : Word) (s : T.chip.S) : Prop := T.pc s.1 = back

instance (T : Target) (back : Word) : DecidablePred (T.BackAt back) := fun s => inferInstanceAs (Decidable (T.pc s.1 = back))

/-- The chip, watched until it's back at the caller. -/
abbrev Target.until (T : Target) (back : Word) : Hardware Empty := T.chip.stopAt (T.BackAt back)

/-- **Math:** for every start s that has x, there's a t with s →* t and pc(t) = back that has y. For every address a outside
memory(x), mem(t)(a) = mem(s)(a). The run is Safe, with only memory(x) handed over, and only the code itself, lent(x) and the slip lent.
dom(memory(y)) ⊆ dom(memory(x)), and lent(y) = ∅. And |words(x)| ≤ |argument|.

**English:** call this code with `x`, and it always comes back, with `y`. It changes no memory apart from what came with `x`,
and it leaves alone the registers that the rules for calls tell a function to leave alone. It never writes to its own code, or to what it
was only lent. It gives back only memory that came with `x` to keep, never something that was only lent. When it comes back every loan is over,
so there's nothing in the answer that's still on loan. The last line says that there are enough registers for `x`. Without it, nobody could
call the code, and then the rest would promise nothing.

There's no way out in here, like "or it ran out of memory", because code like this never asks for any. -/
structure Returns (T : Target) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) : Prop where
  answers : ∀ place back s, Call T code place back x s →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧ (∀ a, ¬ (Passed.memory x).Has a → t.2 a = s.2 a) ∧
      T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s →
    ∃ own, Safe (T.until back) (Passed.memory x).Has (fun a => row place code.length a ∨ (Passed.lent x).Has a ∨ T.slip s.1 a) nothing
      (T.BackAt back) s own
  yours : ∀ a, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : Passed.lent y = .empty
  fits : (Passed.words x).length ≤ T.argument.length

/-! ## For functions that ask for new memory

`Returns` leaves no way out, because code like that needs nothing it could run out of. Functions that ask for more memory will
need a weaker promise. This is the one from the design page. Nothing uses it yet. -/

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
