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
call begins, a relation between cores and addresses, a set stack(c, n) of addresses for every core c and number n, and a relation between two
cores

**English:**
- `chip`: what the chip does.
- `pc`: where the next instruction is.
- `argument`: the registers that a function finds its argument in, in order.
- `answer`: the registers that it leaves its answer in, in order.
- `called`: what else is true when code at `place` has just been called and has to go on at `back` in the end.
- `slip`: the boxes that say where to go back to, if that's in memory. The caller lends those.
- `stack`: the next `n` boxes of the stack, where nobody keeps anything yet. The caller hands those over.
- `kept`: what a function has to leave as it was, from the first core to the last. -/
structure Target where
  chip     : Hardware Empty
  pc       : chip.Core → Word
  argument : List (chip.Core → Word)
  answer   : List (chip.Core → Word)
  called   : (code : List Byte) → (place back : Word) → chip.S → Prop
  slip     : chip.Core → Word → Prop
  stack    : chip.Core → Nat → Word → Prop
  kept     : chip.Core → chip.Core → Prop

/-- **Math:** (r₀(s), r₁(s), …) = words(v), memory(v) ⊆ mem and lent(v) ⊆ mem

**English:** the state has the value `v`: its numbers are in these registers, and its memory has in it what it should. If there are more
numbers than registers, then no state has it. -/
structure Holds {α : Type} [Passed α] {T : Target} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words v).length), registers[i]?.map (· s.1) = some (Passed.words v)[i]
  memory : (Passed.memory v).In s.2
  lent   : ∀ c ∈ Passed.lent v, c.In s.2

/-- Somebody calls the code, the way every program on this kind of computer calls a function.

The code sits somewhere in memory, and the core has the argument. The place to go back to is outside the code. The memory that the function
gets to change is apart from the code, from what the function is only lent, and from the slip that says where to go back to: what somebody may
write to, nobody else may look at. If the function needs `stack` boxes of the stack, then those are free: they're apart from all of that too.
Everything else can be anything: the other registers, the rest of the memory, where the code is, and where the argument's memory is. A function may
even be lent its own code to read. -/
structure Call (T : Target) {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : T.chip.S) (stack : Nat := 0) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back
  room     : ∀ a, T.stack s.1 stack a → ¬ row place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a ∧ ¬ (Passed.memory x).Has a

/-- **Math:** back(s) means pc(s) = back

**English:** the core is back at whoever called. This is the only thing that counts as a proper end. -/
def Target.BackAt (T : Target) (back : Word) (s : T.chip.S) : Prop := T.pc s.1 = back

instance (T : Target) (back : Word) : DecidablePred (T.BackAt back) := fun s => inferInstanceAs (Decidable (T.pc s.1 = back))

/-- The chip, watched until it's back at the caller. -/
abbrev Target.until (T : Target) (back : Word) : Hardware Empty := T.chip.stopAt (T.BackAt back)

/-- **Math:** let n = stack. For every start s that has x and n free boxes of stack, there's a t with s →* t and pc(t) = back that has y. For every
address a outside memory(x) ∪ stack(s, n), mem(t)(a) = mem(s)(a). The run is Safe, with only memory(x) ∪ stack(s, n) handed over, and only the code
itself, lent(x) and the slip lent. dom(memory(y)) ⊆ dom(memory(x)), and lent(y) = ∅. |words(x)| ≤ |argument|. For every state u on the way
from s to t, pc(u) is in the code. And n < 2³¹, whole(x) and whole(y).

**English:** call this code with `x`, and it always comes back, with `y`. It changes no memory apart from what came with `x` and the free stack
that it was handed, and it leaves alone the registers that the rules for calls tell a function to leave alone. It never writes to its own code, or
to what it was only lent. It gives back only memory that came with `x` to keep, never something that was only lent, and never a piece of the stack.
When it comes back every loan is over, so there's nothing in the answer that's still on loan. There are enough registers for `x`: without that line,
nobody could call the code, and then the rest would promise nothing. And until it's back, the core runs only the bytes that you see in `code`.

`stack` is how many boxes of the stack it needs, everything that it calls included. Whoever calls it has to have that many left. If the claim doesn't
mention it, it's 0: then the function writes nowhere but in memory that came with `x`. It's always less than 2 GB. Otherwise somebody could ask for more
stack than there is memory, and that would be another promise that nobody can ever call on.

The last line, `whole`, is about numbers without a limit. A Lean `Nat` can be as big as you like, and a register can't. So the claim is only about numbers below 2⁶⁴. A claim about any
other `Nat` would be false, and nobody can make one by mistake.

There's no way out in here, like "or it ran out of memory", because code like this never asks for any. Running out of stack isn't a way out either:
the number is in the claim, so the caller can know beforehand. -/
structure Returns (T : Target) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
      (fun a => row place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : Passed.lent y = []
  fits : (Passed.words x).length ≤ T.argument.length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole x ∧ Passed.whole y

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
