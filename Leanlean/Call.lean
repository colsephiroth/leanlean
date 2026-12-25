import Leanlean.Arm
import Leanlean.Safe
import Leanlean.Permission

/-! # Layer 5: what it means that machine code computes a function

This is the claim, and it's what a person should read. How the compiler proves it is in `Compile.lean`, and nobody has to look
at that.
-/

namespace Leanlean

/-- **Math:** words(v) = (x0, x1, …), memory(v) ⊆ mem and lent(v) ⊆ mem

**English:** the core has the value `v`: its numbers are in the first registers, and its memory has in it what it should. Arm's
rules for calls say the same, for values of one or two numbers. We have no longer ones. -/
structure Holds {α : Type} [Passed α] (v : α) (s : arm.S) : Prop where
  words  : ∀ i (h : i < (Passed.words v).length), s.1.x (BitVec.ofNat 5 i) = (Passed.words v)[i]
  memory : (Passed.memory v).In s.2
  lent   : (Passed.lent v).In s.2

/-- Somebody calls the code, the way every program on a 64-bit Arm calls a function.

The code sits somewhere in memory, the core has the argument, and `x30` says where to come back to. That place is outside the
code, and so is the memory that the function gets to change. That's also not part of what it's only lent: what somebody may write to, nobody
else may look at. The core didn't write the code itself just before. Everything else can be anything: the other registers, the rest of the
memory, where the code is, and where the argument's memory is. A function may even be lent its own code to read. -/
structure Call {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : arm.S) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  settled  : ∀ a, row place code.length a → s.1.wrote a = false
  aligned  : place.toNat % 4 = 0
  begins   : s.1.pc = place
  argument : Holds x s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ (Passed.lent x).Has a
  comeBack : s.1.x 30 = back
  outside  : ¬ row place code.length back

/-- **Math:** back(s) means pc(s) = back

**English:** the core is back at whoever called. This is the only thing that counts as a proper end. -/
def BackAt (back : Word) (s : arm.S) : Prop := s.1.pc = back

instance (back : Word) : DecidablePred (BackAt back) := fun s => inferInstanceAs (Decidable (s.1.pc = back))

/-- An Arm core, watched until it's back at the caller. -/
abbrev armUntil (back : Word) : Hardware Empty := arm.stopAt (BackAt back)

/-- **Math:** for every start s that has x, there's a t with s →* t and pc(t) = back that has y. For every address a outside
memory(x), mem(t)(a) = mem(s)(a). The run is Safe, with only memory(x) handed over, and only the code itself and lent(x) lent.
dom(memory(y)) ⊆ dom(memory(x)), and lent(y) = ∅.

**English:** call this code with `x`, and it always comes back, with `y`. It changes no memory apart from what came with `x`,
and it leaves alone the registers that Arm's rules for calls tell a function to leave alone. It never writes to its own code, or to what it
was only lent. It gives back only memory that came with `x` to keep, never something that was only lent. When it comes back every loan is over,
so there's nothing in the answer that's still on loan.

There's no way out in here, like "or it ran out of memory", because code like this never asks for any. -/
structure Returns {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) : Prop where
  answers : ∀ place back s, Call code place back x s →
    ∃ t, (armUntil back).Reaches s t ∧ BackAt back t ∧ Holds y t ∧ (∀ a, ¬ (Passed.memory x).Has a → t.2 a = s.2 a) ∧
      ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → t.1.x r = s.1.x r
  safe : ∀ place back s, Call code place back x s →
    ∃ own, Safe (armUntil back) (Passed.memory x).Has (fun a => row place code.length a ∨ (Passed.lent x).Has a) nothing (BackAt back) s own
  yours : ∀ a, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : Passed.lent y = .empty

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
