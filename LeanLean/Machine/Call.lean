import LeanLean.Machine.Safe
import LeanLean.Machine.Permission

/-! # Layer 5: what it means that machine code computes a function

This is the claim, and it's what a person should read. How the compiler proves it is in other files, and nobody has to look at those.

The claim is the same for every kind of computer. What's different is said in a `Target`: read `X86.linux` in `X86/Target.lean` for a normal
PC or server with Linux, or `Arm.bare` in `Arm/Target.lean`.
-/

namespace LeanLean

variable {bits : Nat}

/-- A kind of computer to make code for: the chip, and the rules that programs on it follow when they call each other.

**Math:** a hardware h, a map pc : Core → Address, two lists of maps Core → Word (where numbers go in and come out), a condition on how a
call begins, a relation between cores and addresses, a set stack(c, n) of addresses for every core c and number n, a relation between two
cores, a row of bytes with an address, either nothing or a map elsewhere : Core × Address → Byte that no step changes, a set there(c) of addresses
for every core c, a relation between cores and numbers, and one between rows of bytes and two numbers

**English:**
- `chip`: what the chip does.
- `pc`: where the next instruction is.
- `argument`: the registers that a function finds its argument in, in order.
- `answer`: the registers that it leaves its answer in, in order.
- `called`: what else is true when code at `place` has just been called and has to go on at `back` in the end.
- `slip`: the boxes that say where to go back to, if that's in memory. The caller lends those.
- `stack`: the next `n` boxes of the stack, where nobody keeps anything yet. The caller hands those over.
- `kept`: what a function has to leave as it was, from the first core to the last.
- `text`, `base`: code that's there already, and where. It's empty, unless functions get handed to each other while the program runs. `Compiler/Functions.lean` is about those.
- `elsewhere`: on most computers, code lies in the same memory as everything else. Then there's nothing to say here, and the place of a byte of code is its address. On others, like WebAssembly, the code is somewhere that the
program can't read or write. Then this says which byte of code is at which place, and a place has nothing to do with an address in memory, even if both are the same number.
- `stays`: no step changes the code that's elsewhere. If the code is in memory, a claim says that itself.

The last three are about computers that refuse something. On x86-64 and Arm all of them always hold, so there they say nothing. Each of them is a condition in a claim, so whoever describes a computer
has to show that somebody can really meet it.
- `there`: which boxes there are. WebAssembly may have less memory than there are addresses, and it stops a program that goes to a box that isn't there.
- `enough`: some computers keep track of calls outside of memory, where a program can't get at it. That takes room too. This says that there's room for `n` boxes there.
- `accepts`: some computers look at code before they run it, and may refuse it. This says that this one takes the code as a function that gets this many numbers and gives back this many. -/
structure Target (bits : Nat) where
  chip     : Hardware bits Empty
  pc       : chip.Core → Address bits
  argument : List (chip.Core → Word)
  answer   : List (chip.Core → Word)
  called   : (code : List Byte) → (place back : Address bits) → chip.S → Prop
  slip     : chip.Core → Address bits → Prop
  stack    : chip.Core → Nat → Address bits → Prop
  kept     : chip.Core → chip.Core → Prop
  text     : List Byte := []
  base     : Address bits := 0
  elsewhere : Option (chip.Core → Address bits → Byte) := none
  stays    : ∀ code, elsewhere = some code → ∀ s t es, chip.step s = some (t, es) → code t.1 = code s.1 := by exact nofun
  there    : chip.Core → Address bits → Prop := fun _ _ => True
  enough   : chip.Core → (n : Nat) → Prop := fun _ _ => True
  accepts  : (code : List Byte) → (gets gives : Nat) → Prop := fun _ _ _ => True

/-- **Math:** code(s, a) = elsewhere(core(s), a) if there's such a map, and mem(s)(a) if there isn't

**English:** the byte of code at this place. -/
def Target.code (T : Target bits) (s : T.chip.S) (a : Address bits) : Byte :=
  match T.elsewhere with
  | none => s.2 a
  | some code => code s.1 a

/-- **Math:** Takes(p, n) = {p, …, p + n − 1} if the code is in memory, and ∅ if it's elsewhere

**English:** the boxes of memory that `n` bytes of code take up, if they start at `place`. Code that's elsewhere takes up none. -/
def Target.Takes (T : Target bits) (place : Address bits) (n : Nat) : Address bits → Prop :=
  match T.elsewhere with
  | none => row place n
  | some _ => nothing

/-- **Math:** Runs(a) means a ∈ {base, …, base + |text| − 1}

**English:** some of the code that's there already is at this place. -/
def Target.Runs (T : Target bits) (a : Address bits) : Prop := row T.base T.text.length a

/-- **Math:** (r₀(s), r₁(s), …) = words(v), memory(v) ⊆ mem and lent(v) ⊆ mem

**English:** the state has the value `v`: its numbers are in these registers, and its memory has in it what it should. If there are more
numbers than registers, then no state has it. -/
structure Holds {α : Type} [Passed α bits] {T : Target bits} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words bits v).length), registers[i]?.map (· s.1) = some (Passed.words bits v)[i]
  memory : (Passed.memory v).In s.2
  lent   : ∀ c ∈ Passed.lent v, c.In s.2

/-- Somebody calls the code, the way every program on this kind of computer calls a function.

The code is there, in memory or wherever this kind of computer has it, and the core has the argument. The place to go back to is outside the code. The memory that the function
gets to change is apart from the code, from what the function is only lent, and from the slip that says where to go back to: what somebody may
write to, nobody else may look at. If the function needs `stack` boxes of the stack, then those are free: they're apart from all of that too. All of these boxes are really there. And if this kind of computer
keeps track of calls outside of memory, there's enough room for that.
Everything else can be anything: the other registers, the rest of the memory, where the code is, and where the argument's memory is. A function may
even be lent its own code to read. -/
structure Call (T : Target bits) {α : Type} [Passed α bits] (code : List Byte) (place back : Address bits) (x : α) (s : T.chip.S) (stack : Nat := 0) : Prop where
  loaded   : ∀ i (h : i < code.length), T.code s (place + BitVec.ofNat bits i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ T.Takes place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back
  room     : ∀ a, T.stack s.1 stack a → ¬ T.Takes place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a ∧ ¬ (Passed.memory x).Has a
  there    : ∀ a, (Passed.memory x).Has a ∨ T.stack s.1 stack a ∨ Passed.Lends x a ∨ T.slip s.1 a → T.there s.1 a
  enough   : T.enough s.1 stack

/-- **Math:** back(s) means pc(s) = back

**English:** the core is back at whoever called. This is the only thing that counts as a proper end. -/
def Target.BackAt (T : Target bits) (back : Address bits) (s : T.chip.S) : Prop := T.pc s.1 = back

instance (T : Target bits) (back : Address bits) : DecidablePred (T.BackAt back) := fun s => inferInstanceAs (Decidable (T.pc s.1 = back))

/-- The chip, watched until it's back at the caller. -/
abbrev Target.until (T : Target bits) (back : Address bits) : Hardware bits Empty := T.chip.stopAt (T.BackAt back)

/-- **Math:** let n = stack. For every start s that has x and n free boxes of stack, there's a t with s →* t and pc(t) = back that has y. For every
address a outside memory(x) ∪ stack(s, n), mem(t)(a) = mem(s)(a). The run is Safe, with only memory(x) ∪ stack(s, n) handed over, and only the code
itself, lent(x) and the slip lent. dom(memory(y)) ⊆ dom(memory(x)), and lent(y) = ∅. |words(x)| ≤ |argument|. For every state u on the way
from s to t, pc(u) is in the code. n < 2³¹, whole(x) and whole(y). And accepts(code, |words(x)|, |words(y)|).

**English:** call this code with `x`, and it always comes back, with `y`. It changes no memory apart from what came with `x` and the free stack
that it was handed, and it leaves alone the registers that the rules for calls tell a function to leave alone. It never writes to its own code, or
to what it was only lent. It gives back only memory that came with `x` to keep, never something that was only lent, and never a piece of the stack.
When it comes back every loan is over, so there's nothing in the answer that's still on loan. There are enough registers for `x`: without that line,
nobody could call the code, and then the rest would promise nothing. And until it's back, the core runs only the bytes that you see in `code`.

`stack` is how many boxes of the stack it needs, everything that it calls included. Whoever calls it has to have that many left. If the claim doesn't
mention it, it's 0: then the function writes nowhere but in memory that came with `x`. It's always less than 2 GB. Otherwise somebody could ask for more
stack than there is memory, and that would be another promise that nobody can ever call on.

The line `whole` is about numbers without a limit. A Lean `Nat` can be as big as you like, and a register can't. So the claim is only about numbers below 2⁶⁴. A claim about any
other `Nat` would be false, and nobody can make one by mistake.

The last line, `accepted`, says that this kind of computer takes the code. A chip runs any bytes. But WebAssembly refuses a whole file if one instruction in it gets the wrong kind of number, and then nobody could call the code either.

Somebody else may use the stack in the middle of a run, below the stack pointer, like Linux does when a signal comes. This doesn't say anything about that. So code that counts on what's down there can have this
claim and still go wrong. Ours doesn't count on it: `Tests/AllSignals.lean` goes over every instruction.

There's no way out in here, like "or it ran out of memory". A function that asks for memory has an error for that among its answers, and then `y` is that error. Running out of stack isn't a way out either:
the number is in the claim, so the caller can know beforehand. -/
structure Returns (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
      (fun a => T.Takes place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a : Address bits, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List (Piece bits)) = []
  fits : (Passed.words bits x).length ≤ T.argument.length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y
  accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length

/-! ## For functions that ask for new memory

They get the same promise. Running out of memory is one of their answers, an ordinary error, and not another way for a run to end. `Runs` in `Runtime/New.lean` says it, and it has this
`Returns` inside. -/

namespace Compile

/-- **Math:** dom(memory(x)) ⊆ dom(memory(y))

**English:** no box gets lost on the way from the argument to the answer. -/
def Keeps (bits : Nat) {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) : Prop := ∀ a : Address bits, (Passed.memory x).Has a → (Passed.memory y).Has a

theorem Keeps.answers {α β : Type} [Passed α bits] [Passed β bits] {x : α} {y y' : β} (h : y = y') (k : Keeps bits x y') : Keeps bits x y := h ▸ k
theorem Keeps.trans {α β γ : Type} [Passed α bits] [Passed β bits] [Passed γ bits] {x : α} {y : β} {z : γ} (h : Keeps bits x y) (h' : Keeps bits y z) : Keeps bits x z := fun a ha => h' a (h a ha)

end Compile

end LeanLean
