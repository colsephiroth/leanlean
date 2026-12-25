import Leanlean.Arm
import Leanlean.Safe

/-! # Layer 5: what it means that machine code computes a function

This is the claim, and it's what a person should read. How the compiler proves it is in `Compile.lean`, and nobody has to look
at that.
-/

namespace Leanlean

/-- Somebody calls the code, the way every program on a 64-bit Arm calls a function.

The code sits somewhere in memory, the argument is in `x0`, and `x30` says where to come back to. That place is outside the
code. Everything else can be anything: the other registers, the rest of the memory, and where the code is. -/
structure Call (code : List Byte) (place back : Word) (x : UInt64) (s : arm.S) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  aligned  : place.toNat % 4 = 0
  begins   : s.1.pc = place
  argument : s.1.x 0 = x.toBitVec
  comeBack : s.1.x 30 = back
  outside  : ¬ row place code.length back

/-- **Math:** back(s) means pc(s) = back

**English:** the core is back at whoever called. This is the only thing that counts as a proper end. -/
def BackAt (back : Word) (s : arm.S) : Prop := s.1.pc = back

instance (back : Word) : DecidablePred (BackAt back) := fun s => inferInstanceAs (Decidable (s.1.pc = back))

/-- An Arm core, watched until it's back at the caller. -/
abbrev armUntil (back : Word) : Hardware Empty := arm.stopAt (BackAt back)

/-- **Math:** for every start s with x in x0, there's a t with s →* t, pc(t) = back, x0(t) = y and mem(t) = mem(s). And the run
is Safe, with nothing handed over but the code itself.

**English:** call this code with `x`, and it always comes back, with `y`. Memory is as it was, and so are the registers that Arm's
rules for calls tell a function to leave alone. -/
structure Returns (code : List Byte) (x y : UInt64) : Prop where
  answers : ∀ place back s, Call code place back x s →
    ∃ t, (armUntil back).Reaches s t ∧ BackAt back t ∧ t.1.x 0 = y.toBitVec ∧ t.2 = s.2 ∧
      ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → t.1.x r = s.1.x r
  safe : ∀ place back s, Call code place back x s →
    ∃ own, Safe (armUntil back) (row place code.length) nothing (BackAt back) s own

/-! ## For functions that need memory

`Returns` leaves no way out, because code like that needs nothing it could run out of. Functions that ask for memory will need a
weaker promise. This is the one from the design page. Nothing uses it yet. -/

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
