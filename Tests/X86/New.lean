import Tests.New
import Tests.X86.CallsC
import LeanLean.Programs.Heap.Code
import LeanLean.Compiler.X86.Real

/-! The functions from `Tests/New.lean`, as machine code. Each claim is about any heap: big, small, full or in pieces. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

compile_def copyInto
compile_def copy
compile_def twoBlocks
compile_def orSmaller
compile_def twoCopies
compile_def many
compile_def deep
compile_def grow
compile_def replace
compile_def atMost
compile_def isThereRoom
compile_def sizeOnly
compile_def justSayNo
compile_def readThenFree

/-! This is what the claims look like. `Runs` says that it ends with an answer or an error, that the heap decides which one, and that nothing is lost. The last number is how much of the
stack it needs. -/

theorem copy_compiled (b : Buf) (heap : Heap) (b_size_fits : b.size < 2 ^ 64) : Runs linux copy.code (Lent.mk b) (copy b) heap 120 := copy.compiled b heap b_size_fits
example (n k : Nat) (h : Heap) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) : Runs linux many.code (n, k) (many n k) h 120 := many.compiled n k h hn hk

/-- A block that the function gets to keep has to be one that can go back to the heap, and it's apart from the heap. All blocks that come from there are like that. -/
example (b : Buf) (n : Nat) (h : Heap) (small : n < 2 ^ 64) (apart : (Passed.memory (b, n)).Apart (Passed.memory h)) (keep : Heap.Keepable b.address b.size) :
    Runs linux grow.code (b, n) (grow b n) h 152 := grow.compiled b n h small apart keep

/-- **From the proof about the Lean function to the machine code.** The code of `copy` comes back with a real copy, or with the error. -/
theorem copy_code_right (b : Buf) (h : Heap) (small : b.size < 2 ^ 64) : ∃ (y : Except OutOfMemory Buf) (h' : Heap), Returns linux copy.code (Lent.mk b, h) (WithHeap.mk y h') 120 ∧
    ∀ c, y = .ok c → c.size = max b.size 16 ∧ ∀ i (h : i < b.size) (h' : i < c.size), c[i] = b[i] :=
  (copy.compiled b h small).always (copy_right b)

/-- On the real chip, with anything around it that the rules for calls allow. -/
example (real : RealChip) (b : Buf) (h : Heap) (small : b.size < 2 ^ 64) : Runs (linuxOn real) copy.code (Lent.mk b) (copy b) h 120 := X86.runs_on_real real (copy.compiled b h small)

/-! Nothing here rests on code that nobody proved, the heap included. With C it works as for any function: the C is a condition that everyone sees. -/

/--
info: 'Tests.twoCopies' trusts no other code.
The proof is about calls where this holds:
- `b.size < 2 ^ 64`: `b.size` fits in a register
-/
#guard_msgs in
#trusts twoCopies

def squared (x : UInt64) : New Buf := do
  let ⟨b, h⟩ ← Buf.new 16
  return b.set 0 (square x).toUInt8Wrapping (by have := h.size; omega)
compile_def squared trusting square
example (real : RealChip) (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x)) (x : UInt64) (h : Heap) :
    Runs (linuxOn real) squared.code x (squared x) h 120 := squared.compiled real trust_square x h
/-- info: 'Tests.X86.squared' trusts this code to do what it should, without a proof: Tests.square -/
#guard_msgs in
#trusts squared

/-! ## What it can't do yet -/

def withFor (n : Nat) : New Nat := do
  let mut k := 0
  for _ in [0:n] do
    let _ ← Buf.new 16
    k := 1
  return k
/-- error: So far I can't do a `for` loop that asks for memory. Write a function that calls itself. A loop that asks for none can go in an `Id.run do` of its own. -/
#guard_msgs in
compile_def withFor

def twoAnswers (n : Nat) : New (Nat × Nat) := return (n, n)
/--
error: I don't know yet how a function can give back this or an error:
  Nat × Nat
So far it can be a block, a number, a Bool or nothing.
-/
#guard_msgs in
compile_def twoAnswers

def fourBlocks (n : Nat) : New Nat := do
  let ⟨a, _⟩ ← Buf.new n
  let ⟨b, _⟩ ← Buf.new n
  let ⟨c, _⟩ ← Buf.new n
  let ⟨d, _⟩ ← Buf.new n
  if a.size < b.size then return c.size else return d.size
/--
error: 'Tests.X86.fourBlocks' has too much to remember on the way: there are only 7 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too.
Put a part of it in a function of its own, and write @[noinline] in front of that.
-/
#guard_msgs in
compile_def fourBlocks

/-- Twice the size could be too big for a register, and then the machine would say something else than Lean. -/
def tooBig (n : Nat) : New Nat := do
  let ⟨a, _⟩ ← Buf.new n
  return a.size + a.size
/--
error: 'Tests.X86.tooBig' gives back a number, and I can't see that it always fits in a register, so below 2^64. Ask first, with `if`, whether what goes into it is small enough.
-/
#guard_msgs in
compile_def tooBig

/-- A `Flag` is a single byte. The heap keeps notes in what's free, and there's no room for them in there. -/
def forgetsAFlag (f : Flag) : New Bool := do
  let _ := f
  return true
/--
error: 'Tests.X86.forgetsAFlag' forgets memory that can't go back to the heap:
  f
Only a whole block can do that, and only one that came from the heap.
-/
#guard_msgs in
compile_def forgetsAFlag

end Tests.X86
