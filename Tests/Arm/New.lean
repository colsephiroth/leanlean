import Tests.New
import Tests.Arm.Calls
import LeanLean.Programs.Heap.Arm

/-! The functions from `Tests/New.lean` that ask for new memory, as Arm code. Each claim is about any heap: big, small, full or in pieces. The heap itself is compiled too, in
`Heap/Arm.lean`. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

compile_def copyInto for arm
compile_def copy for arm
compile_def twoBlocks for arm
compile_def orSmaller for arm
compile_def twoCopies for arm
compile_def many for arm
compile_def deep for arm
compile_def grow for arm
compile_def replace for arm
compile_def atMost for arm
compile_def isThereRoom for arm
compile_def sizeOnly for arm
compile_def justSayNo for arm
compile_def readThenFree for arm
compile_def fourBlocks for arm
compile_def nineAndHeap for arm

theorem copy_compiled (b : Buf) (heap : Heap) (b_size_fits : b.size < 2 ^ 64) : Runs bare copy.arm.code (Lent.mk b) (copy b) heap 128 := copy.arm.compiled b heap b_size_fits
/-- Two at once, and if the second one doesn't work out, the first one goes back. -/
theorem twoCopies_compiled (b : Buf) (heap : Heap) (b_size_fits : b.size < 2 ^ 64) : Runs bare twoCopies.arm.code (Lent.mk b) (twoCopies b) heap 208 :=
  twoCopies.arm.compiled b heap b_size_fits
example (n k : Nat) (h : Heap) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) : Runs bare many.arm.code (n, k) (many n k) h 160 := many.arm.compiled n k h hn hk
example (b : Buf) (n : Nat) (h : Heap) (small : n < 2 ^ 64) (apart : (Passed.memory (b, n)).Apart (Passed.memory h)) (keep : Heap.Keepable b.address b.size) :
    Runs bare grow.arm.code (b, n) (grow b n) h 176 := grow.arm.compiled b n h small apart keep

/-- **From the proof about the Lean function to the machine code.** The code of `copy` comes back with a real copy, or with the error. -/
theorem copy_code_right (b : Buf) (h : Heap) (small : b.size < 2 ^ 64) : ∃ (y : Except OutOfMemory Buf) (h' : Heap), Returns bare copy.arm.code (Lent.mk b, h) (WithHeap.mk y h') 128 ∧
    ∀ c, y = .ok c → c.size = max b.size 16 ∧ ∀ i (h : i < b.size) (h' : i < c.size), c[i] = b[i] :=
  (copy.arm.compiled b h small).always (copy_right b)

/-- On the real chip, with anything around it that the rules for calls allow. -/
example (real : RealChip) (b : Buf) (h : Heap) (small : b.size < 2 ^ 64) : Runs (bareOn real) copy.arm.code (Lent.mk b) (copy b) h 128 :=
  Arm.runs_on_real real (copy.arm.compiled b h small)

/--
info: 'Tests.twoCopies' trusts no other code.
The proof is about calls where this holds:
- `b.size < 2 ^ 64`: `b.size` fits in a register
-/
#guard_msgs in
#trusts twoCopies for arm

end Tests.Arm
