import LeanLean.Runtime.Alloc.New
import LeanLean.Lint.Named
import LeanLean.Lint.PanicMath

/-! Functions that ask for new memory, in ordinary Lean. What their machine code does is in `X86/New.lean` and `Arm/New.lean`. -/

namespace Tests
open LeanLean

/-! ## Making, giving back, forgetting -/

/-- Copy the boxes of `b` into `c`, from box `i` on, as far as there's room. -/
def copyInto (b : @& Buf) (c : Buf) (i : Nat) : Buf :=
  if h : i < b.size ∧ i < c.size then copyInto b (c.set i b[i]) (i + 1) else c
termination_by b.size - i

/-- A copy in new memory. -/
@[noinline] def copy (b : @& Buf) : New Buf := do
  let ⟨c, _⟩ ← Buf.new b.size
  return copyInto b c 0

/-- Two new blocks at once. One of them comes back, and the other one is forgotten. -/
def twoBlocks (n : Nat) (first : Bool) : New Buf := do
  let ⟨b, hb⟩ ← Buf.new n
  let ⟨c, hc⟩ ← Buf.new n
  let b := b.set 0 1 (by have := hb.size; omega)
  let c := c.set 0 2 (by have := hc.size; omega)
  if first then return b else return c

/-- If there's no block of `n` boxes, be happy with a small one. -/
def orSmaller (n : Nat) : New Buf := do
  try
    let ⟨b, _⟩ ← Buf.new n
    return b
  catch _ =>
    let ⟨b, _⟩ ← Buf.new 16
    return b

/-- It uses a function that asks for memory, twice, and forgets both copies. -/
def twoCopies (b : @& Buf) : New Bool := do
  let c ← copy b
  let d ← copy c
  return c.size == d.size

/-- `n` new blocks, one after the other. Nobody uses them, so each goes back before the next one, and it can go on like this forever. -/
def many (n k : Nat) : New Nat := do
  match n with
  | 0 => return k
  | n + 1 =>
    let _ ← Buf.new k
    many n k

/-- `n` new blocks, and it holds on to all of them until it has the last one. So this one really needs that much memory. -/
def deep (n : Nat) : New Nat := do
  match n with
  | 0 => return 0
  | n + 1 =>
    let ⟨b, _⟩ ← Buf.new 32
    let k ← deep n
    if k < 1000000 then return k + b.size else return 0

/-- A bigger block with the same bytes in it, if the one it gets is too small. The old one goes back. This is what's behind a list that grows. -/
def grow (b : Buf) (n : Nat) : New Buf := do
  if n ≤ b.size then return b
  let ⟨c, _⟩ ← Buf.new n
  return copyInto b c 0

/-- Give a block back early, to have more room for the next one. -/
def replace (b : Buf) (n : Nat) : New Buf := do
  b.free
  let ⟨c, _⟩ ← Buf.new n
  return c

/-- It says itself that something is too much. That's the same error. -/
def atMost (n limit : Nat) : New Buf := do
  if limit < n then throw .outOfMemory
  let ⟨b, _⟩ ← Buf.new n
  return b

/-- Did it work? This one never fails. -/
def isThereRoom (n : Nat) : New Bool := do
  try
    let _ ← Buf.new n
    return true
  catch _ => return false

/-- It gets a block, and has no use for it. -/
def sizeOnly (b : Buf) : New Nat := return b.size

/-- It asks for nothing and gives nothing. -/
def justSayNo (n : Nat) : New Buf := do
  let _ := n
  throw .outOfMemory

/-- Four blocks at once are more to remember than there are registers. -/
def fourBlocks (n : Nat) : New Nat := do
  let ⟨a, _⟩ ← Buf.new n
  let ⟨b, _⟩ ← Buf.new n
  let ⟨c, _⟩ ← Buf.new n
  let ⟨d, _⟩ ← Buf.new n
  if a.size < b.size then return c.size else return d.size

/-- Nine numbers and the heap. -/
def nineAndHeap (a b c d e f g h : UInt8) (n : Nat) : New Buf := do
  let ⟨x, hx⟩ ← Buf.new n
  let y := x.set 0 (a ^^^ .wrappingMul 3 b ^^^ .wrappingMul 5 c ^^^ .wrappingMul 7 d) (by have := hx.size; omega)
  return y.set 15 (e ^^^ .wrappingMul 3 f ^^^ .wrappingMul 5 g ^^^ .wrappingMul 7 h) (show 15 < x.size by have := hx.size; omega)

/-! ## Proofs about them

They work as for any other function. The heap could say anything, so there's no way to prove that there's enough memory. But if there's an answer, it's the right one. -/

theorem copyInto_size (b c : Buf) (i : Nat) : (copyInto b c i).size = c.size := by
  fun_induction copyInto b c i with
  | case1 c i h ih => exact ih
  | case2 => rfl

theorem copyInto_item (b c : Buf) (i j : Nat) (hj : j < (copyInto b c i).size) (hb : j < b.size) (hc : j < c.size) :
    (copyInto b c i)[j] = if i ≤ j then b[j] else c[j] := by
  fun_induction copyInto b c i with
  | case1 c i h ih =>
    rw [ih hj hc]
    by_cases e : i = j
    · subst e; rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _)]; exact (Buf.getElem_set c i i _ h.2 hc).trans (ite_eq_left rfl)
    · by_cases l : i ≤ j
      · rw [ite_eq_left (by omega), ite_eq_left l]
      · rw [ite_eq_right (by omega), ite_eq_right l]; exact (Buf.getElem_set c i j _ h.2 hc).trans (ite_eq_right e)
  | case2 c i h => rw [ite_eq_right (by omega)]

/-- **English:** if `copy b` has an answer, then it's a copy: at least as long, with the same bytes. -/
theorem copy_right (b : Buf) : (copy b).Always fun c => c.size = max b.size 16 ∧ ∀ i (h : i < b.size) (h' : i < c.size), c[i] = b[i] := by
  rintro (_ | ⟨c, new⟩)
  · trivial
  · refine ⟨(copyInto_size ..).trans new.size, fun i h h' => ?_⟩
    exact (copyInto_item b c 0 i h' h (by have := new.size; omega)).trans (ite_eq_left (Nat.zero_le _))

/-- `isThereRoom` never says that memory ran out. -/
theorem always_an_answer (n : Nat) {all : Word → Prop} {h h' : Heap} (r : Except OutOfMemory Bool) (g : (isThereRoom n).Goes all h r h') : ∃ q, r = .ok q := by
  obtain ⟨h₁, -, -, go⟩ := Asks.Goes.of_ask (k := _) (n := n) g
  cases e : (h₁.new n).answer <;> rw [e] at go <;> exact ⟨_, go.of_done⟩

/-! ## The heap itself -/

/-- **Nothing is handed out twice.** Two blocks that you ask for one after the other share no box. -/
theorem never_the_same_block (h : Heap) (n m : Nat) (b : {b : Buf // b.New n}) (c : {c : Buf // c.New m}) (first : (h.new n).answer = .ok b)
    (second : ((h.new n).heap.new m).answer = .ok c) (a : Word) : ¬ ((Passed.memory b.1).Has a ∧ (Passed.memory c.1).Has a) := by
  rintro ⟨hb, hc⟩
  have r := (h.new_right n).2; rw [first] at r
  have r' := ((h.new n).heap.new_right m).2; rw [second] at r'
  exact (r.2 a).elim (fun e => (r'.1 a).2 (.inr hc) e) (hb ·)

/-- **Whatever goes back can be had again.** Ask, give it back, and the heap has the same free boxes as before. So it answers everything the way it did. -/
theorem as_good_as_before (h : Heap) (n : Nat) (b : {b : Buf // b.New n}) (is : (h.new n).answer = .ok b) (apart : (Passed.memory (h.new n).heap).Apart (Passed.memory b.1)) (m : Nat) :
    (∃ c, (h.new m).answer = .ok c) ↔ ∃ c, (((h.new n).heap.back b.1 apart b.2.keep).new m).answer = .ok c := by
  have r := h.new_right n; rw [is] at r
  obtain ⟨hd, all⟩ := (h.new n).heap.back_right b.1 apart b.2.keep
  refine Heap.same_answers _ _ (fun a => ?_) m
  rw [Heap.Free, Heap.Free, hd, r.1, all, r.2.1]

/-! ## What isn't possible

Twice, or after it's gone: Lean says so right there, as with any other block. -/

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def freeTwice (b : Buf) : New Unit := do b.free; b.free

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def useAfterFree (b : Buf) : New Buf := do b.free; return b

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def readAfterFree (b : Buf) (h : 0 < b.size) : New UInt8 := do b.free; return b[0]

/-- Reading it first is fine. -/
def readThenFree (b : Buf) (h : 0 < b.size) : New UInt8 := do
  let x := b[0]
  b.free
  return x

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def twiceTheSame (n : Nat) : New (Buf × Buf) := do
  let b ← Buf.new n
  return (b.1, b.1)

end Tests
