import Leanlean.Memory
import Leanlean.Once

/-!
# Layer 2, second half: pointers and permissions

A pointer is split in two. The **address** is a number that anyone may copy. The **permission** is the right to use what's
there.
-/

namespace Leanlean

/-- How a value sits in memory: how many bytes it takes, which bytes they are, and how to get the value back from them. -/
class Stored (α : Type) where
  size : Nat
  toBytes : α → Fin size → Byte
  ofBytes : (Fin size → Byte) → α
  back : ∀ x, ofBytes (toBytes x) = x

instance : Stored UInt8 where
  size := 1
  toBytes x _ := x.toBitVec
  ofBytes f := ⟨f 0⟩
  back _ := rfl

instance {n : Nat} : Stored (Vector UInt8 n) where
  size := n
  toBytes xs i := xs[i].toBitVec
  ofBytes f := Vector.ofFn fun i => ⟨f i⟩
  back xs := by ext i hi; simp

/-- What's left of a value when a program runs, and somebody hands it to a function or gets it back from one.

**Math:** two maps, words : α → Word* and memory : α → Piece

**English:** some 64-bit numbers, which go in the first registers, and the memory that comes along with them. A number has no
memory. A block that you own is two numbers, how long it is and where it is, and its bytes come along. -/
class Passed (α : Type) where
  words : α → List Word
  memory : α → Piece

instance : Passed UInt64 where
  words x := [x.toBitVec]
  memory _ := .empty

/-- **English:** just a number. It lets you do nothing by itself. -/
structure Ptr (α : Type) where
  addr : Word

variable {α : Type} [Stored α]

/-- **Math:** p ↦ x, as a piece: the box at p + i has byte i of x in it, for every i < size(α).

**English:** the boxes at `p`, with `x` in them. -/
def Ptr.holds (p : Ptr α) (x : α) : Piece := fun a =>
  if h : (a - p.addr).toNat < Stored.size α then some (Stored.toBytes x ⟨_, h⟩) else none

/-- The right to use the boxes of one piece of memory, and the knowledge of what's in them.

It has no content, because it's only there for the proof. So is the piece: `Erased` is Lean's own word for that, and Lean
refuses to run code that uses an erased value. The constructor is private, so other files get a permission only from somebody
who has one, and `NoCopy` tells the use-it-once check that nobody may use one twice. -/
structure Permission (c : Erased Piece) : Type where
  private mk ::

instance (c : Erased Piece) : NoCopy (Permission c) where

/-- **English:** one permission becomes two. `a` has to be a part of what you had. -/
def Permission.cut {c : Erased Piece} (_own : Permission c) (a : Erased Piece) (_h : a.out.PartOf c.out) :
    Permission a × Permission (.mk (c.out.without a.out)) := (⟨⟩, ⟨⟩)

/-- **English:** two permissions become one. You have to show that they share no box. -/
def Permission.join {a b : Erased Piece} (_own : Permission a) (_own' : Permission b) (_h : a.out.Apart b.out) :
    Permission (.mk (a.out.join b.out)) := ⟨⟩

/-- **English:** the same permission, with its piece written another way. -/
def Permission.as {c : Erased Piece} (_own : Permission c) (d : Erased Piece) (_h : c.out = d.out) : Permission d := ⟨⟩

/-- **Math:** p ↦ x

**English:** `p` holds `x`, and I own it. -/
abbrev Owns (p : Ptr α) (x : Erased α) : Type := Permission (.mk (p.holds x.out))

/-- **Math:** if p ↦ x, then read(p) = x

**English:** to read, you show your permission and keep it.

In a proof the answer comes from the permission. In a running program it has to come from memory. Lean's own compiler can't
do that, and `extern` tells it that the code comes from somewhere else. Our compiler can't read yet either. -/
@[extern "leanlean_read"]
def Ptr.read (p : Ptr α) {x : Erased α} (_own : @& Owns p x) : α := x.out

/-- **Math:** p ↦ x becomes p ↦ y

**English:** to write, you hand your permission in and get back one that says what's there now.

Don't run this through Lean's own compiler. It sees that a permission has no content, and then it throws away the write that
made the permission. Our compiler starts from the definitions here, and not from what Lean's compiler makes of them. -/
@[extern "leanlean_write"]
def Ptr.write (p : Ptr α) {x : Erased α} (_own : Owns p x) (y : α) : Owns p (.mk y) := ⟨⟩

/-- **Math:** load(p, m) = the value whose byte i is m(p + i)

**English:** what a machine finds when it really looks at `p`. -/
def Ptr.load (p : Ptr α) (m : Mem) : α := Stored.ofBytes fun i => m (p.addr + BitVec.ofNat 64 i)

/-- Reading from the permission and reading from memory give the same answer, as long as the memory has in it what the
permission says. That's what our compiler has to keep true. -/
theorem Ptr.read_eq_load (p : Ptr α) {x : Erased α} (own : Owns p x) (m : Mem)
    (fits : Stored.size α ≤ 2 ^ 64) (h : (p.holds x.out).In m) : p.read own = p.load m := by
  have : (fun i : Fin (Stored.size α) => m (p.addr + BitVec.ofNat 64 i)) = Stored.toBytes x.out := by
    funext i
    apply h
    have e : (p.addr + BitVec.ofNat 64 i - p.addr).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp; omega
    simp [holds, e]
  rw [load, this, Stored.back]; rfl

/-- Writing keeps you in the same boxes: `y` takes up exactly the boxes that `x` did. -/
theorem Ptr.same_boxes (p : Ptr α) (x y : α) (a : Word) : p.holds x a = none ↔ p.holds y a = none := by
  simp only [holds]; split <;> simp

end Leanlean
