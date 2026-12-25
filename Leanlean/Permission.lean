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

**Math:** three maps, words : α → Word*, memory : α → Piece and lent : α → Piece

**English:** some 64-bit numbers, which go in the first registers, and the memory that comes along with them. A number has no
memory. A block that you own is two numbers, how long it is and where it is, and its bytes come along. `memory` comes along to keep and
to change. `lent` is only there to look at, and nearly nothing has any of that: see `Lent`. -/
class Passed (α : Type) where
  words : α → List Word
  memory : α → Piece
  lent : α → Piece := fun _ => .empty

instance : Passed UInt64 where
  words x := [x.toBitVec]
  memory _ := .empty

/-- A byte takes up a whole register, and the rest of that is 0. Not every C compiler makes sure of the zeros when it calls a function. -/
instance : Passed UInt8 where
  words x := [x.toBitVec.setWidth 64]
  memory _ := .empty

/-- An argument that's only lent to a function. This is what Lean's `@&` means once a program runs: `f (b : @& Buf)` gets `Lent.mk b`.

**Math:** words(lent b) = words(b), memory(lent b) = ∅ and lent(lent b) = memory(b)

**English:** you get the same numbers, and you may look at the memory, but it isn't yours. You can't change it, and you can't keep it: the loan
is over when the function comes back. You never write this yourself. Lean programs say `@&`, and `compile_def` turns that into `Lent`. -/
structure Lent (α : Type) where
  value : α

instance {α : Type} [Passed α] : Passed (Lent α) where
  words x := Passed.words x.value
  memory _ := .empty
  lent x := Passed.memory x.value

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

/-- **Lending, from the smallest part up.** `@&` is Lean's own mark for an argument that's only lent. You show a permission and keep it. So you
can show it again, to as many functions as you like, and once they're all back it's still yours to write with.

**Math:** if c is a permission's piece and (p ↦ x) ⊆ c, then readIn(p) = x

**English:** to read at `p`, show any permission that has `p` in it. It can be for a bigger piece, like a whole block when you want one byte.
There's no need to cut anything, which would use the permission up.

In a proof the answer comes from the permission. In a running program it has to come from memory. Lean's own compiler can't
do that, and `extern` tells it that the code comes from somewhere else. Our compiler loads it. -/
@[extern "leanlean_read"]
def Ptr.readIn (p : Ptr α) (x : Erased α) {c : Erased Piece} (_own : @& Permission c) (_h : (p.holds x.out).PartOf c.out) : α := x.out

/-- **Math:** if p ↦ x, then read(p) = x

**English:** the same, with a permission for just that. -/
def Ptr.read (p : Ptr α) {x : Erased α} (own : @& Owns p x) : α := p.readIn x own (by intro _ _ h; simpa using h)

/-- **Math:** p ↦ x becomes p ↦ y

**English:** to write, you hand your permission in and get back one that says what's there now.

Don't run this through Lean's own compiler. It sees that a permission has no content, and then it throws away the write that
made the permission. Our compiler starts from the definitions here, and not from what Lean's compiler makes of them. -/
@[extern "leanlean_write"]
def Ptr.write (p : Ptr α) {x : Erased α} (_own : Owns p x) (y : α) : Owns p (.mk y) := ⟨⟩

/-- **Math:** load(p, m) = the value whose byte i is m(p + i)

**English:** what a machine finds when it really looks at `p`. -/
def Ptr.load (p : Ptr α) (m : Mem) : α := Stored.ofBytes fun i => m (p.addr + BitVec.ofNat 64 i)

/-- What's in memory, bigger piece or not, is in memory for every part of it. -/
theorem Piece.PartOf.in_ {a c : Piece} (part : a.PartOf c) {m : Mem} (h : c.In m) : a.In m := fun x v hv => h x v (part x v hv)

/-- Reading from the permission and reading from memory give the same answer, as long as the memory has in it what the
permission says. That's what our compiler has to keep true. -/
theorem Ptr.read_eq_load (p : Ptr α) (x : Erased α) {c : Erased Piece} (own : Permission c) (part : (p.holds x.out).PartOf c.out)
    (m : Mem) (fits : Stored.size α ≤ 2 ^ 64) (mem : c.out.In m) : p.readIn x own part = p.load m := by
  have h := part.in_ mem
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
