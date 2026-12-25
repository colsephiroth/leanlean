import Leanlean

/-! What can go wrong with permissions, and why they are defined the way they are. -/

namespace Tests
open Leanlean

/-! ## Memory -/

/-- Two neighbours are apart, and together they are the whole. -/
def boxes (from_ to : Nat) : Piece := fun a => if from_ ≤ a.toNat ∧ a.toNat < to then some 0 else none

example : (boxes 0 4).Apart (boxes 4 8) := by intro a; simp only [boxes]; grind
example : (boxes 0 4).join (boxes 4 8) = boxes 0 8 := by funext a; simp only [Piece.join, boxes]; grind
/-- Pieces that overlap aren't apart. -/
example : ¬ (boxes 0 5).Apart (boxes 4 8) := by intro h; have := h 4; simp [boxes] at this

/-! ## Why a permission isn't a `Prop`

Lean forgets proofs when a program runs, so a permission that is a proof sounds right. But then writing would go from a proof
to a proof, and that makes every permission for `p` equal to every other. It could no longer say what's in the box. -/

theorem prop_permission_says_nothing {α : Type} (OwnsP : Ptr α → α → Prop)
    (write : ∀ p x y, OwnsP p x → OwnsP p y) (p : Ptr α) (x y : α) : OwnsP p x ↔ OwnsP p y :=
  ⟨write p x y, write p y x⟩

/-! ## The value in a permission is only there for the proof

A program can't take it out. It has to read memory, or Lean stops it. -/

/--
error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'.
-/
#guard_msgs in
def skipsMemory (p : Ptr UInt8) {x : Erased UInt8} (_own : Owns p x) : UInt8 := x.out

def readsMemory (p : Ptr UInt8) {x : Erased UInt8} (own : Owns p x) : UInt8 := p.read own

/-- Write 5, read it back, and you get 5. -/
theorem read_after_write (p : Ptr UInt8) {x : Erased UInt8} (own : Owns p x) : p.read (p.write own 5) = 5 := by
  simp [Ptr.read, Ptr.readIn]

/-! ## Why Lean isn't told that two permissions never share a box

It's true once the use-it-once check is there. But plain Lean can use one permission twice, so with that rule, holding a
single permission would prove anything at all. The check has to live in the compiler, not in Lean's logic. -/

theorem telling_lean_proves_anything (Perm : Piece → Type) (rule : ∀ a b, Perm a → Perm b → a.Apart b)
    (c : Piece) (own : Perm c) (a : Word) (v : Byte) (h : c a = some v) : False := by
  rcases rule c c own own a with e | e <;> simp [h] at e

/-! ## Making one up

The private constructor stops you if you ask for it by name. Proof mode doesn't look at `private`, so there the use-it-once check
has to say no. The function still exists after the error, but the file doesn't build. -/

/-- error: Invalid `⟨...⟩` notation: Constructor for `Leanlean.Permission` is marked as private -/
#guard_msgs in
example (c : Erased Piece) : Permission c := ⟨⟩

/--
error: This makes up a `Permission` out of nothing.
You can only get one from somebody who has one.
-/
#guard_msgs in
def madeUp (c : Erased Piece) : Permission c := by constructor

/-- This is why it matters. With two made-up permissions, one box holds 1 and 2 at once. -/
example (p : Ptr UInt8) :
    p.read (madeUp _ : Owns p (.mk 1)) = 1 ∧ p.read (madeUp _ : Owns p (.mk 2)) = 2 := by simp [Ptr.read, Ptr.readIn]

/-! ## The two switches

As first sketched, a type had to switch copying **on**. Then no type of today's Lean could be copied. And if everything is
switched on at once, so is `Buf`, because Lean has no "everything but". So the switches are the other way around now. -/

namespace Sketch
class MayCopy (α : Type)

/-- error: failed to synthesize instance of type class
  MayCopy Nat -/
#guard_msgs (substring := true) in
example : MayCopy Nat := inferInstance

instance (α : Type) : MayCopy α where
example : MayCopy Buf := inferInstance
end Sketch

example : NoCopy Buf := inferInstance

end Tests
