/-!
# Layer 2, first half: memory

Math and English are given for every definition. The proofs are here to check that the definitions fit together.
-/

namespace Leanlean

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- **Math:** Mem = the functions from {0, …, 2⁶⁴ − 1} to {0, …, 255}

**English:** memory is a long row of numbered boxes with one byte in each. -/
abbrev Mem := Word → Byte

/-- **Math:** row(a, n) = {a, a + 1, …, a + n − 1}

**English:** the `n` boxes from `a` on. -/
def row (start : Word) (n : Nat) : Word → Prop := fun a => (a - start).toNat < n

/-- **Math:** a piece is a partial function from Word to Byte.

**English:** a piece is some of the boxes, and what's in them. -/
abbrev Piece := Word → Option Byte

namespace Piece

/-- **Math:** ∅

**English:** no memory at all. -/
def empty : Piece := fun _ => none

/-- **Math:** a ∈ dom(c)

**English:** this box is one of the piece's. -/
def Has (c : Piece) (a : Word) : Prop := c a ≠ none

/-- **Math:** dom(a) ∩ dom(b) = ∅

**English:** the two pieces share no box. -/
def Apart (a b : Piece) : Prop := ∀ x, a x = none ∨ b x = none

/-- **Math:** a ∪ b

**English:** both pieces as one. -/
def join (a b : Piece) : Piece := fun x => (a x).or (b x)

/-- **Math:** a ⊆ b

**English:** every box of `a` is in `b` too, with the same byte in it. -/
def PartOf (a b : Piece) : Prop := ∀ x v, a x = some v → b x = some v

/-- **Math:** c restricted to dom(c) ∖ dom(a)

**English:** what's left of `c` once `a` is cut out. -/
def without (c a : Piece) : Piece := fun x => if (a x).isSome then none else c x

/-- **Math:** c ⊆ m

**English:** the memory has in it what the piece says. -/
def In (c : Piece) (m : Mem) : Prop := ∀ x v, c x = some v → m x = v

theorem Apart.symm {a b : Piece} (h : a.Apart b) : b.Apart a := fun x => (h x).symm

/-- The order doesn't matter when you join two pieces that are apart. -/
theorem join_comm {a b : Piece} (h : a.Apart b) : a.join b = b.join a := by
  funext x; rcases h x with h | h <;> simp [join, h]

theorem join_assoc (a b c : Piece) : (a.join b).join c = a.join (b.join c) := by
  funext x; simp [join, Option.or_assoc]

/-- What you cut out and what's left share no box. -/
theorem apart_without (c a : Piece) : a.Apart (c.without a) := by
  intro x; cases h : a x <;> simp [without, h]

/-- Cut a piece in two, join the two, and you have the piece you started with. -/
theorem join_without {c a : Piece} (h : a.PartOf c) : a.join (c.without a) = c := by
  funext x
  cases hx : a x with
  | none => simp [join, without, hx]
  | some v => simp [join, hx, h x v hx]

end Piece
end Leanlean
