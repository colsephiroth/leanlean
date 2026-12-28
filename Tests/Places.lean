import LeanLean

/-! Structures with a proof in them about one of their own fields: a piece of a text, and a stretch of a list. The proof isn't there when the program runs. But when that field gets another name on the way, the proof has to be about the new one.
`Tests/X86/Places.lean` and `Tests/Arm/Places.lean` compile them. -/

namespace Tests.Making

/-! ## Pieces of a text

A `String.Slice` is a text and two places in it, with the proofs that a letter starts there. A place in a slice has a type that says which slice. -/

/-- All of it. **Math:** (s, 0, |s|), with the length in bytes -/
def wholeText (s : String) : String.Slice := s.toSlice
/-- The empty piece at the end. The same length is in there twice. -/
def atItsEnd (s : String.Slice) : s.Subslice := ⟨s.endPos, s.endPos, by simp⟩
/-- From `a` up to `b`. If `b` comes first, then nothing, at `b`. -/
def upToThere (s : String.Slice) (a b : s.Pos) : s.Subslice := if h : a ≤ b then s.subslice a b h else s.subslice b b (by simp)
/-- What starts at `p`, unless that's all of it. -/
def fromThere (s : String.Slice) (p : s.Pos) : Option String.Slice := if p ≠ s.startPos then some (s.sliceFrom p) else none

/-! ## A type of our own -/

structure Index where
  at_ : Nat
deriving DecidableEq

/-- A place in this list, or right behind it. -/
structure Within (xs : List Nat) where
  index : Index
  ok : index.at_ ≤ xs.length
deriving DecidableEq

instance (xs : List Nat) : LE (Within xs) := ⟨fun a b => a.index.at_ ≤ b.index.at_⟩
instance {xs : List Nat} (a b : Within xs) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.index.at_ ≤ b.index.at_))

/-- From one place up to another one that doesn't come before it. -/
structure Stretch (xs : List Nat) where
  first : Within xs
  last  : Within xs
  le    : first ≤ last

/-- A place that isn't `b`. -/
structure Other (xs : List Nat) (b : Within xs) where
  it    : Within xs
  other : it ≠ b

def stretch? (xs : List Nat) (a b : Within xs) : Option (Stretch xs) := if h : a ≤ b then some ⟨a, b, h⟩ else none
def other? (xs : List Nat) (a b : Within xs) : Option (Other xs b) := if h : a ≠ b then some ⟨a, h⟩ else none

end Tests.Making
