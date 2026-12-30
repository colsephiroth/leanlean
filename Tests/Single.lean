import LeanLean.Lint.Named

/-! Functions that work with a structure that has only one number in it, and with things that come with a proof. Lean's own code is full of both, like a place in a string. `Tests/X86/Single.lean` and `Tests/Arm/Single.lean` compile them. -/

namespace Tests.Making

/-- One number with a name around it. When the program runs, there's only the number. -/
structure Meters where
  value : Nat
/-- One meter more, for each of them. -/
def further (ms : List Meters) : List Meters := ms.map fun m => ⟨m.value + 1⟩

/-- A text with a place in it. Lean's own `Substring` is like this, with two places. -/
structure Marked where
  text  : String
  place : String.Pos.Raw
/-- The place right before the first letter. -/
def atStart (s : String) : Marked := ⟨s, ⟨0⟩⟩
/-- The place behind the last one. -/
def atEnd (s : String) : Marked := ⟨s, ⟨s.utf8ByteSize⟩⟩

/-- The list in the first pair. Only a part of what comes out of the array gets used. -/
def firstList (ps : Array (List Nat × Nat)) : List Nat := match ps[0]? with
  | some (xs, _) => xs
  | none => []

structure Shelf where
  rows : Array (Array Nat)
  last : Nat
/-- One more row, with one thing in it. -/
def Shelf.put (s : Shelf) (x : Nat) : Shelf := { s with rows := s.rows.push #[x], last := x }

/-- The first two change places. A `Vector` is an array that comes with a proof of how long it is. -/
def turnFront (xs : Vector Nat 3) : Vector Nat 3 := xs.swapIfInBounds 0 1

end Tests.Making
