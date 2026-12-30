import LeanLean.Lint.Named

/-! Functions that work with `Int`, so with numbers that can be below 0. `Tests/X86/Whole.lean` and `Tests/Arm/Whole.lean` compile them. -/

namespace Tests.Making

/-- What comes out of two of them. -/
def intWork (i j : Int) : List Int := [i + j, i - j, i * j, -i]
/-- How often `j` goes into `i`, and what's left. -/
def intShare (i j : Int) : List Int := if j = 0 then [] else [i / j, i % j]
/-- Every way to compare two of them. `which` says which one it is. -/
def intAsk (which : UInt8) (i j : Int) : List Bool :=
  [if which = 0 then i < j else if which = 1 then i ≤ j else if which = 2 then i > j else if which = 3 then i = j else if which = 4 then i != j else i < -3 ∨ j ≥ 1000]
/-- **Math:** i₁ + i₂ + … -/
def intSum (is : List Int) : Int := is.foldl (· + ·) 0
/-- In a list that's in order, a place for one more. -/
def intInsert (i : Int) (is : List Int) : List Int := match is with
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: intInsert i js

/-- How far each of them is from 0. -/
def sizes (is : List Int) : List Nat := is.map Int.natAbs
/-- Which ones are below 0? That's one of the two constructors of `Int`. -/
def signs (is : List Int) : List Bool := is.map fun | .ofNat _ => false | .negSucc _ => true
/-- **Math:** a − b, from two natural numbers -/
def difference (a b : Nat) : Int := (a : Int) - b
/-- Numbers in the program can be of any size too. -/
def farAway (i : Int) : List Int := [i + 123456789012345678901234567890, i * -18446744073709551616, 2147483647, -2147483648]
structure Place where
  x : Int
  y : Int
/-- A quarter turn to the left. -/
def Place.turn (p : Place) : Place := ⟨-p.y, p.x⟩
/-- With arrays it's the same. -/
def upBy (is : Array Int) (k : Int) : Array Int := is.map (· + k)

end Tests.Making
