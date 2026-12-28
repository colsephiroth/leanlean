import Tests.Values
import Tests.Making

/-! Functions that decide something, and ones that ask one of those. A `Decidable p` is a yes or a no, together with the proof. In a running program only the yes or no is there, so the machine code gives a `Bool`. Their machine code is in `X86/Decided.lean` and `Arm/Decided.lean`. -/

namespace Tests.Values

-- Lean writes the function that finds out if two shapes are the same, and it calls itself for the shapes inside.
deriving instance DecidableEq for Shape

/-- **Math:** 1 if a = b, and 0 otherwise -/
def Shape.same (a b : @& Shape) : Bool := a = b
/-- **Math:** x if a = b, and y otherwise -/
def Shape.which (a b : @& Shape) (x y : UInt64) : UInt64 := if a = b then x else y

/-- Nothing in here compares two lists. It only looks if there's something. -/
def nothingIn (xs : @& List UInt64) : Decidable (xs = []) := inferInstance
/-- **Math:** a = b, for a, b ∈ {none} ∪ {some x : 0 ≤ x < 2⁶⁴} -/
def sameMaybe (a b : @& Option UInt64) : Decidable (a = b) := inferInstance
/-- **Math:** x ≤ y -/
def inOrder (x y : UInt64) : Decidable (x ≤ y) := inferInstance
/-- A question about a number and one about a list, and only the second one needs a function of its own.

**Math:** x < 10 and xs = [] -/
def smallAlone (x : UInt64) (xs : @& List UInt64) : Decidable (x < 10 ∧ xs = []) := inferInstance
/-- **Math:** p = q, for pairs of a number and a string -/
def samePair (p q : @& UInt64 × String) : Bool := p == q

end Tests.Values

namespace Tests.Making

/-- A list of numbers by another name, so that there's a type of our own to compare. -/
inductive Chain where
  | stop
  | link (n : Nat) (more : Chain)
  deriving DecidableEq

/-- **Math:** xs if a = b, and [1, x₁, …, xₙ] otherwise -/
def oneIfOther (a b : Option Nat) (xs : List Nat) : List Nat := if a = b then xs else 1 :: xs
/-- **Math:** [q ∈ ps : q ≠ p] -/
def dropSame (p : Nat × String) (ps : List (Nat × String)) : List (Nat × String) := match ps with
  | [] => []
  | q :: ps => if q = p then dropSame p ps else q :: dropSame p ps
/-- **Math:** [1, x₁, …, xₙ] if a = b, and xs otherwise -/
def oneIfSame (a b : Chain) (xs : List Nat) : List Nat := if a = b then 1 :: xs else xs
/-- The same for two lists. The function that decides that is for lists of anything, so the compiler makes one that's only for these.

**Math:** [1, x₁, …, xₙ] if a = b, and xs otherwise -/
def oneIfEqual (a b xs : List Nat) : List Nat := if a = b then 1 :: xs else xs

end Tests.Making
