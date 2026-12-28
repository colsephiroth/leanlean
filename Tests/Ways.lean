import LeanLean

/-! Functions that answer with a way to do something: a default value, a place to go on from in a list, or how to compare two values. In Lean those are structures. One with a single thing in it is that thing when the program runs,
and one that only says what's true is nothing. `Tests/X86/Ways.lean` and `Tests/Arm/Ways.lean` compile them. -/

-- Nobody looks for these by their type. They're here to be compiled.
set_option warn.classDefReducibility false

namespace Tests.Making

/-! ## A value in it -/

/-- A list to start with. When the program runs, there's only the list. -/
def startWith (n : Nat) : Inhabited (List Nat) := ⟨[n, n]⟩
/-- That list, with something in front. -/
def inFrontOfIt (x : Nat) (i : Inhabited (List Nat)) : List Nat := x :: i.default
/-- A `Vector` comes with a proof of how long it is. Here the type itself speaks of `n`. -/
def nones (n : Nat) : Inhabited (Vector Nat n) := ⟨.replicate n 0⟩

/-! ## A place in a list -/

/-- To go through a list one by one, Lean keeps what's left of it. -/
def through (xs : List Nat) : Std.Iter (α := Std.Iterators.Types.ListIterator Nat) Nat := xs.iter
/-- What's still to come. -/
def stillToCome (it : Std.Iter (α := Std.Iterators.Types.ListIterator Nat) Nat) : List Nat := it.internalState.list

/-! ## Only what's true

When the program runs, there's nothing in these. The machine code gives the word that Lean has for that. -/

/-- A way to order numbers: only say that one is below another if there's more than `k` between them. -/
def farBelow (k : Nat) : LT Nat := ⟨fun a b => a + k < b⟩
/-- From a ≤ b and b ≤ c comes a ≤ c. -/
def onward (_ : List Nat) : Trans (α := Nat) (β := Nat) (γ := Nat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Nat.le_trans⟩
/-- What gets smaller: the first number. -/
def bySize (_ : Nat) : WellFoundedRelation (Nat × Nat) := invImage Prod.fst inferInstance

end Tests.Making

namespace Tests.FromLean

/-! ## A number in it

These go in a register. -/

/-- **Math:** (x + 1) mod 2⁶⁴ -/
def oneMore (x : UInt64) : Inhabited UInt64 := ⟨x.wrappingAdd 1⟩
/-- **Math:** 1 if x = 3, and 0 otherwise -/
def isThree (x : UInt64) : Inhabited Bool := ⟨x == 3⟩
/-- **Math:** (i + x) mod 2⁶⁴, for the number i that's in the instance -/
def plusDefault (i : Inhabited UInt64) (x : UInt64) : UInt64 := i.default.wrappingAdd x

/-- Eight bytes with a few answers packed into them, like the notes that Lean keeps about each of its expressions. -/
def Notes := UInt64
/-- **Math:** bit 3 of n -/
def Notes.third (n : Notes) : Bool := UInt64.land (UInt64.shiftRight n 3) 1 == 1

end Tests.FromLean

namespace Tests.Fresh

/-! ## A function in it

Then the program makes a new function. -/

/-- A hash that starts from `k`.

**Math:** x ↦ x ⊕ k -/
def hashFrom (k : UInt64) : Hashable UInt64 := ⟨fun x => x ^^^ k⟩
/-- What `+` does is up to `b`.

**Math:** (a, b) ↦ a + b, or (a, b) ↦ a · b -/
def plusOrTimes (b : Bool) : Add Nat := ⟨if b then fun x y => x + y else fun x y => x * y⟩
/-- Something between the two.

**Math:** (as, bs) ↦ as ++ xs ++ bs -/
def between (xs : List UInt64) : Append (List UInt64) := ⟨fun as bs => as ++ xs ++ bs⟩

end Tests.Fresh
