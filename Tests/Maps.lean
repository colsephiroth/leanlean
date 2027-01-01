import LeanLean.Compiler.Making

/-! Functions that work with a `USize`, and functions on Lean's own hash maps. `Tests/X86/Maps.lean`, `Tests/Arm/Maps.lean` and the files next to them compile these.

A hash map has a row of lists, and the hash of a key says which of them has it. Lean works out that place with a `USize`, and its logic leaves open if a `USize` has 32 or 64 bits. So the claims about maps have that as a condition. -/

namespace Tests
set_option linter.panic false

/-! ## Working with a `USize` -/

/-- Where a hash map with `size` lists has the key with this hash. That's the middle of Lean's own `mkIdx`. -/
def mapPlace (hash : UInt64) (size : Nat) : Nat := (hash.toUSize &&& (.ofNat size - 1)).toNat
/-- Everything that there is for a `USize`. -/
def wideWork (a b : USize) : USize := (a + b) * (3 : USize) ^^^ a >>> 7 ||| (b / (5 : USize) - ~~~a) % (9 : USize)
def wideMoves (a b : USize) : USize := (a <<< b) + ((-a) >>> b) + (a <<< 3)
/-- These come out the same for 32 bits and for 64. So the claim has no condition. -/
def eitherWay (a b : USize) : USize := if a < b then a &&& b else (a ^^^ b) >>> 4
def cutUp (a : USize) : UInt64 := a.toUInt64 ^^^ a.toUInt32.toUInt64 ^^^ a.toUInt16.toUInt64 ^^^ a.toUInt8.toUInt64
def fromSmall (a : UInt32) (b : UInt8) : USize := a.toUSize ||| b.toUSize

end Tests

namespace Tests.Making

/-! ## Hash maps -/

def emptyMap (n : Nat) : Std.HashMap Nat Nat := .emptyWithCapacity n
def putIn (m : Std.HashMap Nat Nat) (k v : Nat) : Std.HashMap Nat Nat := m.insert k v
def lookIn (m : Std.HashMap Nat Nat) (k : Nat) : Option Nat := m.get? k
def isIn (m : Std.HashMap Nat Nat) (k : Nat) : Bool := m.contains k
def dropFrom (m : Std.HashMap Nat Nat) (k : Nat) : Std.HashMap Nat Nat := m.erase k
/-- Every key with its value, in the order of the lists. -/
def listed (m : Std.HashMap Nat Nat) : List (Nat × Nat) := m.toList
/-- How often is each number in there? It starts with an empty map, and looks something up and puts something in for every number. -/
def timesSeen (xs : List Nat) : Std.HashMap Nat Nat := xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}
/-- A set is a map too. -/
def asSet (xs : List Nat) (s : Std.HashSet Nat) : Std.HashSet Nat := xs.foldl (fun s x => s.insert x) s

/-! An array can have a `USize` for a place too. -/

def atPlace (xs : Array Nat) (i : USize) (h : i.toNat < xs.size) : Nat := xs[i]
def putAt (xs : Array Nat) (i : USize) (x : Nat) (h : i.toNat < xs.size) : Array Nat := xs.uset i x h

/-! And a `USize` can become a value, or a text. Any 64 bits can be in there, and for most of those a word that somebody links to is too small. -/

def keepPlace (i : USize) (xs : List Nat) : List Nat := i.toNat :: xs
def showPlace (i : USize) : String := toString i
def keepBoth (a b : UInt64) (xs : List Nat) : List Nat := (a ^^^ b).toNat :: xs

end Tests.Making
