import LeanLean

/-! The names for what happens if an answer doesn't fit: what they give, and functions that use them. `X86/Named.lean` and `Arm/Named.lean` compile these. -/

namespace Tests.Named

/-! ## What they give -/

/-! 200 + 100, 100 - 200 and 100 · 3, where 255 is the biggest number. -/
#guard (200 : UInt8).wrappingAdd 100 == 44 && (200 : UInt8).saturatingAdd 100 == 255 && (200 : UInt8).checkedAdd 100 == none
#guard (100 : UInt8).wrappingSub 200 == 156 && (100 : UInt8).saturatingSub 200 == 0 && (100 : UInt8).checkedSub 200 == none
#guard (100 : UInt8).wrappingMul 3 == 44 && (100 : UInt8).saturatingMul 3 == 255 && (100 : UInt8).checkedMul 3 == none
#guard (1 : UInt8).wrappingNeg == 255 && (7 : UInt8).checkedDiv 0 == none && (7 : UInt8).checkedMod 0 == none

/-! Right at the edge, everything fits, and all of them say the same. -/
#guard (200 : UInt8).wrappingAdd 55 == 255 && (200 : UInt8).saturatingAdd 55 == 255 && (200 : UInt8).checkedAdd 55 == some 255
#guard (100 : UInt8).wrappingSub 100 == 0 && (100 : UInt8).saturatingSub 100 == 0 && (100 : UInt8).checkedSub 100 == some 0
#guard (85 : UInt8).wrappingMul 3 == 255 && (85 : UInt8).saturatingMul 3 == 255 && (85 : UInt8).checkedMul 3 == some 255
#guard (7 : UInt8).checkedMul 0 == some 0 && (7 : UInt8).saturatingMul 0 == 0 && (7 : UInt8).checkedDiv 2 == some 3 && (7 : UInt8).checkedMod 2 == some 1

/-! On both sides of 0, from -128 to 127. -/
#guard (100 : Int8).wrappingAdd 100 == -56 && (100 : Int8).saturatingAdd 100 == 127 && (100 : Int8).checkedAdd 100 == none
#guard (-100 : Int8).wrappingSub 100 == 56 && (-100 : Int8).saturatingSub 100 == -128 && (-100 : Int8).checkedSub 100 == none
#guard (-100 : Int8).wrappingMul 3 == -44 && (-100 : Int8).saturatingMul 3 == -128 && (-100 : Int8).checkedMul 3 == none
#guard (-128 : Int8).wrappingNeg == -128 && (100 : Int8).checkedAdd 27 == some 127 && (-100 : Int8).checkedSub 28 == some (-128)

/-! Bits that move too far. A `UInt8` has 8 of them, so after 7 places it starts again at 0. An `Int8` keeps its sign on the way down, and below 0 it goes on at the other end. -/
#guard (3 : UInt8).wrappingShiftLeft 9 == 6 && (3 : UInt8).checkedShiftLeft 9 == none && (200 : UInt8).wrappingShiftRight 8 == 200 && (200 : UInt8).checkedShiftRight 8 == none
#guard (3 : UInt8).wrappingShiftLeft 7 == 128 && (3 : UInt8).checkedShiftLeft 7 == some 128 && (200 : UInt8).checkedShiftRight 7 == some 1 && (200 : UInt8).checkedShiftRight 0 == some 200
#guard (-100 : Int8).wrappingShiftRight 9 == -50 && (-100 : Int8).wrappingShiftRight (-1) == -1 && (3 : Int8).wrappingShiftLeft (-1) == -128 && (-100 : Int8).checkedShiftRight 1 == some (-50)
#guard (3 : Int8).checkedShiftLeft 8 == none && (3 : Int8).checkedShiftLeft (-1) == none && (-100 : Int8).checkedShiftRight 8 == none && (-100 : Int8).checkedShiftRight 7 == some (-1)

/-! Natural numbers, and going from one kind of number to another. -/
#guard (3 : Nat).saturatingSub 5 == 0 && (3 : Nat).checkedSub 5 == none && (5 : Nat).checkedSub 3 == some 2 && (7 : Nat).checkedDiv 0 == none && (7 : Nat).checkedMod 0 == none
#guard UInt8.ofNatWrapping 300 == 44 && UInt8.ofNat? 300 == none && UInt8.ofNat? 255 == some 255 && Int8.ofInt? 128 == none && Int8.ofInt? (-128) == some (-128)
#guard Int8.ofIntWrapping 128 == -128 && Int8.ofNatWrapping 200 == -56 && (300 : UInt64).toUInt8Wrapping == 44 && (200 : Int64).toInt8Wrapping == -56 && (300 : UInt64).toUInt16Wrapping == 300

/-! Lists. -/
#guard [1, 2].setIfInBounds 9 0 == [1, 2] && [1, 2].setIfInBounds 1 0 == [1, 0] && [1, 2].modifyIfInBounds 9 (· + 1) == [1, 2] && [1, 2].modifyIfInBounds 0 (· + 1) == [2, 2]
#guard [1, 2].eraseIdxIfInBounds 9 == [1, 2] && [1, 2].eraseIdxIfInBounds 0 == [2] && [1, 2].insertIdxIfInBounds 9 0 == [1, 2] && [1, 2].insertIdxIfInBounds 2 0 == [1, 2, 0]
#guard [1, 2, 3].zipShortest [4] == [(1, 4)] && List.zipWithShortest (· + ·) [1, 2, 3] [4] == [5] && [1, 2].takeAtMost 9 == [1, 2] && [1, 2].dropAtMost 9 == []
#guard ([] : List Nat).tailIfAny == [] && [1, 2].tailIfAny == [2] && ([] : List Nat).dropLastIfAny == [] && [1, 2].dropLastIfAny == [1]
#guard #[1, 2].modifyIfInBounds 9 (· + 1) == #[1, 2] && (#[] : Array Nat).popIfAny == #[] && #[1, 2].takeAtMost 9 == #[1, 2] && #[1, 2].dropAtMost 9 == #[] && #[1, 2, 3].extractAtMost 1 9 == #[2, 3]
#guard #[1, 2, 3].zipShortest #[4] == #[(1, 4)] && Array.zipWithShortest (· + ·) #[1, 2, 3] #[4] == #[5]

/-! ## In a proof

Each has a theorem that says what it gives. -/

example (x y : UInt64) : (x.wrappingAdd y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := x.toNat_wrappingAdd y
example (x y : UInt64) : (x.saturatingAdd y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := x.toNat_saturatingAdd y
example (x y z : UInt64) : x.checkedAdd y = some z ↔ x.toNat + y.toNat = z.toNat := x.checkedAdd_iff y z

example (x y : UInt64) : (x.wrappingShiftRight y).toNat = x.toNat / 2 ^ (y.toNat % 64) := x.toNat_wrappingShiftRight y
example (x y z : UInt64) : x.checkedShiftRight y = some z ↔ y.toNat < 64 ∧ x.toNat / 2 ^ y.toNat = z.toNat := x.checkedShiftRight_iff y z
example (x y : Int64) : (x.wrappingShiftRight y).toInt = x.toInt / 2 ^ (y.toInt % 64).toNat := x.toInt_wrappingShiftRight y
example (x y z : USize) : x.checkedShiftLeft y = some z ↔ y.toNat < System.Platform.numBits ∧ x.toNat * 2 ^ y.toNat % USize.size = z.toNat := x.checkedShiftLeft_iff y z

/-! A wrapping one turns back into the plain one, and what Lean knows about that one does the rest. -/

example (x y : UInt64) : x.wrappingAdd y = y.wrappingAdd x := by grind
example (x y : UInt64) (fits : x.toNat + y.toNat < 2 ^ 64) : (x.wrappingAdd y).toNat = x.toNat + y.toNat := by grind
example (x : UInt64) : x.wrappingShiftRight 70 = x >>> 6 := by grind
example (x y : UInt64) : x ≤ x.saturatingAdd y := by have := x.toNat_lt_size; rw [UInt64.le_iff_toNat_le, UInt64.toNat_saturatingAdd]; omega
example (x y z : UInt64) (h : x.checkedAdd y = some z) : z.toNat = x.toNat + y.toNat := ((x.checkedAdd_iff y z).mp h).symm

/-! ## Functions to compile -/

set_option linter.panic false in
def plain (x y : UInt64) : UInt64 := x + y
def adds (x y : UInt64) : UInt64 := x.wrappingAdd y

/-- Each of these starts again at the other end. -/
def wraps (x y z : UInt64) : UInt64 := (x.wrappingAdd y).wrappingMul (x.wrappingSub z.wrappingNeg)
def wrapsByte (x y : UInt8) : UInt8 := (x.wrappingAdd y).wrappingMul (x.wrappingSub y)

def addStops (x y : UInt64) : UInt64 := x.saturatingAdd y
def subStops (x y : UInt64) : UInt64 := x.saturatingSub y
def mulStops (x y : UInt64) : UInt64 := x.saturatingMul y
def addStopsByte (x y : UInt8) : UInt8 := x.saturatingAdd y
def mulStopsByte (x y : UInt8) : UInt8 := x.saturatingMul y

/-- **Math:** addOr(x, y, other) = x + y if x + y < 2⁶⁴, otherwise other

**English:** add, and if the answer doesn't fit, take the other one. -/
def addOr (x y other : UInt64) : UInt64 := (x.checkedAdd y).getD other
def subOr (x y other : UInt64) : UInt64 := (x.checkedSub y).getD other
def mulOr (x y other : UInt64) : UInt64 := (x.checkedMul y).getD other
def mulOrByte (x y other : UInt8) : UInt8 := (x.checkedMul y).getD other
/-- What comes out, and what's left over. -/
def divideOr (x y other : UInt64) : UInt64 × UInt64 := ((x.checkedDiv y).getD other, (x.checkedMod y).getD other)

set_option linter.panic false in
def plainMoves (x y : UInt64) : UInt64 := x <<< y ^^^ x >>> y
def movesAgain (x y : UInt64) : UInt64 := x.wrappingShiftLeft y ^^^ x.wrappingShiftRight y
def movesAgainByte (x y : UInt8) : UInt8 := x.wrappingShiftLeft y ^^^ x.wrappingShiftRight y
/-- **Math:** upOr(x, y, other) = x · 2^y mod 2⁶⁴ if y < 64, otherwise other -/
def upOr (x y other : UInt64) : UInt64 := (x.checkedShiftLeft y).getD other
def downOr (x y other : UInt64) : UInt64 := (x.checkedShiftRight y).getD other
def downOrByte (x y other : UInt8) : UInt8 := (x.checkedShiftRight y).getD other

/-- **Math:** a - b if b ≤ a, otherwise other -/
def takeAway (a b other : Nat) : Nat := (a.checkedSub b).getD other
def atLeastZero (a b : Nat) : Nat := a.saturatingSub b
/-- With a large number that's written out. Lean could count down from there one by one, and nobody should have to wait for that. -/
def wellBelow (a : Nat) : Nat := if 1085 ≤ a then a - 1085 else a
def lastByte (n : Nat) : UInt8 := .ofNatWrapping n
def byteOr (n : Nat) (other : UInt8) : UInt8 := (UInt8.ofNat? n).getD other

end Tests.Named
