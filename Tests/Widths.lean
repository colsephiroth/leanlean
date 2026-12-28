/-! Functions on numbers whose width is an argument, like `BitVec w`, and on numbers below a limit that's an argument, like `Fin n`. In memory each of them is a plain number of any size.
`Tests/X86/Widths.lean` and `Tests/Arm/Widths.lean` compile them. -/

namespace Tests.Making

/-- What doesn't fit in `w` bits is gone. -/
def wideSum (w : Nat) (x y : BitVec w) : BitVec w := x + y
/-- Below 0 it goes on from the top. -/
def wideMinus (w : Nat) (x y : BitVec w) : BitVec w := x - y
def wideTimes (w : Nat) (x y : BitVec w) : BitVec w := x * y
def wideUp (w : Nat) (x : BitVec w) (k : Nat) : BitVec w := x <<< k
/-- All bits the other way around. -/
def wideNot (w : Nat) (x : BitVec w) : BitVec w := ~~~x
/-- The width of the answer is a sum. -/
def sideBySide (v w : Nat) (x : BitVec v) (y : BitVec w) : BitVec (v + w) := x ++ y
/-- Bits `lo` to `hi`. -/
def cutOut (w : Nat) (x : BitVec w) (hi lo : Nat) : BitVec (hi - lo + 1) := x.extractLsb hi lo
/-- The bits on the left come back in on the right. -/
def turnedBits (w : Nat) (x : BitVec w) (k : Nat) : BitVec w := x.rotateLeftAux k
/-- How many bits are 1? This one goes through them one by one. -/
def ones (w : Nat) (x : BitVec w) : BitVec w := x.cpop
/-- Of a number that can be below 0, this is the bit that says so. -/
def topBit (w : Nat) (x : BitVec w) : Bool := x.msb
def sameBits (w : Nat) (x y : BitVec w) : Bool := x == y
def lessBits (w : Nat) (x y : BitVec w) : Bool := x < y

/-- On a clock with `n` hours. -/
def clockTimes (n : Nat) (a b : Fin n) : Fin n := a * b
def clockBack (n : Nat) (a b : Fin n) : Fin n := a - b
/-- Any number of hours, on that clock. -/
def onClock (n k : Nat) : Fin (n + 1) := Fin.ofNat (n + 1) k

end Tests.Making
