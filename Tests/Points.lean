/-! Functions on numbers with a decimal point. `Tests/X86/Points.lean` compiles them. -/

namespace Tests.Points

/-- One step with each of the instructions. -/
def sum (x y : Float) : Float := x + y
def minus (x y : Float) : Float := x - y
def times (x y : Float) : Float := x * y
def over (x y : Float) : Float := x / y
def root (x : Float) : Float := x.sqrt
def isBelow (x y : Float) : Bool := x < y
def isAtMost (x y : Float) : Bool := x ≤ y
def isSame (x y : Float) : Bool := x == y
def isOther (x y : Float) : Bool := x != y
/-- `=` is about the bits: 0 and -0 aren't equal, and what's not a number is equal to itself. -/
def isEqual (x y : Float) : Bool := x = y

/-- These only look at the bits. -/
def opposite (x : Float) : Float := -x
def size (x : Float) : Float := x.abs
def isNone (x : Float) : Bool := x.isNaN
def isPlain (x : Float) : Bool := x.isFinite
def isEndless (x : Float) : Bool := x.isInf
def bitsOf (x : Float) : UInt64 := x.toBits
def withBits (v : UInt64) : Float := .ofBits v

/-- Numbers that are written out. -/
def toFahrenheit (c : Float) : Float := c * 1.8 + 32
def tenth : Float := 0.1
def shares (x : Float) : Float := x * tenth - 1e-300 + -2.5e10
/-- What's written out can also be a few steps. Here the answers are 0.333… and what isn't a number. -/
def thirds (x : Float) : Float := x * (1 / 3)
def noneOr (x : Float) : Float := if x.isNaN then 0 / 0 else -x
def endless (x : Float) : Bool := x == .inf || x == -.inf

/-- From a whole number to one with a decimal point, and back. What's below 0 or not a number gives 0, and what's too large gives the largest one. -/
def ofWhole (n : UInt64) : Float := n.toFloat
def ofThirtyTwo (n : UInt32) : Float := n.toFloat
def ofSixteen (n : UInt16) : Float := n.toFloat
def ofByte (n : UInt8) : Float := n.toFloat
def ofNat (n : Nat) : Float := n.toFloat
def whole (x : Float) : UInt64 := x.toUInt64
def thirtyTwo (x : Float) : UInt32 := x.toUInt32
def sixteen (x : Float) : UInt16 := x.toUInt16
def byte (x : Float) : UInt8 := x.toUInt8

/-- The smaller and the larger one. If one of them isn't a number, the first two give that, and the other two give the other one. -/
def smaller (x y : Float) : Float := x.minimum y
def larger (x y : Float) : Float := x.maximum y
def smallerNumber (x y : Float) : Float := x.minimumNumber y
def largerNumber (x y : Float) : Float := x.maximumNumber y

/-- `part` of `all` in percent, rounded to a whole number. -/
def percent (part all : UInt64) : UInt8 := (part.toFloat / all.toFloat * 100 + 0.5).toUInt8
/-- The mean of the numbers from 0 to n - 1, added up one by one. -/
def mean (n : Nat) : Float := Id.run do
  let mut all := 0
  for i in [0:n] do all := all + i.toFloat
  return all / n.toFloat
/-- The whole number below √n, for a number that isn't too large. -/
def wholeRoot (n : UInt32) : UInt32 := n.toFloat.sqrt.toUInt32
/-- How bright is a color? Red, green and blue count differently. -/
def bright (red green blue : UInt8) : UInt8 := (0.299 * red.toFloat + 0.587 * green.toFloat + 0.114 * blue.toFloat).toUInt8

/-- These are C in Lean too, and there's C for them here. -/
def down (x : Float) : Float := x.floor
def up (x : Float) : Float := x.ceil
def nearest (x : Float) : Float := x.round
def sine (x : Float) : Float := x.sin
def cosine (x : Float) : Float := x.cos
/-- How many doublings is it from 1 to x? With e and with 10 in place of 2, it's the two after that. -/
def inTwos (x : Float) : Float := x.log2
def inEs (x : Float) : Float := x.log
def inTens (x : Float) : Float := x.log10
def doubled (x : Float) : Float := x.exp2
/-- What becomes of 1 after the time x, if it always grows as fast as it's large. -/
def grown (x : Float) : Float := x.exp
/-- The largest multiple of `step` that isn't above x. -/
def downTo (step x : Float) : Float := (x / step).floor * step
/-- The sine of x, for whoever brings C of their own. That it's `opaque` means that Lean knows nothing about it, and it's like that for its own `Float.sin` too. The C is in `Tests/X86/PointsCalls.lean`. -/
opaque wave (x : Float) : Float
/-- On a clock, how far is the end of the hand above the lowest point, if the whole clock is 1 high? A full turn is 60. -/
def above (minutes : Float) : Float := 0.5 - 0.5 * wave (minutes * 0.10471975511965977)
/-- This one only calls C, and doesn't calculate itself. -/
def waveTwice (x : Float) : Float := wave (wave x)

/-- How far is it from (0, 0) to (x, y)? -/
@[noinline] def far (x y : Float) : Float := (x * x + y * y).sqrt
/-- It calls another one twice. -/
def twice (x : Float) : Float := far x x + far x x
/-- a·x² + b·x + c -/
def curve (a b c x : Float) : Float := (a * x + b) * x + c
/-- The larger x with a·x² + b·x + c = 0. If there's none, the answer isn't a number. -/
def largerRoot (a b c : Float) : Float :=
  let d := b * b - 4 * a * c
  if d < 0 then .nan else (-b + d.sqrt) / (2 * a)
/-- The number between `low` and `high` that's closest to x. -/
def between (low high x : Float) : Float := if x < low then low else if high < x then high else x

/-- Start with a guess and make it better n times: that's how to get √a with only + and /. -/
def better (a guess : Float) : Nat → Float
  | 0 => guess
  | n + 1 => better a ((guess + a / guess) / 2) n
/-- Add a tenth n times. That's not the same as n / 10. -/
def tenths (n : Nat) : Float := Id.run do
  let mut x := 0
  for _ in [0:n] do x := x + 0.1
  return x
/-- The two parts of (x + i·y)² + cx + i·cy. -/
@[noinline] def nextX (cx x y : Float) : Float := x * x - y * y + cx
@[noinline] def nextY (cy x y : Float) : Float := 2 * x * y + cy
/-- How many steps does z := z² + c take until it's far away? Not more than `left` of them. That's the picture of the Mandelbrot set. -/
def steps (cx cy x y : Float) : Nat → Nat
  | 0 => 0
  | left + 1 => if 2 < far x y then 0 else steps cx cy (nextX cx x y) (nextY cy x y) left + 1

/-- Two of them in one structure, that comes and goes in registers. -/
structure Place where
  x : Float
  y : Float
/-- One of them with something that's proved about it. -/
structure Known where
  x : Float
  known : x.isNaN = false
def next (k : Known) : Float := k.x + 1

end Tests.Points

/-! Functions that make values, or look at them. They can have such numbers in them. -/

namespace Tests.Making
open Points (Place)

def ifNumber (v : UInt64) : List UInt64 := if (Float.ofBits v).isNaN then [] else [v]
/-- Every number times `k`. -/
def scaled (k : Float) (xs : List Float) : List Float := xs.map (· * k)
/-- The mean of a list. For one with nothing in it, that's 0 / 0, which isn't a number. -/
def meanOf (xs : List Float) : Float := xs.foldl (· + ·) 0 / xs.length.toFloat
def tooLarge (most : Float) (xs : List Float) : List Float := xs.filter (most < ·)
/-- Whole numbers become ones with a decimal point, and the other way around. -/
def spread (v : UInt64) (x : Float) : List Float × List UInt64 := ([v.toFloat, -x, x.abs, x.minimum 0.5], [x.toUInt64, x.toUInt8.toUInt64])
def Place.moved (p : Place) (dx dy : Float) : Place := { x := p.x + dx, y := p.y + dy }
/-- It goes by the chip's setting and by a `USize` having 64 bits. -/
def weighed (n k : USize) (x : Float) : List Float := [(n * k).toUInt64.toFloat * x]

/-- Whole numbers of any size, and whatever's closest to them. From 2¹⁰²⁴ on, that's ∞. -/
def asFloats (ns : List Nat) : List Float := ns.map Nat.toFloat
def belowToo (is : List Int) : List Float := is.map Int.toFloat
def average (ns : List Nat) : Float := (ns.foldl (· + ·) 0).toFloat / ns.length.toFloat
/-- **Math:** m · 10ᵉ, or m / 10ᵉ if it's `below`

**English:** what Lean does with a number like `1.5e300` in a file: that's 15 and 299. -/
def readAs (m : Nat) (below : Bool) (e : Nat) : Float := .ofScientific m below e
def wordLengths (ss : List String) : List Float := ss.map fun s => s.length.toFloat
/-- **Math:** n mod 2⁶⁴ for each n. The ones from 2⁶³ on are in memory, also if they'd fit in a register. -/
def lowWords (ns : List Nat) : List UInt64 := ns.map Nat.toUInt64
/-- How many digits a number has, if there's only 0 and 1. -/
def sizeInBits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- These write numbers out. What the letters are, C says. -/
def inWords (x : Float) : String := s!"It's {x} degrees"
def Place.said (p : Place) : String := s!"({p.x}, {p.y})"
def eachDown (xs : List Float) : List Float := xs.map Float.floor

end Tests.Making
