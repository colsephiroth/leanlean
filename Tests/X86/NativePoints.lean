import Tests.X86.PointsCalls
import LeanLean.Programs.X86.Native

/-! Functions on numbers with a decimal point, on the chip of the computer that this runs on. `lake exe native` tries them.

They're compared with two things. For one step, that's what Lean says about it: `Float.Model` works out every bit with whole numbers, so no chip is asked. For the longer functions it's what Lean's own compiler makes of
them, through C. -/

namespace Tests.Points

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-! ## What should come out

These are made before `use_compiled`, so they still run what Lean's own compiler made. -/

def exact (f : Float.Model → Float.Model → Float.Model) (x y : Float) : Float := .ofModel (f x.toModel y.toModel)
@[noinline] def farBefore := far
@[noinline] def curveBefore := curve
@[noinline] def largerRootBefore := largerRoot
@[noinline] def betweenBefore := between
@[noinline] def stepsBefore := steps
@[noinline] def fahrenheitBefore := toFahrenheit
@[noinline] def sharesBefore := shares
@[noinline] def percentBefore := percent
@[noinline] def brightBefore := bright
@[noinline] def downBefore := down
@[noinline] def upBefore := up
@[noinline] def nearestBefore := nearest
@[noinline] def sineBefore := sine
@[noinline] def cosineBefore := cosine
@[noinline] def inTwosBefore := inTwos
@[noinline] def inEsBefore := inEs
@[noinline] def inTensBefore := inTens
@[noinline] def doubledBefore := doubled
@[noinline] def grownBefore := grown

use_compiled sum
use_compiled minus
use_compiled times
use_compiled over
use_compiled root
use_compiled isBelow
use_compiled isAtMost
use_compiled isSame
use_compiled isOther
use_compiled opposite
use_compiled size
use_compiled isNone
use_compiled isPlain
use_compiled isEndless
use_compiled bitsOf
use_compiled withBits
use_compiled toFahrenheit
use_compiled shares
use_compiled far
use_compiled curve
use_compiled largerRoot
use_compiled between
use_compiled next
use_compiled ofWhole
use_compiled ofByte
use_compiled whole
use_compiled byte
use_compiled smaller
use_compiled larger
use_compiled smallerNumber
use_compiled largerNumber
use_compiled percent
use_compiled bright
use_compiled down trusting Float.floor
use_compiled up trusting Float.ceil
use_compiled nearest trusting Float.round
use_compiled sine trusting Float.sin
use_compiled cosine trusting Float.cos
use_compiled inTwos trusting Float.log2
use_compiled inEs trusting Float.log
use_compiled inTens trusting Float.log10
use_compiled doubled trusting Float.exp2
use_compiled grown trusting Float.exp
use_compiled letterIn trusting LeanLean.Point.letterOf

/-! ## Trying them -/

/-- The bits of numbers where something special happens: zeros, the smallest and the largest numbers, ∞, and patterns that aren't a number. -/
def special : Array UInt64 := #[0, 1, 2, 0x000fffffffffffff, 0x0010000000000000, 0x3ca0000000000000, 0x3cb0000000000000, 0x3fe0000000000000, 0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001,
  0x4000000000000000, 0x4330000000000000, 0x433fffffffffffff, 0x7fe0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000, 0x7fffffffffffffff]

def randomBits : IO UInt64 := do
  let word : UInt64 ← (List.range 4).foldlM (fun (n : UInt64) _ => return n <<< 16 ||| (← IO.rand 0 0xffff).toUInt64) 0
  -- Half of them are close to 1, so that a sum has something to round. The rest can be anything.
  let near : UInt64 := 0x3fe + word / 4 % 4
  let close : UInt64 := (word &&& (0x800fffffffffffff : UInt64)) ||| (near <<< (52 : UInt64))
  return if word % 2 = 0 then close else word

/-- One of the special ones, one near those, or any other, with either sign. -/
def someBits : IO UInt64 := do
  let i ← IO.rand 0 (2 * special.size)
  let v ← match special[i]? with
    | some v => pure v
    | none => randomBits
  return if (← IO.rand 0 1) = 0 then v else v ^^^ 0x8000000000000000

/-- The same down to the last bit. For numbers that aren't one, Lean has only one pattern. -/
def alike (x y : Float) : Bool := x.toBits == y.toBits

/-- The same, or at most `by` numbers away from it. Lean asks the C library of the computer for a sine or a logarithm, and that one is sometimes off by one in the last bit. For `log10`, it's two on most Linux computers.
Ours has to be right down to the last bit, and `scripts/chips/functions.py` checks that. -/
def close (x y : Float) (by_ : UInt64 := 1) : Bool := alike x y || x.toBits - y.toBits ≤ by_ || y.toBits - x.toBits ≤ by_

/-- A number written out, with our code for each letter. Lean's own C for that isn't asked. -/
def inLetters (x : Float) : String := Id.run do
  let mut s := ""
  for k in [0:400] do
    let c := letterIn x k.toUInt64
    if c = 0xffffffff then break
    s := s.push (.ofNat c.toNat)
  return s

def tryAll (check : String → Bool → IO Unit) : IO Unit := do
  for _ in [0:20000] do
    let (v, w) := (← someBits, ← someBits)
    let (x, y) := (Float.ofBits v, Float.ofBits w)
    check "withBits" (alike (withBits v) (.ofModel (.ofBits v)))
    check "sum" (alike (sum x y) (exact (· + ·) x y))
    check "minus" (alike (minus x y) (exact (· - ·) x y))
    check "times" (alike (times x y) (exact (· * ·) x y))
    check "over" (alike (over x y) (exact (· / ·) x y))
    check "root" (alike (root x) (exact (fun x _ => x.sqrt) x x))
    check "opposite" (alike (opposite x) (exact (fun x _ => -x) x x))
    check "size" (alike (size x) (exact (fun x _ => x.abs) x x))
    check "isBelow" (isBelow x y == x.toModel.lt y.toModel)
    check "isAtMost" (isAtMost x y == x.toModel.le y.toModel)
    check "isSame" (isSame x y == x.toModel.beq y.toModel)
    check "isOther" (isOther x y == !x.toModel.beq y.toModel)
    check "isNone" (isNone x == x.toModel.isNaN)
    check "isPlain" (isPlain x == x.toModel.isFinite)
    check "isEndless" (isEndless x == x.toModel.isInf)
    check "bitsOf" (bitsOf x == x.toBits)
    let (a, b) := (Float.ofBits (← someBits), Float.ofBits (← someBits))
    check "toFahrenheit" (alike (toFahrenheit x) (fahrenheitBefore x))
    check "shares" (alike (shares x) (sharesBefore x))
    check "far" (alike (far x y) (farBefore x y))
    check "curve" (alike (curve x y a b) (curveBefore x y a b))
    check "largerRoot" (alike (largerRoot x y a) (largerRootBefore x y a))
    check "between" (alike (between x y a) (betweenBefore x y a))
    -- A whole number of any length, and one near the edges of what a byte or eight can hold.
    let n := (← someBits) >>> (← IO.rand 0 63).toUInt64
    let z ← if (← IO.rand 0 1) = 0 then pure x else do
      let e : UInt64 := 0x3fe + (← IO.rand 0 67).toUInt64
      pure (Float.ofBits ((v &&& (0x800fffffffffffff : UInt64)) ||| (e <<< (52 : UInt64))))
    let (n₁, m₁, k₁) := (n.toUInt8, v.toUInt8, w.toUInt8)
    check "ofWhole" (alike (ofWhole n) (.ofModel (.ofUInt64 n)))
    check "ofByte" (alike (ofByte n₁) (.ofModel (.ofUInt8 n₁)))
    check "whole" (whole z == z.toModel.toUInt64)
    check "byte" (byte z == z.toModel.toUInt8)
    check "smaller" (alike (smaller x y) (exact .minimum x y))
    check "larger" (alike (larger x y) (exact .maximum x y))
    check "smallerNumber" (alike (smallerNumber x y) (exact .minimumNumber x y))
    check "largerNumber" (alike (largerNumber x y) (exact .maximumNumber x y))
    check "percent" (percent n w == percentBefore n w)
    check "bright" (bright n₁ m₁ k₁ == brightBefore n₁ m₁ k₁)
    -- And these are C in Lean too.
    check "down" (alike (down z) (downBefore z))
    check "up" (alike (up z) (upBefore z))
    check "nearest" (alike (nearest z) (nearestBefore z))
    check "sine" (close (sine x) (sineBefore x))
    check "cosine" (close (cosine x) (cosineBefore x))
    for y in [x, z] do check "inTwos" (close (inTwos y) (inTwosBefore y))
    for y in [x, z] do check "inEs" (close (inEs y) (inEsBefore y))
    for y in [x, z] do check "inTens" (close (inTens y) (inTensBefore y) 2)
    for y in [x, z] do check "doubled" (close (doubled y) (doubledBefore y))
    for y in [x, z] do check "grown" (close (grown y) (grownBefore y))
    check "letterIn" (inLetters z == z.toString)
    check "letterIn" (inLetters x == x.toString)
  IO.println "+ - * / √ < ≤ ==, whole numbers there and back, and longer functions on numbers with a decimal point, 33 in all: every bit is right, 20000 times"
  IO.println "floor, ceil, round and toString: the same as from Lean's own C, 20000 times. sin, cos, exp, exp2, log, log2 and log10: the same, or the next number to it. For log10, it can be one further"

end Tests.Points
