import LeanLean.Runtime.Alloc.PointWhole

/-! # Layer 5: sine and cosine, in Lean

Lean's own `x.sin` is C, and Lean says nothing about what comes out of it. So here are the two in Lean, with whole numbers of any size: a number t stands for t / 2¹⁹².

1. **How many quarters of a turn is x?** That's x · 2/π. For a large x, only the digits of 2/π far behind the point matter, because 4 quarters are a whole turn. So there are 21 words of them here, and this takes the 6 that count.
2. **What's left over** is at most half a quarter, if it's counted from the nearest one: an angle a of up to π/4.
3. **The sine of that** is a - a³/6 + a⁵/120 - …, and the cosine is 1 - a²/2 + a⁴/24 - …. From the last part to the first, each step is 1 - a² / (n · (n + 1)) · (what came before).
4. **Only the end gets rounded**, by the same function that turns a whole number into a `Float`.

The right answer hardly ever fits in 64 bits. This gives the `Float` that's nearest to it, for every x that anybody has tried. Nobody has proved that: Lean has no real numbers, and so it can't even say what a sine is. C
libraries promise less, and they don't all agree. The one on most Linux computers gives the `Float` next to the nearest one for about 1 number in 1,000. So `x.sin` in an ordinary Lean program can end in another last bit than here.

Each function is small, so that each gets machine code of its own. -/

namespace LeanLean.Point

/-- **Math:** 2/π = Σᵢ twoOverPi(i) / 2⁶⁴⁽ⁱ⁺¹⁾, for as many digits as anybody can need here -/
@[noinline] def twoOverPi (i : UInt64) : UInt64 := match i with
  | 0 => 0xa2f9836e4e441529 | 1 => 0xfc2757d1f534ddc0 | 2 => 0xdb6295993c439041 | 3 => 0xfe5163abdebbc561
  | 4 => 0xb7246e3a424dd2e0 | 5 => 0x06492eea09d1921c | 6 => 0xfe1deb1cb129a73e | 7 => 0xe88235f52ebb4484
  | 8 => 0xe99c7026b45f7e41 | 9 => 0x3991d639835339f4 | 10 => 0x9c845f8bbdf9283b | 11 => 0x1ff897ffde05980f
  | 12 => 0xef2f118b5a0a6d1f | 13 => 0x6d367ecf27cb09b7 | 14 => 0x4f463f669e5fea2d | 15 => 0x7527bac7ebe5f17b
  | 16 => 0x3d0739f78a5292ea | 17 => 0x6bfb5fb11f8d5d08 | 18 => 0x56033046fc7b6bab | 19 => 0xf0cfbc209af4361d
  | 20 => 0xa9e391615ee61b08 | _ => 0

-- It's never more than 15 + 6.
set_option linter.panic false in
/-- `n` words of 2/π from word `i` on, one behind the other, and `so` in front of them. -/
def digitsFrom (i : UInt64) : (n so : Nat) → Nat
  | 0, so => so
  | n + 1, so => digitsFrom (i + 1) n (so <<< 64 + (twoOverPi i).toNat)

/-- **Math:** ⌊a · b / 2¹⁹²⌋, so that's a · b for numbers with 192 digits after the point -/
@[noinline] def times (a b : Nat) : Nat := (a * b) >>> 192
/-- **Math:** part · π/2, so that's the angle for a part of a quarter turn -/
@[noinline] def angle (part : Nat) : Nat := times part 0x1921fb54442d18469898cc51701b839a252049c1114cf98e8
-- What gets taken away here is always less than 1.
set_option linter.panic false in
/-- **Math:** 1 - t, where 1 is 2¹⁹² -/
@[noinline] def fromOne (t : Nat) : Nat := 2 ^ 192 - t
-- `n` is never 0, and far from 2⁶⁴.
set_option linter.panic false in
/-- **Math:** t / (n · (n + 1)) -/
@[noinline] def shared (t : Nat) (n : UInt64) : Nat := t / (n * (n + 1)).toNat

-- The `k` steps never go below 0.
set_option linter.panic false in
/-- **Math:** 1 - a² / (m · (m + 1)) · (1 - a² / ((m + 2) · (m + 3)) · (…)), with k of those, and n for the last m, the largest one

`square` is a², and `so` is what came out of the steps behind this one. If the first m is 2, that's the sine of a, divided by a. If it's 1, it's the cosine. -/
def series (square : Nat) (n : UInt64) : (k : Nat) → (so : Nat) → Nat
  | 0, so => so
  | k + 1, so => series square (n - 2) k (fromOne (shared (times square so) n))

/-- The sine of an angle, for a part of a quarter turn up to ½. If `how` has its lowest bit, it's the cosine. -/
@[noinline] def ofAngle (a : Nat) (how : UInt64) : Nat :=
  let square := times a a
  if how &&& 1 = 0 then times a (series square 44 22 (fromOne (shared square 46))) else series square 43 22 (fromOne (shared square 45))

/-- The bits of a number from 0 to 1. If `how` has its second bit, there's a minus in front of it. -/
@[noinline] def withSign (size : Nat) (how : UInt64) : UInt64 := fitted size true 192 ||| (how &&& 2) <<< 62

/-- The bits of the sine or the cosine for a part of a quarter turn. -/
@[noinline] def atPart (part : Nat) (how : UInt64) : UInt64 := withSign (ofAngle (angle part) how) how
/-- How far is it to the closer end of the quarter turn? That's the other end if `far` isn't 0. -/
@[noinline] def closer (part : Nat) (far : UInt64) : Nat := if far = 0 then part else fromOne part
-- Only the two lowest bits matter, so it may start again at 0.
set_option linter.panic false in
/-- At an odd number of quarters, a sine is a cosine, and so it is if somebody counts from the other end. In the second half of a turn, it's on the other side of 0. -/
@[noinline] def howAt (quarters minus far : UInt64) : UInt64 := (quarters + far) &&& 1 ||| (quarters ^^^ minus) &&& 2
/-- The same as `atTurn`, once it's clear which end is closer. -/
@[noinline] def fromEnd (quarters : UInt64) (part : Nat) (minus far : UInt64) : UInt64 := atPart (closer part far) (howAt quarters minus far)

/-- The bits of the sine at so many quarters of a turn and a part of one more. If `minus` is 2 and not 0, it's the sine of an angle below 0. -/
@[noinline] def atTurn (quarters : UInt64) (part : Nat) (minus : UInt64) : UInt64 := fromEnd quarters part minus (cutAt part 191)

/-- **Math:** ⌊t / 2ᵏ⌋ -/
@[noinline] def without (t k : Nat) : Nat := t >>> k
-- What gets taken away is a part of it.
set_option linter.panic false in
/-- **Math:** t - ⌊t / 2¹⁹²⌋ · 2¹⁹², so that's what's behind the point -/
@[noinline] def behindPoint (t : Nat) : Nat := t - zeros (without t 192) 192
/-- How many quarters of a turn is the number with the bits v? The answer has all the digits that matter, and some that only make whole turns. -/
@[noinline] def turnsOf (v skip : UInt64) : Nat := (v &&& 0xfffffffffffff ||| 0x10000000000000).toNat * digitsFrom skip 6 0
-- `k` is always more than 192, and the quarters may start again at 0.
set_option linter.panic false in
/-- The same as `atTurn`, for quarters with `k` digits behind the point. -/
@[noinline] def atTurns (turns : Nat) (k ahead minus : UInt64) : UInt64 :=
  atTurn (cutAt turns k.toNat + ahead) (behindPoint (without turns (k - 192).toNat)) minus
-- The comparisons in front say that none of these can go below 0.
set_option linter.panic false in
/-- The bits of the sine of x, out of the bits of x. A quarter of a turn `ahead` of that, it's the cosine. -/
@[noinline] def wave (v ahead : UInt64) : UInt64 :=
  let e := v >>> 52 &&& 0x7ff
  if e = 0x7ff then 0x7ff8000000000000
  -- Below 2⁻²⁷, the nearest `Float` is x for the sine, and 1 for the cosine.
  else if e < 996 then if ahead = 0 then v else 0x3ff0000000000000
  else
    -- So many words of 2/π only make whole turns out of x.
    let skip := if e < 1077 then 0 else (e - 1077) / 64
    atTurns (turnsOf v skip) (1459 + 64 * skip - e) ahead (if ahead = 0 then v >>> 62 &&& 2 else 0)

/-- The sine of x. This is `Float.sin`, written in Lean. -/
def sin (x : Float) : Float := .ofBits (wave x.toBits 0)
/-- The cosine of x. This is `Float.cos`, written in Lean. -/
def cos (x : Float) : Float := .ofBits (wave x.toBits 1)

end LeanLean.Point
