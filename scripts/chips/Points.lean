import LeanLean.Machine.Point
import Tests.Claims

/-! Numbers with a decimal point for the cases that compare our descriptions with real chips, and descriptions of calculating that are wrong on purpose.

What we expect has to come from `Float.Model`. `Float.add` itself runs the chip's own instruction, so with that, the chip would be compared with itself. -/

namespace Points
open LeanLean Point Tests
open Float (Model)
open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- Where something special happens: 0, the smallest and the largest numbers of each kind, some around 1 and around the largest whole numbers, and each kind of NaN. -/
def special : List Word := [0, 1, 2, 3, 0xfffffffffffff, 0x10000000000000, 0x10000000000001, 0x1fffffffffffff, 0x20000000000000, 0x3ff0000000000000, 0x3ff0000000000001, 0x3fefffffffffffff,
  0x3fe0000000000000, 0x3ff8000000000000, 0x4000000000000000, 0x4008000000000000, 0x3cb0000000000000, 0x3ca0000000000000, 0x3ca0000000000001, 0x43dfffffffffffff, 0x43e0000000000000, 0x43e0000000000001, 0x43f0000000000000,
  0x4340000000000000, 0x4330000000000001, 0x7fefffffffffffff, 0x7fe0000000000000, 0x7ff0000000000000, 0x7ff8000000000000, 0x7ff8000000000123, 0x7ff0000000000001, 0x7ff4000000000000, 0x5fe0000000000000,
  0x1ff0000000000000, 0x1e60000000000000]

def high : Word := 0x8000000000000000
private def anyBits : IO Word := return BitVec.ofNat 64 (← below (2 ^ 64))
/-- With this exponent. The other bits stay. -/
def withExponent (v : Word) (e : Nat) : Word := (v &&& 0x800fffffffffffff) ||| (BitVec.ofNat 64 (e % 2047) <<< 52)
def exponent (v : Word) : Nat := ((v >>> 52) &&& 0x7ff).toNat

private def one : IO Word := do return special[← below special.length]! ||| (if ← oneIn 2 then high else 0)

/-- Two numbers that are worth a try. -/
def pair : IO (Word × Word) := do
  match ← below 8 with
  | 0 | 1 => return (← one, ← one)
  -- The same number twice, or with the other sign, or one next to it.
  | 6 =>
    let a ← (do if ← oneIn 2 then one else anyBits)
    return (a, [a, a ^^^ high, a + 1, a - 1][← below 4]!)
  | 2 => return (← anyBits, ← anyBits)
  -- Close enough that both of them matter for a sum.
  | 3 =>
    let a := withExponent (← anyBits) (60 + (← below 1900))
    return (a, withExponent (← anyBits) (exponent a + (← below 109) - 54))
  -- Only a few bits are on. So the answer is often exact, or exactly in the middle.
  | 4 =>
    let few : IO Word := return withExponent (((1 : Word) <<< (← below 52)) ||| BitVec.ofNat 64 (← below 2) ||| (if ← oneIn 2 then high else 0)) (963 + (← below 120))
    return (← few, ← few)
  -- 0, infinity and a NaN with each other. By themselves, such pairs hardly ever come up.
  | 5 =>
    let odd : IO Word := return [0, high, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000][← below 5]!
    return (← odd, ← odd)
  -- Very small answers.
  | _ => return (withExponent (← anyBits) (1 + (← below 1000)), withExponent (← anyBits) (1 + (← below 1100)))

/-- Whole numbers that are worth a try. Those above 2⁵³ often have to be rounded. -/
def whole : IO Word := do
  match ← below 3 with
  | 0 => number
  | 1 => return (← anyBits) >>> (← below 64)
  | _ => return - ((← anyBits) >>> (← below 64))

/-! ## Wrong ideas about how to calculate -/

/-- What Lean's own definition does before it rounds: a number with more bits than fit. -/
private def exact (spec : Format) (op : Calc) (a b : Model) : UnpackedFloat :=
  match op with
  | .add => a.unpack.add spec b.unpack
  | .sub => a.unpack.sub spec b.unpack
  | .mul => a.unpack.mul spec b.unpack
  | .div => a.unpack.div spec b.unpack
  | .sqrt => b.unpack.sqrt spec

/-- Numbers with 64 bits in front, like the ones that old chips calculate with. -/
private abbrev old : Format := ⟨63, by decide, 15, by decide⟩
/-- And with many more. -/
private abbrev wide : Format := ⟨300, by decide, 15, by decide⟩

/-- First round it to 64 bits, and then once more. -/
def twice (op : Calc) (a b : Model) : Model :=
  .pack <| match exact old op a b with
    | .finite s m e _ => round .binary64 s m e
    | f => f

/-- Cut off what doesn't fit, in the place of rounding. -/
def cut (op : Calc) (a b : Model) : Model :=
  .pack <| match exact wide op a b with
    | .finite s m e _ =>
      let (m', e') := shiftToTargetExponent .binary64 m e .exact
      if h : 0 < m'.mantissa then .finite s m'.mantissa e' h else .zero s
    | f => f

/-- In the middle, go away from 0. -/
def away (op : Calc) (a b : Model) : Model :=
  .pack <| match exact wide op a b with
    | .finite s m e _ =>
      let (m', e') := shiftToTargetExponent .binary64 m e .exact
      if m'.roundBit && !m'.stickyBit then round .binary64 s (m'.mantissa + 1) e' else round .binary64 s m e
    | f => f

/-- A number that's closer to 0 than the ordinary ones becomes 0. -/
def flat (v : Word) : Word := if exponent v = 0 then v &&& high else v

end Points
