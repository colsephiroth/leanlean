import LeanLean.Machine.Hardware

/-! # Layer 3: numbers with a decimal point, as 64 bits

Lean says exactly what `+`, `-`, `*`, `/`, `sqrt` and comparing do with a `Float`: in `Float.Model`, with whole numbers, down to the last bit. The descriptions of the chips use that, so nobody has to
describe rounding a second time. Only one thing is different on a chip. Many patterns of bits stand for "not a number", or NaN. That's what comes out of 0 / 0, for example. Lean has just one of them,
and a chip has rules for which one comes out. -/

namespace LeanLean.Point
open Float (Model)

/-- **Math:** NaN(v) ⇔ v mod 2⁶³ > 0x7ff0000000000000

**English:** do these bits stand for no number at all? The highest one is the sign, and it doesn't matter for this. -/
def NaN (v : Word) : Prop := 0x7ff0000000000000#64 < v &&& 0x7fffffffffffffff#64
instance (v : Word) : Decidable (NaN v) := by unfold NaN; infer_instance

/-- **Math:** quiet(v) is v with bit 51 on

**English:** there are two kinds of NaN, and that bit tells them apart. Without it, the NaN wants to be noticed. After any calculation it's on. -/
def quiet (v : Word) : Word := v ||| 0x0008000000000000#64

/-- The number that these bits stand for in Lean. -/
def model (v : Word) : Model := .ofBits ⟨v⟩
/-- And back. -/
def bits (f : Model) : Word := f.toBits.toBitVec

/-- What can be worked out from two numbers. For the square root, only the second one counts. -/
inductive Calc where
  | add | sub | mul | div | sqrt
  deriving DecidableEq, Repr

/-- **Math:** a + b, a - b, a · b, a / b and √b, each one rounded to the nearest `Float`, and to the one that ends in 0 if two are equally near

**English:** what Lean says. That goes for very small and very large numbers too, and for both zeros. -/
def Calc.lean (a b : Model) : Calc → Model
  | add => a + b
  | sub => a - b
  | mul => a * b
  | div => a / b
  | sqrt => b.sqrt

/-- What can be asked about two numbers. -/
inductive Ask where
  | same | below | atMost
  deriving DecidableEq, Repr

/-- **Math:** a = b, a < b and a ≤ b, all wrong if one of them is a NaN, and with 0 = -0

**English:** what Lean says. -/
def Ask.lean (a b : Model) : Ask → Bool
  | same => a == b
  | below => decide (a < b)
  | atMost => decide (a ≤ b)

end LeanLean.Point
