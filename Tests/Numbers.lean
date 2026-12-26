import LeanLean

/-! Functions that multiply, divide, and work with bits: normal Lean functions, with normal proofs. -/

namespace Tests
open LeanLean

/-! ## Multiply and divide -/

def triple (x : UInt64) : UInt64 := .wrappingMul 3 x
def area (width height : UInt64) : UInt64 := width.wrappingMul height

set_option linter.panic false in
/-- What comes out, and what's left over. Lean says that x / 0 is 0 and x % 0 is x, so the machine code has to say that too. -/
def divide (x y : UInt64) : UInt64 × UInt64 := (x / y, x % y)
example : divide 17 5 = (3, 2) ∧ divide 17 0 = (0, 17) := by decide +kernel

/-- **Math:** average(a, b) = ⌊(a + b) / 2⌋

**English:** with a `Nat` nothing wraps around, so it takes a promise that the sum fits. -/
def average (a b : Nat) (_small : a + b < 2 ^ 64) : Nat := (a + b) / 2

/-- **Math:** ⌈n / 16⌉ · 16

**English:** the next multiple of 16, or `n` itself if it is one. -/
def roundUp (n : Nat) (_small : n < 2 ^ 63) : Nat := (n + 15) / 16 * 16
theorem roundUp_right (n : Nat) (small : n < 2 ^ 63) : n ≤ roundUp n small ∧ roundUp n small < n + 16 ∧ roundUp n small % 16 = 0 := by
  unfold roundUp; omega

/-- The greatest number that divides both, the way that everybody does it today. The one in `Functions.lean` only takes away. -/
def euclid (a b : Nat) : Nat := if b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
theorem euclid_eq (a b : Nat) : euclid a b = Nat.gcd a b := by
  fun_induction euclid a b with
  | case1 => simp
  | case2 a b _ ih => rw [ih, Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-- How many digits does it take to write this down? -/
def digits (n : Nat) (count : UInt64 := 1) : UInt64 := if n < 10 then count else digits (n / 10) (count.wrappingAdd 1)

/-- **Math:** power(x, n, y) = xⁿ · y mod 2⁶⁴

**English:** a power, with few steps: twice as big an `n` takes one step more. -/
def power (x : UInt64) (n : Nat) (sofar : UInt64 := 1) : UInt64 :=
  if n = 0 then sofar else power (x.wrappingMul x) (n / 2) (if n % 2 = 1 then sofar.wrappingMul x else sofar)
theorem pow_twice (x : UInt64) (n : Nat) : (x * x) ^ n = x ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [UInt64.pow_succ, ih, Nat.mul_succ, UInt64.pow_succ, UInt64.pow_succ, UInt64.mul_assoc]
theorem power_eq (x : UInt64) (n : Nat) (y : UInt64) : power x n y = x ^ n * y := by
  fun_induction power x n y with
  | case1 => simp
  | case2 x n y h ih =>
    simp only [dite_eq_ite, UInt64.wrappingMul_eq] at ih ⊢
    rw [ih, pow_twice]
    split <;> rename_i odd
    · rw [show x ^ n = x ^ (2 * (n / 2) + 1) by congr 1; omega, UInt64.pow_succ]; ac_rfl
    · rw [show x ^ n = x ^ (2 * (n / 2)) by congr 1; omega]

/-! ## Bits -/

/-- For each bit: the one from `x` where `mask` has a 1, and the one from `y` where it has a 0. -/
def blend (mask x y : UInt64) : UInt64 := x &&& mask ||| y &&& ~~~mask
theorem blend_bit (mask x y : UInt64) (i : Nat) (h : i < 64) :
    (blend mask x y).toBitVec[i] = if mask.toBitVec[i] then x.toBitVec[i] else y.toBitVec[i] := by
  simp only [blend, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases mask.toBitVec[i] <;> simp

/-- The bits that fall out on the left come back in on the right. A `UInt64` only looks at the last six bits of how far it should go, and so does the chip. -/
def rotate (x n : UInt64) : UInt64 := x <<< n ||| x >>> (.wrappingSub 64 n)
example : rotate 0x8000000000000001 1 = 3 ∧ rotate 5 0 = 5 := by decide +kernel

/-- How many of the bits are 1? -/
def ones (x : UInt64) : UInt64 := Id.run do
  let mut count : UInt64 := 0
  for i in [0:64] do count := count.wrappingAdd (x >>> .ofNat i &&& 1)
  return count

/-- Two bytes as one number, the lower one first. -/
def twoBytes (b : @& Buf) (h : 1 < b.size) : UInt64 := b[0].toUInt64 ||| b[1].toUInt64 <<< 8

/-- **Math:** h₀ = 2166136261 and hᵢ₊₁ = (hᵢ ⊕ bᵢ) · 16777619 mod 2³²

**English:** a small hash that many programs use. It's called FNV-1a. -/
def fnv (b : @& Buf) : UInt64 := Id.run do
  let mut hash : UInt64 := 2166136261
  for h : i in [0:b.size] do hash := (hash ^^^ b[i].toUInt64).wrappingMul 16777619 &&& 0xffffffff
  return hash

/-! ## The other kinds of numbers -/

set_option linter.panic false in
/-- A single byte wraps around at 256, and all of this has to do that too. -/
def bytes (a b : UInt8) : UInt8 := (((a.wrappingMul b).wrappingAdd (a / b)) ^^^ ((~~~a <<< b) ||| (a.wrappingSub b >>> 3))).wrappingSub (a % b &&& b.wrappingNeg)

/-- The digit for the lowest four bits, the way that it's written in hex. -/
def hexDigit (x : UInt8) : UInt8 := let d := x &&& 15; if d < 10 then 48 + d else 87 + d

/-- A `Nat` can move as far as it likes. The chip can't, so the machine code has to ask first: after 64 places nothing is left. -/
def shiftRight (a n : Nat) : Nat := a >>> n

/-- The same for a `BitVec`, to both sides. -/
def shiftBoth (a : BitVec 64) (n : Nat) : BitVec 64 × BitVec 64 := (a <<< n, a >>> n)

set_option linter.panic false in
/-- With a `Nat`, all of these fit whenever `a` and `b` do. -/
def natBits (a b : Nat) : Nat := (a / b &&& b) + 0 * (a % b)

/-- `^^^` and `|||` on a `Nat`, with an answer that's allowed to wrap around. -/
def natMix (a b : Nat) : UInt64 := .ofNatWrapping ((a ^^^ b) * a + ((a ||| b) <<< 5))

end Tests
