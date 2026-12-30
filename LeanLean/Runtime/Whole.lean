import LeanLean.Runtime.BigSteps

/-! # Layer 5: `Int`, whole numbers that can be below 0

A small `Int` goes in a word, the way Lean's own runtime does it: 32 bits of it, and below 0 it's counted down from 2³². This file says what such a word looks like. Larger ones have a block of their own, and that's in
`BigInt.lean`.

Adding and the rest are ordinary Lean functions at the end, each with a proof that it's the same as Lean's own. They go through the compiler like everything else. Small numbers are worked out in registers. For large ones, they
look at the sign, and do the rest with natural numbers. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece} {R : List Holder} {w v : Word} {i j : Int} {n k : Nat}

/-! ## The number in the word -/

namespace Layout

/-- **Math:** 2ᵇ / 2

**English:** the first `Int` that's too big for a word. With Lean's layout that's 2³¹. -/
def intMost (L : Layout) : Nat := 2 ^ L.intBits / 2
/-- The same in a register: the first number there that stands for one below 0. -/
def intHalf (L : Layout) : Word := BitVec.ofNat 64 (2 ^ L.intBits / 2)
/-- **Math:** 2ᵇ − 1 -/
def intMask (L : Layout) : Word := BitVec.ofNat 64 (2 ^ L.intBits - 1)
/-- **Math:** 2ᵇ -/
def intTop (L : Layout) : Word := BitVec.ofNat 64 (2 ^ L.intBits)

theorem int_bits (L : Layout) : L.intBits ≤ 64 ∧ 2 ^ L.intBits ≤ 2 ^ 64 ∧ 2 * (2 ^ L.intBits / 2) = 2 ^ L.intBits ∧ 0 < 2 ^ L.intBits / 2 := by
  have h := Nat.le_trans (L.nat.le _) L.int_fits.2
  refine ⟨(Nat.pow_le_pow_iff_right (by decide)).1 h, h, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, L.intBits = b + 1 := ⟨L.intBits - 1, by have := L.int_fits.1; omega⟩
  have := Nat.pow_pos (n := b) (show 0 < 2 by decide)
  rw [hb, Nat.pow_succ]; omega

/-- What `Holds` says, with a number that has a name. -/
theorem holds_iff (L : Layout) (i : Int) : L.Holds i ↔ -((2 ^ L.intBits / 2 : Nat) : Int) ≤ i ∧ i < (2 ^ L.intBits / 2 : Nat) := by
  have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
  have := L.int_bits
  rw [Holds, ← e]; omega

instance (L : Layout) (i : Int) : Decidable (L.Holds i) := decidable_of_iff _ (L.holds_iff i).symm

/-- **Math:** for a small i, the number is i, or i + 2ᵇ if i < 0 -/
theorem int_is (h : L.Holds i) : (0 ≤ i ∧ ((BitVec.ofInt L.intBits i).toNat : Int) = i) ∨ (i < 0 ∧ ((BitVec.ofInt L.intBits i).toNat : Int) = i + (2 ^ L.intBits : Nat)) := by
  have := L.int_bits
  rw [holds_iff] at h
  rw [BitVec.toNat_ofInt]
  rcases (by omega : i < 0 ∨ 0 ≤ i) with neg | ge
  · have k : i % (2 ^ L.intBits : Nat) = i + (2 ^ L.intBits : Nat) := by rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact .inr ⟨neg, by omega⟩
  · have k : i % (2 ^ L.intBits : Nat) = i := Int.emod_eq_of_lt ge (by omega)
    exact .inl ⟨ge, by omega⟩

end Layout

/-- **Math:** 2ᵇ ≤ 2³² and 2ᵇ ≤ 2⁶⁴⁻ˢ -/
theorem Counts.int_range (C : Counts L) : 2 ^ L.intBits ≤ 2 ^ 32 ∧ 2 ^ L.intBits ≤ L.nat.limit ∧ L.intHalf.toNat = 2 ^ L.intBits / 2 ∧ L.intMask.toNat = 2 ^ L.intBits - 1 ∧ L.intTop.toNat = 2 ^ L.intBits := by
  have a := Nat.pow_le_pow_right (n := 2) (by decide) C.int_short
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · have h := L.int_fits.2
    rw [← L.nat.limit_mul, InWord.of] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right ..) h) (Nat.pow_pos (by decide))
  · rw [Layout.intHalf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [Layout.intMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [Layout.intTop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Math:** −2ᵇ ≤ 2i < 2ᵇ and w = word(i mod 2ᵇ)

**English:** `w` is the word for the small `Int` `i`. -/
def IntWord (L : Layout) (w : Word) (i : Int) : Prop := L.Holds i ∧ w = BitVec.ofNat 64 (L.intOf i)

theorem IntWord.num (h : IntWord L w i) : (w >>> L.nat.shift).toNat = (BitVec.ofInt L.intBits i).toNat := by
  rw [h.2, Layout.intOf, L.nat.back (L.int_num i), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) L.int_bits.2.1)]

/-- **Math:** the word for (x mod 2ᵇ) -/
def smallWord (L : Layout) (x : Word) : Word := natOf L (x &&& L.intMask)

theorem smallWord_is (C : Counts L) (h : L.Holds i) (x : Word) (e : x = BitVec.ofInt 64 i) : IntWord L (smallWord L x) i := by
  have r := C.int_range; have lt := (BitVec.ofInt L.intBits i).isLt
  have k : (x &&& L.intMask).toNat = (BitVec.ofInt L.intBits i).toNat := by
    rw [BitVec.toNat_and, r.2.2.2.1, Nat.and_two_pow_sub_one_eq_mod, e, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have d : ((2 ^ L.intBits : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 L.int_bits.1)
    have a := Int.emod_emod_of_dvd i d
    have pos : (0 : Int) < (2 ^ 64 : Nat) := by decide
    have p := Int.emod_nonneg i (Int.ne_of_gt pos)
    have q := Int.toNat_of_nonneg p
    rw [← a]; generalize i % ((2 ^ 64 : Nat) : Int) = z at *
    rw [← q]; rfl
  exact ⟨h, by rw [smallWord, natOf_is (by omega), k]; rfl⟩

/-- **Math:** (n + 2ᵇ⁻¹) mod 2ᵇ, for word(n)

**English:** all small `Int`s in the order that they have, counted from the lowest one. -/
def rankOf (L : Layout) (w : Word) : Word := (w >>> L.nat.shift + L.intHalf) &&& L.intMask

theorem rankOf_is (C : Counts L) (h : IntWord L w i) : ((rankOf L w).toNat : Int) = i + (2 ^ L.intBits / 2 : Nat) := by
  have r := C.int_range; have b := L.int_bits; have k := (L.holds_iff i).1 h.1
  rw [rankOf, BitVec.toNat_and, r.2.2.2.1, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, h.num, r.2.2.1]
  rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩
  · rw [Nat.mod_eq_of_lt (a := _ + _) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (a := _ + _) (by omega), show (BitVec.ofInt L.intBits i).toNat + 2 ^ L.intBits / 2 = ((BitVec.ofInt L.intBits i).toNat + 2 ^ L.intBits / 2 - 2 ^ L.intBits) + 2 ^ L.intBits by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Math:** i mod 2⁶⁴ -/
def backInt (L : Layout) (w : Word) : Word := rankOf L w - L.intHalf

theorem backInt_is (C : Counts L) (h : IntWord L w i) : backInt L w = BitVec.ofInt 64 i := by
  have r := C.int_range; have k := rankOf_is C h
  have half : L.intHalf = BitVec.ofInt 64 ((2 ^ L.intBits / 2 : Nat) : Int) := by rw [Layout.intHalf]; exact (BitVec.ofInt_natCast ..).symm
  have e : rankOf L w = BitVec.ofInt 64 (i + (2 ^ L.intBits / 2 : Nat)) := by rw [← k, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [backInt, e, BitVec.ofInt_add, ← half, BitVec.add_sub_cancel]

/-! ## Questions about an `Int`, and what a register can get from it

The compiler asks these. Each one is an ordinary function, and there's one for a pool that finds out. -/

/-- `i < 0`, asked by a function. -/
def intNeg (i : Int) : Bool := decide (i < 0)
/-- `i < j`, asked by a function. -/
def intLess (i j : Int) : Bool := decide (i < j)
/-- `i = j`, asked by a function. -/
def intSame (i j : Int) : Bool := decide (i = j)
/-- **Math:** −2³¹ ≤ i < 2³¹

**English:** does it fit in 32 bits? Then two of them can be worked out in registers, and nothing gets too big on the way. -/
def intSmall (i : Int) : Bool := decide (-2147483648 ≤ i ∧ i < 2147483648)
/-- The same as something to prove. It has a name because nobody should work these numbers out one by one. -/
def In32 (i : Int) : Prop := -2147483648 ≤ i ∧ i < 2147483648
/-- **Math:** i mod 2⁶⁴ -/
def intLow (i : Int) : UInt64 := .ofBitVec (BitVec.ofInt 64 i)
/-- **Math:** the i with i ≡ x mod 2⁶⁴ and −2⁶³ ≤ i < 2⁶³

**English:** what a register says, if the numbers in the upper half stand for those below 0. -/
def intSigned (x : UInt64) : Int := x.toBitVec.toInt
/-- **Math:** −n, for a natural number n -/
def intBelow (n : Nat) : Int := -(n : Int)

theorem intNeg_got {x : Bool} (h : x = true ↔ i < 0) : intNeg i = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intLess_got {x : Bool} (h : x = true ↔ i < j) : intLess i j = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intSame_got {x : Bool} (h : x = true ↔ i = j) : intSame i j = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intSmall_got {x : Bool} (h : x = true ↔ In32 i) : intSmall i = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intLow_got {x : Word} (h : x = BitVec.ofInt 64 i) : intLow i = .ofBitVec x := by rw [h]; rfl
theorem intLess_lt (i j : Int) : (i < j) = (intLess i j = true) := (propext decide_eq_true_iff).symm
theorem intLess_le (i j : Int) : (i ≤ j) = ¬ (intLess j i = true) := by rw [← intLess_lt]; exact propext Int.not_lt.symm
theorem intSame_eq (i j : Int) : (i = j) = (intSame i j = true) := (propext decide_eq_true_iff).symm

/-- **Every `Int` is one of its two constructors**, and a question about it says which. -/
theorem int_which (i : Int) : i = if intNeg i = true then .negSucc (i.natAbs - 1) else .ofNat i.natAbs := by
  cases i with
  | ofNat n => rw [ite_eq_right (by simp [intNeg])]; rfl
  | negSucc n => rw [ite_eq_left (by simp only [intNeg, decide_eq_true_iff]; omega)]; rfl

/-- `Int.negSucc n` is −(n + 1). -/
theorem int_succ (n : Nat) : Int.negSucc n = intBelow (n + 1) := rfl

/-- What's left after dividing is never more than what was there, and it's less than what it was divided by. -/
theorem mod_most (a b : Nat) : a % b ≤ a ∧ (b = 0 ∨ a % b < b) := ⟨Nat.mod_le a b, by rcases Nat.eq_zero_or_pos b with h | h; exact .inl h; exact .inr (Nat.mod_lt a h)⟩

theorem mul_most {a b : Nat} (ha : a ≤ 2147483648) (hb : b ≤ 2147483648) : a * b ≤ 4611686018427387904 := Nat.mul_le_mul ha hb

/-! ## Working something out

Two small numbers go into registers, and there's no way out of 64 bits from there. Otherwise it's about the sign and about natural numbers. Lean's own `/` and `%` give a rest that's never below 0.

They're functions of their own, so that a program calls them, and doesn't have all the cases in it each time. -/

/-- **Math:** |i| + |j| -/
@[noinline] def intPlus (i j : Int) : Nat := i.natAbs + j.natAbs
/-- **Math:** |i| · |j| -/
@[noinline] def intTimes (i j : Int) : Nat := i.natAbs * j.natAbs
-- `intDiv` asks first whether j is 0. For 0 this one gives what Lean's own `/` for natural numbers gives.
set_option linter.panic false in
/-- **Math:** ⌊|i| / |j|⌋ -/
@[noinline] def intParts (i j : Int) : Nat := i.natAbs / j.natAbs
-- `intDiv` asks first whether j is 0. For 0 this one gives what Lean's own `/` for natural numbers gives.
set_option linter.panic false in
/-- **Math:** ⌈|i| / |j|⌉, for i ≠ 0 -/
@[noinline] def intPartsUp (i j : Int) : Nat := i.natAbs.saturatingSub 1 / j.natAbs + 1

/-- **Math:** a − b, for natural numbers -/
def intFrom (a b : Nat) : Int := if b ≤ a then .ofNat (a - b) else intBelow (b - a)
/-- **Math:** |i| − |j| -/
@[noinline] def intGap (i j : Int) : Int := intFrom i.natAbs j.natAbs

theorem intGap_is (i j : Int) : intGap i j = (i.natAbs : Int) - j.natAbs := by
  unfold intGap intFrom intBelow; split
  · simp only [Int.ofNat_eq_natCast]; omega
  · omega

@[noinline] def intAdd (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned ((intLow i).wrappingAdd (intLow j))
  else if intNeg i = true then if intNeg j = true then intBelow (intPlus i j) else intGap j i
  else if intNeg j = true then intGap i j else .ofNat (intPlus i j)

@[noinline] def intSub (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned ((intLow i).wrappingSub (intLow j))
  else if intNeg i = true then if intNeg j = true then intGap j i else intBelow (intPlus i j)
  else if intNeg j = true then .ofNat (intPlus i j) else intGap i j

@[noinline] def intMul (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned ((intLow i).wrappingMul (intLow j))
  else if intNeg i = true then if intNeg j = true then .ofNat (intTimes i j) else intBelow (intTimes i j)
  else if intNeg j = true then intBelow (intTimes i j) else .ofNat (intTimes i j)

@[noinline] def intMinus (i : Int) : Int :=
  if intSmall i = true then intSigned ((0 : UInt64).wrappingSub (intLow i)) else if intNeg i = true then .ofNat i.natAbs else intBelow i.natAbs

/-- **Math:** −x mod 2⁶⁴ -/
def minus64 (x : UInt64) : UInt64 := (0 : UInt64).wrappingSub x
/-- **Math:** |i|, for the i with −2⁶³ ≤ i < 2⁶³ that x stands for -/
def size64 (x : UInt64) : UInt64 := if x >>> 63 = 0 then x else minus64 x

/-- **Math:** ⌊i / j⌋ for j > 0, ⌈i / j⌉ for j < 0, and 0 for j = 0

**English:** `/` for two registers with a sign. -/
@[noinline] def signedDiv (x y : UInt64) : UInt64 :=
  let d := size64 y
  if d = 0 then 0
  else if x >>> 63 = 0 then if y >>> 63 = 0 then x / d else minus64 (x / d)
  else if y >>> 63 = 0 then minus64 (((minus64 x).wrappingSub 1 / d).wrappingAdd 1) else ((minus64 x).wrappingSub 1 / d).wrappingAdd 1

/-- **Math:** i − j · signedDiv(i, j)

**English:** and what's left, which is never below 0. -/
@[noinline] def signedMod (x y : UInt64) : UInt64 :=
  let d := size64 y
  if d = 0 then x else if x >>> 63 = 0 then x % d else (d.wrappingSub 1).wrappingSub ((minus64 x).wrappingSub 1 % d)

@[noinline] def intDiv (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned (signedDiv (intLow i) (intLow j))
  else if j = 0 then .ofNat 0
  else if intNeg i = true then if intNeg j = true then .ofNat (intPartsUp i j) else intBelow (intPartsUp i j)
  else if intNeg j = true then intBelow (intParts i j) else .ofNat (intParts i j)

@[noinline] def intMod (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned (signedMod (intLow i) (intLow j))
  else if j = 0 then i
  else if intNeg i = true then .ofNat (j.natAbs.saturatingSub (i.natAbs.saturatingSub 1 % j.natAbs + 1))
  else .ofNat (i.natAbs % j.natAbs)

/-! ### They're the same as Lean's -/

theorem intNeg_iff : intNeg i = true ↔ i < 0 := decide_eq_true_iff
theorem intSmall_iff : intSmall i = true ↔ -2147483648 ≤ i ∧ i < 2147483648 := decide_eq_true_iff

/-- **Math:** r stands for i in 64 bits with a sign -/
def Sign64 (r : UInt64) (i : Int) : Prop := (0 ≤ i ∧ i < 9223372036854775808 ∧ (r.toNat : Int) = i) ∨ (i < 0 ∧ -9223372036854775808 ≤ i ∧ (r.toNat : Int) = i + 18446744073709551616)

theorem Sign64.is {r : UInt64} (h : Sign64 r i) : intSigned r = i := by
  rw [intSigned, BitVec.toInt_eq_toNat_cond]
  show (if 2 * r.toNat < 2 ^ 64 then (r.toNat : Int) else (r.toNat : Int) - (2 ^ 64 : Nat)) = i
  rcases h with ⟨a, b, e⟩ | ⟨a, b, e⟩
  · rw [ite_eq_left (by omega), e]
  · rw [ite_eq_right (by omega), e]; omega
theorem Sign64.low (a : -9223372036854775808 ≤ i) (b : i < 9223372036854775808) : Sign64 (intLow i) i := by
  have e : ((intLow i).toNat : Int) = i % 18446744073709551616 := by
    show ((BitVec.ofInt 64 i).toNat : Int) = _
    rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  unfold Sign64; omega

private theorem top {x : UInt64} : x >>> 63 = 0 ↔ x.toNat < 9223372036854775808 := below_half
private theorem none64 {x : UInt64} : x = 0 ↔ x.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
private theorem minus64_is (x : UInt64) : (minus64 x).toNat = (18446744073709551616 - x.toNat) % 18446744073709551616 := by
  have := x.toNat_lt
  rw [minus64, UInt64.wrappingSub_eq, UInt64.toNat_sub]; show (18446744073709551616 - x.toNat + 0) % _ = _; rw [Nat.add_zero]
private theorem size64_is {x : UInt64} (h : Sign64 x i) : (size64 x).toNat = i.natAbs := by
  have := minus64_is x
  unfold size64; split <;> rename_i t <;> rw [top] at t <;> unfold Sign64 at h <;> omega

/-- **Math:** intAdd(i, j) = i + j for all i and j

**English:** whatever two numbers you add, the machine code gives what Lean gives.

**Goal:** the compiler puts our function in place of Lean's `+` for `Int`. This is why it may.

**Proof:** the numbers `i` and `j`. Our function has two ways to add them: a quick one for small numbers, and one that only needs natural numbers.
- `(-2147483648 ≤ i ∧ i < 2147483648) ∧ -2147483648 ≤ j ∧ j < 2147483648`: if both fit in 32 bits, they go in registers.
  Why: a register has no sign. A number below 0 goes in as that number plus 2⁶⁴, and the upper half of all numbers in a register stands for those below 0.
  - `a`, `b`: each of the registers stands for its number.
    Why: that's what the sign rule says for every number between -2³¹ and 2³¹.
  - `end`: adding the registers gives the right one.
    Why: if it goes over 2⁶⁴, that much falls off, and that's just what makes the signs come out right. With 32 bits each, the sum can't get too big for 64 bits with a sign.
- `¬((-2147483648 ≤ i ∧ i < 2147483648) ∧ -2147483648 ≤ j ∧ j < 2147483648)`: otherwise it goes by which side of 0 each one is on. On the same side, add how far they are from 0.
  Why: that's four cases, and each one only needs natural numbers. On the same side, the sum is on that side too.
  Math: `i.natAbs + j.natAbs` is |i| + |j|
- `intGap_is`: on two sides, take one from the other.
  Why: the number that's further from 0 says on which side the sum is.
  Math: `(i.natAbs : Int) - j.natAbs` is |i| − |j|

So it's right for all numbers, however large. After splitting it into these cases, `omega` does each of them by itself. The other operations go the same way, and dividing has a bit more in it, because
Lean's `%` is never below 0. Numbers that don't fit in a register go to the code for big numbers. -/
theorem int_add : Int.add = intAdd := by
  funext i j; show i + j = _
  unfold intAdd; simp only [intSmall_iff, intNeg_iff]
  split
  · next h =>
    have a := Sign64.low (i := i) (by omega) (by omega); have b := Sign64.low (i := j) (by omega) (by omega)
    refine (Sign64.is ?_).symm
    rw [UInt64.wrappingAdd_eq]; unfold Sign64 at *; rw [UInt64.toNat_add]; omega
  · simp only [intGap_is, intPlus, intBelow, Int.ofNat_eq_natCast]; omega
theorem int_sub : Int.sub = intSub := by
  funext i j; show i - j = _
  unfold intSub; simp only [intSmall_iff, intNeg_iff]
  split
  · next h =>
    have a := Sign64.low (i := i) (by omega) (by omega); have b := Sign64.low (i := j) (by omega) (by omega)
    refine (Sign64.is ?_).symm
    rw [UInt64.wrappingSub_eq]; unfold Sign64 at *; rw [UInt64.toNat_sub]; omega
  · simp only [intGap_is, intPlus, intBelow, Int.ofNat_eq_natCast]; omega
theorem int_minus : Int.neg = intMinus := by
  funext i; show -i = _
  unfold intMinus; simp only [intSmall_iff, intNeg_iff]
  split
  · next h =>
    have a := Sign64.low (i := i) (by omega) (by omega)
    refine (Sign64.is ?_).symm
    have := minus64_is (intLow i); rw [minus64] at this; unfold Sign64 at *; omega
  · simp only [intBelow, Int.ofNat_eq_natCast]; omega
theorem int_mul : Int.mul = intMul := by
  funext i j; show i * j = _
  unfold intMul; simp only [intSmall_iff, intNeg_iff]
  split
  · next h =>
    have most : (i * j).natAbs ≤ 4611686018427387904 := by rw [Int.natAbs_mul]; exact mul_most (by omega) (by omega)
    have e : intLow i * intLow j = intLow (i * j) := by rw [← UInt64.toBitVec_inj]; exact (BitVec.ofInt_mul ..).symm
    rw [UInt64.wrappingMul_eq, e]
    exact (Sign64.low (by omega) (by omega)).is.symm
  · have e : ((i.natAbs * j.natAbs : Nat) : Int) = i.natAbs * j.natAbs := Int.natCast_mul ..
    have hi : (i.natAbs : Int) = if i < 0 then -i else i := by split <;> omega
    have hj : (j.natAbs : Int) = if j < 0 then -j else j := by split <;> omega
    simp only [intTimes, intBelow, Int.ofNat_eq_natCast, e, hi, hj]
    split <;> split <;> simp [Int.neg_mul, Int.mul_neg]

/-- **Math:** i / j and i mod j, by |i|, |j| and the signs -/
private theorem div_mod (i j : Int) (h : j.natAbs ≠ 0) :
    (0 ≤ i → 0 ≤ j → i / j = (i.natAbs / j.natAbs : Nat)) ∧ (0 ≤ i → j < 0 → i / j = -(i.natAbs / j.natAbs : Nat)) ∧
      (i < 0 → 0 ≤ j → i / j = -((i.natAbs - 1) / j.natAbs + 1 : Nat)) ∧ (i < 0 → j < 0 → i / j = ((i.natAbs - 1) / j.natAbs + 1 : Nat)) ∧
      (0 ≤ i → i % j = (i.natAbs % j.natAbs : Nat)) ∧ (i < 0 → i % j = (j.natAbs - ((i.natAbs - 1) % j.natAbs + 1) : Nat)) := by
  have m : i < 0 → i % j = (j.natAbs - ((i.natAbs - 1) % j.natAbs + 1) : Nat) := by
    intro lt
    match i, lt with
    | .negSucc k, _ =>
      show Int.subNatNat j.natAbs (k % j.natAbs + 1) = _
      have := Nat.mod_lt k (Nat.pos_of_ne_zero h)
      rw [Int.subNatNat_eq_coe]; show _ = ((j.natAbs - ((k + 1 - 1) % j.natAbs + 1) : Nat) : Int)
      rw [Nat.add_sub_cancel]; omega
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a => ?_, m⟩
  · match i, j, a, b with | .ofNat _, .ofNat _, _, _ => rfl
  · match i, j, a, b with | .ofNat _, .negSucc _, _, _ => rfl
  · match i, j, a, b with | .negSucc _, .ofNat (_ + 1), _, _ => rfl
  · match i, j, a, b with | .negSucc _, .negSucc _, _, _ => rfl
  · match i, a with | .ofNat _, _ => rfl

private theorem sign_is {x : UInt64} (h : Sign64 x i) : x >>> 63 = 0 ↔ 0 ≤ i := by rw [top]; unfold Sign64 at h; omega
private theorem less_one {x : UInt64} (h : Sign64 x i) (neg : i < 0) : ((minus64 x).wrappingSub 1).toNat = i.natAbs - 1 := by
  have := minus64_is x
  rw [UInt64.wrappingSub_eq, UInt64.toNat_sub]; show (18446744073709551616 - 1 + _) % 18446744073709551616 = _
  unfold Sign64 at h; omega
private theorem Sign64.up {x : UInt64} (e : x.toNat = n) (small : n < 9223372036854775808) : Sign64 x n := .inl ⟨by omega, by omega, by rw [e]⟩
private theorem Sign64.down {x : UInt64} (e : x.toNat = n) (small : n < 9223372036854775808) : Sign64 (minus64 x) (-(n : Int)) := by
  have := minus64_is x; rw [e] at this; unfold Sign64; omega

theorem signedDiv_is {x y : UInt64} (hx : Sign64 x i) (hy : Sign64 y j) (si : i.natAbs ≤ 2147483648) : Sign64 (signedDiv x y) (i / j) := by
  have d := size64_is hy; have sx := sign_is hx; have sy := sign_is hy; have p := less_one hx
  simp only [signedDiv, sx, sy]
  by_cases z : j = 0
  · rw [ite_eq_left (none64.2 (by rw [d, z]; rfl)), z, Int.ediv_zero]; exact .inl ⟨by decide, by decide, rfl⟩
  rw [ite_eq_right (fun e => z (by rw [none64, d] at e; omega))]
  have t := div_mod i j (by omega)
  have q := Nat.div_le_self i.natAbs j.natAbs; have q' := Nat.div_le_self (i.natAbs - 1) j.natAbs
  by_cases i0 : 0 ≤ i
  · have e : (x / size64 y).toNat = i.natAbs / j.natAbs := by rw [UInt64.toNat_div, d]; congr 1; clear t q q' p d; unfold Sign64 at hx; omega
    rw [ite_eq_left i0]
    by_cases j0 : 0 ≤ j
    · rw [ite_eq_left j0, t.1 i0 j0]; exact .up e (by omega)
    · rw [ite_eq_right j0, t.2.1 i0 (by omega)]; exact .down e (by omega)
  · have p := p (by omega)
    have f : (((minus64 x).wrappingSub 1 / size64 y).wrappingAdd 1).toNat = (i.natAbs - 1) / j.natAbs + 1 := by
      rw [UInt64.wrappingAdd_eq, UInt64.toNat_add, UInt64.toNat_div, d, p]; show (_ + 1) % 18446744073709551616 = _
      clear t q p d; generalize (i.natAbs - 1) / j.natAbs = k at *; omega
    rw [ite_eq_right i0]
    by_cases j0 : 0 ≤ j
    · rw [ite_eq_left j0, t.2.2.1 (by omega) j0]; exact .down f (by omega)
    · rw [ite_eq_right j0, t.2.2.2.1 (by omega) (by omega)]; exact .up f (by omega)

theorem signedMod_is {x y : UInt64} (hx : Sign64 x i) (hy : Sign64 y j) (sj : j.natAbs ≤ 2147483648) : Sign64 (signedMod x y) (i % j) := by
  have d := size64_is hy; have sx := sign_is hx; have p := less_one hx
  simp only [signedMod, sx]
  by_cases z : j = 0
  · rw [ite_eq_left (none64.2 (by rw [d, z]; rfl)), z, Int.emod_zero]; exact hx
  rw [ite_eq_right (fun e => z (by rw [none64, d] at e; omega))]
  have t := div_mod i j (by omega)
  have pos : 0 < j.natAbs := by omega
  by_cases i0 : 0 ≤ i
  · have r := Nat.mod_lt i.natAbs pos
    rw [ite_eq_left i0, t.2.2.2.2.1 i0]
    exact .up (by rw [UInt64.toNat_mod, d]; congr 1; clear t p d; unfold Sign64 at hx; omega) (by omega)
  · have p := p (by omega); have r := Nat.mod_lt (i.natAbs - 1) pos
    rw [ite_eq_right i0, t.2.2.2.2.2 (by omega)]
    refine .up ?_ (by omega)
    rw [UInt64.wrappingSub_eq, UInt64.wrappingSub_eq, UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_mod, d, p]
    show (18446744073709551616 - _ + (18446744073709551616 - 1 + _) % 18446744073709551616) % 18446744073709551616 = _
    clear t d p; omega

theorem int_div : Int.ediv = intDiv := by
  funext i j; show i / j = _
  unfold intDiv; simp only [intSmall_iff, intNeg_iff]
  split
  · next h => exact (signedDiv_is (Sign64.low (by omega) (by omega)) (Sign64.low (by omega) (by omega)) (by omega)).is.symm
  · split
    · next z => subst z
                exact Int.ediv_zero _
    · next z =>
      have t := div_mod i j (by omega)
      simp only [intParts, intPartsUp, Nat.saturatingSub_eq, intBelow, Int.ofNat_eq_natCast]
      split <;> split
      · exact t.2.2.2.1 ‹_› ‹_›
      · exact t.2.2.1 ‹_› (by omega)
      · exact t.2.1 (by omega) ‹_›
      · exact t.1 (by omega) (by omega)

theorem int_mod : Int.emod = intMod := by
  funext i j; show i % j = _
  unfold intMod; simp only [intSmall_iff, intNeg_iff, Nat.saturatingSub_eq]
  split
  · next h => exact (signedMod_is (Sign64.low (by omega) (by omega)) (Sign64.low (by omega) (by omega)) (by omega)).is.symm
  · split
    · next z => subst z
                exact Int.emod_zero _
    · next z =>
      have t := div_mod i j (by omega)
      split
      · exact t.2.2.2.2.2 ‹_›
      · exact t.2.2.2.2.1 (by omega)

end LeanLean
