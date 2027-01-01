import LeanLean.Machine.Point

/-! # Layer 5: a `USize` and a `Float`, as 64 bits

Many values in Lean have a `USize` or a `Float` in them that hardly any function works with. It only comes along: a function changes something else, and has to put the same number in the new value. For that, nobody has to know
how to calculate with it, only which bits stand for it. What the code does with a `USize` when it works with one is in `Wide.lean`.

There are two things that are special about them:

- **Where they are.** In a cell of Lean's, a `USize` comes before all other numbers, also before a `UInt64`. `leanLayout` says that.
- **Which bits they are.** A `USize` is its number. For a `Float`, Lean has only one NaN, "not a number". A chip has many patterns of bits for that, and Lean's own programs put whatever the chip made into a cell. So any of them can be
  there, and all of them stand for the same `Float`. -/

namespace LeanLean

/-! ## Which bits stand for a `Float` -/

namespace Point
open Float.Model (Format)
open Float.Model.UnpackedFloat

/-- **Math:** NaN(v) ⇔ all 11 bits of the exponent are on and the mantissa isn't 0 -/
theorem NaN_iff (v : Word) : NaN v ↔ v.extractLsb' 52 11 = -1#11 ∧ v.extractLsb' 0 52 ≠ 0#52 := by
  have := v.isLt
  have low : (v &&& 0x7fffffffffffffff#64).toNat = v.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod v.toNat 63
  have e : (v.extractLsb' 52 11).toNat = v.toNat / 2 ^ 52 % 2 ^ 11 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have m : (v.extractLsb' 0 52).toNat = v.toNat % 2 ^ 52 := by rw [BitVec.extractLsb'_toNat]; rfl
  unfold NaN
  rw [BitVec.lt_def, low, ← BitVec.toNat_inj, Ne, ← BitVec.toNat_inj, e, m]
  show 9218868437227405312 < _ ↔ _ = 2047 ∧ ¬ _ = 0
  omega

/-- Lean's one NaN. -/
def one : Word := 0x7ff8000000000000#64

/-- A `Float` never has the bits of another NaN. -/
theorem bits_NaN (f : Float.Model) (h : NaN (bits f)) : bits f = one :=
  let ⟨e, m⟩ := (NaN_iff _).1 h
  (f.valid.eq_packedNaN e m).trans (by decide)

/-- **Math:** usual(n) = 0x7ff8000000000000 if n is a NaN, and n if not

**English:** the bits that Lean says for this `Float`. -/
def usual (n : UInt64) : UInt64 := if 0x7ff0000000000000 < n &&& 0x7fffffffffffffff then 0x7ff8000000000000 else n

theorem usual_is (n : UInt64) : usual n = if NaN n.toBitVec then ⟨one⟩ else n := rfl

/-- The same without a choice, for machine code. What's in the outer brackets is 1 if `n` is a NaN, and 0 if not. -/
def fast (n : UInt64) : UInt64 :=
  (((n &&& (0x7fffffffffffffff : UInt64)).wrappingAdd 0x000fffffffffffff >>> (63 : UInt64)).wrappingMul (n ^^^ (0x7ff8000000000000 : UInt64))) ^^^ n

/-- The same bits without asking anything, so machine code can work them out in a few steps.

**Math:** usual(n) = (⌊((n mod 2⁶³) + 2⁵² − 1) / 2⁶³⌋ · (n ⊕ 0x7ff8000000000000)) ⊕ n for all n

**English:** there are many ways to write down with 64 bits that a `Float` isn't a number, and Lean knows only one. This turns all of them into that one, and leaves everything else as it is. The part in the outer brackets is 1 if `n`
isn't a number, and 0 if it is one.

**Goal:** a chip can put any of those ways into memory. The code goes over each `Float` that it loads like this, so it has the same bits as Lean says.

**Proof:** any 64 bits `n`.
- `low`: without its first bit, `n` is below 2⁶³.
  Why: there are only 63 bits left. The first one is the sign, and it doesn't matter here.
- `one`: moving a number down by 63 places leaves only its first bit.
  Why: that's the same as dividing by 2⁶³.
- `9218868437227405312#64 < n &&& 9223372036854775807#64`: `n` isn't a number.
  Why: then the sum is 2⁶³ or more, so its first bit is 1. Once 1 times `n ⊕ x`, and that `⊕ n`, is `x`.
- `¬9218868437227405312#64 < n &&& 9223372036854775807#64`: `n` is a number.
  Why: then the sum is below 2⁶³, so its first bit is 0. And 0 `⊕ n` is `n`. -/
theorem usual_fast (n : UInt64) : usual n = fast n := UInt64.toBitVec_inj.1 <| by
  obtain ⟨n⟩ := n
  rw [usual_is, apply_ite UInt64.toBitVec]
  show (if 0x7ff0000000000000#64 < n &&& 0x7fffffffffffffff#64 then 0x7ff8000000000000#64 else n) =
    ((((n &&& 0x7fffffffffffffff#64) + 0x000fffffffffffff#64) >>> 63) * (n ^^^ 0x7ff8000000000000#64)) ^^^ n
  have low : (n &&& 0x7fffffffffffffff#64).toNat ≤ 0x7fffffffffffffff := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  generalize n &&& 0x7fffffffffffffff#64 = m at *
  have one {v : BitVec 64} {k : Nat} (h : v.toNat / 2 ^ 63 = k) (small : k < 2 ^ 64) : v >>> 63 = BitVec.ofNat 64 k := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small])
  split <;> rename_i h <;> rw [BitVec.lt_def] at h <;> simp only [BitVec.toNat_ofNat] at h
  · rw [one (k := 1) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) (by decide), BitVec.one_mul,
      BitVec.xor_comm n, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rw [one (k := 0) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) (by decide), BitVec.zero_mul, BitVec.zero_xor]
end Point

/-! ## The two of them -/

/-- A number that's different from a plain one of the same size: by where it is in a cell, or by which bits stand for it. Both of them take eight boxes. -/
inductive Special where
  | usize | float
  deriving DecidableEq, Repr, Inhabited

/-- **Math:** reads(usize, n) = n, and reads(float, n) = usual(n)

**English:** a cell has the bits `n`. Which ones does Lean say for the number that they stand for? -/
def Special.reads : Special → UInt64 → UInt64
  | usize, n => n
  | float, n => Point.usual n

/-- A type of numbers that can only come along, so far. What counts is which 64 bits Lean says for each of them.

**Math:** an injective map plain : α → {0, …, 2⁶⁴ − 1}, with reads(plain(x)) = plain(x) -/
class Along (α : Type) where
  special : Special
  plain   : α → UInt64
  same    : ∀ x y, plain x = plain y → x = y
  steady  : ∀ x, special.reads (plain x) = plain x

export Along (plain)

/-- **Math:** plain(x) = x

**English:** Lean's logic doesn't say if a `USize` has 32 or 64 bits. It always fits in 64, and here nobody needs to know more. -/
instance : Along USize where
  special := .usize
  plain x := x.toUInt64
  same x y h := USize.toNat_inj.1 (by simpa using congrArg UInt64.toNat h)
  steady _ := rfl

/-- **Math:** plain(x) = the 64 bits of x, with 0x7ff8000000000000 for NaN -/
instance : Along Float where
  special := .float
  plain x := x.toBits
  same x y h := by
    obtain ⟨⟨a, _⟩⟩ := x; obtain ⟨⟨b, _⟩⟩ := y
    cases (show a = b from h); rfl
  steady x := by
    show Point.usual x.toBits = x.toBits
    rw [Point.usual_is]; split
    · rename_i h; exact congrArg UInt64.ofBitVec (Point.bits_NaN x.toModel h).symm
    · rfl

/-- `x`, by its bits `n`. Machine code only has the bits.

**Math:** the x with plain(x) = n -/
noncomputable def Along.named {α : Type} [Along α] (n : UInt64) (x : Erased α) (_ : plain x.out = n) : α := x.out
theorem Along.named_is {α : Type} [Along α] {x : α} {n : UInt64} (h : plain x = n) : x = named n (.mk x) (by rw [Erased.out_mk]; exact h) := (Erased.out_mk x).symm
theorem Along.plain_named {α : Type} [Along α] {n : UInt64} {x : Erased α} (h : plain x.out = n) : plain (named n x h) = n := h
attribute [irreducible] Along.named

/-- A `USize` that's written in the program. Below 2³² it doesn't matter how many bits there are. -/
theorem Along.usize_is (n : Nat) (h : n < 2 ^ 32) : plain (USize.ofNat n) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.1
  have : n < 2 ^ System.Platform.numBits := by cases System.Platform.numBits_eq with | _ h' => rw [h']; omega
  show (USize.ofNat n).toUInt64.toNat = _
  rw [USize.toNat_toUInt64, USize.toNat_ofNat', Nat.mod_eq_of_lt this, UInt64.toNat_ofNat']; omega
/-- The same for one that comes with a proof that it fits, like Lean's own default. -/
theorem Along.usize_fits (n : Nat) (h : n < 2 ^ 32) (fits : n < 2 ^ System.Platform.numBits) : plain (USize.ofBitVec (BitVec.ofNatLT n fits)) = UInt64.ofNat n := by
  rw [← usize_is n h]; exact congrArg (fun b => plain (USize.ofBitVec b)) (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt fits]))

end LeanLean
