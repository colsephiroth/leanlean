import LeanLean.Machine.Along

/-! # Layer 5: working with a `USize`, in 64 bits

A `USize` has as many bits as an address has on the computer: 32 or 64. Lean's logic leaves open which, and we only make code for chips with 64. The code works with the 64 bits that stand for the number, which is `plain x`. So for
each step there has to be a proof that the same step on 64 bits gives the bits for the right answer.

- **For many steps that's so either way.** `a &&& b` comes out the same with 32 bits and with 64, and so do a division, a comparison, and a number that's small enough. Those proofs need nothing else.
- **For the others it's only so with 64 bits.** With 32, `a + b` starts again at 0 after 2³² − 1, and with 64 only after 2⁶⁴ − 1. Those proofs have `System.Platform.numBits = 64` in front, and nobody can prove that in Lean. So a claim
  that rests on one of them has it in front too. -/

namespace LeanLean.Along

/-- **Math:** x = plain(x), as numbers

**English:** The 64 bits stand for the same number as the `USize`. -/
theorem usize_nat (x : USize) : x.toNat = (plain x).toNat := by show _ = x.toUInt64.toNat; simp
/-- **Math:** x < 2⁶⁴

**English:** A `USize` always fits in 64 bits, whichever size it has. -/
theorem usize_lt (x : USize) : x.toNat < 2 ^ 64 := by rw [usize_nat]; exact UInt64.toNat_lt _
/-- **Math:** y = x, as numbers ⇒ plain(y) = x

**English:** If a `USize` is the same number as these 64 bits, then those are its bits. -/
theorem usize_from (x : UInt64) (y : USize) (h : y.toNat = x.toNat) : plain y = x := UInt64.toNat_inj.1 ((usize_nat y).symm.trans h)
/-- **Math:** n < 2³² ⇒ n < 2^numBits

**English:** A number below 2³² fits either way. -/
theorem bits_small {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq with | _ h' => rw [h']; omega

/-! ## The same for 32 bits and for 64 -/

section
variable (a b : USize)
/-- **Math:** plain(a ∧ b) = plain(a) ∧ plain(b), bit by bit

**English:** Take the bits that both have on. -/
theorem usize_and : plain (a &&& b) = plain a &&& plain b := usize_from _ _ (by simp [← usize_nat])
/-- **Math:** plain(a ∨ b) = plain(a) ∨ plain(b), bit by bit

**English:** Take the bits that one of them has on. -/
theorem usize_or : plain (a ||| b) = plain a ||| plain b := usize_from _ _ (by simp [← usize_nat])
/-- **Math:** plain(a ⊕ b) = plain(a) ⊕ plain(b), bit by bit

**English:** Take the bits where they're different. -/
theorem usize_xor : plain (a ^^^ b) = plain a ^^^ plain b := usize_from _ _ (by simp [← usize_nat])
/-- **Math:** plain(a / b) = plain(a) / plain(b)

**English:** A division never gives a larger number, so it comes out the same for both sizes. -/
theorem usize_div : plain (a / b) = plain a / plain b := usize_from _ _ (by simp [← usize_nat])
/-- **Math:** plain(a mod b) = plain(a) mod plain(b)

**English:** What's left over is never larger either. -/
theorem usize_mod : plain (a % b) = plain a % plain b := usize_from _ _ (by simp [← usize_nat])
/-- **Math:** plain(x) = x, for x < 2⁸

**English:** A byte fits either way. -/
theorem usize_of8 (x : UInt8) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
/-- **Math:** plain(x) = x, for x < 2¹⁶

**English:** So do 16 bits. -/
theorem usize_of16 (x : UInt16) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
/-- **Math:** plain(x) = x, for x < 2³²

**English:** And so do 32. -/
theorem usize_of32 (x : UInt32) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
/-- **Math:** b ≤ a ⇒ plain(a - b) = plain(a) - plain(b)

**English:** If it doesn't go below 0, a subtraction comes out the same for both sizes. -/
theorem usize_sub_small (h : b.toNat ≤ a.toNat) : plain (a - b) = plain a - plain b := usize_from _ _ (by
  have h' : plain b ≤ plain a := UInt64.le_iff_toNat_le.2 (by rw [← usize_nat, ← usize_nat]; exact h)
  rw [USize.toNat_sub_of_le a b (USize.le_iff_toNat_le.2 h), UInt64.toNat_sub_of_le _ _ h', ← usize_nat, ← usize_nat])
/-- **Math:** b < 32 ⇒ plain(a ≫ b) = plain(a) ≫ plain(b)

**English:** Move the bits to the right, by less than 32 places. Lean takes the number of places modulo the size, and below 32 that changes nothing for either. -/
theorem usize_shr_small (h : b.toNat < 32) : plain (a >>> b) = plain a >>> plain b := usize_from _ _ (by
  rw [USize.toNat_shiftRight, UInt64.toNat_shiftRight, ← usize_nat, ← usize_nat, Nat.mod_eq_of_lt (show b.toNat < System.Platform.numBits by cases System.Platform.numBits_eq with | _ h' => rw [h']; omega), Nat.mod_eq_of_lt (by omega)])
/-- **Math:** plain(a) = n and n < 32 ⇒ a < 32

**English:** A number that's written in the program is below 32 if its bits say so. -/
theorem usize_near {n : Nat} (is : plain a = UInt64.ofNat n) (h : n < 32) : a.toNat < 32 := by
  rw [usize_nat, is, UInt64.toNat_ofNat']; omega
/-- **Math:** n < 2^numBits ⇒ plain(n) = n

**English:** A number that fits stays what it is. -/
theorem usize_ofNatLT (n : Nat) (h : n < USize.size) : plain (USize.ofNatLT n h) = UInt64.ofNat n := usize_from _ _ (by
  have := usize_lt (USize.ofNatLT n h)
  rw [USize.toNat_ofNatLT] at this ⊢; rw [UInt64.toNat_ofNat']; omega)
/-- **Math:** plain(a) = plain(b) ⇔ a = b

**English:** Two of them are the same if their bits are. -/
theorem usize_same : plain a = plain b ↔ a = b := ⟨Along.same a b, congrArg _⟩
/-- **Math:** plain(a) < plain(b) ⇔ a < b

**English:** And one is smaller if its bits say so. -/
theorem usize_below : plain a < plain b ↔ a < b := by rw [UInt64.lt_iff_toNat_lt, USize.lt_iff_toNat_lt, ← usize_nat, ← usize_nat]
/-- **Math:** n < 2³² ⇒ plain(n) = n

**English:** A `Nat` below 2³² becomes the same number for both sizes. -/
theorem usize_ofNat_small (n : Nat) (h : n < 2 ^ 32) : plain (USize.ofNat n) = UInt64.ofNat n := usize_is n h
/-- **Math:** x < 2³² ⇒ plain(x) = x

**English:** So does a `UInt64` below 2³². -/
theorem usize_of64_small (x : UInt64) (h : x.toNat < 2 ^ 32) : plain x.toUSize = x := usize_from _ _ (by
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (bits_small h)])
end

/-! ## Only with 64 bits -/

section
variable (wide : System.Platform.numBits = 64) (a b : USize)
include wide
/-- **Math:** numBits = 64 ⇒ plain(a + b) = plain(a) + plain(b), mod 2⁶⁴

**English:** With 64 bits, both start again at 0 in the same place. -/
theorem usize_add : plain (a + b) = plain a + plain b := usize_from _ _ (by rw [USize.toNat_add, wide]; simp [← usize_nat])
/-- **Math:** numBits = 64 ⇒ plain(a - b) = plain(a) - plain(b), mod 2⁶⁴

**English:** The same for a subtraction that goes below 0. -/
theorem usize_sub : plain (a - b) = plain a - plain b := usize_from _ _ (by rw [USize.toNat_sub, wide]; simp [← usize_nat, UInt64.toNat_sub])
/-- **Math:** numBits = 64 ⇒ plain(a · b) = plain(a) · plain(b), mod 2⁶⁴

**English:** The same for a product that's too big. -/
theorem usize_mul : plain (a * b) = plain a * plain b := usize_from _ _ (by rw [USize.toNat_mul, wide]; simp [← usize_nat])
/-- **Math:** numBits = 64 ⇒ plain(-a) = -plain(a), mod 2⁶⁴

**English:** The number that's missing up to 2⁶⁴. -/
theorem usize_neg : plain (-a) = -plain a := usize_from _ _ (by rw [USize.toNat_neg, USize.size, wide]; simp [← usize_nat, UInt64.toNat_neg])
/-- **Math:** numBits = 64 ⇒ plain(¬a) = ¬plain(a), bit by bit

**English:** Every bit turns around, and with 64 bits that's all of them. -/
theorem usize_not : plain (~~~a) = ~~~plain a := usize_from _ _ (by rw [USize.toNat_not, USize.size, wide]; simp [← usize_nat, UInt64.toNat_not])
/-- **Math:** numBits = 64 ⇒ plain(a ≪ b) = plain(a) ≪ plain(b)

**English:** Move the bits to the left. Lean takes the number of places modulo 64 for both. -/
theorem usize_shl : plain (a <<< b) = plain a <<< plain b := usize_from _ _ (by rw [USize.toNat_shiftLeft, wide]; simp [← usize_nat])
/-- **Math:** numBits = 64 ⇒ plain(a ≫ b) = plain(a) ≫ plain(b)

**English:** Move them to the right, by any number of places. -/
theorem usize_shr : plain (a >>> b) = plain a >>> plain b := usize_from _ _ (by rw [USize.toNat_shiftRight, wide]; simp [← usize_nat])
/-- **Math:** numBits = 64 ⇒ plain(n mod 2^numBits) = n mod 2⁶⁴

**English:** A `Nat` of any size loses the same bits. -/
theorem usize_ofNat (n : Nat) : plain (USize.ofNat n) = UInt64.ofNat n := usize_from _ _ (by rw [USize.toNat_ofNat', wide]; simp)
/-- **Math:** numBits = 64 ⇒ plain(x) = x

**English:** With 64 bits, a `UInt64` always fits. -/
theorem usize_of64 (x : UInt64) : plain x.toUSize = x := usize_from _ _ (by rw [UInt64.toNat_toUSize, wide, Nat.mod_eq_of_lt (UInt64.toNat_lt x)])
end

end LeanLean.Along
