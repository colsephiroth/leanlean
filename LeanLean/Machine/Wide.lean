import LeanLean.Machine.Along

namespace LeanLean.Along

theorem usize_nat (x : USize) : x.toNat = (plain x).toNat := by show _ = x.toUInt64.toNat; simp
theorem usize_lt (x : USize) : x.toNat < 2 ^ 64 := by rw [usize_nat]; exact UInt64.toNat_lt _
theorem usize_from (x : UInt64) (y : USize) (h : y.toNat = x.toNat) : plain y = x := UInt64.toNat_inj.1 ((usize_nat y).symm.trans h)
theorem bits_small {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq with | _ h' => rw [h']; omega

section
variable (a b : USize)
theorem usize_and : plain (a &&& b) = plain a &&& plain b := usize_from _ _ (by simp [← usize_nat])
theorem usize_or : plain (a ||| b) = plain a ||| plain b := usize_from _ _ (by simp [← usize_nat])
theorem usize_xor : plain (a ^^^ b) = plain a ^^^ plain b := usize_from _ _ (by simp [← usize_nat])
theorem usize_div : plain (a / b) = plain a / plain b := usize_from _ _ (by simp [← usize_nat])
theorem usize_mod : plain (a % b) = plain a % plain b := usize_from _ _ (by simp [← usize_nat])
theorem usize_of8 (x : UInt8) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
theorem usize_of16 (x : UInt16) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
theorem usize_of32 (x : UInt32) : plain x.toUSize = x.toUInt64 := usize_from _ _ (by simp)
theorem usize_sub_small (h : b.toNat ≤ a.toNat) : plain (a - b) = plain a - plain b := usize_from _ _ (by
  have h' : plain b ≤ plain a := UInt64.le_iff_toNat_le.2 (by rw [← usize_nat, ← usize_nat]; exact h)
  rw [USize.toNat_sub_of_le a b (USize.le_iff_toNat_le.2 h), UInt64.toNat_sub_of_le _ _ h', ← usize_nat, ← usize_nat])
theorem usize_shr_small (h : b.toNat < 32) : plain (a >>> b) = plain a >>> plain b := usize_from _ _ (by
  rw [USize.toNat_shiftRight, UInt64.toNat_shiftRight, ← usize_nat, ← usize_nat, Nat.mod_eq_of_lt (show b.toNat < System.Platform.numBits by cases System.Platform.numBits_eq with | _ h' => rw [h']; omega), Nat.mod_eq_of_lt (by omega)])
theorem usize_near {n : Nat} (is : plain a = UInt64.ofNat n) (h : n < 32) : a.toNat < 32 := by
  rw [usize_nat, is, UInt64.toNat_ofNat']; omega
theorem usize_ofNatLT (n : Nat) (h : n < USize.size) : plain (USize.ofNatLT n h) = UInt64.ofNat n := usize_from _ _ (by
  have := usize_lt (USize.ofNatLT n h)
  rw [USize.toNat_ofNatLT] at this ⊢; rw [UInt64.toNat_ofNat']; omega)
theorem usize_same : plain a = plain b ↔ a = b := ⟨Along.same a b, congrArg _⟩
theorem usize_below : plain a < plain b ↔ a < b := by rw [UInt64.lt_iff_toNat_lt, USize.lt_iff_toNat_lt, ← usize_nat, ← usize_nat]
theorem usize_ofNat_small (n : Nat) (h : n < 2 ^ 32) : plain (USize.ofNat n) = UInt64.ofNat n := usize_is n h
theorem usize_of64_small (x : UInt64) (h : x.toNat < 2 ^ 32) : plain x.toUSize = x := usize_from _ _ (by
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (bits_small h)])
end

section
variable (wide : System.Platform.numBits = 64) (a b : USize)
include wide
theorem usize_add : plain (a + b) = plain a + plain b := usize_from _ _ (by rw [USize.toNat_add, wide]; simp [← usize_nat])
theorem usize_sub : plain (a - b) = plain a - plain b := usize_from _ _ (by rw [USize.toNat_sub, wide]; simp [← usize_nat, UInt64.toNat_sub])
theorem usize_mul : plain (a * b) = plain a * plain b := usize_from _ _ (by rw [USize.toNat_mul, wide]; simp [← usize_nat])
theorem usize_neg : plain (-a) = -plain a := usize_from _ _ (by rw [USize.toNat_neg, USize.size, wide]; simp [← usize_nat, UInt64.toNat_neg])
theorem usize_not : plain (~~~a) = ~~~plain a := usize_from _ _ (by rw [USize.toNat_not, USize.size, wide]; simp [← usize_nat, UInt64.toNat_not])
theorem usize_shl : plain (a <<< b) = plain a <<< plain b := usize_from _ _ (by rw [USize.toNat_shiftLeft, wide]; simp [← usize_nat])
theorem usize_shr : plain (a >>> b) = plain a >>> plain b := usize_from _ _ (by rw [USize.toNat_shiftRight, wide]; simp [← usize_nat])
theorem usize_ofNat (n : Nat) : plain (USize.ofNat n) = UInt64.ofNat n := usize_from _ _ (by rw [USize.toNat_ofNat', wide]; simp)
theorem usize_of64 (x : UInt64) : plain x.toUSize = x := usize_from _ _ (by rw [UInt64.toNat_toUSize, wide, Nat.mod_eq_of_lt (UInt64.toNat_lt x)])
theorem usize_size : USize.size = 2 ^ 64 := by rw [USize.size, wide]
end
end LeanLean.Along
