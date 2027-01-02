import LeanLean.Runtime.Core.Fractions

/-! # Layer 5: how many digits a number has

`Nat.log2 n` is the exponent of the largest power of two in n. Lean counts how often it can divide by two, and for a number of any size that would be a new number each time. This takes 63 digits at once, until
the rest fits in a register. -/

namespace LeanLean.Point
set_option linter.panic false

/-- How many digits `w` has, without the first one, and `k` more. -/
@[noinline] def digits (w : UInt64) (k : UInt64) : UInt64 := if w < 2 then k else digits (w >>> 1) (k.wrappingAdd 1)
termination_by w.toNat
decreasing_by
  rename_i h
  have : 2 ≤ w.toNat := Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k)
  rw [UInt64.toNat_shiftRight]; show w.toNat >>> 1 < _
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem digits_is (w k : UInt64) : digits w k = UInt64.ofNat (w.toNat.log2 + k.toNat) := by
  fun_induction digits w k with
  | case1 w k h =>
    have : w.toNat < 2 := UInt64.lt_iff_toNat_lt.1 h
    have : w.toNat.log2 = 0 := by rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [this, Nat.zero_add]; exact UInt64.toNat_inj.1 (by simp)
  | case2 w k h ih =>
    have : 2 ≤ w.toNat := Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k)
    have e : (w >>> 1).toNat = w.toNat / 2 ^ 1 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
    rw [ih, e, log2_half w.toNat 1 (by omega)]
    exact UInt64.toNat_inj.1 (by simp [UInt64.wrappingAdd]; omega)

/-- **Math:** ⌊log₂ n⌋ + k -/
@[noinline] def logOf (n k : Nat) : Nat := if n ≤ 0x7fffffffffffffff then k + (digits n.toUInt64 0).toNat else logOf (n >>> 63) (k + 63)
termination_by n
decreasing_by rw [Nat.shiftRight_eq_div_pow]; omega

theorem logOf_is (n k : Nat) : logOf n k = n.log2 + k := by
  fun_induction logOf n k with
  | case1 n k h =>
    have : n.log2 < 64 := by
      by_cases z : n = 0
      · rw [z]; decide
      · exact (Nat.log2_lt z).2 (by omega)
    rw [digits_is, show n.toUInt64.toNat = n from UInt64.toNat_ofNat_of_lt (show n < 2 ^ 64 by omega), show (UInt64.ofNat (n.log2 + (0 : UInt64).toNat)).toNat = n.log2 from UInt64.toNat_ofNat_of_lt (show n.log2 + 0 < 2 ^ 64 by omega), Nat.add_comm]
  | case2 n k h ih =>
    rw [ih, Nat.shiftRight_eq_div_pow, log2_half n 63 (by omega)]; omega

theorem log2_way (n : Nat) : n.log2 = logOf n 0 := (logOf_is n 0).symm

end LeanLean.Point
