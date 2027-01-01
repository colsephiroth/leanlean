import LeanLean.Runtime.Alloc.BigSteps

/-! # Layer 5: a number of any size as text

A register can hold a number of up to 18 digits, whatever it is. So a longer one gets cut into pieces of 18 digits, from the end, and each piece is text on its own. These are ordinary functions on numbers and strings, and
they get compiled like anybody else's. -/

namespace LeanLean

open Nat in
/-- With `k` more zeros in front, the digits are the ones of `n · 10^…` and what comes behind it. -/
theorem digits_behind {n r k : Nat} (pos : 0 < n) (lt : r < 10 ^ (k + 1)) :
    toDigits 10 (n * 10 ^ (k + 1) + r) = toDigits 10 n ++ (List.replicate (k + 1 - (toDigits 10 r).length) '0' ++ toDigits 10 r) := by
  induction k generalizing r with
  | zero =>
    have lt : r < 10 := lt
    rw [toDigits_of_lt_base lt]
    show toDigits 10 (n * 10 + r) = toDigits 10 n ++ [r.digitChar]
    rw [← toDigits_of_lt_base lt, toDigits_append_toDigits (by decide) pos lt, Nat.mul_comm]
  | succ k ih =>
    have small : r / 10 < 10 ^ (k + 1) := by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact lt
    have last : r % 10 < 10 := Nat.mod_lt _ (by decide)
    have cut : n * 10 ^ (k + 1 + 1) + r = 10 * (n * 10 ^ (k + 1) + r / 10) + r % 10 := by
      rw [Nat.pow_succ 10 (k + 1), ← Nat.mul_assoc, Nat.mul_add, Nat.mul_comm _ 10]; omega
    have more : 0 < n * 10 ^ (k + 1) + r / 10 := Nat.add_pos_left (Nat.mul_pos pos (Nat.pow_pos (by decide))) _
    rw [cut, ← toDigits_append_toDigits (by decide) more last, ih small, List.append_assoc, List.append_assoc]
    congr 1
    by_cases one : r < 10
    · rw [Nat.div_eq_of_lt one, Nat.mod_eq_of_lt one, toDigits_of_lt_base one, toDigits_of_lt_base (by decide : 0 < 10)]
      simp only [List.length_singleton, Nat.add_sub_cancel]
      rw [List.replicate_succ', List.append_assoc]; rfl
    · have e : toDigits 10 r = toDigits 10 (r / 10) ++ toDigits 10 (r % 10) := by
        rw [toDigits_append_toDigits (by decide) (by omega) last]; congr 1; omega
      rw [e, List.length_append, toDigits_of_lt_base last, List.length_singleton]
      congr 2; omega

/-- **Math:** s · 0…0 · (the digits of r), with as many zeros as r is shorter than m

**English:** `m` is 1, 10, 100 and so on. -/
def padded (r m : UInt64) (s : String) : String := if r < m ∧ 1 < m then padded r (m / 10) (s ++ "0") else s ++ r.toNat.repr
termination_by m.toNat
decreasing_by
  rename_i h
  have : 1 < m.toNat := h.2
  rw [UInt64.toNat_div]; exact Nat.div_lt_self (by omega) (by decide)

theorem padded_is (k : Nat) (r m : UInt64) (s : String) (hm : m.toNat = 10 ^ k) (lt : r.toNat < 10 ^ (k + 1)) :
    padded r m s = s ++ String.ofList (List.replicate (k + 1 - (Nat.toDigits 10 r.toNat).length) '0' ++ Nat.toDigits 10 r.toNat) := by
  induction k generalizing m s with
  | zero =>
    rw [padded, ite_eq_right (fun h => by have : 1 < m.toNat := h.2; omega), Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base lt]; rfl
  | succ k ih =>
    have ten : 1 < 10 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide)
    rw [padded]
    by_cases h : r.toNat < 10 ^ (k + 1)
    · have len := (Nat.length_toDigits_le_iff (b := 10) (n := r.toNat) (k := k + 1) (by decide) (by omega)).2 h
      rw [ite_eq_left ⟨show r.toNat < m.toNat by omega, show 1 < m.toNat by omega⟩, ih (m / 10) _ (by rw [UInt64.toNat_div, hm, Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)) h,
        show k + 1 + 1 - (Nat.toDigits 10 r.toNat).length = (k + 1 - (Nat.toDigits 10 r.toNat).length) + 1 by omega, List.replicate_succ, List.cons_append, String.append_assoc,
        show ("0" : String) = String.ofList ['0'] from rfl, ← String.ofList_append]
      rfl
    · have len : ¬ (Nat.toDigits 10 r.toNat).length ≤ k + 1 := mt (Nat.length_toDigits_le_iff (by decide) (by omega)).1 h
      rw [ite_eq_right (fun e => h (by have : r.toNat < m.toNat := e.1; omega)), show k + 1 + 1 - (Nat.toDigits 10 r.toNat).length = 0 by omega]
      exact congrArg _ Nat.repr_eq_ofList_toDigits

/-- **Math:** (the digits of n) · s -/
def textBefore (n : Nat) (s : String) : String :=
  if n < 1000000000000000000 then (UInt64.ofNat n).toNat.repr ++ s
  else textBefore (n / 1000000000000000000) (padded (.ofNat (n % 1000000000000000000)) 100000000000000000 "" ++ s)
termination_by n
decreasing_by omega

/-- **Math:** the digits of n

**English:** the same as Lean's own `Nat.repr`, 18 digits at a time. -/
@[noinline] def bigText (n : Nat) : String :=
  if n < 1000000000000000000 then (UInt64.ofNat n).toNat.repr else textBefore n ""

/-- The last 18 digits, and the ones in front of them. -/
theorem repr_cut {n : Nat} (h : ¬ n < 1000000000000000000) : n.repr = (n / 1000000000000000000).repr ++ padded (.ofNat (n % 1000000000000000000)) 100000000000000000 "" := by
  have small : (UInt64.ofNat (n % 1000000000000000000)).toNat = n % 1000000000000000000 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [padded_is 17 _ _ _ rfl (by rw [small]; show _ < 1000000000000000000; omega), small, String.empty_append, Nat.repr_eq_ofList_toDigits, Nat.repr_eq_ofList_toDigits, ← String.ofList_append,
    ← digits_behind (k := 17) (by omega) (show _ < 1000000000000000000 by omega)]
  congr 2; show n = n / 1000000000000000000 * 1000000000000000000 + _; omega

theorem textBefore_is (n : Nat) (s : String) : textBefore n s = n.repr ++ s := by
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [textBefore]
    split
    · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · next h => rw [ih _ (by omega), repr_cut h, String.append_assoc]

theorem nat_repr (n : Nat) : n.repr = bigText n := by
  rw [bigText]
  split
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rw [textBefore_is, String.append_empty]

/-! ## The lowest word -/

-- It's Lean's own `UInt64.ofNat`, so whoever wrote that gets just that.
set_option linter.panic false in
/-- `UInt64.ofNat n`, for a number that isn't in a register. -/
def lowOf (n : Nat) : UInt64 := .ofNat n
theorem low_of (n : Nat) : UInt64.ofNat n = lowOf n := rfl
theorem low_got {n : Nat} {x : Word} (h : x.toNat = n % 2 ^ 64) : lowOf n = UInt64.ofBitVec x := UInt64.toNat_inj.1 (by rw [lowOf, UInt64.toNat_ofNat']; exact h.symm)
theorem low_u32 (n : Nat) : UInt32.ofNat n = (UInt64.ofNat n).toUInt32 := UInt32.toNat_inj.1 (by simp)
theorem low_u16 (n : Nat) : UInt16.ofNat n = (UInt64.ofNat n).toUInt16 := UInt16.toNat_inj.1 (by simp)
theorem low_u8 (n : Nat) : UInt8.ofNat n = (UInt64.ofNat n).toUInt8 := UInt8.toNat_inj.1 (by simp)

end LeanLean
