import LeanLean.Runtime.Core.RowRoom
import LeanLean.Lint.Named

/-! # Layer 5: `/` and `%` in a register, for numbers that can be below 0

A register has no sign. Here the upper half of its numbers stands for the ones below 0, and these two functions divide them the way Lean's `Int` does: what's left is never below 0. `Whole.lean` uses them for an `Int` that
fits in 32 bits. -/

namespace LeanLean

variable {i j : Int} {n : Nat}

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

/-! ## They give what Lean gives -/

/-- **Math:** r stands for i in 64 bits with a sign -/
def Sign64 (r : UInt64) (i : Int) : Prop := (0 ≤ i ∧ i < 9223372036854775808 ∧ (r.toNat : Int) = i) ∨ (i < 0 ∧ -9223372036854775808 ≤ i ∧ (r.toNat : Int) = i + 18446744073709551616)

private theorem top {x : UInt64} : x >>> 63 = 0 ↔ x.toNat < 9223372036854775808 := below_half
private theorem none64 {x : UInt64} : x = 0 ↔ x.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
theorem minus64_is (x : UInt64) : (minus64 x).toNat = (18446744073709551616 - x.toNat) % 18446744073709551616 := by
  have := x.toNat_lt
  rw [minus64, UInt64.wrappingSub_eq, UInt64.toNat_sub]; show (18446744073709551616 - x.toNat + 0) % _ = _; rw [Nat.add_zero]
private theorem size64_is {x : UInt64} (h : Sign64 x i) : (size64 x).toNat = i.natAbs := by
  have := minus64_is x
  unfold size64; split <;> rename_i t <;> rw [top] at t <;> unfold Sign64 at h <;> omega

/-- **Math:** i / j and i mod j, by |i|, |j| and the signs -/
theorem div_mod (i j : Int) (h : j.natAbs ≠ 0) :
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

end LeanLean
