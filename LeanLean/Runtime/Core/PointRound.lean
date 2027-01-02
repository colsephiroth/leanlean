import LeanLean.Runtime.Core.PointMath

/-! # Layer 5: `floor`, `ceil` and `round`, in Lean

Lean's own `x.floor` is C, and Lean says nothing about what comes out of it. So here are the three in Lean. The theorems at the end say that they're right: `floor x` is the largest whole number that isn't above x.

A `Float` has 52 bits after its first one. Those at the end stand for what comes after the point, and the exponent says how many there are. Rounding takes them away, and adds 1 in front of them if it goes up. All of that
works on the 64 bits, so no chip has to round anything, and no setting matters. -/

namespace LeanLean.Point
open Float (Model)
open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

/-! For a number from 1 to 2⁵², the exponent is from 1023 to 1074. So `k = 1075 - a >>> 52` is how many bits stand for what comes after the point, and that's 1 to 52. Lean doesn't see that by itself, and the theorems below need it
anyway. So the check for it is off here. -/

-- The comparisons in front say that the exponent is at most 1074 here.
set_option linter.panic false in
/-- The whole number below, out of the bits of a number that isn't negative. From 2⁵² on, all of them are whole. -/
@[inline] def down (a : UInt64) : UInt64 :=
  if a < 0x3ff0000000000000 then 0
  else if 0x4330000000000000 ≤ a then a
  else
    let k := (1075 : UInt64) - a >>> 52
    a >>> k <<< k

-- The comparisons in front say that the exponent is at most 1074 here.
set_option linter.panic false in
/-- The whole number above. -/
@[inline] def up (a : UInt64) : UInt64 :=
  if a = 0 then 0
  else if a < 0x3ff0000000000000 then 0x3ff0000000000000
  else if 0x4330000000000000 ≤ a then a
  else
    let k := (1075 : UInt64) - a >>> 52
    if a >>> k <<< k = a then a else a >>> k <<< k + 1 <<< k

-- The comparisons in front say that the exponent is at most 1074 here.
set_option linter.panic false in
/-- The nearest whole number, and the one above if it's exactly in the middle. -/
@[inline] def near (a : UInt64) : UInt64 :=
  if a < 0x3fe0000000000000 then 0
  else if a < 0x3ff0000000000000 then 0x3ff0000000000000
  else if 0x4330000000000000 ≤ a then a
  else
    let k := (1075 : UInt64) - a >>> 52
    (a + 1 <<< (k - 1)) >>> k <<< k

/-- **Math:** ⌊x⌋, the largest whole number that isn't above x

This is `Float.floor`, written in Lean. `floor_value` says that it's right. -/
@[noinline] def floor (x : Float) : Float :=
  if x.toBits < 0x8000000000000000 then .ofBits (down x.toBits) else .ofBits (up (x.toBits &&& 0x7fffffffffffffff) ||| 0x8000000000000000)

/-- **Math:** ⌈x⌉, the smallest whole number that isn't below x

This is `Float.ceil`, written in Lean. `ceil_value` says that it's right. -/
@[noinline] def ceil (x : Float) : Float :=
  if x.toBits < 0x8000000000000000 then .ofBits (up x.toBits) else .ofBits (down (x.toBits &&& 0x7fffffffffffffff) ||| 0x8000000000000000)

/-- **Math:** ⌊x + ½⌋ for x ≥ 0, and -⌊-x + ½⌋ for x < 0: the nearest whole number, and the one further away from 0 if it's exactly in the middle

This is `Float.round`, written in Lean. `round_value` says that it's right. -/
@[noinline] def round (x : Float) : Float :=
  if x.toBits < 0x8000000000000000 then .ofBits (near x.toBits) else .ofBits (near (x.toBits &&& 0x7fffffffffffffff) ||| 0x8000000000000000)

/-! ## What they are

A `Float` stands for a fraction, ±m · 2ᵉ, by Lean's own rules. With that, the theorems at the end say what the three functions are. -/

set_option linter.panic false

/-- m / 2ᵏ. -/
def over (m k : Nat) : Rat := (m : Rat) / ((2 ^ k : Nat) : Rat)

theorem two_pos (k : Nat) : (0 : Rat) < ((2 ^ k : Nat) : Rat) := by
  have := Nat.two_pow_pos k
  exact_mod_cast this

theorem floor_eq {q : Int} {r : Rat} (h : (q : Rat) ≤ r) (h' : r < (q : Rat) + 1) : r.floor = q := by
  refine Int.le_antisymm (Int.lt_add_one_iff.1 (Rat.floor_lt_iff.2 ?_)) (Rat.le_floor_iff.2 h)
  exact_mod_cast h'

theorem over_floor (m k : Nat) : (over m k).floor = ((m / 2 ^ k : Nat) : Int) := by
  have pos := two_pos k
  have e := Nat.div_add_mod m (2 ^ k)
  have lt := Nat.mod_lt m (Nat.two_pow_pos k)
  have e' : (m : Rat) = ((2 ^ k : Nat) : Rat) * ((m / 2 ^ k : Nat) : Rat) + ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast e.symm
  have lt' : ((m % 2 ^ k : Nat) : Rat) < ((2 ^ k : Nat) : Rat) := by exact_mod_cast lt
  have nn : (0 : Rat) ≤ ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
  unfold over
  refine floor_eq ?_ ?_
  · rw [← Rat.not_lt, Rat.div_lt_iff pos]; show ¬ _ < ((m / 2 ^ k : Nat) : Rat) * _; grind
  · rw [Rat.div_lt_iff pos]; show _ < (((m / 2 ^ k : Nat) : Rat) + 1) * _; grind

theorem over_ceil (m k : Nat) : (over m k).ceil = (((m / 2 ^ k + if m % 2 ^ k = 0 then 0 else 1 : Nat)) : Int) := by
  have pos := two_pos k
  have e := Nat.div_add_mod m (2 ^ k)
  have lt := Nat.mod_lt m (Nat.two_pow_pos k)
  have e' : (m : Rat) = ((2 ^ k : Nat) : Rat) * ((m / 2 ^ k : Nat) : Rat) + ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast e.symm
  have lt' : ((m % 2 ^ k : Nat) : Rat) < ((2 ^ k : Nat) : Rat) := by exact_mod_cast lt
  refine Int.le_antisymm (Rat.ceil_le_iff.2 ?_) (Int.le_of_sub_one_lt (Rat.lt_ceil_iff.2 ?_))
  · unfold over
    rw [← Rat.not_lt, Rat.lt_div_iff pos]; show ¬ ((m / 2 ^ k + _ : Nat) : Rat) * _ < _
    split
    · rename_i z; rw [z] at e'; rw [Nat.add_zero, e']; grind
    · rw [Rat.natCast_add]; grind
  · unfold over
    rw [Rat.lt_div_iff pos]
    split
    · rename_i z; rw [z] at e'; rw [Nat.add_zero, Rat.intCast_sub, e']; show (((m / 2 ^ k : Nat) : Rat) - 1) * _ < _; grind
    · rename_i z
      have : (0 : Rat) < ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast Nat.pos_of_ne_zero z
      rw [show (((m / 2 ^ k + 1 : Nat) : Int) - 1) = ((m / 2 ^ k : Nat) : Int) from by omega]; show ((m / 2 ^ k : Nat) : Rat) * _ < _; grind

theorem over_half (m k : Nat) : over m (k + 1) + 1 / 2 = over (m + 2 ^ k) (k + 1) := by
  have pos := two_pos k
  unfold over
  rw [Nat.pow_succ, Rat.natCast_add, Rat.natCast_mul]
  show _ = _ / (_ * 2)
  grind

theorem over_whole (m k : Nat) : over (m * 2 ^ k) k = m := by
  have pos := two_pos k
  unfold over; rw [Rat.natCast_mul]; grind

/-- What the bits of a number stand for, if that isn't negative: first m, and then the power of two. -/
def worth (a : Nat) : Rat := if 1075 ≤ a / 2 ^ 52 then ((2 ^ 52 + a % 2 ^ 52) * 2 ^ (a / 2 ^ 52 - 1075) : Nat)
  else if a / 2 ^ 52 = 0 then over a 1074 else over (2 ^ 52 + a % 2 ^ 52) (1075 - a / 2 ^ 52)

theorem worth_at (E c : Nat) (pos : 0 < E) (lt : E < 1075) (le : c ≤ 2 ^ 52) : worth (E * 2 ^ 52 + c) = over (2 ^ 52 + c) (1075 - E) := by
  unfold worth
  by_cases h : c = 2 ^ 52
  · subst h
    rw [show (E * 2 ^ 52 + 2 ^ 52) / 2 ^ 52 = E + 1 from by omega, show (E * 2 ^ 52 + 2 ^ 52) % 2 ^ 52 = 0 from by omega]
    split
    · rw [show E = 1074 from by omega]; exact (over_whole (2 ^ 52) 1).symm
    · rw [ite_eq_right (by omega)]
      rw [show 1075 - E = (1075 - (E + 1)) + 1 from by omega]
      generalize 1075 - (E + 1) = k
      have pos := two_pos k
      unfold over; rw [Nat.pow_succ 2 k, Nat.add_zero, Rat.natCast_mul (2 ^ k), ← Nat.mul_two, Rat.natCast_mul (2 ^ 52)]; show _ = _ * 2 / (_ * 2); grind
  · rw [show (E * 2 ^ 52 + c) / 2 ^ 52 = E from by omega, show (E * 2 ^ 52 + c) % 2 ^ 52 = c from by omega, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The bits of a whole number that takes away the last k. -/
theorem cut_nat (a k : UInt64) (lt : k.toNat < 64) : (a >>> k <<< k).toNat = a.toNat / 2 ^ k.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt lt, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) a.toNat_lt

theorem one_nat (k : UInt64) (lt : k.toNat < 64) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt lt, Nat.shiftLeft_eq]
  show 1 * _ % _ = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) lt)]

theorem exp_nat (a : UInt64) : (a >>> 52).toNat = a.toNat / 2 ^ 52 := by rw [UInt64.toNat_shiftRight]; show a.toNat >>> 52 = _; rw [Nat.shiftRight_eq_div_pow]

theorem after_nat (a : UInt64) (le : a.toNat / 2 ^ 52 ≤ 1075) : ((1075 : UInt64) - a >>> 52).toNat = 1075 - a.toNat / 2 ^ 52 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [exp_nat]; exact le)), exp_nat]; rfl

theorem worth_zero : worth 0 = 0 := by unfold worth over; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; grind
theorem worth_one : worth 0x3ff0000000000000 = 1 := by
  rw [show 0x3ff0000000000000 = 1023 * 2 ^ 52 + 0 from rfl, worth_at _ _ (by decide) (by decide) (by decide)]; exact over_whole 1 52

/-- Below 1, and below ½. -/
theorem worth_small {a : Nat} {n : Nat} (lt : a < (1023 - n) * 2 ^ 52) (le : n < 1022) : ∃ m k, worth a = over m k ∧ m * 2 ^ n < 2 ^ k ∧ (a = 0 ↔ m = 0) ∧ n + 1 < k := by
  unfold worth
  rw [ite_eq_right (by omega)]
  split
  · refine ⟨a, 1074, rfl, ?_, Iff.rfl, by omega⟩
    calc a * 2 ^ n < 2 ^ 52 * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos n)
      _ = 2 ^ (52 + n) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨_, _, rfl, ?_, ⟨by omega, by omega⟩, by omega⟩
    calc (2 ^ 52 + a % 2 ^ 52) * 2 ^ n < 2 ^ 53 * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos n)
      _ = 2 ^ (53 + n) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ (1075 - a / 2 ^ 52) := Nat.pow_le_pow_right (by decide) (by omega)

/-- From 2⁵² on, they're all whole. -/
theorem worth_large {a : Nat} (h : 1075 ≤ a / 2 ^ 52) : ∃ m : Nat, worth a = m := by unfold worth; rw [ite_eq_left h]; exact ⟨_, rfl⟩

/-- The bits of what's left when something gets added and the last k are 0 after that. -/
theorem split_at {a E k : Nat} (t : Nat) (e : a / 2 ^ 52 = E) (k_is : k = 1075 - E) (lo : 1023 ≤ E) (hi : E < 1075) :
    (a + t) / 2 ^ k * 2 ^ k = E * 2 ^ 52 + ((2 ^ 52 + a % 2 ^ 52 + t) / 2 ^ k * 2 ^ k - 2 ^ 52) ∧ 2 ^ 52 ≤ (2 ^ 52 + a % 2 ^ 52 + t) / 2 ^ k * 2 ^ k := by
  have up : 2 ^ 52 = 2 ^ (52 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have pos := Nat.two_pow_pos k
  have : (2 ^ 52 + a % 2 ^ 52 + t) / 2 ^ k = 2 ^ (52 - k) + (a % 2 ^ 52 + t) / 2 ^ k := by
    conv => lhs; rw [show 2 ^ 52 + a % 2 ^ 52 + t = a % 2 ^ 52 + t + 2 ^ (52 - k) * 2 ^ k from by omega]
    rw [Nat.add_mul_div_right _ _ pos, Nat.add_comm]
  have that : (a + t) / 2 ^ k = E * 2 ^ (52 - k) + (a % 2 ^ 52 + t) / 2 ^ k := by
    conv => lhs; rw [show a + t = a % 2 ^ 52 + t + E * 2 ^ (52 - k) * 2 ^ k from by rw [Nat.mul_assoc, ← up]; omega]
    rw [Nat.add_mul_div_right _ _ pos, Nat.add_comm]
  rw [this, that, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, ← up]
  omega

theorem worth_whole {a : UInt64} (lo : 1023 * 2 ^ 52 ≤ a.toNat) (hi : a.toNat < 1075 * 2 ^ 52) (up : Nat) (le : up ≤ 1) :
    worth (a.toNat / 2 ^ (1075 - a.toNat / 2 ^ 52) * 2 ^ (1075 - a.toNat / 2 ^ 52) + up * 2 ^ (1075 - a.toNat / 2 ^ 52))
      = ((2 ^ 52 + a.toNat % 2 ^ 52) / 2 ^ (1075 - a.toNat / 2 ^ 52) + up : Nat) := by
  generalize a.toNat = a at *
  have E1 : 1023 ≤ a / 2 ^ 52 := by omega
  have E2 : a / 2 ^ 52 < 1075 := by omega
  obtain ⟨s, l⟩ := split_at 0 rfl rfl E1 E2
  rw [Nat.add_zero, Nat.add_zero] at s
  rw [Nat.add_zero] at l
  have full : 2 ^ (1075 - a / 2 ^ 52) ∣ 2 ^ 53 := Nat.pow_dvd_pow 2 (by omega)
  have lt : (2 ^ 52 + a % 2 ^ 52) / 2 ^ (1075 - a / 2 ^ 52) * 2 ^ (1075 - a / 2 ^ 52) + up * 2 ^ (1075 - a / 2 ^ 52) ≤ 2 ^ 53 := by
    obtain ⟨q, hq⟩ := full
    have pos := Nat.two_pow_pos (1075 - a / 2 ^ 52)
    rw [← Nat.add_mul, hq, Nat.mul_comm _ q]
    refine Nat.mul_le_mul_right _ ?_
    have : (2 ^ 52 + a % 2 ^ 52) / 2 ^ (1075 - a / 2 ^ 52) < q := (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm, ← hq]; omega)
    omega
  rw [s, Nat.add_assoc, worth_at _ _ (by omega) E2 (by omega)]
  rw [show ∀ x y : Nat, 2 ^ 52 ≤ x → 2 ^ 52 + (x - 2 ^ 52 + y) = x + y from fun x y h => by omega, ← Nat.add_mul]
  · exact over_whole _ _
  · exact l

theorem down_floor (a : UInt64) : worth (down a).toNat = (worth a.toNat).floor := by
  unfold down
  split
  · rename_i h
    obtain ⟨m, k, w, lt, _⟩ := worth_small (n := 0) (UInt64.lt_iff_toNat_lt.1 h) (by decide)
    rw [w, over_floor, Nat.div_eq_of_lt (by omega)]; exact worth_zero
  split
  · rename_i h
    obtain ⟨m, w⟩ := worth_large (a := a.toNat) (by have := UInt64.le_iff_toNat_le.1 h; exact (Nat.le_div_iff_mul_le (by decide)).2 this)
    rw [w]; show _ = (((m : Int) : Rat).floor : Rat); rw [Rat.floor_intCast]; rfl
  · rename_i lo hi
    have lo : 1023 * 2 ^ 52 ≤ a.toNat := Nat.le_of_not_lt fun h => lo (UInt64.lt_iff_toNat_lt.2 h)
    have hi : a.toNat < 1075 * 2 ^ 52 := Nat.lt_of_not_le fun h => hi (UInt64.le_iff_toNat_le.2 h)
    have k := after_nat a (by omega)
    show worth (_ <<< _ : UInt64).toNat = _
    rw [cut_nat _ _ (by omega), k]
    have := worth_whole lo hi 0 (by decide)
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at this
    rw [this]
    unfold worth
    rw [ite_eq_right (by omega), ite_eq_right (by omega), over_floor]; rfl

theorem up_ceil (a : UInt64) : worth (up a).toNat = (worth a.toNat).ceil := by
  unfold up
  split
  · rename_i h; rw [h]; show worth 0 = (worth 0).ceil; rw [worth_zero]; rfl
  split
  · rename_i z h
    obtain ⟨m, k, w, lt, same, _⟩ := worth_small (n := 0) (UInt64.lt_iff_toNat_lt.1 h) (by decide)
    have : m ≠ 0 := fun h => z (UInt64.toNat_inj.1 (same.2 h))
    rw [w, over_ceil, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_right this]; exact worth_one
  split
  · rename_i h
    obtain ⟨m, w⟩ := worth_large (a := a.toNat) (by have := UInt64.le_iff_toNat_le.1 h; exact (Nat.le_div_iff_mul_le (by decide)).2 this)
    rw [w]; show _ = (((m : Int) : Rat).ceil : Rat); rw [Rat.ceil_intCast]; rfl
  · rename_i lo hi
    have lo : 1023 * 2 ^ 52 ≤ a.toNat := Nat.le_of_not_lt fun h => lo (UInt64.lt_iff_toNat_lt.2 h)
    have hi : a.toNat < 1075 * 2 ^ 52 := Nat.lt_of_not_le fun h => hi (UInt64.le_iff_toNat_le.2 h)
    have k := after_nat a (by omega)
    have pos := Nat.two_pow_pos (1075 - a.toNat / 2 ^ 52)
    obtain ⟨s, l⟩ := split_at (a := a.toNat) 0 rfl rfl (by omega) (by omega)
    rw [Nat.add_zero, Nat.add_zero] at s
    rw [Nat.add_zero] at l
    have e := Nat.div_add_mod (2 ^ 52 + a.toNat % 2 ^ 52) (2 ^ (1075 - a.toNat / 2 ^ 52))
    rw [Nat.mul_comm] at e
    have value : worth a.toNat = over (2 ^ 52 + a.toNat % 2 ^ 52) (1075 - a.toNat / 2 ^ 52) := by unfold worth; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show worth (if _ = a then a else _ : UInt64).toNat = _
    have same : (a >>> ((1075 : UInt64) - a >>> 52) <<< ((1075 : UInt64) - a >>> 52) = a) ↔ (2 ^ 52 + a.toNat % 2 ^ 52) % 2 ^ (1075 - a.toNat / 2 ^ 52) = 0 := by
      rw [← UInt64.toNat_inj, cut_nat _ _ (by omega), k]; omega
    split
    · rename_i h
      have h := same.1 h
      rw [value, over_ceil, ite_eq_left h, Nat.add_zero]
      conv => lhs; rw [← e, h, Nat.add_zero]
      exact over_whole _ _
    · rename_i h
      have h := mt same.2 h
      rw [value, over_ceil, ite_eq_right h]
      have := worth_whole lo hi 1 (by decide)
      rw [Nat.one_mul] at this
      rw [UInt64.toNat_add, cut_nat _ _ (by omega), one_nat _ (by omega), k, Nat.mod_eq_of_lt, this]; rfl
      have : 2 ^ (1075 - a.toNat / 2 ^ 52) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.div_mul_le_self a.toNat (2 ^ (1075 - a.toNat / 2 ^ 52))
      omega

theorem near_floor (a : UInt64) : worth (near a).toNat = (worth a.toNat + 1 / 2).floor := by
  unfold near
  split
  · rename_i h
    obtain ⟨m, k, w, lt, _, big⟩ := worth_small (n := 1) (UInt64.lt_iff_toNat_lt.1 h) (by decide)
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [w, over_half, over_floor, Nat.div_eq_of_lt (by rw [Nat.pow_succ] at *; omega)]; exact worth_zero
  split
  · rename_i z h
    have z : 1022 * 2 ^ 52 ≤ a.toNat := Nat.le_of_not_lt fun h => z (UInt64.lt_iff_toNat_lt.2 h)
    have h : a.toNat < 1023 * 2 ^ 52 := UInt64.lt_iff_toNat_lt.1 h
    have : worth a.toNat = over (2 ^ 52 + a.toNat % 2 ^ 52) (52 + 1) := by unfold worth; rw [ite_eq_right (by omega), ite_eq_right (by omega), show 1075 - a.toNat / 2 ^ 52 = 52 + 1 from by omega]
    rw [this, over_half, over_floor, show (2 ^ 52 + a.toNat % 2 ^ 52 + 2 ^ 52) / 2 ^ (52 + 1) = 1 from by omega]; exact worth_one
  split
  · rename_i h
    obtain ⟨m, w⟩ := worth_large (a := a.toNat) (by have := UInt64.le_iff_toNat_le.1 h; exact (Nat.le_div_iff_mul_le (by decide)).2 this)
    rw [w, floor_eq (q := (m : Int))]
    · rfl
    · show (m : Rat) ≤ (m : Rat) + 1 / 2; grind
    · show (m : Rat) + 1 / 2 < (m : Rat) + 1; grind
  · rename_i lo hi
    have lo : 1023 * 2 ^ 52 ≤ a.toNat := Nat.le_of_not_lt fun h => lo (UInt64.lt_iff_toNat_lt.2 h)
    have hi : a.toNat < 1075 * 2 ^ 52 := Nat.lt_of_not_le fun h => hi (UInt64.le_iff_toNat_le.2 h)
    have k := after_nat a (by omega)
    have k' : ((1075 : UInt64) - a >>> 52 - 1).toNat = 1074 - a.toNat / 2 ^ 52 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [k]; show 1 ≤ _; omega)), k]; show _ - 1 = _; omega
    obtain ⟨s, l⟩ := split_at (a := a.toNat) (2 ^ (1074 - a.toNat / 2 ^ 52)) rfl rfl (by omega) (by omega)
    have small : 2 ^ (1074 - a.toNat / 2 ^ 52) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) (by omega)
    have full : 2 ^ (1075 - a.toNat / 2 ^ 52) ∣ 2 ^ 53 := Nat.pow_dvd_pow 2 (by omega)
    have twice : 2 ^ (1075 - a.toNat / 2 ^ 52) = 2 * 2 ^ (1074 - a.toNat / 2 ^ 52) := by
      rw [show 1075 - a.toNat / 2 ^ 52 = 1074 - a.toNat / 2 ^ 52 + 1 from by omega, Nat.pow_succ']
    have lt : (2 ^ 52 + a.toNat % 2 ^ 52 + 2 ^ (1074 - a.toNat / 2 ^ 52)) / 2 ^ (1075 - a.toNat / 2 ^ 52) * 2 ^ (1075 - a.toNat / 2 ^ 52) ≤ 2 ^ 53 := by
      obtain ⟨q, hq⟩ := full
      have pos := Nat.two_pow_pos (1075 - a.toNat / 2 ^ 52)
      conv => rhs; rw [hq, Nat.mul_comm]
      refine Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 ?_))
      rw [Nat.succ_mul, Nat.mul_comm q, ← hq]; omega
    show worth (_ <<< _ : UInt64).toNat = _
    rw [cut_nat _ _ (by omega), k, UInt64.toNat_add, one_nat _ (by omega), k', Nat.mod_eq_of_lt (by omega), s, worth_at _ _ (by omega) (by omega) (by omega),
      show ∀ x : Nat, 2 ^ 52 ≤ x → 2 ^ 52 + (x - 2 ^ 52) = x from fun x h => by omega, over_whole]
    · unfold worth
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show 1075 - a.toNat / 2 ^ 52 = 1074 - a.toNat / 2 ^ 52 + 1 from by omega, over_half, over_floor]; rfl
    · exact l

/-- **Math:** ±m · 2ᵉ, as a fraction -/
def amount : UnpackedFloat → Rat
  | .finite s m e _ => ((s.apply m : Int) : Rat) * 2 ^ e
  | _ => 0

/-- What 64 bits stand for, if that's a number. -/
def valueOf (v : Word) : Rat := amount (unpack .binary64 v)

/-- **Math:** ±m · 2ᵉ, as a fraction

What x stands for, by Lean's own rules for a `Float`. Infinity and what isn't a number have none, and get 0. -/
def value (x : Float) : Rat := valueOf (bits x.toModel)

theorem power (e : Int) (m : Nat) : (m : Rat) * 2 ^ e = if 0 ≤ e then ((m * 2 ^ e.toNat : Nat) : Rat) else over m (-e).toNat := by
  split
  · rename_i h; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Rat.zpow_natCast, Int.toNat_natCast, Rat.natCast_mul, Rat.natCast_pow]; rfl
  · rename_i h; obtain ⟨n, rfl⟩ : ∃ n : Nat, e = -(n : Int) := ⟨(-e).toNat, by omega⟩
    rw [Rat.zpow_neg, Rat.zpow_natCast, Int.neg_neg, Int.toNat_natCast]; unfold over; rw [Rat.natCast_pow, Rat.div_def]; rfl

theorem value_word (v : Word) (fin : v.toNat % 2 ^ 63 < 2047 * 2 ^ 52) : valueOf v = if v.toNat < 2 ^ 63 then worth v.toNat else -worth (v.toNat % 2 ^ 63) := by
  have lt := v.isLt
  have s : (v.extractLsb' 63 1).toNat = v.toNat / 2 ^ 63 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have e : (v.extractLsb' 52 11).toNat = v.toNat % 2 ^ 63 / 2 ^ 52 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have m : (v.extractLsb' 0 52).toNat = v.toNat % 2 ^ 63 % 2 ^ 52 := by rw [BitVec.extractLsb'_toNat]; show v.toNat % 2 ^ 52 = _; omega
  have sign : Sign.ofBitVec (v.extractLsb' 63 1) = if v.toNat < 2 ^ 63 then .positive else .negative := by
    split
    · rw [show v.extractLsb' 63 1 = 0#1 from BitVec.eq_of_toNat_eq (by rw [s]; show _ = 0; omega)]; rfl
    · rw [show v.extractLsb' 63 1 = 1#1 from BitVec.eq_of_toNat_eq (by rw [s]; show _ = 1; omega)]; rfl
  have one : (1#1 ++ v.extractLsb' 0 52).toNat = 2 ^ 52 + v.toNat % 2 ^ 63 % 2 ^ 52 := by
    rw [BitVec.toNat_append, m, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]; rfl
  have signed (m : Nat) (e : Int) : (((if v.toNat < 2 ^ 63 then Sign.positive else .negative).apply m : Int) : Rat) * 2 ^ e = if v.toNat < 2 ^ 63 then (m : Rat) * 2 ^ e else -((m : Rat) * 2 ^ e) := by
    split
    · rfl
    · show ((-(m : Int) : Int) : Rat) * _ = _; rw [Rat.intCast_neg, Rat.neg_mul]; rfl
  have small (h : v.toNat < 2 ^ 63) : v.toNat = v.toNat % 2 ^ 63 := (Nat.mod_eq_of_lt h).symm
  suffices valueOf v = if v.toNat < 2 ^ 63 then worth (v.toNat % 2 ^ 63) else -worth (v.toNat % 2 ^ 63) by
    rw [this]; split
    · rename_i h; rw [Nat.mod_eq_of_lt h]
    · rfl
  unfold valueOf
  rw [unpack_is, sign]
  rw [ite_eq_right (fun z => by have := congrArg BitVec.toNat z; rw [e] at this; have : _ = 2047 := this; omega)]
  by_cases z' : v.extractLsb' 52 11 = 0#11
  · have z := congrArg BitVec.toNat z'; rw [e] at z; have z : v.toNat % 2 ^ 63 / 2 ^ 52 = 0 := z
    rw [ite_eq_left z']
    by_cases w : v.extractLsb' 0 52 = 0#52
    · rw [dite_eq_left w]
      have w := congrArg BitVec.toNat w; rw [m] at w; have w : v.toNat % 2 ^ 63 % 2 ^ 52 = 0 := w
      rw [show v.toNat % 2 ^ 63 = 0 from by omega, worth_zero]; show (0 : Rat) = _; split <;> rfl
    · rw [dite_eq_right w]
      show (((Sign.apply _ _ : Int)) : Rat) * _ = _
      have : ((v.toNat % 2 ^ 63 : Nat) : Rat) * 2 ^ (((0 : Nat) : Int) - (1023 + 52) + 1) = worth (v.toNat % 2 ^ 63) := by
        rw [power, ite_eq_right (by decide)]; unfold worth; rw [ite_eq_right (by omega), ite_eq_left z]; rfl
      rw [signed, e, m, z, show v.toNat % 2 ^ 63 % 2 ^ 52 = v.toNat % 2 ^ 63 from by omega, this]
  · have z : ¬ v.toNat % 2 ^ 63 / 2 ^ 52 = 0 := fun h => z' (BitVec.eq_of_toNat_eq (e.trans h))
    rw [ite_eq_right z']
    show (((Sign.apply _ _ : Int)) : Rat) * _ = _
    rw [signed, one, e, power]
    have : (if (0 : Int) ≤ ((v.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - (1023 + 52) then (((2 ^ 52 + v.toNat % 2 ^ 63 % 2 ^ 52) * 2 ^ (((v.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - (1023 + 52)).toNat : Nat) : Rat)
        else over (2 ^ 52 + v.toNat % 2 ^ 63 % 2 ^ 52) (-(((v.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - (1023 + 52))).toNat) = worth (v.toNat % 2 ^ 63) := by
      unfold worth
      by_cases h : 1075 ≤ v.toNat % 2 ^ 63 / 2 ^ 52
      · rw [ite_eq_left h, ite_eq_left (by omega), show (((v.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - (1023 + 52)).toNat = v.toNat % 2 ^ 63 / 2 ^ 52 - 1075 from by omega]
      · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right z, show (-(((v.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - (1023 + 52))).toNat = 1075 - v.toNat % 2 ^ 63 / 2 ^ 52 from by omega]
    rw [this]

theorem low_nat (v : UInt64) : (v &&& 0x7fffffffffffffff).toNat = v.toNat % 2 ^ 63 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem sign_nat {w : UInt64} (h : w.toNat < 2 ^ 63) : (w ||| 0x8000000000000000).toNat = 2 ^ 63 + w.toNat := by
  rw [UInt64.toNat_or, Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt h 1).symm

/-- It's infinity or no number at all if the exponent is the last one. -/
theorem finite_iff (x : Float) : x.isFinite ↔ x.toBits &&& 0x7fffffffffffffff < 0x7ff0000000000000 := by
  have lt := x.toBits.toNat_lt
  have e : ((bits x.toModel).extractLsb' 52 11).toNat = x.toBits.toNat / 2 ^ 52 % 2 ^ 11 := by rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; rfl
  show (unpack .binary64 (bits x.toModel)).isFinite = true ↔ _
  rw [UInt64.lt_iff_toNat_lt, low_nat, unpack_is]
  show _ ↔ _ < 2047 * 2 ^ 52
  split
  · rename_i h
    have h := congrArg BitVec.toNat h; rw [e] at h; have h : x.toBits.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := h
    refine ⟨fun z => ?_, fun z => by omega⟩
    split at z <;> cases z
  · rename_i h
    have h : x.toBits.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2047 := fun z => h (BitVec.eq_of_toNat_eq (e.trans z))
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    split
    · split <;> rfl
    · rfl
theorem finite_word {x : Float} (h : x.isFinite) : x.toBits &&& 0x7fffffffffffffff < 0x7ff0000000000000 := (finite_iff x).1 h

/-- What a `Float` stands for, out of its bits. -/
theorem value_bits {x : Float} (h : x.isFinite) : value x = if x.toBits < 0x8000000000000000 then worth x.toBits.toNat else -worth (x.toBits &&& 0x7fffffffffffffff).toNat := by
  have := UInt64.lt_iff_toNat_lt.1 (finite_word h)
  rw [low_nat] at *
  exact value_word _ this

/-- And a `Float` with certain bits. -/
theorem value_made (v : UInt64) (h : v &&& 0x7fffffffffffffff < 0x7ff0000000000000) :
    value (.ofBits v) = if v < 0x8000000000000000 then worth v.toNat else -worth (v &&& 0x7fffffffffffffff).toNat := by
  have small := UInt64.lt_iff_toNat_lt.1 h
  have no : ¬ NaN v.toBitVec := fun n => Nat.lt_asymm small (BitVec.lt_def.1 n)
  rw [low_nat] at *
  show valueOf (bits (model v.toBitVec)) = _
  rw [bits_model, ite_eq_right no]
  exact value_word _ small

private theorem range {a : UInt64} (lo : ¬ a < 0x3ff0000000000000) (hi : ¬ (0x4330000000000000 : UInt64) ≤ a) : 1023 * 2 ^ 52 ≤ a.toNat ∧ a.toNat < 1075 * 2 ^ 52 :=
  ⟨Nat.le_of_not_lt fun h => lo (UInt64.lt_iff_toNat_lt.2 h), Nat.lt_of_not_le fun h => hi (UInt64.le_iff_toNat_le.2 h)⟩

/-- None of the three makes infinity out of a number. -/
theorem down_small (a : UInt64) (h : a < 0x7ff0000000000000) : down a < 0x7ff0000000000000 := by
  unfold down; split
  · decide
  split
  · exact h
  · rename_i lo hi
    obtain ⟨lo, hi⟩ := range lo hi
    have k := after_nat a (by omega)
    refine UInt64.lt_iff_toNat_lt.2 ?_
    show (_ <<< _ : UInt64).toNat < 2047 * 2 ^ 52
    rw [cut_nat _ _ (by omega)]
    have := Nat.div_mul_le_self a.toNat (2 ^ ((1075 : UInt64) - a >>> 52).toNat)
    omega
theorem up_small (a : UInt64) (h : a < 0x7ff0000000000000) : up a < 0x7ff0000000000000 := by
  unfold up; split
  · decide
  split
  · decide
  split
  · exact h
  · rename_i lo hi
    obtain ⟨lo, hi⟩ := range lo hi
    have k := after_nat a (by omega)
    dsimp only; split
    · exact h
    · refine UInt64.lt_iff_toNat_lt.2 ?_
      show (_ + _ : UInt64).toNat < 2047 * 2 ^ 52
      have := Nat.div_mul_le_self a.toNat (2 ^ ((1075 : UInt64) - a >>> 52).toNat)
      have : 2 ^ ((1075 : UInt64) - a >>> 52).toNat ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [UInt64.toNat_add, cut_nat _ _ (by omega), one_nat _ (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
theorem near_small (a : UInt64) (h : a < 0x7ff0000000000000) : near a < 0x7ff0000000000000 := by
  unfold near; split
  · decide
  split
  · decide
  split
  · exact h
  · rename_i lo hi
    obtain ⟨lo, hi⟩ := range lo hi
    have k := after_nat a (by omega)
    have k' : ((1075 : UInt64) - a >>> 52 - 1).toNat = 1074 - a.toNat / 2 ^ 52 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [k]; show 1 ≤ _; omega)), k]; show _ - 1 = _; omega
    have small : 2 ^ (1074 - a.toNat / 2 ^ 52) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) (by omega)
    refine UInt64.lt_iff_toNat_lt.2 ?_
    show (_ <<< _ : UInt64).toNat < 2047 * 2 ^ 52
    rw [cut_nat _ _ (by omega), UInt64.toNat_add, one_nat _ (by omega), k', Nat.mod_eq_of_lt (by omega)]
    have := Nat.div_mul_le_self (a.toNat + 2 ^ (1074 - a.toNat / 2 ^ 52)) (2 ^ ((1075 : UInt64) - a >>> 52).toNat)
    omega

private theorem signed_value (w : UInt64) (h : w < 0x7ff0000000000000) : value (.ofBits (w ||| 0x8000000000000000)) = -worth w.toNat := by
  have h := UInt64.lt_iff_toNat_lt.1 h; change _ < 2047 * 2 ^ 52 at h
  have s := sign_nat (w := w) (by omega)
  have l : (w ||| 0x8000000000000000) &&& 0x7fffffffffffffff = w := UInt64.toNat_inj.1 (by rw [low_nat, s]; omega)
  rw [value_made _ (by rw [l]; exact UInt64.lt_iff_toNat_lt.2 h), l, ite_eq_right]
  rw [UInt64.lt_iff_toNat_lt, s]; show ¬ _ < 2 ^ 63; omega
private theorem low_same {w : UInt64} (h : w < 0x8000000000000000) : w &&& 0x7fffffffffffffff = w :=
  UInt64.toNat_inj.1 (by rw [low_nat]; exact Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.1 h))
private theorem plain_value (w : UInt64) (h : w < 0x7ff0000000000000) : value (.ofBits w) = worth w.toNat := by
  have h' : w < 0x8000000000000000 := UInt64.lt_trans h (by decide)
  rw [value_made _ (by rw [low_same h']; exact h), ite_eq_left h']
private theorem plain_small {x : Float} (h : x.isFinite) (lt : x.toBits < 0x8000000000000000) : x.toBits < 0x7ff0000000000000 := low_same lt ▸ finite_word h

/-- **Math:** floor(x) = ⌊x⌋ -/
theorem floor_value {x : Float} (h : x.isFinite) : value (floor x) = (value x).floor := by
  rw [value_bits h]; unfold floor; split
  · rename_i lt; rw [plain_value _ (down_small _ (plain_small h lt)), down_floor]
  · rw [signed_value _ (up_small _ (finite_word h)), up_ceil, Rat.ceil_eq_neg_floor_neg, Rat.intCast_neg, Rat.neg_neg]

/-- **Math:** ceil(x) = ⌈x⌉ -/
theorem ceil_value {x : Float} (h : x.isFinite) : value (ceil x) = (value x).ceil := by
  rw [value_bits h]; unfold ceil; split
  · rename_i lt; rw [plain_value _ (up_small _ (plain_small h lt)), up_ceil]
  · rw [signed_value _ (down_small _ (finite_word h)), down_floor, Rat.ceil_eq_neg_floor_neg, Rat.intCast_neg, Rat.neg_neg]

theorem worth_nonneg (a : Nat) : 0 ≤ worth a := by
  have pos (m k : Nat) : 0 ≤ over m k := by
    have := two_pos k
    have : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
    unfold over; rw [← Rat.not_lt, Rat.div_lt_iff (two_pos k)]; grind
  unfold worth; split
  · exact_mod_cast Nat.zero_le _
  · split <;> exact pos _ _

private theorem over_floor_half : ((1 / 2 : Rat)).floor = 0 := floor_eq (by show (0 : Rat) ≤ 1 / 2; grind) (by show (1 / 2 : Rat) < 0 + 1; grind)

/-- **Math:** round(x) = ⌊x + ½⌋ for x ≥ 0, and -⌊-x + ½⌋ for x < 0 -/
theorem round_value {x : Float} (h : x.isFinite) : value (round x) = if value x < 0 then -((-value x + 1 / 2).floor : Rat) else (value x + 1 / 2).floor := by
  rw [value_bits h]; unfold round; split
  · rename_i lt; rw [plain_value _ (near_small _ (plain_small h lt)), near_floor, ite_eq_right (by have := worth_nonneg x.toBits.toNat; grind)]
  · rw [signed_value _ (near_small _ (finite_word h)), near_floor, Rat.neg_neg]
    split
    · rfl
    · have z : worth (x.toBits &&& 0x7fffffffffffffff).toNat = 0 := by have := worth_nonneg (x.toBits &&& 0x7fffffffffffffff).toNat; grind
      rw [z, Rat.neg_zero, Rat.zero_add, over_floor_half]; rfl

/-- Infinity and what isn't a number stay what they are. -/
theorem not_finite {x : Float} (h : ¬ x.isFinite) : floor x = x ∧ ceil x = x ∧ round x = x := by
  rw [finite_iff, UInt64.not_lt] at h
  have same : Float.ofBits x.toBits = x := congrArg Float.ofModel (model_bits x.toModel)
  have big {a : UInt64} (b : 0x7ff0000000000000 ≤ a) : down a = a ∧ up a = a ∧ near a = a := by
    have a1 : 0x4330000000000000 ≤ a := UInt64.le_trans (by decide) b
    have a2 : ¬ a < 0x3ff0000000000000 := UInt64.not_lt.2 (UInt64.le_trans (by decide) b)
    have a3 : ¬ a < 0x3fe0000000000000 := UInt64.not_lt.2 (UInt64.le_trans (by decide) b)
    have a4 : a ≠ 0 := fun z => by rw [z] at b; exact absurd b (by decide)
    unfold down up near; rw [ite_eq_right a2, ite_eq_left a1, ite_eq_right a4, ite_eq_right a2, ite_eq_left a1, ite_eq_right a3, ite_eq_right a2, ite_eq_left a1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨d, u, n⟩ := big h
  by_cases lt : x.toBits < 0x8000000000000000
  · rw [low_same lt] at d u n
    unfold floor ceil round; rw [ite_eq_left lt, ite_eq_left lt, ite_eq_left lt, d, u, n]; exact ⟨same, same, same⟩
  · have back : x.toBits &&& 0x7fffffffffffffff ||| 0x8000000000000000 = x.toBits := by
      have := x.toBits.toNat_lt
      have : 2 ^ 63 ≤ x.toBits.toNat := Nat.le_of_not_lt fun h => lt (UInt64.lt_iff_toNat_lt.2 h)
      refine UInt64.toNat_inj.1 ?_
      rw [sign_nat (by rw [low_nat]; omega), low_nat]; omega
    unfold floor ceil round; rw [ite_eq_right lt, ite_eq_right lt, ite_eq_right lt, d, u, n, back]; exact ⟨same, same, same⟩

end LeanLean.Point
