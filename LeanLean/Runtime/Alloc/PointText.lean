import LeanLean.Runtime.Alloc.PointWhole
import LeanLean.Runtime.Core.PointRound

/-! # Layer 5: writing out a `Float`, in Lean

Lean's own `toString x` is C, and Lean says nothing about what comes out of it. So here it is in Lean. It writes the number with six digits after the point, and that's the one with six digits that's nearest to x: `millionths_is` says
so. However large x is, all the digits in front of the point are there, up to 309 of them. -/

namespace LeanLean.Point

-- `nearest` never divides by 0 here, because 2ᵏ is at least 1.
set_option linter.panic false in
/-- **Math:** m / 2ᵏ, rounded to the nearest whole number, and to the even one if it's exactly in the middle -/
@[noinline] def nearestTo (m k : Nat) : Nat := nearest m (2 ^ k)

/-- The 53 digits of a number, out of its bits without the sign. The first one is a 1 that isn't written down, unless the exponent is the smallest. -/
@[noinline] def digitsOf (a : UInt64) : UInt64 := if a < 0x10000000000000 then a else a &&& 0xfffffffffffff ||| 0x10000000000000

-- The comparison in front says that neither goes below 0.
set_option linter.panic false in
/-- **Math:** |x| · 10⁶, rounded to the nearest whole number, and to the even one if it's exactly in the middle

`a` are the bits of x without the sign. -/
@[noinline] def millionths (a : UInt64) : Nat :=
  let m := (digitsOf a).toNat * 1000000
  let e := a >>> 52
  if 1075 ≤ e then zeros m (e - 1075).toNat else if e = 0 then nearestTo m 1074 else nearestTo m (1075 - e).toNat

/-- The zeros that are missing in front of n, if it should have six digits. -/
@[noinline] def zerosBefore (n : Nat) : String := if n < 10 then ".00000" else if n < 100 then ".0000" else if n < 1000 then ".000" else if n < 10000 then ".00" else if n < 100000 then ".0" else "."

/-- **Math:** n / 10⁶, with six digits after the point -/
@[noinline] def withPoint (n : Nat) : String := (n / 1000000).repr ++ zerosBefore (n % 1000000) ++ (n % 1000000).repr

/-- The text for a number that isn't below 0, out of its bits. -/
@[noinline] def textOf (a : UInt64) : String := if 0x7ff0000000000000 ≤ a then "inf" else withPoint (millionths a)

/-- x as text, with six digits after the point. This is `Float.toString`, written in Lean. -/
@[noinline] def text (x : Float) : String :=
  let v := x.toBits
  if v = 0x7ff8000000000000 then "NaN" else if v < 0x8000000000000000 then textOf v else "-" ++ textOf (v &&& 0x7fffffffffffffff)

/-! ## The digits are the nearest ones -/

set_option linter.panic false

/-- What `nearest` gives is at most ½ away. -/
theorem nearest_close (m k : Nat) : over m k - 1 / 2 ≤ nearest m (2 ^ k) ∧ (nearest m (2 ^ k) : Rat) ≤ over m k + 1 / 2 := by
  have pos := two_pos k
  have e := Nat.div_add_mod m (2 ^ k)
  have lt := Nat.mod_lt m (Nat.two_pow_pos k)
  have e' : (m : Rat) = ((2 ^ k : Nat) : Rat) * ((m / 2 ^ k : Nat) : Rat) + ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast e.symm
  have o : over m k * ((2 ^ k : Nat) : Rat) = m := by unfold over; grind
  unfold nearest
  split
  · rename_i h
    have up : ((2 ^ k : Nat) : Rat) ≤ 2 * ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast (show 2 ^ k ≤ 2 * (m % 2 ^ k) by omega)
    have lt : ((m % 2 ^ k : Nat) : Rat) < ((2 ^ k : Nat) : Rat) := by exact_mod_cast lt
    rw [Rat.natCast_add]
    constructor
    · refine Rat.le_of_mul_le_mul_right (c := ((2 ^ k : Nat) : Rat)) ?_ pos
      rw [Rat.sub_eq_add_neg, Rat.add_mul, o, Rat.add_mul]; grind
    · refine Rat.le_of_mul_le_mul_right (c := ((2 ^ k : Nat) : Rat)) ?_ pos
      rw [Rat.add_mul, Rat.add_mul, o]; grind
  · rename_i h
    have down : 2 * ((m % 2 ^ k : Nat) : Rat) ≤ ((2 ^ k : Nat) : Rat) := by exact_mod_cast (show 2 * (m % 2 ^ k) ≤ 2 ^ k by omega)
    have nn : (0 : Rat) ≤ ((m % 2 ^ k : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
    rw [Nat.add_zero]
    constructor
    · refine Rat.le_of_mul_le_mul_right (c := ((2 ^ k : Nat) : Rat)) ?_ pos
      rw [Rat.sub_eq_add_neg, Rat.add_mul, o]; grind
    · refine Rat.le_of_mul_le_mul_right (c := ((2 ^ k : Nat) : Rat)) ?_ pos
      rw [Rat.add_mul, o]; grind

theorem over_times (m c k : Nat) : over (m * c) k = over m k * c := by unfold over; rw [Rat.natCast_mul]; have := two_pos k; grind

theorem millionths_eq (a : UInt64) : millionths a = if 1075 ≤ a.toNat / 2 ^ 52 then ((digitsOf a).toNat * 1000000) <<< (a.toNat / 2 ^ 52 - 1075)
    else nearest ((digitsOf a).toNat * 1000000) (2 ^ (1075 - max (a.toNat / 2 ^ 52) 1)) := by
  have e : (a >>> 52).toNat = a.toNat / 2 ^ 52 := exp_nat a
  have c : (1075 : UInt64) ≤ a >>> 52 ↔ 1075 ≤ a.toNat / 2 ^ 52 := by rw [UInt64.le_iff_toNat_le, e]; rfl
  have k : 1075 ≤ a.toNat / 2 ^ 52 → (a >>> 52 - 1075).toNat = a.toNat / 2 ^ 52 - 1075 := fun h => by rw [UInt64.toNat_sub_of_le _ _ (c.2 h), e, show (1075 : UInt64).toNat = 1075 from rfl]
  have k' : ¬ 1075 ≤ a.toNat / 2 ^ 52 → (if a >>> 52 = 0 then (1074 : UInt64) else (1075 : UInt64) - a >>> 52).toNat = 1075 - max (a.toNat / 2 ^ 52) 1 := fun h => by
    by_cases z : a.toNat / 2 ^ 52 = 0
    · rw [ite_eq_left (show a >>> 52 = 0 from UInt64.toNat_inj.1 (e.trans z)), z]; decide
    · rw [ite_eq_right (fun y => z (e.symm.trans (congrArg UInt64.toNat y))), after_nat a (by omega), Nat.max_eq_left (by omega)]
  have open_ : millionths a = if (1075 : UInt64) ≤ a >>> 52 then zeros ((digitsOf a).toNat * 1000000) (a >>> 52 - 1075).toNat
    else nearestTo ((digitsOf a).toNat * 1000000) (if a >>> 52 = 0 then (1074 : UInt64) else (1075 : UInt64) - a >>> 52).toNat := by
    unfold millionths; dsimp only; repeat' split
    all_goals rfl
  rw [open_]
  by_cases h : 1075 ≤ a.toNat / 2 ^ 52
  · rw [ite_eq_left h, ite_eq_left (c.2 h), k h, zeros]
  · rw [ite_eq_right h, ite_eq_right (mt c.1 h), k' h, nearestTo]

/-- **Math:** |a · 10⁶ - millionths(a)| ≤ ½ -/
theorem millionths_close (a : UInt64) : worth a.toNat * 1000000 - 1 / 2 ≤ millionths a ∧ (millionths a : Rat) ≤ worth a.toNat * 1000000 + 1 / 2 := by
  have lt := a.toNat_lt
  have e : (a >>> 52).toNat = a.toNat / 2 ^ 52 := exp_nat a
  have m : (a &&& 0xfffffffffffff ||| 0x10000000000000).toNat = 2 ^ 52 + a.toNat % 2 ^ 52 := by
    rw [UInt64.toNat_or, UInt64.toNat_and, show (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 52, Nat.or_comm]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 52) (Nat.mod_lt _ (by decide)) 1).symm
  have size : (digitsOf a).toNat = if a.toNat / 2 ^ 52 = 0 then a.toNat else 2 ^ 52 + a.toNat % 2 ^ 52 := by
    unfold digitsOf
    by_cases h : a < 0x10000000000000
    · have h' : a.toNat < 2 ^ 52 := UInt64.lt_iff_toNat_lt.1 h
      rw [ite_eq_left h, ite_eq_left (by omega)]
    · have h' : ¬ a.toNat < 2 ^ 52 := fun z => h (UInt64.lt_iff_toNat_lt.2 z)
      rw [ite_eq_right h, ite_eq_right (by omega), m]
  have close (m k : Nat) := nearest_close (m * 1000000) k
  simp only [over_times] at close
  rw [millionths_eq, size]
  unfold worth
  by_cases big : 1075 ≤ a.toNat / 2 ^ 52
  · rw [ite_eq_left big, ite_eq_left big, ite_eq_right (by omega), Nat.shiftLeft_eq, Nat.mul_right_comm, Rat.natCast_mul _ 1000000]
    constructor
    · show _ * (1000000 : Rat) - 1 / 2 ≤ _ * (1000000 : Rat); grind
    · show _ * (1000000 : Rat) ≤ _ * (1000000 : Rat) + 1 / 2; grind
  · rw [ite_eq_right big, ite_eq_right big]
    by_cases z : a.toNat / 2 ^ 52 = 0
    · rw [ite_eq_left z, ite_eq_left z, z, show 1075 - max 0 1 = 1074 from rfl]; exact close _ 1074
    · rw [ite_eq_right z, ite_eq_right z, Nat.max_eq_left (by omega)]; exact close _ _

/-- **Math:** | |x| · 10⁶ - millionths(x) | ≤ ½

So the text says the number with six digits after the point that's nearest to x. -/
theorem millionths_is {x : Float} (h : x.isFinite) :
    (if value x < 0 then -value x else value x) * 1000000 - 1 / 2 ≤ millionths (x.toBits &&& 0x7fffffffffffffff) ∧
      (millionths (x.toBits &&& 0x7fffffffffffffff) : Rat) ≤ (if value x < 0 then -value x else value x) * 1000000 + 1 / 2 := by
  have : (if value x < 0 then -value x else value x) = worth (x.toBits &&& 0x7fffffffffffffff).toNat := by
    have n := worth_nonneg (x.toBits &&& 0x7fffffffffffffff).toNat
    rw [value_bits h]
    split
    · rename_i lt
      have : x.toBits &&& 0x7fffffffffffffff = x.toBits := UInt64.toNat_inj.1 (by rw [low_nat]; exact Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.1 lt))
      rw [this] at n ⊢; rw [ite_eq_right (by grind)]
    · split
      · rw [Rat.neg_neg]
      · grind
  rw [this]; exact millionths_close _

end LeanLean.Point
