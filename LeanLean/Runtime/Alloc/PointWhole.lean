import LeanLean.Runtime.Core.Fractions
import LeanLean.Runtime.Alloc.Whole
import LeanLean.Runtime.Alloc.BigText
import LeanLean.Runtime.Alloc.Log

/-! # Layer 5: a whole number of any size as a `Float`

The chip turns a number below 2⁶³ into a `Float` by itself. A larger one is in memory. So this takes its first 64 digits, writes down if there's a 1 behind those, and puts the bits together. Numbers like
`1.5e300` go the same way, after multiplying or dividing by a power of ten.

These are ordinary functions, and the theorems that end in `_way` say that each gives exactly what Lean's own gives. -/

namespace LeanLean.Point
open Float (Model)
open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

-- It can go past 64 bits for any `base`, but `ends_is` is about those where it doesn't.
set_option linter.panic false in
/-- The bits of a number, if `w` has 11 digits too many and the exponent comes with `base`. -/
@[noinline] def ends (w base : UInt64) : UInt64 :=
  if 0x400 < w &&& 0x7ff ∨ w &&& 0x7ff = 0x400 ∧ w >>> 11 &&& 1 = 1 then base + w >>> (11 : UInt64) + 1 else base + w >>> (11 : UInt64)

theorem ends_is (w base : UInt64) (p : Nat) (hp : p < 2046) (hb : base.toNat = p * 2 ^ 52) : (ends w base).toNat = p * 2 ^ 52 + nearest w.toNat (2 ^ 11) := by
  have := w.toNat_lt
  have up := up_is w
  unfold roundsUp at up
  have h1 : (base + w >>> (11 : UInt64)).toNat = p * 2 ^ 52 + w.toNat / 2 ^ 11 := by rw [UInt64.toNat_add, high, hb]; omega
  have eq : (2 ^ 11 < 2 * (w.toNat % 2 ^ 11) ∨ 2 * (w.toNat % 2 ^ 11) = 2 ^ 11 ∧ w.toNat / 2 ^ 11 % 2 = 1) ↔ 2 ^ 10 < w.toNat % 2 ^ 11 ∨ w.toNat % 2 ^ 11 = 2 ^ 10 ∧ w.toNat / 2 ^ 11 % 2 = 1 := by omega
  unfold ends nearest
  split
  · rename_i h; rw [ite_eq_left (eq.2 (up.1 h)), UInt64.toNat_add, h1]; show (_ + 1) % 2 ^ 64 = _; omega
  · rename_i h; rw [ite_eq_right (mt eq.1 (mt up.2 h)), h1]; rfl

/-! Each of these is small, so that each gets machine code of its own. Numbers of any size are in memory, and one function with all of it would be very long. -/

/-- What's left of `q` without its last `k` digits. From 2⁶³ on, a number is in memory, and `lowOf` gets it from there. -/
@[noinline] def cutAt (q k : Nat) : UInt64 := lowOf (q >>> k)
/-- Is one of the last `k` digits of `q` a 1? -/
@[noinline] def more (q k : Nat) : Bool := q % 2 ^ k != 0
@[noinline] def marked (w : UInt64) (rest : Bool) : UInt64 := if rest then w ||| 1 else w
-- Below 0, this stays at 0 on purpose: then the exponent is the smallest one.
set_option linter.panic false in
/-- s - t, and 0 if t is larger -/
@[noinline] def less (s t : Nat) : Nat := s - t
@[noinline] def placed (q k : Nat) (rest : Bool) (base : UInt64) : UInt64 := ends (marked (marked (cutAt q k) (more q k)) rest) base
/-- The exponent, as it goes into the bits. From 2046 on, the number is too large. -/
@[noinline] def exponent (q s : Nat) : UInt64 :=
  let p := less (logOf q 1022) s
  if p < 2046 then p.toUInt64 else 2046
@[noinline] def withExponent (q : Nat) (rest : Bool) (s : Nat) (p : UInt64) : UInt64 :=
  if p = 2046 then 0x7ff0000000000000 else placed q (less (p.toNat + s) 1085) rest (p <<< (52 : UInt64))

/-- **Math:** the bits of q · 2⁻ˢ, rounded. `rest` says if there was more behind q. -/
@[noinline] def fitted (q : Nat) (rest : Bool) (s : Nat) : UInt64 := withExponent q rest s (exponent q s)

theorem fitted_eq (q : Nat) (rest : Bool) (s p : Nat) (hp : q.log2 + 1022 - s = p) : fitted q rest s =
    if 2046 ≤ p then 0x7ff0000000000000
    else ends (if rest || q % 2 ^ (p + s - 1085) != 0 then (q >>> (p + s - 1085)).toUInt64 ||| 1 else (q >>> (p + s - 1085)).toUInt64) (p.toUInt64 <<< 52) := by
  have e : exponent q s = if p < 2046 then p.toUInt64 else 2046 := by unfold exponent less; rw [logOf_is, hp]
  unfold fitted withExponent
  rw [e]
  by_cases h : 2046 ≤ p
  · rw [ite_eq_right (c := p < 2046) (by omega), ite_eq_left rfl, ite_eq_left h]
  · have t : p.toUInt64.toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 by omega)
    have ne : p.toUInt64 ≠ 2046 := fun z => by have := congrArg UInt64.toNat z; rw [t] at this; exact h (Nat.le_of_eq this.symm)
    rw [ite_eq_left (c := p < 2046) (by omega), ite_eq_right ne, ite_eq_right h, t]
    unfold placed less marked more cutAt lowOf
    cases rest <;> cases (q % 2 ^ (p + s - 1085) != 0)
    · rfl
    · rfl
    · rfl
    · refine congrArg (ends · _) ?_
      show _ ||| 1 ||| 1 = _ ||| 1
      rw [UInt64.or_assoc]; rfl

theorem fitted_is (a d s : Nat) (pos : 0 < d) (big : 2 ^ 63 ≤ a / d) : (fitted (a / d) (a % d != 0) s).toNat =
    if 2046 ≤ place (a / d) (-(s : Int)) + 1074 then 0x7ff0000000000000
    else (place (a / d) (-(s : Int)) + 1074).toNat * 2 ^ 52 + nearest a (d * 2 ^ (place (a / d) (-(s : Int)) - -(s : Int)).toNat) := by
  have l : 63 ≤ (a / d).log2 := (Nat.le_log2 (by omega)).2 big
  have hp : place (a / d) (-(s : Int)) = max (((a / d).log2 : Int) + 1 + -s - 53) (-1074) := rfl
  obtain ⟨p, p0⟩ : ∃ p, (a / d).log2 + 1022 - s = p := ⟨_, rfl⟩
  obtain ⟨k, k0⟩ : ∃ k, p + s - 1085 = k := ⟨_, rfl⟩
  have t : place (a / d) (-(s : Int)) = (p : Int) - 1074 := by omega
  have n : (place (a / d) (-(s : Int)) - -(s : Int)).toNat = k + (9 + 2) := by omega
  rw [n, t]
  rw [fitted_eq _ _ _ p p0, k0]
  by_cases o : 2046 ≤ p
  · rw [ite_eq_left o, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right o, ite_eq_right (c := 2046 ≤ (p : Int) - 1074 + 1074) (by omega), show ((p : Int) - 1074 + 1074).toNat = p from by omega]
    have small : a / d / 2 ^ k < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    have w : ((a / d) >>> k).toUInt64.toNat = a / (d * 2 ^ k) := by
      rw [Nat.shiftRight_eq_div_pow, ← Nat.div_div_eq_div_mul]; exact UInt64.toNat_ofNat_of_lt small
    have wl : (if a % d != 0 || a / d % 2 ^ k != 0 then ((a / d) >>> k).toUInt64 ||| 1 else ((a / d) >>> k).toUInt64).toNat = last (a / (d * 2 ^ k)) (a % (d * 2 ^ k) != 0) := by
      rw [rest_more _ _ _ pos]; unfold last; split
      · rw [UInt64.toNat_or, w]; rfl
      · exact w
    rw [ends_is _ _ p (by omega), wl, Nat.pow_add 2 k, ← Nat.mul_assoc, nearest_last _ _ _ (Nat.mul_pos pos (Nat.two_pow_pos k))]
    rw [UInt64.toNat_shiftLeft, show p.toUInt64.toNat = p from UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 by omega)]
    show p <<< 52 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; omega

/-- What Lean's calculation rounds, and what ours does, is the same number: a · 2ᵉ / d. -/
theorem same_round (m : Nat) (e : Int) (acc : Accuracy) (a d s j : Nat) (pos : 0 < d) (hm : m = a / d) (h : ExtendedMantissa.ofMantissaAndAccuracy m acc = part a d)
    (up : e ≤ place m e) (big : 2 ^ 63 ≤ a * 2 ^ j / d) (hj : e - j = -(s : Int)) (ne : m ≠ 0 ∨ e ≤ -1022) :
    (fitted (a * 2 ^ j / d) (a * 2 ^ j % d != 0) s).toNat = (pack .binary64 (roundWithAccuracy .binary64 .positive m e acc)).toNat := by
  have pl := place_zeros a d j e (hm ▸ ne)
  rw [hj, ← hm] at pl
  rw [fitted_is _ _ _ pos big, round_is m e acc a d pos hm h up, pl]
  refine congrArg (fun x : Nat => if 2046 ≤ place m e + 1074 then 0x7ff0000000000000 else (place m e + 1074).toNat * 2 ^ 52 + x) ?_
  rw [show (place m e - -(s : Int)).toNat = (place m e - e).toNat + j from by omega, Nat.pow_add, ← Nat.mul_assoc, nearest_zeros _ _ _ (Nat.mul_pos pos (Nat.two_pow_pos _)) (Nat.two_pow_pos j)]

@[noinline] def tenTimes (e : Nat) : Nat := 10 ^ e
@[noinline] def zeros (m k : Nat) : Nat := m <<< k
/-- **Math:** the bits of n / d · 2⁻ˢ -/
@[noinline] def divided (n d s : Nat) : UInt64 := if 0 < d then fitted (n / d) (n % d != 0) s else 0
@[noinline] def tooSmall (m e : Nat) : Bool := logOf m 2048 < e

/-- **Math:** the bits of m · 10ᵉ, or of m / 10ᵉ -/
@[noinline] def scientific (m : Nat) (below : Bool) (e : Nat) : UInt64 :=
  if m = 0 then 0
  else if below && e != 0 then if tooSmall m e then 0 else divided (zeros m (4 * e + 64)) (tenTimes e) (4 * e + 64)
  else if 2048 < e then 0x7ff0000000000000
  else fitted (zeros (m * tenTimes e) 64) false 64

theorem scientific_up (m e : Nat) : (if m = 0 then (0 : UInt64) else if 2048 < e then 0x7ff0000000000000 else fitted ((m * 10 ^ e) <<< 64) false 64).toNat = (bits (Model.ofScientific m (e : Int))).toNat := by
  show _ = (pack .binary64 (UnpackedFloat.ofScientific .binary64 m (e : Int))).toNat
  unfold UnpackedFloat.ofScientific
  split
  · rfl
  · rename_i z
    have two : (2 : Int) ^ Format.binary64.exponentBits = 2048 := rfl
    rw [two]
    split
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      show _ = (pack .binary64 (roundWithAccuracy .binary64 .positive ((m <<< 53) * 10 ^ (e : Int).toNat) (-53) .exact)).toNat
      rw [Int.toNat_natCast, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_right_comm m (2 ^ 53)]
      have qpos : 0 < m * 10 ^ e := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      generalize m * 10 ^ e = q at *
      obtain ⟨Q, hQ⟩ : ∃ Q : Nat, q * 2 ^ 53 = Q := ⟨_, rfl⟩
      have lQ : Q.log2 = q.log2 + 53 := by
        rw [← hQ, log2_half (q * 2 ^ 53) 53 (by rw [Nat.mul_div_cancel _ (by decide)]; omega), Nat.mul_div_cancel _ (by decide)]
      have := same_round Q (-53) .exact Q 1 64 11 (by decide) (by rw [Nat.div_one]) (part_one Q)
        (by unfold place; omega)
        (by rw [Nat.div_one]; omega) (by omega) (.inl (by omega))
      rw [Nat.div_one, Nat.mod_one, show Q * 2 ^ 11 = q * 2 ^ 64 from by rw [← hQ, Nat.mul_assoc]] at this
      rw [hQ]; exact this

theorem scientific_down (m e : Nat) (e0 : e ≠ 0) :
    (if m = 0 then (0 : UInt64) else if 2048 + m.log2 < e then 0 else fitted ((m <<< (4 * e + 64)) / 10 ^ e) ((m <<< (4 * e + 64)) % 10 ^ e != 0) (4 * e + 64)).toNat = (bits (Model.ofScientific m (-(e : Int)))).toNat := by
  show _ = (pack .binary64 (UnpackedFloat.ofScientific .binary64 m (-(e : Int)))).toNat
  unfold UnpackedFloat.ofScientific
  split
  · rfl
  · rename_i z
    have two : (2 : Int) ^ Format.binary64.exponentBits = 2048 := rfl
    rw [two, ite_eq_right (c := -(e : Int) > 2048) (by omega)]
    split
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [show (- -(e : Int)).toNat = e from by omega]
      have D : 0 < 10 ^ e := Nat.pow_pos (by decide)
      have D4 : 10 ^ e < 2 ^ (4 * e) := by rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left (by decide) e0
      have lD : (10 ^ e).log2 < 4 * e := (Nat.log2_lt (by omega)).2 D4
      show _ = (pack .binary64 (roundWithAccuracy .binary64 .positive (divCore .binary64 m 0 (10 ^ e) 0).1 (divCore .binary64 m 0 (10 ^ e) 0).2.1 (divCore .binary64 m 0 (10 ^ e) 0).2.2)).toNat
      generalize 10 ^ e = d at *
      obtain ⟨g, hg⟩ : ∃ g : Int, min ((0 : Int) - 0) (max (((m.log2 : Int) + 1 + 0 - (((d.log2 : Nat) : Int) + 1 + 0)) - 53) (-1074)) = g := ⟨_, rfl⟩
      have core : divCore .binary64 m 0 d 0 = (m * 2 ^ (0 - 0 - g : Int).toNat / d, g, accuracyOfFraction (m * 2 ^ (0 - 0 - g : Int).toNat % d) d) := by
        rw [← Nat.shiftLeft_eq, ← hg]; rfl
      rw [core]; dsimp only
      obtain ⟨h, hh⟩ : ∃ h, (0 - 0 - g : Int).toNat = h := ⟨_, rfl⟩
      rw [hh]
      have gh : g = -(h : Int) := by omega
      have large : h ≠ 1074 → 2 ^ 52 ≤ m * 2 ^ h / d := fun ne => by
        rw [Nat.le_div_iff_mul_le D]
        have a : 2 ^ m.log2 ≤ m := Nat.log2_self_le z
        have b : d < 2 ^ (d.log2 + 1) := Nat.lt_log2_self
        calc 2 ^ 52 * d ≤ 2 ^ 52 * 2 ^ (d.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt b)
          _ = 2 ^ (52 + (d.log2 + 1)) := (Nat.pow_add ..).symm
          _ ≤ 2 ^ (m.log2 + h) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ m.log2 * 2 ^ h := Nat.pow_add ..
          _ ≤ m * 2 ^ h := Nat.mul_le_mul_right _ a
      have := same_round (m * 2 ^ h / d) g (accuracyOfFraction (m * 2 ^ h % d) d) (m * 2 ^ h) d (4 * e + 64) (4 * e + 64 - h) D rfl (part_of _ _ D)
        (by
          unfold place
          by_cases c : h = 1074
          · omega
          · have := (Nat.le_log2 (n := m * 2 ^ h / d) (k := 52) (by have := large c; omega)).2 (large c)
            omega)
        (by
          rw [Nat.mul_assoc, ← Nat.pow_add, show h + (4 * e + 64 - h) = 4 * e + 64 from by omega, Nat.le_div_iff_mul_le D]
          calc 2 ^ 63 * d ≤ 2 ^ 64 * 2 ^ (4 * e) := Nat.mul_le_mul (by decide) (Nat.le_of_lt D4)
            _ = 1 * 2 ^ (4 * e + 64) := by rw [← Nat.pow_add, Nat.one_mul, Nat.add_comm]
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega))
        (by omega)
        (by by_cases c : h = 1074
            · exact .inr (by omega)
            · exact .inl (by have := large c; omega))
      rw [Nat.mul_assoc, ← Nat.pow_add, show h + (4 * e + 64 - h) = 4 * e + 64 from by omega, ← Nat.shiftLeft_eq] at this
      exact this

theorem scientific_is (m : Nat) (below : Bool) (e : Nat) : (scientific m below e).toBitVec = bits (Model.ofScientific m (if below then Int.negOfNat e else Int.ofNat e)) := by
  refine BitVec.eq_of_toNat_eq ?_
  show (scientific m below e).toNat = _
  cases below with
  | false => exact scientific_up m e
  | true =>
    cases e with
    | zero => unfold scientific; rw [ite_eq_right (c := (true && 0 != 0) = true) (by decide)]; exact scientific_up m 0
    | succ e =>
      have small : (tooSmall m (e + 1) = true) = (2048 + m.log2 < e + 1) := by unfold tooSmall; rw [logOf_is, Nat.add_comm]; exact decide_eq_true_eq
      have d : divided (zeros m (4 * (e + 1) + 64)) (tenTimes (e + 1)) (4 * (e + 1) + 64) =
          fitted ((m <<< (4 * (e + 1) + 64)) / 10 ^ (e + 1)) ((m <<< (4 * (e + 1) + 64)) % 10 ^ (e + 1) != 0) (4 * (e + 1) + 64) := ite_eq_left (Nat.pow_pos (by decide))
      unfold scientific
      rw [d]; simp only [small]
      exact scientific_down m (e + 1) (by omega)

/-- **Math:** the bits of n -/
theorem fitted_ofNat (n : Nat) (big : 2 ^ 63 ≤ n) : (fitted n false 0).toBitVec = bits (Model.ofScientific n 0) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [← show ((0 : Nat) : Int) = 0 from rfl, ← scientific_up, ite_eq_right (by omega), ite_eq_right (by decide), Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq]
  show (fitted n false 0).toNat = _
  have a := fitted_is n 1 0 (by decide) (by rw [Nat.div_one]; exact big)
  have b := fitted_is (n * 2 ^ 64) 1 64 (by decide) (by rw [Nat.div_one]; omega)
  have pl := place_zeros n 1 64 0 (.inl (by rw [Nat.div_one]; omega))
  rw [Nat.div_one, Nat.mod_one] at a b
  rw [Nat.div_one, Nat.div_one] at pl
  refine a.trans (.trans ?_ b.symm)
  rw [show ((0 : Int) - (64 : Nat)) = -((64 : Nat) : Int) from by omega] at pl
  rw [pl]
  have : 0 ≤ place n 0 := by
    unfold place; have := (Nat.le_log2 (n := n) (k := 63) (by omega)).2 big; omega
  change (if 2046 ≤ place n 0 + 1074 then _ else (place n 0 + 1074).toNat * 2 ^ 52 + nearest n (1 * 2 ^ (place n 0 - 0).toNat)) = _
  rw [show (place n 0 - -((64 : Nat) : Int)).toNat = (place n 0 - 0).toNat + 64 from by omega, Nat.pow_add, ← Nat.mul_assoc, nearest_zeros _ _ _ (by rw [Nat.one_mul]; exact Nat.two_pow_pos _) (by decide)]
theorem from_bits {v : UInt64} {f : Model} (e : v.toBitVec = bits f) : Float.ofModel f = Float.ofBits v := by
  refine congrArg Float.ofModel (model_ext ?_)
  show bits f = bits (model v.toBitVec)
  rw [e, model_bits]

@[noinline] def fromBits (v : UInt64) : Float := .ofBits v
@[noinline] def smallWhole (w : UInt64) : Float := if w < 0x20000000000000 then w.toFloat * 1 else w.toFloat

/-- **Math:** n, rounded -/
@[noinline] def whole (n : Nat) : Float := if n ≤ 0x7fffffffffffffff then smallWhole n.toUInt64 else fromBits (fitted n false 0)

theorem whole_way (n : Nat) : Float.ofNat n = whole n := by
  unfold whole
  split
  · rename_i h
    rw [ofNat_way n (by omega)]; unfold smallWhole
    have t : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt (show n < 2 ^ 64 by omega)
    have : n.toUInt64 < 0x20000000000000 ↔ n < 0x20000000000000 := by rw [UInt64.lt_iff_toNat_lt, t]; rfl
    by_cases k : n < 0x20000000000000
    · rw [ite_eq_left k, ite_eq_left (this.2 k)]
    · rw [ite_eq_right k, ite_eq_right (mt this.1 k)]
  · rename_i h
    show Float.ofScientific n false 0 = _
    unfold Float.ofScientific
    rw [dite_eq_right (fun x => h (by omega))]
    exact from_bits (fitted_ofNat n (by omega))

@[noinline] def turned (x : Float) : Float := x.neg
/-- **Math:** n or −n, rounded -/
@[noinline] def signed (below : Bool) (n : Nat) : Float := if below then turned (whole n) else whole n

theorem signed_way (i : Int) : Float.ofInt i = signed (intNeg i) i.natAbs := by
  unfold signed turned intNeg
  cases i with
  | ofNat n => rw [ite_eq_right (by rw [decide_eq_true_iff]; exact Int.not_lt.2 (Int.natCast_nonneg n))]; exact whole_way n
  | negSucc n => rw [ite_eq_left (decide_eq_true (Int.negSucc_lt_zero n))]; exact congrArg Float.neg (whole_way (n + 1))

/-- **Math:** x · 10ᵉ. Up to 10²², nothing gets rounded on the way. -/
@[noinline] def tenTo (e : Nat) (x : Float) : Float := match e with | 0 => x | e + 1 => tenTo e (x * 10)
private abbrev tab (k : Nat) (h : k < 23) : Float := Float.exactlyRepresentablePowersOfTen[k]'h
private theorem ten_step : ∀ k : Fin 22, tab k.val (by omega) * 10 = tab (k.val + 1) (by omega) := by decide +kernel
private theorem tenTo_is (e k : Nat) (h : k + e < 23) : tenTo e (tab k (by omega)) = tab (k + e) h := by
  induction e generalizing k with
  | zero => rfl
  | succ e ih => 
    show tenTo e (tab k _ * 10) = _
    rw [ten_step ⟨k, by omega⟩, ih (k + 1) (by omega)]; congr 1; omega
private theorem tab_zero : tab 0 (by decide) = 1 := by decide +kernel

@[noinline] def quick (w : UInt64) (below : Bool) (ten : Float) : Float := if below then w.toFloat / ten else w.toFloat * ten

/-- **Math:** m · 10ᵉ or m / 10ᵉ, rounded -/
@[noinline] def decimal (m : Nat) (below : Bool) (e : Nat) : Float :=
  if m < 0x20000000000000 ∧ e ≤ 22 then quick m.toUInt64 below (tenTo e 1) else fromBits (scientific m below e)

theorem scientific_way (m : Nat) (below : Bool) (e : Nat) : Float.ofScientific m below e = decimal m below e := by
  unfold Float.ofScientific decimal quick
  by_cases h : m < 2 ^ 53 ∧ e ≤ 22
  · rw [dite_eq_left h, ite_eq_left h]
    have this : tab e (by omega) = tenTo e 1 := by have := tenTo_is e 0 (by omega); rw [tab_zero] at this; rw [this]; congr 1; omega
    split
    · exact congrArg (m.toUInt64.toFloat / ·) this
    · exact congrArg (m.toUInt64.toFloat * ·) this
  · rw [dite_eq_right h, ite_eq_right h]
    exact from_bits (scientific_is m below e)
end LeanLean.Point
