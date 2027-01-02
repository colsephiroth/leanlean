import LeanLean.Runtime.Core.PointMath

/-! # Layer 5: how Lean rounds any fraction

Lean turns a whole number, or a number like `1.5e300`, into a `Float` in several steps: it shifts, it keeps two bits about what fell off, and it rounds. Here it says what comes out at the end, for a fraction
a / d of any size: the place of its last digit, and the number that's nearest to it. Our own code works that out in another way, so the proof that it's the same goes through this. -/

namespace LeanLean.Point
open Float (Model)
open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

-- Every theorem about this asks for a d above 0.
set_option linter.panic false in
/-- a / d in Lean's own words: the whole part, if what's left is a half or more, and if it's anything but nothing or exactly a half. -/
def part (a d : Nat) : ExtendedMantissa := ⟨a / d, decide (d ≤ 2 * (a % d)), decide (a % d ≠ 0 ∧ 2 * (a % d) ≠ d)⟩

theorem part_half (a d : Nat) (pos : 0 < d) : (part a d).shiftRightOne = part a (d * 2) := by
  have R : a % (d * 2) = a % d + d * (a / d % 2) := Nat.mod_mul
  have lt := Nat.mod_lt a pos
  have q : a / d / 2 = a / (d * 2) := Nat.div_div_eq_div_mul ..
  unfold part ExtendedMantissa.shiftRightOne
  refine congr (congr (congrArg _ q) ?_) ?_
  · show (a / d % 2 != 0) = _
    rw [R]
    rcases Nat.mod_two_eq_zero_or_one (a / d) with h | h <;> rw [h]
    · simp; omega
    · simp; omega
  · show (decide _ || decide _) = decide _
    rw [R, ← Bool.decide_or]
    refine decide_eq_decide.2 ?_
    rcases Nat.mod_two_eq_zero_or_one (a / d) with h | h <;> rw [h] <;> omega

theorem part_shift (a d n : Nat) (pos : 0 < d) : part a d >>> n = part a (d * 2 ^ n) := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; rfl
  | succ n ih =>
    show ExtendedMantissa.shiftRightOne (part a d >>> n) = _
    rw [ih, part_half _ _ (Nat.mul_pos pos (Nat.two_pow_pos n)), Nat.mul_assoc, ← Nat.pow_succ]

theorem part_zeros (a d k : Nat) (pos : 0 < k) : part (a * k) (d * k) = part a d := by
  unfold part
  rw [Nat.mul_div_mul_right _ _ pos, Nat.mul_mod_mul_right]
  refine congr (congrArg _ (decide_eq_decide.2 ?_)) (decide_eq_decide.2 ?_)
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right_iff pos
  · rw [← Nat.mul_assoc, Ne, Ne, Nat.mul_eq_zero, Ne, Nat.mul_left_inj (by omega)]; constructor <;> (intro h; refine ⟨?_, h.2⟩; have := h.1; omega)

theorem part_one (m : Nat) : ExtendedMantissa.ofMantissaAndAccuracy m .exact = part m 1 := by
  unfold part; rw [Nat.div_one, Nat.mod_one]; rfl

theorem part_of (a d : Nat) (pos : 0 < d) : ExtendedMantissa.ofMantissaAndAccuracy (a / d) (accuracyOfFraction (a % d) d) = part a d := by
  unfold accuracyOfFraction part
  split
  · rename_i h; rw [h]
    show ExtendedMantissa.mk _ _ _ = _
    refine congr (congrArg _ ?_) ?_ <;> simp; omega
  · rename_i h
    rcases c : compare (2 * (a % d)) d
    · have := Nat.compare_eq_lt.1 c
      show ExtendedMantissa.mk _ _ _ = _
      refine congr (congrArg _ ?_) ?_ <;> simp <;> omega
    · have := Nat.compare_eq_eq.1 c
      show ExtendedMantissa.mk _ _ _ = _
      refine congr (congrArg _ ?_) ?_ <;> simp <;> omega
    · have := Nat.compare_eq_gt.1 c
      show ExtendedMantissa.mk _ _ _ = _
      refine congr (congrArg _ ?_) ?_ <;> simp <;> omega

-- Every theorem about this asks for a d above 0.
set_option linter.panic false in
/-- **Math:** a / d, rounded to the nearest whole number, and to the even one if it's exactly in the middle -/
def nearest (a d : Nat) : Nat := a / d + if d < 2 * (a % d) ∨ 2 * (a % d) = d ∧ a / d % 2 = 1 then 1 else 0

theorem part_nearest (a d : Nat) (pos : 0 < d) : (part a d).roundedMantissa = nearest a d := by
  unfold part nearest
  generalize a / d = q; generalize a % d = r
  by_cases h : d ≤ 2 * r <;> by_cases k : r ≠ 0 ∧ 2 * r ≠ d
  · rw [decide_eq_true h, decide_eq_true k]; show q + 1 = _; rw [ite_eq_left (by omega)]
  · rw [decide_eq_true h, decide_eq_false k]; show q + q % 2 = _; split <;> omega
  · rw [decide_eq_false h, decide_eq_true k]; show q = _; rw [ite_eq_right (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_false k]; show q = _; rw [ite_eq_right (by omega)]; rfl

-- For 0, Lean says that the logarithm is 0, and `round_is` is right with that too.
set_option linter.panic false in
/-- The exponent of the last digit that a `Float` has room for, if the number is m · 2ᵉ. -/
def place (m : Nat) (e : Int) : Int := max ((m.log2 : Int) + 1 + e - 53) (-1074)

theorem shift_is (m : Nat) (e : Int) (acc : Accuracy) (a d : Nat) (pos : 0 < d) (h : ExtendedMantissa.ofMantissaAndAccuracy m acc = part a d) :
    shiftToTargetExponent .binary64 m e acc = (part a (d * 2 ^ (place m e - e).toNat), e + ((place m e - e).toNat : Int)) := by
  unfold shiftToTargetExponent shiftToExponent
  rw [h]
  show (part a d >>> (place m e - e).toNat, _) = _
  rw [part_shift _ _ _ pos]; rfl

/-- What Lean rounds, as plain arithmetic. -/
theorem round_is (m : Nat) (e : Int) (acc : Accuracy) (a d : Nat) (pos : 0 < d) (hm : m = a / d) (h : ExtendedMantissa.ofMantissaAndAccuracy m acc = part a d) (up : e ≤ place m e) :
    (pack .binary64 (roundWithAccuracy .binary64 .positive m e acc)).toNat =
      if 2046 ≤ place m e + 1074 then 0x7ff0000000000000 else (place m e + 1074).toNat * 2 ^ 52 + nearest a (d * 2 ^ (place m e - e).toNat) := by
  have ht : place m e = max ((m.log2 : Int) + 1 + e - 53) (-1074) := rfl
  have first := shift_is m e acc a d pos h
  generalize place m e = t at *
  obtain ⟨n, hn⟩ : ∃ n : Nat, (t - e).toNat = n := ⟨_, rfl⟩
  have te : t = e + n := by omega
  rw [hn, ← te] at first
  rw [hn]
  have Dpos : 0 < d * 2 ^ n := Nat.mul_pos pos (Nat.two_pow_pos n)
  have Q : a / (d * 2 ^ n) = m / 2 ^ n := by rw [hm, Nat.div_div_eq_div_mul]
  have most : m / 2 ^ n < 2 ^ 53 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have least : t ≠ -1074 → 2 ^ 52 ≤ m / 2 ^ n := fun ne => by
    have ne0 : m ≠ 0 := fun z => by rw [z] at ht; change t = max ((0 : Int) + 1 + e - 53) (-1074) at ht; omega
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos n), ← Nat.pow_add, show 52 + n = m.log2 from by omega]
    exact Nat.log2_self_le ne0
  have q1 : m / 2 ^ n ≤ nearest a (d * 2 ^ n) ∧ nearest a (d * 2 ^ n) ≤ m / 2 ^ n + 1 := by unfold nearest; rw [Q]; split <;> omega
  have low : -1074 ≤ t := by omega
  unfold roundWithAccuracy
  rw [first]
  dsimp only
  rw [part_nearest _ _ Dpos]
  generalize nearest a (d * 2 ^ n) = q at *
  generalize m / 2 ^ n = Q' at *
  have second := shift_is q t .exact q 1 (by decide) (part_one q)
  have hp : place q t = max ((q.log2 : Int) + 1 + t - 53) (-1074) := rfl
  by_cases over : q = 2 ^ 53
  · have p : place q t = t + 1 := by rw [hp, over, Nat.log2_two_pow]; omega
    rw [p, show (t + 1 - t).toNat = 1 from by omega] at second
    rw [second]
    have m₂ : (part q (1 * 2 ^ 1)).mantissa = 2 ^ 52 := by rw [over]; rfl
    dsimp only
    rw [dite_eq_right (by rw [m₂]; decide)]
    simp only [m₂]
    rw [pack_is]
    split
    · rw [over]; show 0x7ff0000000000000 = _; split <;> omega
    · rw [ite_eq_left (by rw [Nat.log2_two_pow]), ite_eq_right (by omega), over]
      show (0#1 ++ BitVec.ofNat 11 (t + (1 : Nat) + 1023 + 52).toNat ++ BitVec.ofNat 52 (2 ^ 52)).toNat = _
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      show (0 ||| _) * _ + _ = _
      rw [Nat.zero_or, Nat.mod_eq_of_lt (by omega), show (BitVec.ofNat 52 (2 ^ 52)).toNat = 0 from rfl]
      omega
  · have p : (place q t - t).toNat = 0 := by
      have : q.log2 < 53 := by
        by_cases z : q = 0
        · rw [z]; decide
        · exact (Nat.log2_lt z).2 (by omega)
      omega
    rw [p] at second
    have m₂ : part q (1 * 2 ^ 0) = part q 1 := rfl
    have m₃ : (part q 1).mantissa = q := Nat.div_one q
    rw [second]
    dsimp only
    rw [m₂]
    simp only [m₃]
    clear second first m₂ h Q hm
    split
    · rename_i z
      have : t = -1074 := Classical.byContradiction fun ne => by have := least ne; omega
      rw [this, z]; rfl
    · rename_i z
      rw [pack_is]
      split
      · rw [ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (c := 2046 ≤ _) (by omega)]
        by_cases big : 2 ^ 52 ≤ q
        · rw [ite_eq_left (by rw [(Nat.log2_eq_iff z).2 ⟨big, by omega⟩])]
          show (0#1 ++ BitVec.ofNat 11 (t + (0 : Nat) + 1023 + 52).toNat ++ BitVec.ofNat 52 q).toNat = _
          rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          show (0 ||| _) * _ + _ = _
          rw [Nat.zero_or, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat]
          omega
        · have : t = -1074 := Classical.byContradiction fun ne => by have := least ne; omega
          have l : q.log2 < 52 := (Nat.log2_lt z).2 (by omega)
          rw [ite_eq_right (by omega), this]
          show (0#1 ++ 0#11 ++ BitVec.ofNat 52 q).toNat = _
          rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), BitVec.toNat_ofNat]
          show 0 + _ = 0 * _ + _
          omega

theorem nearest_zeros (a d k : Nat) (hd : 0 < d) (pos : 0 < k) : nearest (a * k) (d * k) = nearest a d := by
  rw [← part_nearest _ _ (Nat.mul_pos hd pos), part_zeros _ _ _ pos, part_nearest _ _ hd]

theorem log2_half (q j : Nat) (h : q / 2 ^ j ≠ 0) : q.log2 = (q / 2 ^ j).log2 + j := by
  have pos := Nat.two_pow_pos j
  have l := (Nat.log2_eq_iff h).1 rfl
  refine (Nat.log2_eq_iff (fun z => h (by rw [z, Nat.zero_div]))).2 ⟨?_, ?_⟩
  · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le pos).1 l.1
  · rw [show (q / 2 ^ j).log2 + j + 1 = ((q / 2 ^ j).log2 + 1) + j from by omega, Nat.pow_add]; exact (Nat.div_lt_iff_lt_mul pos).1 l.2

/-- With more zeros at the end, and an exponent that's lower by as many, the last digit stays where it was. -/
theorem place_zeros (a d j : Nat) (e : Int) (h : a / d ≠ 0 ∨ e ≤ -1022) : place (a * 2 ^ j / d) (e - j) = place (a / d) e := by
  have pos := Nat.two_pow_pos j
  have q : a * 2 ^ j / d / 2 ^ j = a / d := by rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ pos]
  unfold place
  by_cases z : a / d = 0
  · have e0 := h.resolve_left (fun n => n z)
    have small : a * 2 ^ j / d < 2 ^ j := by
      have := Nat.lt_of_div_eq_zero pos (q.trans z); exact this
    have : (a * 2 ^ j / d).log2 ≤ j := by
      by_cases y : a * 2 ^ j / d = 0
      · rw [y]; exact Nat.zero_le _
      · exact Nat.le_of_lt ((Nat.log2_lt y).2 small)
    rw [z, show (0 : Nat).log2 = 0 from by decide]
    omega
  · have := log2_half (a * 2 ^ j / d) j (by rw [q]; exact z)
    rw [q] at this
    omega

/-- The last bit says if there's more behind it. -/
def last (w : Nat) (rest : Bool) : Nat := if rest then w ||| 1 else w

theorem last_is (w : Nat) (rest : Bool) : last w rest = if rest then w / 2 * 2 + 1 else w := by
  unfold last
  split
  · have h := Nat.div_add_mod w 2
    rcases Nat.mod_two_eq_zero_or_one w with m | m
    · have : w = 2 ^ 1 * (w / 2) := by omega
      conv => lhs; rw [this]
      rw [← Nat.two_pow_add_eq_or_of_lt (show 1 < 2 ^ 1 by decide)]; omega
    · have := Nat.and_one_is_mod w
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_or]
      have e : w / 2 * 2 + 1 = w := by omega
      rw [e]
      cases i with
      | zero => simp [m]
      | succ i => simp [Nat.testBit_succ]
  · rfl

theorem rest_more (a d k : Nat) (pos : 0 < d) : (a % (d * 2 ^ k) != 0) = (a % d != 0 || a / d % 2 ^ k != 0) := by
  rw [Nat.mod_mul]
  by_cases h : a % d = 0
  · rw [h, Nat.zero_add]
    by_cases z : a / d % 2 ^ k = 0
    · rw [z]; rfl
    · rw [bne_iff_ne.2 z, bne_iff_ne.2 (Nat.mul_ne_zero (by omega) z)]; rfl
  · rw [bne_iff_ne.2 h, bne_iff_ne.2 (by omega)]; rfl

theorem nearest_last (a D n : Nat) (pos : 0 < D) : nearest a (D * 2 ^ (n + 2)) = nearest (last (a / D) (a % D != 0)) (2 ^ (n + 2)) := by
  have main : ∀ W, W = last (a / D) (a % D != 0) → part a (D * 2 ^ 2) = part W (1 * 2 ^ 2) := by
    intro W hW
    rw [last_is] at hW
    have R : a % (D * 2 ^ 2) = a % D + D * (a / D % 4) := Nat.mod_mul
    have q : a / (D * 2 ^ 2) = a / D / 4 := (Nat.div_div_eq_div_mul ..).symm
    have lt := Nat.mod_lt a pos
    unfold part
    rw [R, q, Nat.one_mul]
    generalize a / D = w at *; generalize a % D = r at *
    have c : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
    by_cases z : r = 0
    · rw [z] at hW ⊢
      have : W = w := by rw [hW]; rfl
      rw [this]
      refine congr (congr (congrArg _ rfl) (decide_eq_decide.2 ?_)) (decide_eq_decide.2 ?_) <;> rcases c with c | c | c | c <;> rw [c] <;> omega
    · rw [ite_eq_left (by simpa using z)] at hW
      refine congr (congr (congrArg _ (by omega)) (decide_eq_decide.2 ?_)) (decide_eq_decide.2 ?_) <;> rcases c with c | c | c | c <;> rw [c] <;> omega
  have := main _ rfl
  have p (x d : Nat) (h : 0 < d) : part x (d * 2 ^ (n + 2)) = part x (d * 2 ^ 2) >>> n := by
    rw [part_shift _ _ _ (Nat.mul_pos h (by decide)), Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm n 2]
  rw [← part_nearest _ _ (Nat.mul_pos pos (Nat.two_pow_pos _)), p _ _ pos, this, ← p _ _ (by decide), part_nearest _ _ (by rw [Nat.one_mul]; exact Nat.two_pow_pos _), Nat.one_mul]

end LeanLean.Point
