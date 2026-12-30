import LeanLean.Runtime.RowRoom

/-! # Layer 5: numbers in more than one word

A number from 2⁶³ on gets as many words as it needs, the lowest one first. This file has what's true about such words, and the steps that work with a few of them at a time: add two words and see what's left over, and so on.
Nothing in here knows about memory. -/

namespace LeanLean

variable {ws vs : List Word} {n m i j k : Nat}

/-! ## Words and the number that they say -/

theorem pow_words (i j : Nat) : 2 ^ (64 * (i + j)) = 2 ^ (64 * i) * 2 ^ (64 * j) := by rw [Nat.mul_add, Nat.pow_add]
theorem pow_word (i : Nat) : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := pow_words i 1
theorem pow_words_pos (i : Nat) : 0 < 2 ^ (64 * i) := Nat.pow_pos (by decide)

theorem wordsNat_append (ws vs : List Word) : wordsNat (ws ++ vs) = wordsNat ws + 2 ^ (64 * ws.length) * wordsNat vs := by
  induction ws with
  | nil => simp [wordsNat]
  | cons w ws ih => rw [List.cons_append, wordsNat, wordsNat, ih, List.length_cons, pow_word, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2 ^ (64 * ws.length)) (2 ^ 64), Nat.mul_assoc]
theorem wordsNat_push (ws : List Word) (v : Word) : wordsNat (ws ++ [v]) = wordsNat ws + 2 ^ (64 * ws.length) * v.toNat := by rw [wordsNat_append]; simp [wordsNat]

theorem wordsNat_lt (ws : List Word) : wordsNat ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => exact Nat.one_pos
  | cons w ws ih => have := w.isLt; rw [wordsNat, List.length_cons, pow_word]; omega

theorem wordsNat_at (h : i < ws.length) : wordsNat ws / 2 ^ (64 * i) % 2 ^ 64 = ws[i].toNat := by
  induction ws generalizing i with
  | nil => cases h
  | cons w ws ih =>
    have := w.isLt
    cases i with
    | zero => simp only [wordsNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
    | succ i =>
      rw [pow_word, Nat.mul_comm (2 ^ (64 * i)), ← Nat.div_div_eq_div_mul, wordsNat, show (w.toNat + 2 ^ 64 * wordsNat ws) / 2 ^ 64 = wordsNat ws by omega, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem wordsNat_set (h : i < ws.length) (v : Word) : wordsNat (ws.set i v) + 2 ^ (64 * i) * ws[i].toNat = wordsNat ws + 2 ^ (64 * i) * v.toNat := by
  induction ws generalizing i with
  | nil => cases h
  | cons w ws ih =>
    cases i with
    | zero => simp only [wordsNat, List.set_cons_zero, List.getElem_cons_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]; omega
    | succ i =>
      have := ih (Nat.lt_of_succ_lt_succ h)
      rw [List.set_cons_succ, wordsNat, wordsNat, List.getElem_cons_succ, pow_word, Nat.mul_comm (2 ^ (64 * i)) (2 ^ 64), Nat.mul_assoc, Nat.mul_assoc]; omega

theorem wordsNat_zeros (k : Nat) : wordsNat (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wordsNat, ih]; rfl

/-- **Math:** wordOf(n, i) = ⌊n / 2⁶⁴ⁱ⌋ mod 2⁶⁴

**English:** word number `i` of a number. -/
def wordOf (n i : Nat) : Nat := n / 2 ^ (64 * i) % 2 ^ 64

/-- One word more. -/
theorem mod_word (n i : Nat) : n % 2 ^ (64 * (i + 1)) = n % 2 ^ (64 * i) + 2 ^ (64 * i) * wordOf n i := by rw [pow_word, Nat.mod_mul, wordOf]
theorem div_word (n i : Nat) : n / 2 ^ (64 * i) = 2 ^ 64 * (n / 2 ^ (64 * (i + 1))) + wordOf n i := by
  rw [pow_word, ← Nat.div_div_eq_div_mul, wordOf]; omega

/-- **Math:** wordsFor(n) = ⌊log₂ n⌋ / 64 + 1, and 1 for 0

**English:** how many words `n` needs. -/
def wordsFor (n : Nat) : Nat := if _ : n = 0 then 1 else n.log2 / 64 + 1

theorem wordsFor_pos (n : Nat) : 0 < wordsFor n := by rw [wordsFor]; split <;> omega
theorem lt_wordsFor (n : Nat) : n < 2 ^ (64 * wordsFor n) := by
  by_cases z : n = 0
  · subst z; exact pow_words_pos _
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by rw [wordsFor, dite_eq_right z]; omega))
theorem wordsFor_le (h : n < 2 ^ (64 * k)) (pos : 0 < k) : wordsFor n ≤ k := by
  by_cases z : n = 0
  · subst z; exact pos
  · have := (Nat.log2_lt z).2 h; rw [wordsFor, dite_eq_right z]; omega
theorem le_wordsFor (h : 2 ^ (64 * k) ≤ n) : k + 1 ≤ wordsFor n := by
  have := Nat.lt_of_le_of_lt h (lt_wordsFor n)
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 this; omega
theorem wordsFor_small (h : n < 2 ^ 64) : wordsFor n = 1 := Nat.le_antisymm (wordsFor_le (k := 1) h (by decide)) (wordsFor_pos n)
theorem wordsFor_mono (h : n ≤ m) : wordsFor n ≤ wordsFor m := wordsFor_le (Nat.lt_of_le_of_lt h (lt_wordsFor m)) (wordsFor_pos m)
theorem mod_wordsFor (h : wordsFor n ≤ k) : n % 2 ^ (64 * k) = n := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lt_wordsFor n) (Nat.pow_le_pow_right (by decide) (by omega)))
theorem div_wordsFor (h : wordsFor n ≤ k) : n / 2 ^ (64 * k) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (lt_wordsFor n) (Nat.pow_le_pow_right (by decide) (by omega)))
theorem wordOf_far (h : wordsFor n ≤ i) : wordOf n i = 0 := by rw [wordOf, div_wordsFor h]

/-- If the highest word isn't 0, that's how many it needs. -/
theorem wordsFor_words (top : ws.getLast? ≠ some 0) (some_ : ws ≠ []) : wordsFor (wordsNat ws) = ws.length := by
  have pos := List.length_pos_iff.2 some_
  refine Nat.le_antisymm (wordsFor_le (wordsNat_lt ws) pos) ?_
  have hd := List.dropLast_concat_getLast some_
  have ne : ws.getLast some_ ≠ 0 := fun e => top (by rw [List.getLast?_eq_some_getLast some_, e])
  have : (ws.getLast some_).toNat ≠ 0 := fun e => ne (BitVec.eq_of_toNat_eq e)
  have k : 2 ^ (64 * (ws.length - 1)) ≤ wordsNat ws := by
    rw [← hd, wordsNat_push, List.length_dropLast, hd]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left ..)
  have := le_wordsFor k; omega

/-! ## A few words at a time -/

/-- **Math:** r₁ + 2⁶⁴ · r₂ = x + y + c, if c ≤ 1

**English:** add two words and what was left over from the last ones. The second number is what's left over this time. -/
@[noinline] def addWords (x y c : UInt64) : UInt64 × UInt64 :=
  let s := x.wrappingAdd y
  let t := s.wrappingAdd c
  if s < x then (t, 1) else if t < c then (t, 1) else (t, 0)

theorem addWords_is (x y c : UInt64) (hc : c.toNat ≤ 1) : (addWords x y c).1.toNat + 2 ^ 64 * (addWords x y c).2.toNat = x.toNat + y.toNat + c.toNat ∧ (addWords x y c).2.toNat ≤ 1 := by
  have := x.toNat_lt; have := y.toNat_lt
  have hs : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  have ht : (x + y + c).toNat = ((x + y).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  unfold addWords; simp only [UInt64.wrappingAdd_eq]
  by_cases h : x + y < x
  · have k : (x + y).toNat < x.toNat := h
    simp only [h, ite_true, one]; omega
  · have k : ¬ (x + y).toNat < x.toNat := h
    by_cases h' : x + y + c < c
    · have k' : (x + y + c).toNat < c.toNat := h'
      simp only [h, h', ite_true, ite_false, one]; omega
    · have k' : ¬ (x + y + c).toNat < c.toNat := h'
      simp only [h, h', ite_false, zero]; omega

/-- **Math:** r₁ + y + b = x + 2⁶⁴ · r₂, if b ≤ 1

**English:** take a word away, and what was missing for the last ones. The second number says if something's missing now. -/
@[noinline] def subWords (x y b : UInt64) : UInt64 × UInt64 :=
  let s := x.wrappingSub y
  let t := s.wrappingSub b
  if x < y then (t, 1) else if s < b then (t, 1) else (t, 0)

theorem subWords_is (x y b : UInt64) (hb : b.toNat ≤ 1) : (subWords x y b).1.toNat + y.toNat + b.toNat = x.toNat + 2 ^ 64 * (subWords x y b).2.toNat ∧ (subWords x y b).2.toNat ≤ 1 := by
  have := x.toNat_lt; have := y.toNat_lt
  have hs : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := UInt64.toNat_sub ..
  have ht : (x - y - b).toNat = (2 ^ 64 - b.toNat + (x - y).toNat) % 2 ^ 64 := UInt64.toNat_sub ..
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  unfold subWords; simp only [UInt64.wrappingSub_eq]
  by_cases h : x < y
  · have k : x.toNat < y.toNat := h
    simp only [h, ite_true, one]; omega
  · have k : ¬ x.toNat < y.toNat := h
    by_cases h' : x - y < b
    · have k' : (x - y).toNat < b.toNat := h'
      simp only [h, h', ite_true, ite_false, one]; omega
    · have k' : ¬ (x - y).toNat < b.toNat := h'
      simp only [h, h', ite_false, zero]; omega

/-- **Math:** mulHigh(x, y) = ⌊x · y / 2⁶⁴⌋

**English:** the high word of a product. Each number is split into two halves of 32 bits, because products of those fit in a word. -/
@[noinline] def mulHigh (x y : UInt64) : UInt64 :=
  let a := x >>> 32
  let b := x &&& 4294967295
  let c := y >>> 32
  let d := y &&& 4294967295
  let mid := (a.wrappingMul d).wrappingAdd ((b.wrappingMul d) >>> 32)
  let mid' := (b.wrappingMul c).wrappingAdd (mid &&& 4294967295)
  ((a.wrappingMul c).wrappingAdd (mid >>> 32)).wrappingAdd (mid' >>> 32)

private theorem half_high (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
private theorem half_low (x : UInt64) : (x &&& 4294967295).toNat = x.toNat % 2 ^ 32 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod (n := 32) ..
private theorem halves_fit {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)

theorem mulHigh_is (x y : UInt64) : (mulHigh x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  unfold mulHigh; simp only [UInt64.wrappingAdd_eq, UInt64.wrappingMul_eq, UInt64.toNat_add, UInt64.toNat_mul, half_high, half_low]
  generalize ha : x.toNat / 2 ^ 32 = a
  generalize hb : x.toNat % 2 ^ 32 = b
  generalize hc : y.toNat / 2 ^ 32 = c
  generalize hd : y.toNat % 2 ^ 32 = d
  have ex : x.toNat = 2 ^ 32 * a + b := by omega
  have ey : y.toNat = 2 ^ 32 * c + d := by omega
  have ad := halves_fit (a := a) (b := d) (by omega) (by omega)
  have bd := halves_fit (a := b) (b := d) (by omega) (by omega)
  have bc := halves_fit (a := b) (b := c) (by omega) (by omega)
  have ac := halves_fit (a := a) (b := c) (by omega) (by omega)
  have e : x.toNat * y.toNat = 2 ^ 64 * (a * c) + 2 ^ 32 * (a * d) + 2 ^ 32 * (b * c) + b * d := by
    rw [ex, ey, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a, Nat.mul_left_comm b]; omega
  rw [e]
  generalize a * d = p at *
  generalize b * d = q at *
  generalize b * c = r at *
  generalize a * c = s at *
  omega

/-- **Math:** r₁ + 2⁶⁴ · r₂ = x · y + d + c

**English:** multiply two words, and add two more. -/
@[noinline] def mulWords (x y d c : UInt64) : UInt64 × UInt64 :=
  let s := (x.wrappingMul y).wrappingAdd d
  let t := s.wrappingAdd c
  let h := mulHigh x y
  if s < d then (if t < c then (t, h.wrappingAdd 2) else (t, h.wrappingAdd 1)) else if t < c then (t, h.wrappingAdd 1) else (t, h)

theorem mulWords_is (x y d c : UInt64) : (mulWords x y d c).1.toNat + 2 ^ 64 * (mulWords x y d c).2.toNat = x.toNat * y.toNat + d.toNat + c.toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt; have hd := d.toNat_lt; have hc := c.toNat_lt
  have hs : (x * y + d).toNat = (x.toNat * y.toNat % 2 ^ 64 + d.toNat) % 2 ^ 64 := by rw [UInt64.toNat_add, UInt64.toNat_mul]
  have ht : (x * y + d + c).toNat = ((x * y + d).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  have hh := mulHigh_is x y
  have most : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h1 : (mulHigh x y + 1).toNat = ((mulHigh x y).toNat + 1) % 2 ^ 64 := UInt64.toNat_add ..
  have h2 : (mulHigh x y + 2).toNat = ((mulHigh x y).toNat + 2) % 2 ^ 64 := UInt64.toNat_add ..
  unfold mulWords; simp only [UInt64.wrappingAdd_eq, UInt64.wrappingMul_eq]
  generalize x.toNat * y.toNat = p at *
  by_cases h : x * y + d < d <;> by_cases h' : x * y + d + c < c <;> simp only [h, h', ite_true, ite_false] <;> simp only [UInt64.lt_iff_toNat_lt] at h h' <;> omega

end LeanLean
