import LeanLean.Runtime.Steps

/-! # Layer 5: how big a row gets

An array that grows needs a bigger block now and then. The new one always has a power of 2 as its size, so it's at least twice as big as the old one, and after n times `push`, only about log₂ n blocks were needed. -/

namespace LeanLean

/-- **Math:** rowRoom(n) = the smallest power of 2 that's at least n and at least 32

**English:** how many boxes a row gets that needs `n`. -/
def rowRoom (n : Nat) : Nat := max 32 n.nextPowerOfTwo

/-- How many boxes a new block for `k` links can take. -/
def rowNeed (at_ k : Nat) : Nat := rowRoom (at_ + 8 * k)

/-- How many boxes a string of `k` bytes needs, if it gets a block that's a power of 2. `at_` is where the bytes start, and `more` is how many come at the end. -/
def textNeed (at_ more k : Nat) : Nat := rowRoom (at_ + (k + more))

/-- How many boxes a new block for a `ByteArray` of `k` bytes can take. `at_` is where the bytes start. -/
def bytesNeed (at_ k : Nat) : Nat := rowRoom (at_ + k)

theorem rowRoom_is {n k : Nat} (k5 : 5 ≤ k) (le : n ≤ 2 ^ k) (least : ∀ j, 5 ≤ j → j < k → 2 ^ j < n) : rowRoom n = 2 ^ k := by
  have next {m : Nat} (h : n ≤ 2 ^ m) : n.nextPowerOfTwo ≤ 2 ^ m := (Nat.nextPowerOfTwo_eq_iff.1 rfl).2.2 _ h ⟨m, rfl⟩
  by_cases e : k = 5
  · subst e; have := next le; rw [rowRoom]; omega
  · have low := least (k - 1) (by omega) (by omega)
    have p : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) k5
    have : n.nextPowerOfTwo = 2 ^ k := by
      refine Nat.nextPowerOfTwo_eq_iff.2 ⟨le, ⟨k, rfl⟩, ?_⟩
      rintro _ h ⟨i, rfl⟩
      have : k - 1 < i := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [rowRoom, this]; omega

theorem le_rowRoom (n : Nat) : n ≤ rowRoom n := Nat.le_trans (Nat.le_nextPowerOfTwo n) (Nat.le_max_right ..)

/-- For whoever wants to know how much a function needs at most.

**Math:** if 5 ≤ k and n ≤ 2ᵏ, then room(n) ≤ 2ᵏ -/
theorem rowRoom_le {n : Nat} (k : Nat) (k5 : 5 ≤ k) (h : n ≤ 2 ^ k) : rowRoom n ≤ 2 ^ k :=
  Nat.max_le.2 ⟨Nat.pow_le_pow_right (n := 2) (by decide) k5, (Nat.nextPowerOfTwo_eq_iff.1 rfl).2.2 _ h ⟨k, rfl⟩⟩

/-- It's a power of 2, and the smallest one. -/
theorem rowRoom_power (n : Nat) : ∃ k, 5 ≤ k ∧ rowRoom n = 2 ^ k ∧ ∀ j, 5 ≤ j → j < k → 2 ^ j < n := by
  obtain ⟨le, ⟨k, e⟩, least⟩ := Nat.nextPowerOfTwo_eq_iff.1 (rfl : n.nextPowerOfTwo = n.nextPowerOfTwo)
  by_cases k5 : 5 ≤ k
  · have p : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) k5
    refine ⟨k, k5, by rw [rowRoom, e]; omega, fun j _ hj => Nat.lt_of_not_le fun h => ?_⟩
    have := least _ h ⟨j, rfl⟩
    rw [e] at this
    exact absurd ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 this) (by omega)
  · have p : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨5, Nat.le_refl _, by rw [rowRoom, e]; omega, fun j a b => by omega⟩

theorem rowRoom_size {n : Nat} (h : n ≤ 2 ^ 63) : IsSize (rowRoom n) ∧ rowRoom n ≤ 2 ^ 63 := by
  obtain ⟨k, k5, e, least⟩ := rowRoom_power n
  have k63 : k ≤ 63 := Nat.le_of_not_lt fun h' => absurd (least 63 (by decide) h') (by omega)
  rw [e]
  refine ⟨?_, Nat.pow_le_pow_right (by decide) k63⟩
  by_cases k12 : 12 ≤ k
  · exact .inr ⟨k, k12, by omega, rfl⟩
  · have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    refine .inl ?_
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rowRoom_huge {n : Nat} (h : 2 ^ 63 < n) : 2 ^ 64 ≤ rowRoom n := by
  obtain ⟨k, k5, e, least⟩ := rowRoom_power n
  have := le_rowRoom n
  have : 63 < k := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  rw [e]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem below_half {r : UInt64} : r >>> 63 = 0 ↔ r.toNat < 2 ^ 63 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight]
  show r.toNat >>> 63 = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow]; omega

/-- **Math:** roomFrom(n, 32) = rowRoom(n) if n ≤ 2⁶³

**English:** double it until it's enough. For more than 2⁶³ there's no such number in a register, and then the answer is too small. -/
def roomFrom (n r : UInt64) : UInt64 := if _ : r < n ∧ r >>> 63 = 0 ∧ 0 < r then roomFrom n (r + r) else r
termination_by 2 ^ 64 - r.toNat
decreasing_by
  rename_i h
  have a := below_half.1 h.2.1; have b : 0 < r.toNat := h.2.2
  rw [UInt64.toNat_add]; omega

theorem roomFrom_is {n : UInt64} : ∀ (d k : Nat) (r : UInt64), d + k = 63 → 5 ≤ k → r.toNat = 2 ^ k → (∀ j, 5 ≤ j → j < k → 2 ^ j < n.toNat) →
    (n.toNat ≤ 2 ^ 63 → (roomFrom n r).toNat = rowRoom n.toNat) ∧ (2 ^ 63 < n.toNat → (roomFrom n r).toNat < n.toNat)
  | d, k, r, dk, k5, rk, least => by
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    by_cases more : r.toNat < n.toNat
    · match d with
      | 0 =>
        obtain rfl : k = 63 := by omega
        have : ¬ (r < n ∧ r >>> 63 = 0 ∧ 0 < r) := fun h => by have := below_half.1 h.2.1; omega
        rw [roomFrom, dite_eq_right this]
        exact ⟨fun h => absurd h (by omega), fun _ => more⟩
      | d + 1 =>
        have top : 2 ^ (k + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        have twice : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have go : r < n ∧ r >>> 63 = 0 ∧ 0 < r := ⟨more, below_half.2 (by omega), by show 0 < r.toNat; omega⟩
        rw [roomFrom, dite_eq_left go]
        refine roomFrom_is d (k + 1) (r + r) (by omega) (by omega) (by rw [UInt64.toNat_add]; omega) fun j a b => ?_
        by_cases e : j = k
        · subst e; omega
        · exact least j a (by omega)
    · have : ¬ (r < n ∧ r >>> 63 = 0 ∧ 0 < r) := fun h => more h.1
      have small : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [roomFrom, dite_eq_right this]
      exact ⟨fun _ => by rw [rk, rowRoom_is k5 (by omega) least], fun h => by omega⟩

/-- How many boxes a row gets that needs `n`. If it's below `n`, there's no block that big. -/
@[noinline] def roomWord (n : UInt64) : UInt64 := roomFrom n 32

theorem roomWord_is {n : UInt64} (h : n.toNat ≤ 2 ^ 63) : (roomWord n).toNat = rowRoom n.toNat := (roomFrom_is 58 5 32 rfl (by decide) rfl fun j a b => by omega).1 h
theorem roomWord_huge {n : UInt64} (h : (roomWord n).toNat < n.toNat) : 2 ^ 64 ≤ rowRoom n.toNat := by
  by_cases le : n.toNat ≤ 2 ^ 63
  · rw [roomWord_is le] at h; exact absurd (le_rowRoom n.toNat) (by omega)
  · exact rowRoom_huge (by omega)

/-- How many boxes a pool needs for a new number `n`, if there may be `k` words in it for a while. `at_` is where the words start. A number below `limit` goes into a word, and nobody can have more than `most` words. -/
def numberNeed (limit at_ most n k : Nat) : Nat := if n < limit then 0 else if k ≤ most then rowRoom (at_ + 8 * k) else tooMuch

-- `toNat` gives 0 for a number on the other side of 0, and that's what's wanted here: there's nothing to compare on that side. `need_int` proves that this asks whether the word can hold it.
set_option linter.panic false in
/-- The same for a new `Int`. From −`half` up to `half` − 1 it goes into a word, and otherwise there may be `k` words in its block. It asks about natural numbers, one for each side of 0, because then Lean never has
to count up to `half` when it compares two of these. -/
def intNeed (half at_ most : Nat) (i : Int) (k : Nat) : Nat := if i.toNat < half ∧ (-i).toNat ≤ half then 0 else if k ≤ most then rowRoom (at_ + 8 * k) else tooMuch

end LeanLean
