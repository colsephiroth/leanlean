import LeanLean.Runtime.Alloc.BigMade

/-! # Layer 5: numbers of any size, one step at a time

What `Compiler/Making.lean` needs to know about a `Nat` whose word may be an address: how to ask something about it, and how to call the functions that work with it. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece} {R : List Holder} {w v : Word} {n m l need : Nat}

attribute [local instance] lowestFirst

/-! ## Questions

If one side of a question is small for sure, a look at the word of the other one is enough. -/

/-- **Math:** n = m ⇔ w = 2ˢ · m + p, for m < 2⁶⁴⁻ˢ -/
theorem Fine.ask_is (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (small : m < L.nat.limit) : n = m ↔ w = BitVec.ofNat 64 (L.nat.of m) := by
  have sm := L.nat.small_iff.2 small
  have k := h.nat_word mem
  constructor
  · rintro rfl; exact k.2 sm
  · rintro rfl
    have := (h.small_is mem (C.nat_unreal m sm)).1
    rw [L.nat.back sm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (L.nat.le m) sm)] at this; exact this.symm

/-- **Math:** n < m ⇔ w isn't an address and ⌊w / 2ˢ⌋ < m, for m < 2⁶⁴⁻ˢ -/
theorem Fine.ask_less (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (small : m < L.nat.limit) :
    n < m ↔ ¬ w &&& BitVec.ofNat 64 C.mask = 0 ∧ (w >>> L.nat.shift).toNat < m := by
  rw [C.real_test]
  constructor
  · intro lt
    have real := (h.nat_word mem).1.1 (L.nat.small_iff.2 (Nat.lt_trans lt small))
    exact ⟨real, by rw [(h.small_is mem real).1]; exact lt⟩
  · rintro ⟨real, lt⟩; rw [(h.small_is mem real).1] at lt; exact lt

/-- **Math:** m < n ⇔ w is an address or m < ⌊w / 2ˢ⌋, for m < 2⁶⁴⁻ˢ -/
theorem Fine.ask_more (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (small : m < L.nat.limit) :
    m < n ↔ w &&& BitVec.ofNat 64 C.mask = 0 ∨ m < (w >>> L.nat.shift).toNat := by
  rw [C.real_test]
  by_cases real : L.real w
  · have big : ¬ L.nat.of n < 2 ^ 64 := fun k => (h.nat_word mem).1.1 k real
    have := Nat.le_of_not_lt (mt L.nat.small_iff.2 big)
    exact ⟨fun _ => .inl real, fun _ => by omega⟩
  · rw [(h.small_is mem real).1]; simp [real]

/-- **Math:** n = m ⇔ w isn't an address and ⌊w / 2ˢ⌋ = m, for m < 2⁶⁴⁻ˢ -/
theorem Fine.ask_same (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (small : m < L.nat.limit) :
    n = m ↔ ¬ w &&& BitVec.ofNat 64 C.mask = 0 ∧ (w >>> L.nat.shift).toNat = m := by
  rw [C.real_test]
  constructor
  · intro e
    have real := (h.nat_word mem).1.1 (L.nat.small_iff.2 (e ▸ small))
    exact ⟨real, by rw [(h.small_is mem real).1]; exact e⟩
  · rintro ⟨real, lt⟩; rw [(h.small_is mem real).1] at lt; exact lt

/-- Is it small enough for a word? -/
theorem Fine.ask_small (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) : n < L.nat.limit ↔ ¬ w &&& BitVec.ofNat 64 C.mask = 0 := by
  rw [C.real_test, ← (h.nat_word mem).1, L.nat.small_iff]

/-- `n < m`, asked by a function. The machine code goes through the words of both, if it has to. -/
def natLess (n m : Nat) : Bool := decide (n < m)
/-- `n = m`, asked by a function. -/
def natSame (n m : Nat) : Bool := decide (n = m)
theorem natLess_iff {n m : Nat} : natLess n m = true ↔ n < m := decide_eq_true_iff
theorem natSame_iff {n m : Nat} : natSame n m = true ↔ n = m := decide_eq_true_iff
theorem natLess_lt (n m : Nat) : (n < m) = (natLess n m = true) := (propext natLess_iff).symm
theorem natLess_le (n m : Nat) : (n ≤ m) = ¬ (natLess m n = true) := by rw [natLess_iff, Nat.not_lt]
theorem natSame_eq (n m : Nat) : (n = m) = (natSame n m = true) := (propext natSame_iff).symm
theorem natLess_got {x : Bool} (h : x = true ↔ n < m) : natLess n m = x := by rw [Bool.eq_iff_iff, natLess_iff, h]
theorem natSame_got {x : Bool} (h : x = true ↔ n = m) : natSame n m = x := by rw [Bool.eq_iff_iff, natSame_iff, h]

/-! Other ways to ask the same. -/

theorem nat_beq (n m : Nat) : (n == m) = decide (n = m) := rfl
theorem nat_bne (n m : Nat) : (n != m) = decide (¬ n = m) := by rw [bne, nat_beq]; simp
theorem nat_beq' (n m : Nat) : Nat.beq n m = decide (n = m) := rfl
theorem nat_ble (n m : Nat) : Nat.ble n m = decide (n ≤ m) := by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
theorem nat_blt (n m : Nat) : Nat.blt n m = decide (n < m) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
theorem nat_bit (n i : Nat) : n.testBit i = decide (n / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
theorem nat_min (n m : Nat) : min n m = if n ≤ m then n else m := Nat.min_def
theorem nat_max (n m : Nat) : max n m = if n ≤ m then m else n := Nat.max_def

/-! ## Calls -/

theorem nats_pre (h : Fine C desk c R) (h₁ : .value w (.nat n) ∈ R) (h₂ : .value v (.nat m) ∈ R) :
    Fine C desk c R ∧ .value w (.nat n) ∈ R ∧ .value v (.nat m) ∈ R := ⟨h, h₁, h₂⟩

/-! ## What's known about dividing -/

theorem shared_out {v n m : Nat} (is : v = n / m) : v ≤ n ∧ (0 < n → 1 < m → v < n) := is ▸ ⟨Nat.div_le_self .., fun n0 m1 => Nat.div_lt_self n0 m1⟩
theorem left_over {v n m : Nat} (is : v = n % m) : v ≤ n ∧ (0 < m → v < m) := is ▸ ⟨Nat.mod_le .., fun m0 => Nat.mod_lt _ m0⟩

/-! ## Powers and shifts -/

/-- **Math:** out · nᵏ, by nᵏ = (n²)ᵏᐟ² for an even k, and n · (n²)⁽ᵏ⁻¹⁾ᐟ² for an odd one

**English:** each time around, `k` is only half as large, so this takes as many turns as `k` has bits. It doesn't multiply with 1, since that would cost one more copy of a large number. That way it never needs more memory than one multiplication after the other. -/
def powOver (n k out : Nat) : Nat :=
  if k = 0 then out
  else if k = 1 then if out = 1 then n else out * n
  else if k % 2 = 0 then powOver (n * n) (k / 2) out
  else if out = 1 then powOver (n * n) (k / 2) n else powOver (n * n) (k / 2) (out * n)
termination_by k

theorem square_half (n k : Nat) : (n * n) ^ (k / 2) = n ^ (2 * (k / 2)) := by rw [Nat.pow_mul, Nat.pow_two]
theorem powOver_is (n k out : Nat) : powOver n k out = out * n ^ k := by
  induction k using Nat.strongRecOn generalizing n out with
  | ind k ih =>
    have half (h : k ≠ 0) : k / 2 < k := by omega
    have odd (h : ¬ k % 2 = 0) (m : Nat) : m * n * n ^ (2 * (k / 2)) = m * n ^ k := by
      rw [Nat.mul_assoc, Nat.mul_comm n, ← Nat.pow_succ]; congr 2; omega
    rw [powOver]
    split
    · rename_i h; rw [h, Nat.pow_zero, Nat.mul_one]
    · rename_i h; split
      · rename_i h1; rw [h1, Nat.pow_one]
        split
        · rename_i one; rw [one, Nat.one_mul]
        · rfl
      · split
        · rw [ih _ (half h), square_half]; congr 2; omega
        · rename_i o; split
          · rename_i one; rw [ih _ (half h), square_half, one, ← odd o, Nat.one_mul]
          · rw [ih _ (half h), square_half, odd o]
theorem nat_pow (n k : Nat) : n ^ k = powOver n k 1 := by rw [powOver_is, Nat.one_mul]
theorem nat_shl (n k : Nat) : n <<< k = n * 2 ^ k := Nat.shiftLeft_eq ..
theorem nat_shr (n k : Nat) : n >>> k = n / 2 ^ k := Nat.shiftRight_eq_div_pow ..

/-- **Math:** is n < 2ᵐ for some m = j, 2j, 4j, … with m ≤ k? Here p = 2ʲ.

**English:** then there's nothing left of `n` when it moves `k` bits to the right, and nobody has to work out 2ᵏ, which could be far larger than `n`. It never looks at a number with more than `k` bits, or with more than twice as many as `n`. -/
def movesOut (n k j p : Nat) : Bool := if n < p then true else if j = 0 then false else if k < j + j then false else movesOut n k (j + j) (p * p)
termination_by k - j

theorem movesOut_is {n k j p : Nat} (is : p = 2 ^ j) (le : j ≤ k) (h : movesOut n k j p = true) : n / 2 ^ k = 0 := by
  induction hm : k - j using Nat.strongRecOn generalizing j p with
  | ind m ih =>
    rw [movesOut] at h
    split at h
    · rename_i lt; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (is ▸ lt) (Nat.pow_le_pow_right (by decide) le))
    · split at h
      · contradiction
      split at h
      · contradiction
      · exact ih (k - (j + j)) (by omega) (by rw [is, ← Nat.pow_add]) (by omega) h rfl

/-- **Math:** ⌊n / 2ᵏ⌋, and it's 0 if 2ᵏ is far too large -/
theorem nat_shr_far (n k : Nat) : n >>> k = if k < 62 then n / 2 ^ k else if movesOut n k 62 4611686018427387904 then 0 else n / 2 ^ k := by
  rw [nat_shr]
  split
  · rfl
  · split
    · rename_i h; exact movesOut_is (by decide) (by omega) h
    · rfl
theorem nat_bit_far (n i : Nat) : n.testBit i = decide ((n >>> i) % 2 = 1) := by rw [nat_shr, nat_bit]

end LeanLean
