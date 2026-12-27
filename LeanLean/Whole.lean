import LeanLean.BigSteps

/-! # Layer 5: `Int`, whole numbers that can be below 0

A small `Int` goes in a word, the way Lean's own runtime does it: 32 bits of it, and below 0 it's counted down from 2³². This file has what `Making.lean` needs for that: how to ask such a word something, how to take the `Int` apart into
its two constructors, and how to make a new one.

One that needs more bits has no word yet. So a function that comes to one gives the same error as for no memory, and `f.room` says so. It's never a wrong number.

Adding and the rest are ordinary Lean functions at the end, each with a proof that it's the same as Lean's own. They go through the compiler like everything else. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece} {R : List Holder} {w v : Word} {i j : Int} {n k : Nat}

/-! ## The number in the word -/

namespace Layout

/-- **Math:** 2ᵇ / 2, the first number that stands for one below 0 -/
def intHalf (L : Layout) : Word := BitVec.ofNat 64 (2 ^ L.intBits / 2)
/-- **Math:** 2ᵇ − 1 -/
def intMask (L : Layout) : Word := BitVec.ofNat 64 (2 ^ L.intBits) - 1

theorem int_bits (L : Layout) : L.intBits ≤ 64 ∧ 2 ^ L.intBits ≤ 2 ^ 64 ∧ 2 * (2 ^ L.intBits / 2) = 2 ^ L.intBits ∧ 0 < 2 ^ L.intBits / 2 := by
  have h := Nat.le_trans (L.nat.le _) L.int_fits.2
  refine ⟨(Nat.pow_le_pow_iff_right (by decide)).1 h, h, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, L.intBits = b + 1 := ⟨L.intBits - 1, by have := L.int_fits.1; omega⟩
  have := Nat.pow_pos (n := b) (show 0 < 2 by decide)
  rw [hb, Nat.pow_succ]; omega

/-- **Math:** for a small i, the number is i, or i + 2ᵇ if i < 0 -/
theorem int_is (h : L.Holds i) : (0 ≤ i ∧ ((BitVec.ofInt L.intBits i).toNat : Int) = i) ∨ (i < 0 ∧ ((BitVec.ofInt L.intBits i).toNat : Int) = i + (2 ^ L.intBits : Nat)) := by
  have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
  have pos := Nat.pow_pos (n := L.intBits) (show 0 < 2 by decide)
  simp only [Holds, ← e] at h
  rw [BitVec.toNat_ofInt]
  rcases (by omega : i < 0 ∨ 0 ≤ i) with neg | ge
  · have k : i % (2 ^ L.intBits : Nat) = i + (2 ^ L.intBits : Nat) := by rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact .inr ⟨neg, by omega⟩
  · have k : i % (2 ^ L.intBits : Nat) = i := Int.emod_eq_of_lt ge (by omega)
    exact .inl ⟨ge, by omega⟩

theorem mask_nat (L : Layout) : L.intMask.toNat = 2 ^ L.intBits - 1 := by
  have := L.int_bits.2.1; have pos := Nat.pow_pos (n := L.intBits) (show 0 < 2 by decide)
  rw [intMask, BitVec.toNat_sub, BitVec.toNat_ofNat, show BitVec.toNat (1 : Word) = 1 from rfl]; omega
theorem half_nat (L : Layout) : L.intHalf.toNat = 2 ^ L.intBits / 2 := by
  have := L.int_bits; rw [intHalf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Layout

/-- **Math:** −2ᵇ ≤ 2i < 2ᵇ and w = word(i mod 2ᵇ)

**English:** `w` is the word for the small `Int` `i`. -/
def IntWord (L : Layout) (w : Word) (i : Int) : Prop := L.Holds i ∧ w = BitVec.ofNat 64 (L.intOf i)

theorem IntWord.num (h : IntWord L w i) : (w >>> L.nat.shift).toNat = (BitVec.ofInt L.intBits i).toNat := by
  rw [h.2, Layout.intOf, L.nat.back (L.int_num i), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) L.int_bits.2.1)]

/-! ## Questions -/

/-- **Is it below 0?** -/
def negInt (_C : Counts L) (w : Word) (i : Erased Int) (h : IntWord L w i.out) : {r : Bool // r = true ↔ i.out < 0} :=
  if small : (w >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨false, by
    have := L.int_bits
    have k := h.1; have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
    simp only [Layout.Holds, ← e] at k
    rw [h.num, L.half_nat] at small
    rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩ <;> simp <;> omega⟩
  else ⟨true, by
    have := L.int_bits
    have k := h.1; have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
    simp only [Layout.Holds, ← e] at k
    rw [h.num, L.half_nat] at small
    rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩ <;> simp <;> omega⟩

/-- What's inside of the constructor: n for `Int.ofNat n` and for `Int.negSucc n`. -/
def intPart : Int → Nat
  | .ofNat n => n
  | .negSucc n => n

theorem intPart_ge (h : 0 ≤ i) : (intPart i : Int) = i := by cases i with | ofNat => rfl | negSucc n => omega
theorem intPart_neg (h : i < 0) : (intPart i : Int) = -i - 1 := by cases i with | ofNat n => simp only [Int.ofNat_eq_natCast] at h; omega | negSucc n => simp only [intPart]; omega

/-- **The number inside of the constructor.** -/
def partInt (_C : Counts L) (w : Word) (i : Erased Int) (h : IntWord L w i.out) : {r : Word // r.toNat = intPart i.out ∧ 2 * r.toNat < 2 ^ L.intBits} :=
  if small : (w >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨w >>> L.nat.shift, by
    have := L.int_bits
    rw [h.num, L.half_nat] at small
    rw [h.num]
    rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩
    · have := intPart_ge a; omega
    · have k := h.1; have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
      simp only [Layout.Holds, ← e] at k; omega⟩
  else ⟨L.intMask - w >>> L.nat.shift, by
    have := L.int_bits; have b := (BitVec.ofInt L.intBits i.out).isLt
    rw [h.num, L.half_nat] at small
    rw [BitVec.toNat_sub, h.num, L.mask_nat]
    have k := h.1; have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
    simp only [Layout.Holds, ← e] at k
    rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩
    · omega
    · have := intPart_neg a; omega⟩

/-- What the word says about the number, in one line for each sign. -/
theorem IntWord.says (h : IntWord L w i) : ((w >>> L.nat.shift).toNat < L.intHalf.toNat ∧ i = ((w >>> L.nat.shift).toNat : Int)) ∨
    (¬ (w >>> L.nat.shift).toNat < L.intHalf.toNat ∧ i < 0 ∧ i = (w >>> L.nat.shift).toNat - (2 ^ L.intBits : Nat)) := by
  have := L.int_bits; have b := (BitVec.ofInt L.intBits i).isLt
  have k := h.1; have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
  simp only [Layout.Holds, ← e] at k
  rw [h.num, L.half_nat]
  rcases L.int_is h.1 with ⟨a, e⟩ | ⟨a, e⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, a, by omega⟩

/-- **Is the first one smaller?** With the same sign, the numbers are in the same order as their words. -/
def lessInt (_C : Counts L) (w v : Word) (i j : Erased Int) (h : IntWord L w i.out ∧ IntWord L v j.out) : {r : Bool // r = true ↔ i.out < j.out} :=
  if a : (w >>> L.nat.shift).toNat < L.intHalf.toNat then
    if b : (v >>> L.nat.shift).toNat < L.intHalf.toNat then
      if less : (w >>> L.nat.shift).toNat < (v >>> L.nat.shift).toNat then ⟨true, by have := h.1.says; have := h.2.says; simp; omega⟩
      else ⟨false, by have := h.1.says; have := h.2.says; simp; omega⟩
    else ⟨false, by have := h.1.says; have := h.2.says; simp; omega⟩
  else if b : (v >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨true, by have := h.1.says; have := h.2.says; simp; omega⟩
  else if less : (w >>> L.nat.shift).toNat < (v >>> L.nat.shift).toNat then ⟨true, by have := h.1.says; have := h.2.says; simp; omega⟩
  else ⟨false, by have := h.1.says; have := h.2.says; simp; omega⟩

/-- **Are they the same?** -/
def sameInt (_C : Counts L) (w v : Word) (i j : Erased Int) (h : IntWord L w i.out ∧ IntWord L v j.out) : {r : Bool // r = true ↔ i.out = j.out} :=
  if same : w = v then ⟨true, by
    have a := h.1.says; have b := h.2.says; rw [same] at a; simp; omega⟩
  else ⟨false, by simp only [Bool.false_eq_true, false_iff]; intro e; exact same (h.1.2.trans ((congrArg (fun i => BitVec.ofNat 64 (L.intOf i)) e).trans h.2.2.symm))⟩

/-! ## In a pool -/

/-- What a word for an `Int` is. -/
theorem Fine.int_word (h : Fine C desk c R) (mem : .value w (.int i) ∈ R) : IntWord L w i := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h
  cases is _ _ mem with | int small word => exact ⟨small, word⟩
theorem Fine.int_words (h : Fine C desk c R) (a : .value w (.int i) ∈ R) (b : .value v (.int j) ∈ R) : IntWord L w i ∧ IntWord L v j := ⟨h.int_word a, h.int_word b⟩
theorem Fine.int_free (h : Fine C desk c (.value w (.int i) :: R)) : ¬ L.real w := by
  have k := h.int_word (.head _); exact k.2 ▸ C.int_unreal k.1
theorem Seen.take_int (h : Seen C desk c R [(w, .int i)]) : Fine C desk c (.value w (.int i) :: R) :=
  h.take fun _ is => by cases is with | int small word => exact word ▸ C.int_unreal small

/-- `Int.ofNat n` has the same word as `n`. -/
theorem Fine.addInt (h : Fine C desk c R) (small : 2 * n < 2 ^ L.intBits) (is : w = BitVec.ofNat 64 (L.nat.of n)) : Fine C desk c (.value w (.int (.ofNat n)) :: R) := by
  have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
  have k : L.Holds (.ofNat n) := by simp only [Layout.Holds, ← e, Int.ofNat_eq_natCast]; omega
  have num : (BitVec.ofInt L.intBits (.ofNat n)).toNat = n := by
    rcases L.int_is k with ⟨a, e'⟩ | ⟨a, e'⟩
    · exact Int.ofNat.inj e'
    · exact absurd a (Int.not_lt.2 (Int.natCast_nonneg n))
  refine h.add (is ▸ C.nat_unreal n ?_) fun _ => .int k (by rw [is, Layout.intOf, num])
  have := L.int_num (.ofNat n); rwa [Layout.intOf, num] at this
/-- And `Int.negSucc n` has the one for 2ᵇ − 1 − n. -/
theorem Fine.addNegInt (h : Fine C desk c R) (small : 2 * n < 2 ^ L.intBits) (all : k + 1 = 2 ^ L.intBits) (is : w = BitVec.ofNat 64 (L.nat.of (k - n))) :
    Fine C desk c (.value w (.int (.negSucc n)) :: R) := by
  have e : ((2 ^ L.intBits : Nat) : Int) = 2 ^ L.intBits := by simp
  have := L.int_bits
  have is' : Int.negSucc n = -(n : Int) - 1 := by omega
  have h' : L.Holds (.negSucc n) := by simp only [Layout.Holds, ← e, is']; omega
  have num : (BitVec.ofInt L.intBits (.negSucc n)).toNat = k - n := by rcases L.int_is h' with ⟨a, e⟩ | ⟨a, e⟩ <;> omega
  refine h.add (is ▸ C.nat_unreal _ ?_) fun _ => .int h' (by rw [is, Layout.intOf, num])
  have := L.int_num (.negSucc n); rwa [Layout.intOf, num] at this

/-! ## The questions that the compiler asks -/

/-- `i < 0`, asked by a function. -/
def intNeg (i : Int) : Bool := decide (i < 0)
/-- `i < j`, asked by a function. -/
def intLess (i j : Int) : Bool := decide (i < j)
/-- `i = j`, asked by a function. -/
def intSame (i j : Int) : Bool := decide (i = j)

theorem intNeg_got {x : Bool} (h : x = true ↔ i < 0) : intNeg i = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intLess_got {x : Bool} (h : x = true ↔ i < j) : intLess i j = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intSame_got {x : Bool} (h : x = true ↔ i = j) : intSame i j = x := by rw [Bool.eq_iff_iff, h]; exact decide_eq_true_iff
theorem intLess_lt (i j : Int) : (i < j) = (intLess i j = true) := (propext decide_eq_true_iff).symm
theorem intLess_le (i j : Int) : (i ≤ j) = ¬ (intLess j i = true) := by rw [← intLess_lt]; exact propext Int.not_lt.symm
theorem intSame_eq (i j : Int) : (i = j) = (intSame i j = true) := (propext decide_eq_true_iff).symm

/-- **Every `Int` is one of its two constructors**, and a question about the word says which. -/
theorem int_which (i : Int) : i = if intNeg i = true then .negSucc (intPart i) else .ofNat (intPart i) := by
  cases i with
  | ofNat n => rw [ite_eq_right (by simp [intNeg])]; rfl
  | negSucc n => rw [ite_eq_left (by simp only [intNeg, decide_eq_true_iff]; omega)]; rfl

/-- What's left after dividing is never more than what was there, and it's less than what it was divided by. -/
theorem mod_most (a b : Nat) : a % b ≤ a ∧ (b = 0 ∨ a % b < b) := ⟨Nat.mod_le a b, by rcases Nat.eq_zero_or_pos b with h | h; exact .inl h; exact .inr (Nat.mod_lt a h)⟩

theorem mul_most {a b : Nat} (ha : a ≤ 2147483648) (hb : b ≤ 2147483648) : a * b ≤ 4611686018427387904 := Nat.mul_le_mul ha hb

/-! ## Working something out

In Lean, `Int.add` and the others go by which constructors the two numbers are. So does each of these. They're functions of their own, so that a program calls them, and doesn't have all the cases in it each time. -/

/-- **Math:** a − b, for natural numbers -/
def intFrom (a b : Nat) : Int := if b ≤ a then .ofNat (a - b) else .negSucc (b - (a + 1))

theorem intFrom_is (a b : Nat) : intFrom a b = (a : Int) - b := by
  unfold intFrom; split
  · simp only [Int.ofNat_eq_natCast]; omega
  · omega

@[noinline] def intAdd (i j : Int) : Int := match i, j with
  | .ofNat m, .ofNat n => .ofNat (m + n)
  | .ofNat m, .negSucc n => intFrom m (n + 1)
  | .negSucc m, .ofNat n => intFrom n (m + 1)
  | .negSucc m, .negSucc n => .negSucc (m + n + 1)

@[noinline] def intSub (i j : Int) : Int := match i, j with
  | .ofNat m, .ofNat n => intFrom m n
  | .ofNat m, .negSucc n => .ofNat (m + n + 1)
  | .negSucc m, .ofNat n => .negSucc (m + n)
  | .negSucc m, .negSucc n => intFrom n m

@[noinline] def intMul (i j : Int) : Int := match i, j with
  | .ofNat m, .ofNat n => .ofNat (m * n)
  | .ofNat m, .negSucc n => intFrom 0 (m * (n + 1))
  | .negSucc m, .ofNat n => intFrom 0 ((m + 1) * n)
  | .negSucc m, .negSucc n => .ofNat ((m + 1) * (n + 1))

@[noinline] def intMinus (i : Int) : Int := match i with
  | .ofNat n => intFrom 0 n
  | .negSucc n => .ofNat (n + 1)

/-- How far it is from 0, and what's left after dividing by that: Lean's `/` and `%` give a rest that's never below 0. -/
@[noinline] def intMod (i j : Int) : Int :=
  let k := match j with | .ofNat n => n | .negSucc n => n + 1
  match i with
  | .ofNat m => if k = 0 then .ofNat m else .ofNat (m % k)
  | .negSucc m => if k = 0 then .negSucc m else intFrom k (m % k + 1)

@[noinline] def intDiv (i j : Int) : Int := match i, j with
  | .ofNat m, .ofNat n => if n = 0 then .ofNat 0 else .ofNat (m / n)
  | .ofNat m, .negSucc n => intFrom 0 (m / (n + 1))
  | .negSucc m, .ofNat n => if n = 0 then .ofNat 0 else .negSucc (m / n)
  | .negSucc m, .negSucc n => .ofNat (m / (n + 1) + 1)

private theorem neg_is (n : Nat) : Int.negSucc n = -(n : Int) - 1 := by omega

theorem int_add : Int.add = intAdd := by
  funext i j; show i + j = _
  cases i <;> cases j <;> simp only [intAdd, intFrom_is, neg_is, Int.ofNat_eq_natCast] <;> omega
theorem int_sub : Int.sub = intSub := by
  funext i j; show i - j = _
  cases i <;> cases j <;> simp only [intSub, intFrom_is, neg_is, Int.ofNat_eq_natCast] <;> omega
theorem int_mul : Int.mul = intMul := by
  funext i j; show i * j = _
  cases i <;> cases j <;> simp only [intMul, intFrom_is, neg_is, Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] <;> grind
theorem int_minus : Int.neg = intMinus := by
  funext i; show -i = _
  cases i <;> simp only [intMinus, intFrom_is, neg_is, Int.ofNat_eq_natCast] <;> omega
theorem int_div : Int.ediv = intDiv := by
  funext i j; show i / j = _
  match i, j with
  | .ofNat m, .ofNat 0 => exact congrArg Int.ofNat (Nat.div_zero m)
  | .ofNat m, .ofNat (n + 1) => rfl
  | .ofNat m, .negSucc n => simp only [intDiv, intFrom_is]; show -((m / (n + 1) : Nat) : Int) = _; omega
  | .negSucc m, .ofNat 0 => rfl
  | .negSucc m, .ofNat (n + 1) => rfl
  | .negSucc m, .negSucc n => rfl
theorem int_mod : Int.emod = intMod := by
  funext i j
  have k : intMod i j = match i with | .ofNat m => if j.natAbs = 0 then .ofNat m else .ofNat (m % j.natAbs) | .negSucc m => if j.natAbs = 0 then .negSucc m else intFrom j.natAbs (m % j.natAbs + 1) := by cases j <;> rfl
  rw [k]
  cases i with
  | ofNat m =>
    show ((m % j.natAbs : Nat) : Int) = if _ then _ else _
    split
    · next z => rw [z, Nat.mod_zero]; rfl
    · rfl
  | negSucc m =>
    show Int.subNatNat j.natAbs (m % j.natAbs + 1) = if _ then _ else _
    rw [Int.subNatNat_eq_coe, intFrom_is]
    split
    · next z => rw [z, Nat.mod_zero, neg_is]; omega
    · rfl

end LeanLean
