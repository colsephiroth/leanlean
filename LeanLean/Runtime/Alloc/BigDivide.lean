import LeanLean.Runtime.Alloc.BigMade

/-! # Layer 5: dividing big numbers

It goes bit by bit, in one block. At the start the block has the first number in its lower half, and 0 in its upper half. Then for each bit, everything moves up by one, and if the upper half is as large as the second
number by now, that number is taken away from it and the lowest bit is set. At the end the upper half is what's left over, and the lower half is the answer.

There are quicker ways, and their proofs are longer. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w v a b : Word} {n m s r i j k l left : Nat}

attribute [local instance] lowestFirst

/-! ## Why that's right -/

/-- **Math:** V + q · D = 2ᵗ · n + q, where D = m · 2ᵏ, q < 2ᵗ and V < D

**English:** what's true after `t` bits, where the block says `V`. -/
structure Halfway (n D P V q : Nat) : Prop where
  is   : V + q * D = P * n + q
  less : q < P
  low  : V < D

theorem Halfway.start {D : Nat} (h : n < D) : Halfway n D 1 n 0 := ⟨by omega, by decide, h⟩
theorem Halfway.no {D P V q : Nat} (h : Halfway n D P V q) (low : 2 * V < D) : Halfway n D (2 * P) (2 * V) (2 * q) := by
  refine ⟨?_, by have := h.less; omega, low⟩
  have := h.is
  rw [Nat.mul_assoc, Nat.mul_assoc]; omega
theorem Halfway.yes {D P V q V' : Nat} (h : Halfway n D P V q) (high : 2 * V = D + V') : Halfway n D (2 * P) (V' + 1) (2 * q + 1) := by
  refine ⟨?_, by have := h.less; omega, by have := h.low; omega⟩
  have := h.is
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega

/-- After as many bits as the lower half has, both answers are there. -/
theorem Halfway.done {A V q : Nat} (h : Halfway n (m * A) A V q) (pos : 0 < A) : V % A = n / m ∧ V / A = n % m := by
  have is := h.is; have low := h.low; have less := h.less
  have e : V + q * m * A = A * n + q := by rw [Nat.mul_assoc]; exact is
  have rest : V / A < m := (Nat.div_lt_iff_lt_mul pos).2 low
  have hq : V % A = q := by
    have := congrArg (· % A) e
    simpa [Nat.add_mul_mod_self_right, Nat.mul_add_mod, Nat.mod_eq_of_lt less] using this
  have hr : V / A + q * m = n := by
    have := congrArg (· / A) e
    simpa [Nat.add_mul_div_right _ _ pos, Nat.mul_add_div pos, Nat.div_eq_of_lt less] using this
  have n_is : n = V / A + m * q := by rw [Nat.mul_comm m q]; exact hr.symm
  have pm : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at low; exact Nat.not_lt_zero _ low
  constructor
  · rw [hq]; conv => rhs; rw [n_is]
    rw [Nat.add_mul_div_left _ _ pm, Nat.div_eq_of_lt rest, Nat.zero_add]
  · conv => rhs; rw [n_is]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rest]

/-! ## The words of a block -/

namespace SoFar

/-- What's in the block is what the number says. -/
theorem word (h : SoFar C desk left c a r k s R) (hi : i < k) : (c.num (a.toNat + (C.bigAt + 8 * i))).toNat = wordOf s i := by
  obtain ⟨ws, b, rfl, rfl⟩ := h
  rw [b.wrote i hi, wordOf, wordsNat_at hi]

/-- Only the lower words. -/
theorem cut (h : SoFar C desk left c a r k s R) (le : j ≤ k) : SoFar C desk left c a r j (s % 2 ^ (64 * j)) R := by
  obtain ⟨ws, b, rfl, rfl⟩ := h
  refine ⟨ws.take j, ⟨b.fine, b.there, b.ok, b.room, ?_, ?_, b.left_⟩, ?_, by simp; omega⟩
  · have := b.fits; simp only [List.length_take]; omega
  · intro i hi
    have hi' : i < ws.length := by simp only [List.length_take] at hi; omega
    rw [b.wrote i hi', List.getElem_take]
  · have e := congrArg wordsNat (List.take_append_drop j ws)
    rw [wordsNat_append] at e
    have lt := wordsNat_lt (ws.take j)
    rw [show (ws.take j).length = j by simp; omega] at e lt
    rw [← e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

end SoFar

/-- Another word in one place changes nothing above it. -/
theorem above_set {B x t s' : Nat} (e : s = s' + B * x) (pos : 0 < B) (lt : t < 2 ^ 64) (is : x = s / B % 2 ^ 64) : (s' + B * t) / (B * 2 ^ 64) = s / (B * 2 ^ 64) := by
  have h₁ : s / B = s' / B + x := by rw [e, Nat.add_mul_div_left _ _ pos]
  have h₂ : (s' + B * t) / B = s' / B + t := Nat.add_mul_div_left _ _ pos
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h₂]; omega

/-- The same, written as three parts: what's below, the word, and what's above. -/
theorem parts_set {B x t s' : Nat} (e : s = s' + B * x) (is : x = s / B % 2 ^ 64) : s' + B * t = s % B + B * t + B * 2 ^ 64 * (s / (B * 2 ^ 64)) := by
  have h₁ := Nat.mod_add_div s B
  have h₂ : B * (s / B) = B * (2 ^ 64 * (s / B / 2 ^ 64) + x) := by congr 1; omega
  rw [Nat.div_div_eq_div_mul, Nat.mul_add, ← Nat.mul_assoc] at h₂; omega

/-! ## Twice as much -/

/-- **What's true each time around the loop.** The lowest `j` words are doubled, `x` is what's left over, and the others are still as they were in `l`. -/
structure Doubling (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r l s j k x : Nat) (R : List Holder) : Prop where
  sofar : SoFar C desk left c a r k s R
  upto  : j ≤ k
  rest  : s / 2 ^ (64 * j) = l / 2 ^ (64 * j)
  is    : s + 2 ^ (64 * j) * x = l + l % 2 ^ (64 * j)
  one   : x ≤ 1

theorem Doubling.next {x : Nat} (h : Doubling C desk left c a r l s j k x R) (more : j < k) :
    Can c a (C.bigAt + 8 * j) ∧ ∀ (t : Word) (x' : Nat), x' ≤ 1 → t.toNat + 2 ^ 64 * x' = (c.num (a.toNat + (C.bigAt + 8 * j))).toNat + (c.num (a.toNat + (C.bigAt + 8 * j))).toNat + x →
      ∃ s', Doubling C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * j))) t) a r l s' (j + 1) k x' R := by
  refine ⟨(h.sofar.set 0 more).1, fun t x' one is => ?_⟩
  obtain ⟨-, s', e, p⟩ := h.sofar.set t more
  have old := h.sofar.word more
  have same : wordOf s j = wordOf l j := by rw [wordOf, wordOf, h.rest]
  refine ⟨_, p, more, ?_, ?_, one⟩
  · have rest : s / 2 ^ (64 * (j + 1)) = l / 2 ^ (64 * (j + 1)) := by rw [pow_word, ← Nat.div_div_eq_div_mul, h.rest, Nat.div_div_eq_div_mul]
    rw [← rest, pow_word]
    exact above_set e (pow_words_pos j) t.isLt old
  · have was := h.is
    have := congrArg (2 ^ (64 * j) * ·) is
    rw [mod_word, ← same, ← old, pow_word, Nat.mul_assoc]
    generalize 2 ^ (64 * j) = B at *
    generalize (c.num (a.toNat + (C.bigAt + 8 * j))).toNat = q at *
    simp only [Nat.mul_add] at this; omega

/-- **Double the number in the block**, from word `j` on. `x` is what's left over from the last one. The answer is what's left over at the end. -/
def doubleFrom (C : Counts L) (desk : Erased Word) (a j k x : Word) (r left l s : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Doubling C desk.out left.out P.bytes.out a r.out l.out s.out j.toNat k.toNat x.toNat R.out) :
    {z : Word × Pool // ∃ s', SoFar C desk.out left.out z.2.bytes.out a r.out k.toNat s' R.out ∧ s' + 2 ^ (64 * k.toNat) * z.1.toNat = 2 * l.out ∧ z.1.toNat ≤ 1} :=
  if z : j = k then ⟨(x, P), s.out, h.sofar, by
    have e := h.is; have lt := h.sofar.lt; have rest := h.rest
    rw [z] at e rest
    rw [Nat.div_eq_of_lt lt] at rest
    have := (Nat.div_eq_zero_iff_lt (pow_words_pos _)).1 rest.symm
    rw [Nat.mod_eq_of_lt this] at e; show _ + _ * x.toNat = _; omega, h.one⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.upto fun e => z (BitVec.eq_of_toNat_eq e)
    have small := h.sofar.below; have few := h.sofar.few
    have can := (h.next more).1
    let d := P.next a j C.bigAt can
    let t := addWords ⟨d⟩ ⟨d⟩ ⟨x⟩
    have is : t.1.toBitVec.toNat + 2 ^ 64 * t.2.toBitVec.toNat = (P.bytes.out.num (a.toNat + (C.bigAt + 8 * j.toNat))).toNat + (P.bytes.out.num (a.toNat + (C.bigAt + 8 * j.toNat))).toNat + x.toNat ∧ t.2.toBitVec.toNat ≤ 1 := by
      rw [← Pool.next_eq P a j C.bigAt can]; exact addWords_is ⟨d⟩ ⟨d⟩ ⟨x⟩ h.one
    have next := (h.next more).2 t.1.toBitVec t.2.toBitVec.toNat is.2 is.1
    doubleFrom C desk a (j + 1) k t.2.toBitVec r left l (.mk next.choose) R (P.setNext a j C.bigAt t.1.toBitVec can) (by
      rw [word_next more k.isLt, Pool.setNext_out, Erased.out_mk]; exact next.choose_spec)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-! ## Taking a number away from the upper half -/

/-- **What's true each time around the loop.** `l` is what was there before. The lowest `j` words of the number `w` are taken away from what starts at word `i`, and `x` says if something's missing. -/
structure Off (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a b w : Word) (r n l s i j k x : Nat) (R : List Holder) : Prop where
  sofar : SoFar C desk left c a r (i + k) s R
  first : .value w (.nat n) ∈ R
  start : b.toNat = a.toNat + 8 * i
  upto  : j ≤ k
  is    : s + 2 ^ (64 * i) * (n % 2 ^ (64 * j)) = l + 2 ^ (64 * (i + j)) * x
  one   : x ≤ 1

theorem Off.next {x x' : Nat} (h : Off C desk left c a b w r n l s i j k x R) (more : j < k) :
    Can c b (C.bigAt + 8 * j) ∧ ∀ t : Word, x' ≤ 1 → t.toNat + wordOf n j + x = (c.num (b.toNat + (C.bigAt + 8 * j))).toNat + 2 ^ 64 * x' →
      ∃ s', Off C desk left (c.putNum (BitVec.ofNat 64 (b.toNat + (C.bigAt + 8 * j))) t) a b w r n l s' i (j + 1) k x' R := by
  have at_ := at_row (C := C) h.start j
  have can := (h.sofar.set 0 (i := i + j) (by omega)).1
  refine ⟨⟨can.narrow, by have := can.room; omega, fun q hq => can.has q (by rw [← at_]; exact hq)⟩, fun t one is => ?_⟩
  rw [at_] at is ⊢
  obtain ⟨-, s', e, p⟩ := h.sofar.set t (i := i + j) (by omega)
  refine ⟨_, p, h.first, h.start, more, ?_, one⟩
  have old := h.is
  have := congrArg (2 ^ (64 * (i + j)) * ·) is
  rw [mod_word, ← Nat.add_assoc, pow_word, Nat.mul_assoc, Nat.mul_add (2 ^ (64 * i)), ← Nat.mul_assoc (2 ^ (64 * i)) (2 ^ (64 * j)), ← pow_words]
  generalize 2 ^ (64 * (i + j)) = B at *
  generalize (c.num (a.toNat + (C.bigAt + 8 * (i + j)))).toNat = q at *
  simp only [Nat.mul_add] at this; omega

/-- One word less. What's missing for the next one comes back too. -/
def offTurn (C : Counts L) (desk : Erased Word) (b w j x : Word) (a : Erased Word) (r left n l s i k : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Off C desk.out left.out P.bytes.out a.out b w r.out n.out l.out s.out i.out j.toNat k.out x.toNat R.out ∧ j.toNat < k.out) :
    {z : Word × Pool // ∃ s', Off C desk.out left.out z.2.bytes.out a.out b w r.out n.out l.out s' i.out (j.toNat + 1) k.out z.1.toNat R.out} :=
  have small := h.1.sofar.below; have few := h.1.sofar.few; have more := h.2
  let p := readWord C desk w j n (.mk (.room a.out r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.sofar.fine, .tail _ h.1.first⟩, by omega⟩)
  have can := (h.1.next (x' := 0) more).1
  let d := P.next b j C.bigAt can
  let t := subWords ⟨d⟩ ⟨p.1⟩ ⟨x⟩
  have is := subWords_is ⟨d⟩ ⟨p.1⟩ ⟨x⟩ h.1.one
  have next := (h.1.next (x' := t.2.toNat) more).2 t.1.toBitVec is.2 (by rw [← p.2, ← Pool.next_eq P b j C.bigAt can]; exact is.1)
  ⟨(t.2.toBitVec, P.setNext b j C.bigAt t.1.toBitVec can), next.choose, by rw [Pool.setNext_out]; exact next.choose_spec⟩

/-- **Take the number `w` away** from what starts at word `i` of the block. The answer says if that was too much. -/
def offFrom (C : Counts L) (desk : Erased Word) (b w j k x : Word) (a : Erased Word) (r left n l s i : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Off C desk.out left.out P.bytes.out a.out b w r.out n.out l.out s.out i.out j.toNat k.toNat x.toNat R.out ∧ wordsFor n.out ≤ k.toNat) :
    {z : Word × Pool // ∃ s', SoFar C desk.out left.out z.2.bytes.out a.out r.out (i.out + k.toNat) s' R.out ∧ s' + 2 ^ (64 * i.out) * n.out = l.out + 2 ^ (64 * (i.out + k.toNat)) * z.1.toNat ∧ z.1.toNat ≤ 1} :=
  if z : j = k then ⟨(x, P), s.out, h.1.sofar, by have e := h.1.is; rw [z, mod_wordsFor h.2] at e; exact e, h.1.one⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.1.upto fun e => z (BitVec.eq_of_toNat_eq e)
    let t := offTurn C desk b w j x a r left n l s i (.mk k.toNat) R P (by rw [Erased.out_mk]; exact ⟨h.1, more⟩)
    offFrom C desk b w (j + 1) k t.1.1 a r left n l (.mk t.2.choose) i R t.1.2 (by
      rw [word_next more k.isLt]; have p := t.2.choose_spec; simp only [Erased.out_mk] at p ⊢; exact ⟨p, h.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-! ## Bit by bit -/

/-- **Copy a number** into an empty block, from word `j` on. After its last word come zeros. -/
def copyFrom (C : Counts L) (desk : Erased Word) (a w j k : Word) (r left n : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out j.toNat (n.out % 2 ^ (64 * j.toNat)) R.out ∧ .value w (.nat n.out) ∈ R.out) ∧ j.toNat ≤ k.toNat ∧ C.bigAt + 8 * k.toNat ≤ r.out) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.toNat (n.out % 2 ^ (64 * k.toNat)) R.out} :=
  if z : j = k then ⟨P, by rw [← z]; exact h.1.1⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.2.1 fun e => z (BitVec.eq_of_toNat_eq e)
    have small := h.1.1.few
    let x := readWord C desk w j n (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.1.fine, .tail _ h.1.2⟩, small⟩)
    have p := h.1.1.push x.1 (by omega)
    copyFrom C desk a w (j + 1) k r left n R (P.setNext a j C.bigAt x.1 p.1) (by
      rw [Pool.setNext_out, word_next more k.isLt]; exact ⟨⟨p.2.same (by rw [mod_word, x.2]), h.1.2⟩, more, h.2.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-- **What's true after some of the bits.** `i` is how many words the lower half has, and `k` is the same for the upper half. -/
structure Halving (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a w : Word) (r n m l q P i k : Nat) (R : List Holder) : Prop where
  sofar : SoFar C desk left c a r (i + k) l R
  other : .value w (.nat m) ∈ R
  room  : C.bigAt + 8 * (i + k + 1) ≤ r
  fits  : wordsFor m ≤ k
  some_ : 0 < i
  half  : Halfway n (m * 2 ^ (64 * i)) P l q

/-- Where the upper half starts. -/
theorem upper_at {a i : Word} (h : a.toNat + 8 * i.toNat < 2 ^ 64) : (i * 8 + a).toNat = a.toNat + 8 * i.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : Word).toNat = 8 from rfl]; omega

/-- **It was too much**: put the number back. -/
def putBack (C : Counts L) (desk : Erased Word) (a w i k : Word) (r left m l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out (i.toNat + k.toNat) l.out R.out ∧ .value w (.nat m.out) ∈ R.out) ∧ C.bigAt + 8 * (i.toNat + k.toNat + 1) ≤ r.out ∧ wordsFor m.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (i.toNat + k.toNat) ((l.out + 2 ^ (64 * i.toNat) * m.out) % 2 ^ (64 * (i.toNat + k.toNat))) R.out} :=
  have small := h.1.1.below
  let P₁ := rowFrom C desk (i * 8 + a) w 1 0 k 0 (.mk a) r left m l l (.mk i.toNat) R P (by
    rw [Erased.out_mk, Erased.out_mk]
    exact ⟨⟨h.1.1, h.1.2, upper_at (by omega), h.2.1, Nat.zero_le _, by simp [Nat.mod_one]⟩, h.2.2⟩)
  ⟨P₁.1, by
    have t := P₁.2
    simp only [Erased.out_mk, show (1 : Word).toNat = 1 from rfl, Nat.mul_one] at t
    exact t.cut (Nat.le_succ _)⟩

/-- **It fits**: set the lowest bit. -/
def bitOn (C : Counts L) (desk : Erased Word) (a : Word) (r left k l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : SoFar C desk.out left.out P.bytes.out a r.out k.out l.out R.out ∧ 0 < k.out ∧ l.out % 2 = 0) : {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.out (l.out + 1) R.out} :=
  have can := (h.1.set 0 h.2.1).1
  let x := P.get a (C.bigAt + 8 * 0) can
  have next := h.1.set (x + 1) h.2.1
  ⟨P.set a (C.bigAt + 8 * 0) (x + 1) can, by
    obtain ⟨-, s', e, p⟩ := next
    have w := h.1.word h.2.1
    rw [Pool.set_out]
    refine p.same ?_
    have hx : x.toNat = l.out % 2 ^ 64 := by simp only [x, Pool.get_eq]; rw [w, wordOf]; simp
    have one : (x + 1).toNat = x.toNat + 1 := by rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl]; have := h.2.2; omega
    rw [one, hx, ← show wordOf l.out 0 = l.out % 2 ^ 64 by rw [wordOf]; simp, ← w]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at e ⊢; omega⟩

theorem even_pow (h : 0 < i) (n : Nat) : 2 ^ (64 * i) * n % 2 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.zero_add, pow_word, Nat.mul_right_comm, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by decide, ← Nat.mul_assoc, Nat.mul_right_comm]; exact Nat.mul_mod_left ..

/-- Twice as much, less `D`, is too little: then putting `D` back gives the double again. -/
theorem too_much {B D l s s' x y : Nat} (hx : s + B * x = 2 * l) (hy : s' + D = s + B * y) (x0 : x = 0) (y1 : y = 1) (lt : s < B) (lt' : s' < B) : (s' + D) % B = 2 * l ∧ 2 * l < D := by
  subst x0 y1
  rw [hy, Nat.mul_one, Nat.add_mod_right, Nat.mod_eq_of_lt lt]; omega
theorem it_fits {B D l s s' x y : Nat} (hx : s + B * x = 2 * l) (hy : s' + D = s + B * y) (no : ¬ (x = 0 ∧ y = 1)) (x1 : x ≤ 1) (y1 : y ≤ 1) (top : D < B) (low : l < D) : 2 * l = D + s' := by
  have : x = 0 ∨ x = 1 := by omega
  have : y = 0 ∨ y = 1 := by omega
  rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;> rcases ‹y = 0 ∨ y = 1› with rfl | rfl <;> omega

/-- **One bit**: double what's there, and take the number away if it fits. -/
def bitTurn (C : Counts L) (desk : Erased Word) (a w i k : Word) (r left n m l q T : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Halving C desk.out left.out P.bytes.out a w r.out n.out m.out l.out q.out T.out i.toNat k.toNat R.out) :
    {P' : Pool // ∃ l' q', Halving C desk.out left.out P'.bytes.out a w r.out n.out m.out l' q' (2 * T.out) i.toNat k.toNat R.out} :=
  have below := h.sofar.below; have few := h.sofar.few; have room := h.room
  have hk : (i + k).toNat = i.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  let x := doubleFrom C desk a 0 (i + k) 0 r left l l R P (by rw [hk]; exact ⟨h.sofar, Nat.zero_le _, rfl, by simp [Nat.mod_one], Nat.zero_le _⟩)
  have hx : ∃ s', SoFar C desk.out left.out x.1.2.bytes.out a r.out (i.toNat + k.toNat) s' R.out ∧ s' + 2 ^ (64 * (i.toNat + k.toNat)) * x.1.1.toNat = 2 * l.out ∧ x.1.1.toNat ≤ 1 :=
    let ⟨s', a, b, c⟩ := x.2; ⟨s', a.count hk, by rw [← hk]; exact b, c⟩
  let y := offFrom C desk (i * 8 + a) w 0 k 0 (.mk a) r left m (.mk hx.choose) (.mk hx.choose) (.mk i.toNat) R x.1.2 (by
    simp only [Erased.out_mk]
    exact ⟨⟨hx.choose_spec.1, h.other, upper_at (by omega), Nat.zero_le _, by simp [Nat.mod_one], Nat.zero_le _⟩, h.fits⟩)
  have hy : ∃ s', SoFar C desk.out left.out y.1.2.bytes.out a r.out (i.toNat + k.toNat) s' R.out ∧ s' + 2 ^ (64 * i.toNat) * m.out = hx.choose + 2 ^ (64 * (i.toNat + k.toNat)) * y.1.1.toNat ∧ y.1.1.toNat ≤ 1 := by
    have t := y.2; simp only [Erased.out_mk] at t; exact t
  have lt := hy.choose_spec.1.lt
  if no : x.1.1 = 0 ∧ y.1.1 = 1 then
    let P₁ := putBack C desk a w i k r left m (.mk hy.choose) R y.1.2 (by simp only [Erased.out_mk]; exact ⟨⟨hy.choose_spec.1, h.other⟩, h.room, h.fits⟩)
    ⟨P₁.1, by
      have t := P₁.2
      have k := too_much hx.choose_spec.2.1 hy.choose_spec.2.1 (congrArg BitVec.toNat no.1) (congrArg BitVec.toNat no.2) hx.choose_spec.1.lt lt
      simp only [Erased.out_mk] at t
      exact ⟨_, _, t.same k.1, h.other, h.room, h.fits, h.some_, h.half.no (by rw [Nat.mul_comm m.out]; exact k.2)⟩⟩
  else
    have key : 2 * l.out = 2 ^ (64 * i.toNat) * m.out + hy.choose := by
      refine it_fits hx.choose_spec.2.1 hy.choose_spec.2.1 (fun e => no ⟨BitVec.eq_of_toNat_eq e.1, BitVec.eq_of_toNat_eq e.2⟩) hx.choose_spec.2.2 hy.choose_spec.2.2 ?_ (by rw [Nat.mul_comm]; exact h.half.low)
      rw [pow_words]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (lt_wordsFor _) (Nat.pow_le_pow_right (by decide) (by have := h.fits; omega))) (pow_words_pos _)
    let P₁ := bitOn C desk a r left (.mk (i.toNat + k.toNat)) (.mk hy.choose) R y.1.2 (by
      simp only [Erased.out_mk]
      exact ⟨hy.choose_spec.1, by have := h.some_; omega, by have := even_pow h.some_ m.out; have := key; omega⟩)
    ⟨P₁.1, by
      have t := P₁.2
      simp only [Erased.out_mk] at t
      exact ⟨_, _, t, h.other, h.room, h.fits, h.some_, h.half.yes (by rw [Nat.mul_comm m.out]; exact key)⟩⟩

/-- **All the bits.** `g` is how many are left. -/
def bitsFrom (C : Counts L) (desk : Erased Word) (a w i k g : Word) (r left n m l q : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (g.toNat ≤ 64 * i.toNat ∧ 0 < m.out) ∧ Halving C desk.out left.out P.bytes.out a w r.out n.out m.out l.out q.out (2 ^ (64 * i.toNat - g.toNat)) i.toNat k.toNat R.out) :
    {P' : Pool // ∃ l', SoFar C desk.out left.out P'.bytes.out a r.out (i.toNat + k.toNat) l' R.out ∧ l' % 2 ^ (64 * i.toNat) = n.out / m.out ∧ l' / 2 ^ (64 * i.toNat) = n.out % m.out} :=
  if z : g = 0 then ⟨P, l.out, h.2.sofar, by have t := h.2.half; rw [z] at t; exact t.done (pow_words_pos _)⟩
  else
    have pos : 0 < g.toNat := Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
    have less : (g - 1).toNat = g.toNat - 1 := by rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 = _; omega
    let P₁ := bitTurn C desk a w i k r left n m l q (.mk (2 ^ (64 * i.toNat - g.toNat))) R P (by rw [Erased.out_mk]; exact h.2)
    bitsFrom C desk a w i k (g - 1) r left n m (.mk P₁.2.choose) (.mk P₁.2.choose_spec.choose) R P₁.1 (by
      have t := P₁.2.choose_spec.choose_spec
      simp only [Erased.out_mk] at t ⊢
      rw [less, show 64 * i.toNat - (g.toNat - 1) = (64 * i.toNat - g.toNat) + 1 by have := h.1.1; omega, Nat.pow_succ, Nat.mul_comm _ 2]
      exact ⟨⟨by have := h.1.1; omega, h.1.2⟩, t⟩)
termination_by g.toNat
decreasing_by rw [less]; omega

/-- **What's true while the upper half moves down.** `l` is what was there before. -/
structure Lowering (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r l s i j k : Nat) (R : List Holder) : Prop where
  sofar : SoFar C desk left c a r (i + k) s R
  upto  : j ≤ k
  some_ : 0 < i
  low   : s % 2 ^ (64 * j) = l / 2 ^ (64 * i) % 2 ^ (64 * j)
  rest  : s / 2 ^ (64 * j) = l / 2 ^ (64 * j)

theorem Lowering.next (h : Lowering C desk left c a r l s i j k R) (more : j < k) (t : Word) (is : t.toNat = wordOf s (i + j)) :
    ∃ s', Lowering C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * j))) t) a r l s' i (j + 1) k R := by
  obtain ⟨-, s', e, p⟩ := h.sofar.set t (i := j) (by omega)
  have old := h.sofar.word (i := j) (by omega)
  have up : wordOf s (i + j) = wordOf (l / 2 ^ (64 * i)) j := by
    rw [wordOf, wordOf, Nat.div_div_eq_div_mul, ← pow_words, Nat.add_comm i j, pow_words, ← Nat.div_div_eq_div_mul, h.rest, Nat.div_div_eq_div_mul]
  refine ⟨_, p, more, h.some_, ?_, ?_⟩
  · rw [mod_word (l / _), ← h.low, ← up, ← is, parts_set e old, pow_word, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.mod_lt s (pow_words_pos j)
    have := Nat.mul_le_mul_left (2 ^ (64 * j)) (show t.toNat + 1 ≤ 2 ^ 64 from t.isLt)
    rw [Nat.mul_add] at this; omega
  · have rest : s / 2 ^ (64 * (j + 1)) = l / 2 ^ (64 * (j + 1)) := by rw [pow_word, ← Nat.div_div_eq_div_mul, h.rest, Nat.div_div_eq_div_mul]
    rw [← rest, pow_word]; exact above_set e (pow_words_pos j) t.isLt old

/-- **Move the upper half down** to where a number starts, from word `j` on. `b` is where the upper half starts. -/
def lowerFrom (C : Counts L) (desk : Erased Word) (a b j k : Word) (r left l s i : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Lowering C desk.out left.out P.bytes.out a r.out l.out s.out i.out j.toNat k.toNat R.out ∧ b.toNat = a.toNat + 8 * i.out) :
    {P' : Pool // ∃ s', SoFar C desk.out left.out P'.bytes.out a r.out (i.out + k.toNat) s' R.out ∧ s' % 2 ^ (64 * k.toNat) = l.out / 2 ^ (64 * i.out) % 2 ^ (64 * k.toNat)} :=
  if z : j = k then ⟨P, s.out, h.1.sofar, by have e := h.1.low; rw [z] at e; exact e⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.1.upto fun e => z (BitVec.eq_of_toNat_eq e)
    have below := h.1.sofar.below; have few := h.1.sofar.few
    have at_ := at_row (C := C) h.2 j.toNat
    have from_ := (h.1.sofar.set 0 (i := i.out + j.toNat) (by omega)).1
    have to := (h.1.sofar.set 0 (i := j.toNat) (by omega)).1
    have can : Can P.bytes.out b (C.bigAt + 8 * j.toNat) := ⟨from_.narrow, by have := from_.room; omega, fun q hq => from_.has q (by rw [← at_]; exact hq)⟩
    let x := P.next b j C.bigAt can
    have next := h.1.next more x (by simp only [x]; rw [Pool.next_eq, at_]; exact h.1.sofar.word (by omega))
    lowerFrom C desk a b (j + 1) k r left l (.mk next.choose) i R (P.setNext a j C.bigAt x to) (by
      rw [word_next more k.isLt, Pool.setNext_out, Erased.out_mk]; exact ⟨next.choose_spec, h.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-! ## The functions -/

/-- **Both answers at once**, in the block `a`: `n / m` in its lower `i` words, and `n % m` in the `k` words above. -/
def shareInto (C : Counts L) (desk : Erased Word) (a w v i k : Word) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (Building C desk.out left.out P.bytes.out a r.out [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * (i.toNat + k.toNat + 1) ≤ r.out) ∧
      (wordsFor n.out ≤ i.toNat ∧ wordsFor m.out ≤ k.toNat) ∧ 0 < m.out ∧ i.toNat < 2 ^ 32) :
    {P' : Pool // ∃ l, SoFar C desk.out left.out P'.bytes.out a r.out (i.toNat + k.toNat) l (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      l % 2 ^ (64 * i.toNat) = n.out / m.out ∧ l / 2 ^ (64 * i.toNat) = n.out % m.out} :=
  have small := h.1.1.below
  have hk : (i + k).toNat = i.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  have hg : (i * 64).toNat = 64 * i.toNat := by rw [BitVec.toNat_mul, show (64 : Word).toNat = 64 from rfl]; have := h.2.2.2; omega
  let P₁ := copyFrom C desk a w 0 (i + k) r left n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by
    simp only [Erased.out_mk]
    exact ⟨⟨(SoFar.start h.1.1).same (by simp [Nat.mod_one]), .head _⟩, Nat.zero_le _, by rw [hk]; have := h.1.2; omega⟩)
  let P₂ := bitsFrom C desk a v i k (i * 64) r left n m n (.mk 0) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P₁.1 (by
    have t := P₁.2
    simp only [Erased.out_mk] at t ⊢
    rw [hg, Nat.sub_self]
    have pos := wordsFor_pos n.out
    refine ⟨⟨Nat.le_refl _, h.2.2.1⟩, ⟨(t.count hk).same (by rw [hk]; exact mod_wordsFor (by omega)), .tail _ (.head _), h.1.2, h.2.1.2, by omega, .start ?_⟩⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (lt_wordsFor _) (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.le_mul_of_pos_left _ h.2.2.1))
  ⟨P₂.1, by have t := P₂.2; simp only [Erased.out_mk] at t; exact t⟩

/-- One of the two answers, where a number starts: `n % m` if `rest` says so, and otherwise `n / m`. -/
def oneHalf (C : Counts L) (desk : Erased Word) (a i k : Word) (rest : Bool) (r left n m l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out (i.toNat + k.toNat) l.out R.out ∧ l.out % 2 ^ (64 * i.toNat) = n.out / m.out ∧ l.out / 2 ^ (64 * i.toNat) = n.out % m.out) ∧
      0 < i.toNat ∧ 0 < m.out ∧ wordsFor m.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (if rest = true then k.toNat else i.toNat) (if rest = true then n.out % m.out else n.out / m.out) R.out} :=
  if yes : rest = true then
    let P₁ := lowerFrom C desk a (i * 8 + a) 0 k r left l l (.mk i.toNat) R P (by
      rw [Erased.out_mk]
      refine ⟨⟨h.1.1, Nat.zero_le _, h.2.1, by simp [Nat.mod_one], rfl⟩, upper_at ?_⟩
      have below := h.1.1.below; obtain ⟨ws, b, -, e⟩ := h.1.1; have := b.fits; omega)
    ⟨P₁.1, by
      obtain ⟨s', p, e⟩ := P₁.2
      rw [ite_eq_left yes, ite_eq_left yes]
      refine (p.cut (Nat.le_add_left ..)).same ?_
      rw [e, Erased.out_mk, h.1.2.2]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h.2.2.1) (Nat.lt_of_lt_of_le (lt_wordsFor _) (Nat.pow_le_pow_right (by decide) (by have := h.2.2.2; omega))))⟩
  else ⟨P, by rw [ite_eq_right yes, ite_eq_right yes]; exact (h.1.1.cut (Nat.le_add_right ..)).same h.1.2.1⟩

/-- Work out the answer in a new block `a`. How many words are there for it comes back too. -/
def shareWork (C : Counts L) (desk : Erased Word) (a w v : Word) (rest : Bool) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (Building C desk.out left.out P.bytes.out a r.out [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * (wordsFor n.out + wordsFor m.out + 1) ≤ r.out) ∧
      wordsFor n.out < 2 ^ 32 ∧ 0 < m.out) :
    {x : Word × Pool // SoFar C desk.out left.out x.2.bytes.out a r.out x.1.toNat (if rest = true then n.out % m.out else n.out / m.out) (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)} :=
  have mem₁ : Fine C desk.out P.bytes.out (.room a r.out :: .value w (.nat n.out) :: .value v (.nat m.out) :: R.out) := h.1.1.fine
  let i := countWords C desk w n (.mk (.room a r.out :: .value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨mem₁, .tail _ (.head _)⟩)
  let k := countWords C desk v m (.mk (.room a r.out :: .value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨mem₁, .tail _ (.tail _ (.head _))⟩)
  have hi := i.2.1; have hj := k.2.1
  let P₁ := shareInto C desk a w v i.1 k.1 r left n m R P
    ⟨⟨h.1.1, by rw [hi, hj]; exact h.1.2⟩, ⟨Nat.le_of_eq hi.symm, Nat.le_of_eq hj.symm⟩, h.2.2, by rw [hi]; exact h.2.1⟩
  let P₂ := oneHalf C desk a i.1 k.1 rest r left n m (.mk P₁.2.choose) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P₁.1 (by
    have p := P₁.2.choose_spec
    simp only [Erased.out_mk] at p ⊢
    exact ⟨p, by have := wordsFor_pos n.out; omega, h.2.2, Nat.le_of_eq hj.symm⟩)
  ⟨(if rest = true then k.1 else i.1, P₂.1), by
    have t := P₂.2
    simp only [Erased.out_mk] at t ⊢
    exact t.count (by split <;> rfl)⟩

/-- Work out the answer in a new block `a`, and let go of both numbers. -/
def shareEnd (C : Counts L) (desk a r w v : Word) (rest : Bool) (left n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : (Building C desk left.out P.bytes.out a r.toNat [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * (wordsFor n.out + wordsFor m.out + 1) ≤ r.toNat) ∧
      (wordsFor n.out < 2 ^ 32 ∧ 0 < m.out) ∧ b.out ≤ left.out + N.out) :
    {x : Word × Pool // Gives C desk (.nat (if rest = true then n.out % m.out else n.out / m.out)) R.out b.out N.out x} :=
  let y := shareWork C (.mk desk) a w v rest (.mk r.toNat) left n m R P (by simp only [Erased.out_mk]; exact ⟨h.1, h.2.1⟩)
  let x := endBig C desk a r y.1.1 w v left n m (.mk (if rest = true then n.out % m.out else n.out / m.out)) R b N y.1.2 (by
    have t := y.2
    simp only [Erased.out_mk] at t ⊢
    exact ⟨t, h.2.2⟩)
  ⟨x.1, by have t := x.2; simp only [Erased.out_mk] at t; exact t⟩

/-- `n / m` or `n % m`, when `n` doesn't fit in a word. -/
def shareBig (C : Counts L) (desk w v : Word) (rest : Bool) (n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ (L.nat.limit ≤ n.out ∧ 0 < m.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost n.out (wordsFor n.out + wordsFor m.out + 1) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (if rest = true then n.out % m.out else n.out / m.out)) R.out b.out N.out r} :=
  let i := countWords C (.mk desk) w n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
  let k := countWords C (.mk desk) v m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .tail _ (.head _)⟩)
  have hk : (i.1 + k.1 + 1).toNat = wordsFor n.out + wordsFor m.out + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, i.2.1, k.2.1, show (1 : Word).toNat = 1 from rfl]; have := i.2.2; have := k.2.2; omega
  have e := need_big (C := C) (k := wordsFor n.out + wordsFor m.out + 1) h.2.1.1
  if few : i.1.toNat ≤ C.bigMost then
    let new := newBig C desk (i.1 + k.1 + 1) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, by omega⟩)
    have o : NewBig C desk (wordsFor n.out + wordsFor m.out + 1) P (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) new.1 := new.2.same hk (Erased.out_mk _)
    if z : new.1.1 = 0 then
      let r := noBig C desk w v n m (.mk (.nat (if rest = true then n.out % m.out else n.out / m.out))) R b N new.1.2.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
    else
      have t := o.ok z
      shareEnd C desk new.1.1 new.1.2.1 w v rest (.mk (o.still z)) n m R b N new.1.2.2 (by
        rw [Erased.out_mk]; exact ⟨⟨t.1, t.2.1⟩, ⟨by have := C.big_fits; have := i.2.1; omega, h.2.1.2⟩, by have := t.2.2; have := h.2.2; omega⟩)
  else
    let r := noBig C desk w v n m (.mk (.nat (if rest = true then n.out % m.out else n.out / m.out))) R b N P ⟨h.1, by
      have lt := Piece.left_lt P.bytes.out desk
      have := h.2.2
      rw [← e, numberNeed, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (by have := i.2.1; omega)] at this; omega⟩
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- For a pool, a small number is 0 if its word is the one for 0. -/
theorem Fine.zero_iff {x : Word} {k : Nat} {R : List Holder} (h : Fine C desk c R) (mem : .value x (.nat k) ∈ R) : x = natOf L 0 ↔ k = 0 := by
  have k0 := h.nat_word mem
  have z : natOf L 0 = BitVec.ofNat 64 (L.nat.of 0) := natOf_is (L := L) (x := 0) L.nat.limit_pos
  constructor
  · intro e
    have real : ¬ L.real x := by rw [e, z]; exact C.nat_unreal 0 (L.nat.small_iff.2 L.nat.limit_pos)
    rw [← (h.small_is mem real).1, e, z, L.nat.back (L.nat.small_iff.2 L.nat.limit_pos)]; rfl
  · rintro rfl; rw [k0.2 (L.nat.small_iff.2 L.nat.limit_pos), z]

-- What it warns about is only there for the proofs. The machine never divides by 0.
set_option linter.panic false in
/-- **`n / m`**, for a pool. Dividing by 0 gives 0, as in Lean.

**Math:** divNat(n, m) = ⌊n / m⌋, with ⌊n / 0⌋ = 0

**English:** dividing a big number goes bit by bit, in a single block. When all bits are done, the lower half of the block has the answer, and the upper half has what's left over.

**Goal:** Lean's numbers have no largest one, and its source divides them for example to print them. For those that don't fit in a register, this is the code that does it.

**Ways:**
- `v = natOf L 0`: if `m` is 0, the answer is 0.
  Why: that's what Lean says about dividing by 0.
- `w &&& BitVec.ofNat 64 C.mask = 0`: if `n` is a big number, divide it bit by bit in a block.
  Why: it doesn't fit in a register.
- `v &&& BitVec.ofNat 64 C.mask = 0`: if only `m` is big, the answer is 0.
  Why: `n` is small, so it's less than `m`.
- `else`: two small numbers take a single instruction.
  Why: both fit in a register, and so does the answer.

**Proof:** the numbers `n` and `m`, and a block that says `n` at the start, with room for twice as many words. For each bit, the code doubles what's in the block. If the upper half is now `m` or more,
it takes `m` away there, and puts a 1 at the very bottom.
- `Halfway`: find something that's true after each bit.
  Why: say that `t` bits are done, that the block says `V`, and that `q` is the answer so far. Then this sum is right, and `V` is always below `D`, which is `m` moved to the upper half.
  Math: `V + q * D = P * n + q` is V + q · D = 2ᵗ · n + q, with q < 2ᵗ and V < D
- `Halfway.start`: at the start it's true.
  Why: no bits are done, the answer so far is 0, and the block says `n`.
- `Halfway.no`: a bit that takes nothing away keeps it true.
  Why: the block, the answer so far and the power of two all double. So both sides of the sum double.
- `Halfway.yes`: a bit that takes `D` away keeps it true too.
  Why: the block has `D` less now, and the answer so far has one more, so `q · D` has `D` more. And there's a 1 at the bottom, on both sides.
- `Halfway.done`: at the end, the lower half is the answer, and the upper half is what's left over.
  Why: now as many bits are done as the lower half has. Say that `A` is the first number that's too big for the lower half. In the sum, everything but `q` is some number of times `A`, and `q` is below
  it. The rest of the sum says that `n` is `q` times `m`, plus the upper half. And the upper half is below `m`. There's only one way to write `n` as some number times `m` with less than `m` left over.
  That's what dividing is.
  Math: `V / A + q * m = n` is ⌊V / A⌋ + q · m = n

That's why it's right. That the block has these numbers in it word by word, at each moment, is the longer part of the proof, and `compile_def` proved that the machine code does the same. Adding,
subtracting and multiplying go the way you learn it at school, only with 64 bits for each digit. -/
def divNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost n.out (wordsFor n.out + wordsFor m.out + 1) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out / m.out)) R.out b.out N.out r} :=
  if v0 : v = natOf L 0 then
    let r := zeroNat C desk w v n m (.mk (n.out / m.out)) R b N P (by rw [Erased.out_mk]; exact ⟨h.1, by rw [(h.1.zero_iff (.tail _ (.head _))).1 v0, Nat.div_zero], by have := h.2; omega⟩)
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have m0 : 0 < m.out := Nat.pos_of_ne_zero fun e => v0 ((h.1.zero_iff (.tail _ (.head _))).2 e)
    if hw : w &&& BitVec.ofNat 64 C.mask = 0 then
      let r := shareBig C desk w v false n m R b N P ⟨h.1, ⟨Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)), m0⟩, h.2⟩
      ⟨r.1, r.2⟩
    else
      have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
      have a := h.1.small_is (.head _) rw'
      if hv : v &&& BitVec.ofNat 64 C.mask = 0 then
        let r := zeroNat C desk w v n m (.mk (n.out / m.out)) R b N P (by
          have := Nat.le_of_not_lt (mt (h.1.real_iff (.tail _ (.head _))).2 fun e => e (C.real_test.1 hv))
          rw [Erased.out_mk]; exact ⟨h.1, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le a.2.1 this), by have := h.2; omega⟩)
        ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
      else
        have rv' : ¬ L.real v := fun e => hv (C.real_test.2 e)
        have b' := h.1.small_is (.tail _ (.head _)) rv'
        let t := (w >>> L.nat.shift) / (v >>> L.nat.shift)
        have ht : t.toNat = n.out / m.out := by simp only [t]; rw [BitVec.toNat_udiv, a.1, b'.1]
        ⟨(natOf L t, P), by
          rw [← ht]
          exact .done (((h.1.forget rw').forget rv').addSmall (by rw [ht]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.2.1)) rfl (by have := h.2; omega)⟩

/-- **`n % m`**, for a pool. If `m` is 0, that's `n`, as in Lean. -/
def modNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost n.out (wordsFor n.out + wordsFor m.out + 1) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out % m.out)) R.out b.out N.out r} :=
  if v0 : v = natOf L 0 then ⟨(w, P), by
    have e := (h.1.zero_iff (.tail _ (.head _))).1 v0
    have real : ¬ L.real v := (h.1.real_iff (.tail _ (.head _))).2 (by rw [e]; exact L.nat.limit_pos)
    rw [e, Nat.mod_zero]
    exact .done ((h.1.perm (List.Perm.swap ..)).forget real) rfl (by have := h.2; omega)⟩
  else
    have m0 : 0 < m.out := Nat.pos_of_ne_zero fun e => v0 ((h.1.zero_iff (.tail _ (.head _))).2 e)
    if hw : w &&& BitVec.ofNat 64 C.mask = 0 then
      let r := shareBig C desk w v true n m R b N P ⟨h.1, ⟨Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)), m0⟩, h.2⟩
      ⟨r.1, r.2⟩
    else
      have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
      have a := h.1.small_is (.head _) rw'
      if hv : v &&& BitVec.ofNat 64 C.mask = 0 then
        let P₁ := letGo C desk v (.mk (.nat m.out)) (.mk (P.bytes.out.left desk)) (.mk (.value w (.nat n.out) :: R.out)) P (by
          simp only [Erased.out_mk]; exact ⟨h.1.perm (List.Perm.swap ..), Nat.le_refl _⟩)
        ⟨(w, P₁.1), by
          have t := P₁.2; simp only [Erased.out_mk] at t
          have := Nat.le_of_not_lt (mt (h.1.real_iff (.tail _ (.head _))).2 fun e => e (C.real_test.1 hv))
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.2.1 this)]
          exact .done t.fine rfl (by have := t.left; have := h.2; omega)⟩
      else
        have rv' : ¬ L.real v := fun e => hv (C.real_test.2 e)
        have b' := h.1.small_is (.tail _ (.head _)) rv'
        let t := (w >>> L.nat.shift) % (v >>> L.nat.shift)
        have ht : t.toNat = n.out % m.out := by simp only [t]; rw [BitVec.toNat_umod, a.1, b'.1]
        ⟨(natOf L t, P), by
          rw [← ht]
          exact .done (((h.1.forget rw').forget rv').addSmall (by rw [ht]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) a.2.1)) rfl (by have := h.2; omega)⟩

end LeanLean
