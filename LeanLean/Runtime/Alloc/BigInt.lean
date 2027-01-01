import LeanLean.Runtime.Alloc.BigMade
import LeanLean.Runtime.Alloc.Whole

/-! # Layer 5: `Int`s of any size in a pool

An `Int` that needs more than 32 bits has a block like the one for a big `Nat`: its words say how far it is from 0, and next to how many there are, the block says whether it's below 0. That's how Lean's own runtime does it.

So an `Int` and a `Nat` can share a block. From 2⁶³ on, `Int.ofNat n` is the very block that `n` has. And to take the sign off or to put one on, only one word of the block changes, if nobody else has it. Between 2³¹ and 2⁶³ it's
different: there a `Nat` goes into its word, and an `Int` has a block with one word in it.

This file has the steps that need to look at such a block. Everything else is worked out from them, in `Whole.lean`. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece} {R : List Holder} {w v a x : Word} {i j : Int} {n k r left : Nat} {m m' : Made} {s s' : Bool} {ws : List Word}

attribute [local instance] lowestFirst

/-! ## What's in such a block -/

/-- **Math:** hasBlock(nat(n), n, false) for n ≥ 2⁶³, and hasBlock(int(i), |i|, i < 0) if −2³¹ ≤ i < 2³¹ doesn't hold

**English:** a number that has a block. Its words say `n`, and `below` says whether it's below 0. -/
inductive HasBlock (L : Layout) : Made → Nat → Bool → Prop where
  | nat {n : Nat} (big : L.nat.limit ≤ n) : HasBlock L (.nat n) n false
  | int {i : Int} (big : ¬ L.Holds i) : HasBlock L (.int i) i.natAbs (decide (i < 0))

theorem HasBlock.pos (h : HasBlock L m n s) : 0 < n := by
  cases h with
  | nat big => exact Nat.lt_of_lt_of_le L.nat.limit_pos big
  | int big => have := L.int_bits; rw [L.holds_iff] at big; omega

/-- What the block for a number says, with the words that are in it. -/
structure BlockIn (C : Counts L) (c : Piece) (w : Word) (r : Nat) (ws : List Word) (below : Bool) : Prop where
  info  : c.num (w.toNat + L.rows.sizeAt) = C.bigWord ((r - C.bigAt) / 8) ws.length below
  items : ∀ i (h : i < ws.length), c.num (w.toNat + (C.bigAt + 8 * i)) = ws[i]
  room  : (r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ ws.length < 2 ^ C.bigSize.width
  fits  : C.bigAt + 8 * ws.length ≤ r
  top   : ws.getLast? ≠ some 0
  below : w.toNat + r < 2 ^ 64
  has   : ∀ y, Tile.Has (w.toNat, r) y → c.Has y

/-- There's a block for it in the books. -/
theorem Is.digits {M : List Obj} (v : Is L M w m) (is : HasBlock L m n s) : ∃ o ∈ M, ∃ r ws, o.at_ = w ∧ o.form = .big r ws s ∧ n = wordsNat ws ∧ ws.getLast? ≠ some 0 := by
  cases is with
  | nat big => cases v with
    | nat small word => exact absurd (L.nat.small_iff.1 small) (Nat.not_lt.2 big)
    | big o r ws hm at_ form is none_ top => exact ⟨o, hm, r, ws, at_, form, is, top⟩
  | int big => cases v with
    | int small word => exact absurd small big
    | bigInt o r ws hm at_ form is none_ top => exact ⟨o, hm, r, ws, at_, form, is, top⟩

theorem Fine.digits_in (h : Fine C desk c R) (mem : .value w m ∈ R) (is : HasBlock L m n s) : L.real w ∧ ∃ r ws, BlockIn C c w r ws s ∧ n = wordsNat ws := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  obtain ⟨o, hm, r', ws, rfl, form, sum, top⟩ := (vals w _ mem).digits is
  have in_ := (g.shown o hm).in_; simp only [Obj.In, form] at in_
  have room : o.room L = r' := by rw [Obj.room, form]
  have bound := (g.cell_in hm).2.2.2; rw [room] at bound
  exact ⟨r.real o hm, r', ws, ⟨in_.2.2.2.2.2.1, in_.2.2.2.2.2.2.2, ⟨in_.2.2.2.1, in_.2.2.2.2.1⟩, in_.2.2.1, top, bound, fun y hy => g.cell_has hm (by simp only [Tile.Has, Obj.tile, room] at *; exact hy)⟩, sum⟩

/-- **An `Int` fits in its word exactly if the word isn't an address.** -/
theorem Fine.int_word (h : Fine C desk c R) (mem : .value w (.int i) ∈ R) : (¬ L.real w ↔ L.Holds i) ∧ (L.Holds i → IntWord L w i) := by
  by_cases small : L.Holds i
  · obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
    cases vals _ _ mem with
    | int _ word => exact ⟨⟨fun _ => small, fun _ => word ▸ C.int_unreal small⟩, fun _ => ⟨small, word⟩⟩
    | bigInt o r ws mem at_ form is none_ => exact absurd small none_
  · exact ⟨⟨fun e => absurd (h.digits_in mem (.int small)).1 e, fun e => absurd e small⟩, fun e => absurd e small⟩
theorem Fine.int_free (h : Fine C desk c (.value w (.int i) :: R)) (small : L.Holds i) : ¬ L.real w := (h.int_word (.head _)).1.2 small
theorem Fine.int_big (h : Fine C desk c R) (mem : .value w (.int i) ∈ R) (real : L.real w) : HasBlock L (.int i) i.natAbs (decide (i < 0)) := .int fun k => (h.int_word mem).1.2 k real
theorem Fine.nat_big (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (real : L.real w) : HasBlock L (.nat n) n false := .nat (Nat.le_of_not_lt fun k => (h.real_iff mem).2 k real)

theorem Fine.addInt (h : Fine C desk c R) (is : IntWord L w i) : Fine C desk c (.value w (.int i) :: R) :=
  h.add (is.2 ▸ C.int_unreal is.1) fun _ => .int is.1 is.2

/-- A small number that's written in the program has its word from there. -/
theorem Fine.addPlain (h : Fine C desk c R) (small : n < L.intMost) (is : w = BitVec.ofNat 64 (L.nat.of n)) : Fine C desk c (.value w (.int (.ofNat n)) :: R) := by
  have b := L.int_bits
  have k : L.Holds (.ofNat n) := by rw [L.holds_iff]; simp only [Layout.intMost, Int.ofNat_eq_natCast] at *; omega
  refine h.addInt ⟨k, ?_⟩
  rw [is, Layout.intOf]; congr 2
  rcases L.int_is k with ⟨a, e⟩ | ⟨a, e⟩
  · exact (Int.ofNat.inj e).symm
  · exact absurd a (Int.not_lt.2 (Int.natCast_nonneg n))
/-- And `Int.negSucc n` has the one for 2ᵇ − 1 − n. -/
theorem Fine.addBelow (h : Fine C desk c R) (small : n < L.intMost) (all : k + 1 = 2 ^ L.intBits) (is : w = BitVec.ofNat 64 (L.nat.of (k - n))) :
    Fine C desk c (.value w (.int (.negSucc n)) :: R) := by
  have b := L.int_bits
  have is' : Int.negSucc n = -(n : Int) - 1 := by omega
  have k' : L.Holds (.negSucc n) := by rw [L.holds_iff]; simp only [Layout.intMost, is'] at *; omega
  refine h.addInt ⟨k', ?_⟩
  rw [is, Layout.intOf]; congr 2
  rcases L.int_is k' with ⟨a, e⟩ | ⟨a, e⟩ <;> omega

/-- **Math:** n ≥ 2⁶³ and w ↦ nat(n) ⇒ w ↦ int(n)

**English:** from there on, a `Nat` and the same number as an `Int` have the same block. -/
theorem Fine.same_block (h : Fine C desk c (.value w m :: R)) (is : HasBlock L m n s) (is' : HasBlock L m' n s) : Fine C desk c (.value w m' :: R) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  refine ⟨M, free, lo, hi, g, r, fun x k e => ?_⟩
  rcases List.mem_cons.1 e with e | e
  · cases e
    obtain ⟨o, hm, r', ws, at_, form, sum, top⟩ := (vals w m (.head _)).digits is
    cases is' with
    | nat big => exact .big o r' ws hm at_ form sum (Nat.le_of_not_lt fun k => absurd (L.nat.small_iff.1 k) (Nat.not_lt.2 big)) top
    | int big => exact .bigInt o r' ws hm at_ form sum big top
  · exact vals x k (.tail _ e)

/-- What a big number is, for the books. -/
theorem HasBlock.is (h : HasBlock L m n s) (is : n = wordsNat ws) (top : ws.getLast? ≠ some 0) (t : Nat) (k : Option Nat) (M : List Obj) : Is L (⟨a, t, k, [], .big r ws s⟩ :: M) a m := by
  cases h with
  | nat big => exact .big _ r ws (.head _) rfl rfl is (Nat.le_of_not_lt fun k => absurd (L.nat.small_iff.1 k) (Nat.not_lt.2 big)) top
  | int big => exact .bigInt _ r ws (.head _) rfl rfl is big top

/-! ## Reading -/

/-- **Math:** 2ˡ, with l = |bigSize| -/
def Counts.sizeTop (C : Counts L) : Word := BitVec.ofNat 64 (2 ^ C.bigSize.width)
theorem Counts.sizeTop_nat (C : Counts L) : C.sizeTop.toNat = 2 ^ C.bigSize.width ∧ 2 ^ C.bigSize.width < 2 ^ 64 := by
  have h := C.big_sign; have a := C.bigSize.fits; have b := C.bigSign.fits
  simp only [Bits.Apart] at h
  have : 2 ^ C.bigSize.width < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨by rw [sizeTop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this], this⟩

/-- What it says about how many words there are and about the sign, and where the words are. -/
theorem Fine.digits_says (h : Fine C desk c R) (mem : .value w m ∈ R) (is : HasBlock L m n s) :
    Can c w L.rows.sizeAt ∧ C.bigSign.get (c.num (w.toNat + L.rows.sizeAt)) = BitVec.ofNat 64 s.toNat ∧
      (C.bigSize.get (c.num (w.toNat + L.rows.sizeAt))).toNat = C.sized (wordsFor n) s ∧ (wordsFor n < 2 ^ 61 ∧ wordsFor n < 2 ^ C.bigSize.width) ∧
      ∀ i, i < wordsFor n → Can c w (C.bigAt + 8 * i) ∧ (c.num (w.toNat + (C.bigAt + 8 * i))).toNat = wordOf n i := by
  obtain ⟨real, r, ws, b, e⟩ := h.digits_in mem is
  have f := C.big_first; have fits := b.fits; have below := b.below
  have some_ : ws ≠ [] := by rintro rfl; have := is.pos; simp only [wordsNat] at e; omega
  have len : wordsFor n = ws.length := by rw [e]; exact wordsFor_words b.top some_
  have can (i : Nat) (hi : i + 8 ≤ r) : Can c w i := ⟨Nat.le_refl _, by omega, fun y hy => b.has y (by simp only [Tile.Has] at *; omega)⟩
  refine ⟨can _ (by omega), by rw [b.info, Counts.word_bigSign b.room.1 b.room.2], ?_, ⟨by omega, len ▸ b.room.2⟩, fun i hi => ⟨can _ (by omega), ?_⟩⟩
  · have := C.sized_fits b.room.2 s; have := C.sizeTop_nat.2
    rw [b.info, Counts.word_bigSize b.room.1 b.room.2, BitVec.toNat_ofNat, len]; exact Nat.mod_eq_of_lt (by omega)
  · rw [b.items i (by omega), ← wordsNat_at (by omega), e]; rfl

/-- **How many words** it has, by what it says about its size and its sign. -/
def countDigits (C : Counts L) (info : Word) (n : Erased Nat) (s : Bool)
    (h : (C.bigSize.get info).toNat = C.sized (wordsFor n.out) s ∧ wordsFor n.out < 2 ^ C.bigSize.width) : {k : Word // k.toNat = wordsFor n.out} :=
  if below : s = true then ⟨C.sizeTop - C.bigSize.get info, by
    have t := C.sizeTop_nat; have p := wordsFor_pos n.out
    rw [BitVec.toNat_sub, h.1, t.1, below]
    simp only [Counts.sized, ite_true]
    rw [Nat.mod_eq_of_lt (a := _ - wordsFor n.out) (by omega)]; omega⟩
  else ⟨C.bigSize.get info, by rw [h.1, Bool.eq_false_iff.2 below]; rfl⟩

/-- **Is it below 0?** -/
def negInt (C : Counts L) (desk : Erased Word) (w : Word) (i : Erased Int) (R : Erased (List Holder)) (P : @& Pool) (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out) :
    {b : Bool // b = true ↔ i.out < 0} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have t := h.1.digits_says h.2 (h.1.int_big h.2 (C.real_test.1 real))
    if z : C.bigSign.get (P.get w L.rows.sizeAt t.1) = 0 then ⟨false, by
      rw [Pool.get_eq, t.2.1] at z
      by_cases neg : i.out < 0
      · simp only [neg, decide_true] at z; exact absurd z (by decide)
      · simpa using neg⟩
    else ⟨true, by
      rw [Pool.get_eq, t.2.1] at z
      by_cases neg : i.out < 0
      · simpa using neg
      · simp only [neg, decide_false] at z; exact absurd rfl z⟩
  else
    have small := (h.1.int_word h.2).1.1 fun e => real (C.real_test.2 e)
    have k := (h.1.int_word h.2).2 small
    if less : (w >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨false, by
      have := L.int_bits; have := (L.holds_iff _).1 small
      rw [k.num, C.int_range.2.2.1] at less
      rcases L.int_is small with ⟨a, e⟩ | ⟨a, e⟩ <;> simp <;> omega⟩
    else ⟨true, by
      have := L.int_bits; have := (L.holds_iff _).1 small
      rw [k.num, C.int_range.2.2.1] at less
      rcases L.int_is small with ⟨a, e⟩ | ⟨a, e⟩ <;> simp <;> omega⟩

/-- **Math:** i mod 2⁶⁴ -/
def lowInt (C : Counts L) (desk : Erased Word) (w : Word) (i : Erased Int) (R : Erased (List Holder)) (P : @& Pool) (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out) :
    {x : Word // x = BitVec.ofInt 64 i.out} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have t := h.1.digits_says h.2 (h.1.int_big h.2 (C.real_test.1 real))
    have p := t.2.2.2.2 0 (wordsFor_pos _)
    let y := P.next w 0 C.bigAt p.1
    have hy : y.toNat = i.out.natAbs % 2 ^ 64 := by simp only [y]; rw [Pool.next_eq]; refine p.2.trans ?_; rw [wordOf]; show _ / 1 % _ = _; rw [Nat.div_one]
    have hy : y = BitVec.ofNat 64 i.out.natAbs := BitVec.eq_of_toNat_eq (by rw [hy, BitVec.toNat_ofNat])
    if z : C.bigSign.get (P.get w L.rows.sizeAt t.1) = 0 then ⟨y, by
      rw [Pool.get_eq, t.2.1] at z
      by_cases neg : i.out < 0
      · simp only [neg, decide_true] at z; exact absurd z (by decide)
      · rw [hy, ← BitVec.ofInt_natCast]; congr 1; omega⟩
    else ⟨0 - y, by
      rw [Pool.get_eq, t.2.1] at z
      by_cases neg : i.out < 0
      · rw [hy, ← BitVec.ofInt_natCast]; show 0#64 - _ = _; rw [BitVec.zero_sub, ← BitVec.ofInt_neg]; congr 1; omega
      · simp only [neg, decide_false] at z; exact absurd rfl z⟩
  else ⟨backInt L w, backInt_is C ((h.1.int_word h.2).2 ((h.1.int_word h.2).1.1 fun e => real (C.real_test.2 e)))⟩

theorem edge32_is : (BitVec.ofNat 64 2147483648).toNat = 2147483648 := by decide

/-- **Does it fit in 32 bits?** For Lean's own layout, that's the same as asking whether it's in the word. -/
def smallInt (C : Counts L) (desk : Erased Word) (w : Word) (i : Erased Int) (R : Erased (List Holder)) (P : @& Pool) (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out) :
    {b : Bool // b = true ↔ In32 i.out} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have t := h.1.digits_says h.2 (h.1.int_big h.2 (C.real_test.1 real))
    have p := t.2.2.2.2 0 (wordsFor_pos _)
    let s := negInt C desk w i R P h
    let k := countDigits C (P.get w L.rows.sizeAt t.1) (.mk i.out.natAbs) s.1 (by
      rw [Erased.out_mk, Pool.get_eq, show s.1 = decide (i.out < 0) by rw [Bool.eq_iff_iff, s.2, decide_eq_true_iff]]; exact ⟨t.2.2.1, t.2.2.2.1.2⟩)
    have hk : k.1.toNat = wordsFor i.out.natAbs := k.2.trans (by rw [Erased.out_mk])
    let y := P.next w 0 C.bigAt p.1
    have hy : y.toNat = i.out.natAbs % 2 ^ 64 := by simp only [y]; rw [Pool.next_eq]; refine p.2.trans ?_; rw [wordOf]; show _ / 1 % _ = _; rw [Nat.div_one]
    if one : k.1 = 1 then
      have this : y.toNat = i.out.natAbs := by
        have q := hk; rw [one] at q
        have lt : i.out.natAbs < 2 ^ 64 := by have := lt_wordsFor i.out.natAbs; rw [← q] at this; exact this
        rw [hy, Nat.mod_eq_of_lt lt]
      if neg : s.1 = true then
        have neg := s.2.1 neg
        if few : y.toNat ≤ (BitVec.ofNat 64 2147483648).toNat then ⟨true, by unfold In32; rw [this, edge32_is] at few; simp; omega⟩
        else ⟨false, by unfold In32; rw [this, edge32_is] at few; simp; omega⟩
      else
        have neg := mt s.2.2 neg
        if few : y.toNat < (BitVec.ofNat 64 2147483648).toNat then ⟨true, by unfold In32; rw [this, edge32_is] at few; simp; omega⟩
        else ⟨false, by unfold In32; rw [this, edge32_is] at few; simp; omega⟩
    else ⟨false, by
      unfold In32; simp only [Bool.false_eq_true, false_iff]; rintro ⟨a, b⟩
      have small : i.out.natAbs < 2 ^ 64 := by omega
      exact one (BitVec.eq_of_toNat_eq (by rw [hk, wordsFor_small small]; rfl))⟩
  else ⟨true, by
    unfold In32
    have small := (h.1.int_word h.2).1.1 fun e => real (C.real_test.2 e)
    have := L.int_bits; have := (L.holds_iff _).1 small; have := C.int_range.1
    simp; omega⟩

/-! ## Comparing -/

/-- Word number `i` of a number that has a block. -/
theorem Fine.digit (h : Fine C desk c R) (mem : .value w m ∈ R) (is : HasBlock L m n s) {i : Word} (hi : i.toNat < wordsFor n) :
    Can c w (C.bigAt + 8 * i.toNat) ∧ (c.num (w.toNat + (C.bigAt + 8 * i.toNat))).toNat = wordOf n i.toNat := (h.digits_says mem is).2.2.2.2 _ hi

/-- **Compare two blocks word by word**, from the highest one down, and without their signs. The words from number `i` on are the same. -/
def orderDigits (C : Counts L) (desk : Erased Word) (w v i : Word) (m m' : Erased Made) (n k : Erased Nat) (s s' : Erased Bool) (R : Erased (List Holder)) (P : @& Pool)
    (h : (Fine C desk.out P.bytes.out R.out ∧ (.value w m.out ∈ R.out ∧ HasBlock L m.out n.out s.out) ∧ .value v m'.out ∈ R.out ∧ HasBlock L m'.out k.out s'.out) ∧
      (i.toNat ≤ wordsFor n.out ∧ i.toNat ≤ wordsFor k.out) ∧ n.out / 2 ^ (64 * i.toNat) = k.out / 2 ^ (64 * i.toNat)) : {x : Word // Order n.out k.out x} :=
  if z : i = 0 then ⟨1, .same (by have := h.2.2; rw [z] at this; simpa using this)⟩
  else
    have pos : 0 < i.toNat := Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
    let j := i - 1
    have hj : i.toNat = j.toNat + 1 := by simp only [j]; rw [BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    have a := h.1.1.digit h.1.2.1.1 h.1.2.1.2 (i := j) (by have := h.2.1; omega)
    have b := h.1.1.digit h.1.2.2.1 h.1.2.2.2 (i := j) (by have := h.2.1; omega)
    let p := P.next w j C.bigAt a.1
    let q := P.next v j C.bigAt b.1
    have hp : p.toNat = wordOf n.out j.toNat := by simp only [p]; rw [Pool.next_eq]; exact a.2
    have hq : q.toNat = wordOf k.out j.toNat := by simp only [q]; rw [Pool.next_eq]; exact b.2
    have above := h.2.2; have above' := h.2.2.symm
    if same : p = q then orderDigits C desk w v j m m' n k s s' R P ⟨h.1, by have := h.2.1; omega, (first_word (hj ▸ above)).2 (by rw [← hp, ← hq, same])⟩
    else if less : p.toNat < q.toNat then ⟨0, .less ((first_word (hj ▸ above)).1 (by rw [← hp, ← hq]; exact less))⟩
    else ⟨2, .more ((first_word (hj ▸ above')).1 (by rw [← hp, ← hq]; exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt less) fun e => same (BitVec.eq_of_toNat_eq e.symm)))⟩
termination_by i.toNat
decreasing_by
  show (i - 1).toNat < _
  rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 < _; omega

/-- **Which of two blocks has the larger number**, without their signs? The answer is like the one of `orderNat`. -/
def orderBlocks (C : Counts L) (desk : Erased Word) (w v : Word) (i j : Erased Int) (s t : Bool) (R : Erased (List Holder)) (P : @& Pool)
    (h : (Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out ∧ .value v (.int j.out) ∈ R.out) ∧ (L.real w ∧ L.real v) ∧ s = decide (i.out < 0) ∧ t = decide (j.out < 0)) :
    {x : Word // Order i.out.natAbs j.out.natAbs x} :=
  have a := h.1.1.int_big h.1.2.1 h.2.1.1
  have b := h.1.1.int_big h.1.2.2 h.2.1.2
  have a' := h.1.1.digits_says h.1.2.1 a
  have b' := h.1.1.digits_says h.1.2.2 b
  let k := countDigits C (P.get w L.rows.sizeAt a'.1) (.mk i.out.natAbs) s (by rw [Erased.out_mk, Pool.get_eq, h.2.2.1]; exact ⟨a'.2.2.1, a'.2.2.2.1.2⟩)
  let l := countDigits C (P.get v L.rows.sizeAt b'.1) (.mk j.out.natAbs) t (by rw [Erased.out_mk, Pool.get_eq, h.2.2.2]; exact ⟨b'.2.2.1, b'.2.2.2.1.2⟩)
  have hk : k.1.toNat = wordsFor i.out.natAbs := k.2.trans (by rw [Erased.out_mk])
  have hl : l.1.toNat = wordsFor j.out.natAbs := l.2.trans (by rw [Erased.out_mk])
  if same : k.1 = l.1 then
    let x := orderDigits C desk w v k.1 (.mk (.int i.out)) (.mk (.int j.out)) (.mk i.out.natAbs) (.mk j.out.natAbs) (.mk (decide (i.out < 0))) (.mk (decide (j.out < 0))) R P (by
      simp only [Erased.out_mk]
      have hl := hl; rw [← same] at hl
      exact ⟨⟨h.1.1, ⟨h.1.2.1, a⟩, h.1.2.2, b⟩, by omega, by rw [div_wordsFor (Nat.le_of_eq hk.symm), div_wordsFor (Nat.le_of_eq hl.symm)]⟩)
    ⟨x.1, by have t := x.2; simp only [Erased.out_mk] at t; exact t⟩
  else if less : k.1.toNat < l.1.toNat then ⟨0, .less (Nat.lt_of_not_le fun le => by have := wordsFor_mono le; omega)⟩
  else ⟨2, .more (Nat.lt_of_not_le fun le => by have := wordsFor_mono le; exact same (BitVec.eq_of_toNat_eq (by omega)))⟩

theorem Fine.int_far (h : Fine C desk c R) (mem : .value w (.int i) ∈ R) (real : L.real w) : i < -(2 ^ L.intBits / 2 : Nat) ∨ ((2 ^ L.intBits / 2 : Nat) : Int) ≤ i := by
  have := mt (h.int_word mem).1.2 fun e => e real
  rw [L.holds_iff] at this; omega
theorem Fine.int_near (h : Fine C desk c R) (mem : .value w (.int i) ∈ R) (real : ¬ L.real w) : IntWord L w i ∧ -((2 ^ L.intBits / 2 : Nat) : Int) ≤ i ∧ i < (2 ^ L.intBits / 2 : Nat) :=
  have small := (h.int_word mem).1.1 real; ⟨(h.int_word mem).2 small, (L.holds_iff _).1 small⟩

/-- **`i < j`**, for a pool. -/
def lessInt (C : Counts L) (desk : Erased Word) (w v : Word) (i j : Erased Int) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out ∧ .value v (.int j.out) ∈ R.out) : {b : Bool // b = true ↔ i.out < j.out} :=
  if rw' : w &&& BitVec.ofNat 64 C.mask = 0 then
    have rw' := C.real_test.1 rw'
    let s := negInt C desk w i R P ⟨h.1, h.2.1⟩
    have hs : s.1 = decide (i.out < 0) := by rw [Bool.eq_iff_iff, s.2, decide_eq_true_iff]
    have a := h.1.int_far h.2.1 rw'
    if rv : v &&& BitVec.ofNat 64 C.mask = 0 then
      have rv := C.real_test.1 rv
      let t := negInt C desk v j R P ⟨h.1, h.2.2⟩
      have ht : t.1 = decide (j.out < 0) := by rw [Bool.eq_iff_iff, t.2, decide_eq_true_iff]
      if one : s.1 = true then
        have one := s.2.1 one
        if two : t.1 = true then
          have two := t.2.1 two
          let x := orderBlocks C desk w v i j s.1 t.1 R P ⟨h, ⟨rw', rv⟩, hs, ht⟩
          if z : x.1 = 2 then ⟨true, by have := x.2.2.2.1 z; simp; omega⟩ else ⟨false, by have := mt x.2.2.2.2 z; simp; omega⟩
        else ⟨true, by have := mt t.2.2 two; simp; omega⟩
      else
        have one := mt s.2.2 one
        if two : t.1 = true then ⟨false, by have := t.2.1 two; simp; omega⟩
        else
          have two := mt t.2.2 two
          let x := orderBlocks C desk w v i j s.1 t.1 R P ⟨h, ⟨rw', rv⟩, hs, ht⟩
          if z : x.1 = 0 then ⟨true, by have := x.2.1.1 z; simp; omega⟩ else ⟨false, by have := mt x.2.1.2 z; simp; omega⟩
    else ⟨s.1, by have := h.1.int_near h.2.2 fun e => rv (C.real_test.2 e); rw [s.2]; omega⟩
  else
    have a := h.1.int_near h.2.1 fun e => rw' (C.real_test.2 e)
    if rv : v &&& BitVec.ofNat 64 C.mask = 0 then
      let t := negInt C desk v j R P ⟨h.1, h.2.2⟩
      have b := h.1.int_far h.2.2 (C.real_test.1 rv)
      if neg : t.1 = true then ⟨false, by have := t.2.1 neg; simp; omega⟩ else ⟨true, by have := mt t.2.2 neg; simp; omega⟩
    else
      have b := h.1.int_near h.2.2 fun e => rv (C.real_test.2 e)
      if less : (rankOf L w).toNat < (rankOf L v).toNat then ⟨true, by have := rankOf_is C a.1; have := rankOf_is C b.1; simp; omega⟩
      else ⟨false, by have := rankOf_is C a.1; have := rankOf_is C b.1; simp; omega⟩

/-- **`i = j`**, for a pool. If one of them is in its word, that's enough to know. -/
def sameInt (C : Counts L) (desk : Erased Word) (w v : Word) (i j : Erased Int) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.int i.out) ∈ R.out ∧ .value v (.int j.out) ∈ R.out) : {b : Bool // b = true ↔ i.out = j.out} :=
  if rw' : w &&& BitVec.ofNat 64 C.mask = 0 then
    if rv : v &&& BitVec.ofNat 64 C.mask = 0 then
      let s := negInt C desk w i R P ⟨h.1, h.2.1⟩
      have hs : s.1 = decide (i.out < 0) := by rw [Bool.eq_iff_iff, s.2, decide_eq_true_iff]
      let t := negInt C desk v j R P ⟨h.1, h.2.2⟩
      have ht : t.1 = decide (j.out < 0) := by rw [Bool.eq_iff_iff, t.2, decide_eq_true_iff]
      let x := orderBlocks C desk w v i j s.1 t.1 R P ⟨h, ⟨C.real_test.1 rw', C.real_test.1 rv⟩, hs, ht⟩
      if z : x.1 = 1 then
        have e := x.2.2.1.1 z
        if one : s.1 = true then
          have one := s.2.1 one
          if two : t.1 = true then ⟨true, by have := t.2.1 two; simp; omega⟩ else ⟨false, by have := mt t.2.2 two; simp; omega⟩
        else
          have one := mt s.2.2 one
          if two : t.1 = true then ⟨false, by have := t.2.1 two; simp; omega⟩ else ⟨true, by have := mt t.2.2 two; simp; omega⟩
      else ⟨false, by have := mt x.2.2.1.2 z; simp; omega⟩
    else ⟨false, by have := h.1.int_far h.2.1 (C.real_test.1 rw'); have := (h.1.int_near h.2.2 fun e => rv (C.real_test.2 e)).2; simp; omega⟩
  else
    have a := h.1.int_near h.2.1 fun e => rw' (C.real_test.2 e)
    if same : w = v then ⟨true, by
      have b := h.1.int_near h.2.2 fun e => rw' (C.real_test.2 (same ▸ e))
      have a := rankOf_is C a.1; have b := rankOf_is C b.1; rw [same] at a; simp; omega⟩
    else ⟨false, by
      simp only [Bool.false_eq_true, false_iff]; intro e
      have b := (h.1.int_word h.2.2).2 (e ▸ a.1.1)
      exact same (a.1.2.trans ((congrArg (fun i => BitVec.ofNat 64 (L.intOf i)) e).trans b.2.symm))⟩

/-! ## Another sign -/

/-- The sign of a number below 0, on its own. -/
def Counts.belowBit (C : Counts L) : Word := C.bigSign.put 1

/-- The word for how many words there are and for the sign. `room` is how many there's room for. -/
def infoOf (C : Counts L) (room k : Word) (below : Bool) : Word :=
  if below = true then C.bigRoom.move room ||| C.bigSize.move (C.sizeTop - k) ||| C.belowBit else C.bigRoom.move room ||| C.bigSize.move k
theorem infoOf_is {room : Word} {x : Nat} (hr : room.toNat = x) {l : Word} (hk : l.toNat = k) (pos : 0 < k) (few : k < 2 ^ C.bigSize.width) (below : Bool) : infoOf C room l below = C.bigWord x k below := by
  have t := C.sizeTop_nat
  have e : room = BitVec.ofNat 64 x := by rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases below
  · have e' : l = BitVec.ofNat 64 k := by rw [← hk, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [infoOf, Bool.false_eq_true, ite_false]; rw [e, e', Bits.move_is, Bits.move_is]; rfl
  · have e' : C.sizeTop - l = BitVec.ofNat 64 (C.sized k true) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hk, t.1, BitVec.toNat_ofNat]; simp only [Counts.sized, ite_true]
      rw [Nat.mod_eq_of_lt (a := _ - k) (by omega)]; omega
    simp only [infoOf, ite_true]; rw [e, e', Bits.move_is, Bits.move_is]; rfl

/-- **Nobody else has the block.** Then the sign can change right there, and nothing else. -/
theorem Fine.resign (h : Fine C desk c (.value w m :: R)) (is : HasBlock L m n s) (is' : HasBlock L m' n s') (one : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    let c' := c.putNum (BitVec.ofNat 64 (w.toNat + L.rows.sizeAt)) (C.bigWord (C.bigRoom.get (c.num (w.toNat + L.rows.sizeAt))).toNat (wordsFor n) s')
    Fine C desk c' (.value w m' :: R) ∧ c'.left desk = c.left desk := by
  have real := (h.digits_in (.head _) is).1
  obtain ⟨o, M, free, lo, hi, rfl, g, r, v, vals⟩ := h.cell real
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 one
  have gone := r.gone one
  obtain ⟨p, hm, r', ws, at_, form, sum, top⟩ := v.digits is
  obtain rfl := same_obj r.once hm (.head _) at_
  have in_ := sh.in_; simp only [Obj.In, form] at in_
  obtain ⟨tag, parts, fits, roomy, few, info, link, items⟩ := in_
  have room : p.room L = r' := by rw [Obj.room, form]
  have links : p.links = [] := by rw [Obj.links, parts]; rfl
  have cell := g.cell_in (.head _); rw [room] at cell
  have size := sh.size; rw [room] at size
  have f := C.big_first; have ap := C.row_apart
  have some_ : ws ≠ [] := by rintro rfl; have := is.pos; simp only [wordsNat] at sum; omega
  have len : wordsFor n = ws.length := by rw [sum]; exact wordsFor_words top some_
  have wide : (C.bigRoom.get (c.num (p.at_.toNat + L.rows.sizeAt))).toNat = (r' - C.bigAt) / 8 := by
    rw [info, Counts.word_bigRoom roomy few, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have ne : p.at_ ≠ 0 := fun e => by have := cell.1; rw [e] at this; exact absurd this (by decide)
  rw [links, List.nil_append] at gone
  have empty : Fine C desk c (.room p.at_ r' :: R) := by
    refine ⟨M, free, lo, hi, ?_, gone, fun x k q => ?_⟩
    · rw [rooms_cons ne, ← room]; exact g.gone fun S h => Agrees.gone r one (g.noted _ h)
    · rcases List.mem_cons.1 q with q | q
      · cases q
      · exact (vals x k q).keep r.once (.tail p) gone.closed r.real fun e => gone.holds (List.mem_flatMap.2 ⟨_, q, .head _⟩) e
  rw [wide, len]
  have t := empty.write ne (C.bigWord ((r' - C.bigAt) / 8) ws.length s') (i := L.rows.sizeAt) (by omega)
  have head := sh.head; rw [Obj.marks, form, one, tag] at head
  have info' := Piece.num_putNum c (n := p.at_.toNat + L.rows.sizeAt) (by omega) (C.bigWord ((r' - C.bigAt) / 8) ws.length s')
  have far {i : Nat} (hi : i + 8 ≤ r') (off : L.rows.sizeAt + 8 ≤ i ∨ i + 8 ≤ L.rows.sizeAt) := num_far (c := c) (a := p.at_) (w := p.at_) (C.bigWord ((r' - C.bigAt) / 8) ws.length s') (i := L.rows.sizeAt) (j := i) (by omega) (by omega) (by omega)
  have head := (far (i := C.headAt) (by omega) (by omega)).trans head
  have link := (far (i := C.roomAt) (by omega) (by omega)).trans link
  have items := fun i (hi : i < ws.length) => (far (i := C.bigAt + 8 * i) (by omega) (by omega)).trans (items i hi)
  let o : Obj := ⟨p.at_, C.bigTag, some 1, [], .big r' ws s'⟩
  refine ⟨Fine.close (o := o) (H := []) t.1 ne rfl rfl rfl rfl ⟨head, ⟨rfl, rfl, fits, roomy, few, info', link, items⟩, C.row_fit C.big_tags.1 (Nat.pow_pos (by decide)), ?_, size, ?_⟩ rfl fun M _ => is'.is sum top .., t.2⟩
  · rintro _ ⟨⟩; exact C.most_pos
  · show C.headAt + 8 ≤ r'; omega

/-! ## A new block -/

/-- **Copy the words** of a number that has a block into an empty one, from word `j` on. -/
def copyDigits (C : Counts L) (desk : Erased Word) (a w j k : Word) (r left n : Erased Nat) (m : Erased Made) (s : Erased Bool) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out j.toNat (n.out % 2 ^ (64 * j.toNat)) R.out ∧ .value w m.out ∈ R.out ∧ HasBlock L m.out n.out s.out) ∧ j.toNat ≤ k.toNat ∧ k.toNat = wordsFor n.out ∧ C.bigAt + 8 * k.toNat ≤ r.out) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.toNat n.out R.out} :=
  if z : j = k then ⟨P, by have t := h.1.1; rw [z, mod_wordsFor (Nat.le_of_eq h.2.2.1.symm)] at t; exact t⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.2.1 fun e => z (BitVec.eq_of_toNat_eq e)
    have from_ := h.1.1.fine.digit (.tail _ h.1.2.1) h.1.2.2 (i := j) (by have := h.2.2.1; omega)
    let x := P.next w j C.bigAt from_.1
    have hx : x.toNat = wordOf n.out j.toNat := by simp only [x]; rw [Pool.next_eq]; exact from_.2
    have p := h.1.1.push x (by have := h.2.2.2; omega)
    copyDigits C desk a w (j + 1) k r left n m s R (P.setNext a j C.bigAt x p.1) (by
      rw [Pool.setNext_out, word_next more k.isLt]; exact ⟨⟨p.2.same (by rw [mod_word, hx]), h.1.2⟩, more, h.2.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-- If a number has as many words as it needs, the last one isn't 0. -/
theorem last_word (sum : n = wordsNat ws) (len : ws.length = wordsFor n) (pos : 0 < n) : ws.getLast? ≠ some 0 := by
  have w1 := wordsFor_pos n
  rw [getLast_of (k := ws.length - 1) (by omega)]
  intro e
  have e := congrArg BitVec.toNat (Option.some.inj e)
  have d := wordsNat_drop (ws := ws) (k := ws.length - 1) (by omega)
  rw [e, show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, ← sum] at d
  have lt := wordsNat_lt ws.dropLast; rw [← d, List.length_dropLast] at lt
  by_cases k1 : ws.length = 1
  · rw [k1] at lt; simp at lt; omega
  · have := wordsFor_le lt (by omega); omega

/-- **The head of a new number with a sign**, once its words are in the block `a`. There are `k` of them, and the block has `r` boxes. -/
def closeDigits (C : Counts L) (desk : Erased Word) (a r k : Word) (below : Bool) (left n : Erased Nat) (m : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : SoFar C desk.out left.out P.bytes.out a r.toNat k.toNat n.out R.out ∧ HasBlock L m.out n.out below ∧ k.toNat = wordsFor n.out) :
    {P' : Pool // Fine C desk.out P'.bytes.out (.value a m.out :: R.out) ∧ P'.bytes.out.left desk.out = left.out} :=
  have t : ∃ ws, (Building C desk.out left.out P.bytes.out a r.toNat ws R.out ∧ ws.length = k.toNat) ∧ ∀ M, Is L (⟨a, C.bigTag, some 1, [], .big r.toNat ws below⟩ :: M) a m.out := by
    obtain ⟨ws, b, sum, len⟩ := h.1
    exact ⟨ws, ⟨b, len⟩, h.2.1.is sum (last_word sum (len.trans h.2.2) h.2.1.pos) _ _⟩
  let ws : Erased (List Word) := .mk t.choose
  have t : (Building C desk.out left.out P.bytes.out a r.toNat ws.out R.out ∧ ws.out.length = k.toNat) ∧ ∀ M, Is L (⟨a, C.bigTag, some 1, [], .big r.toNat ws.out below⟩ :: M) a m.out := by
    simp only [ws, Erased.out_mk]; exact t.choose_spec
  have c := t.1.1.closeAs below t.2
  let info := infoOf C ((r - BitVec.ofNat 64 C.bigAt) >>> 3) k below
  have hi : info = C.bigWord ((r.toNat - C.bigAt) / 8) ws.out.length below := by
    have := r.isLt; have fits := t.1.1.fits; have := C.big_first; have room := t.1.1.room; have p := wordsFor_pos n.out
    refine infoOf_is ?_ t.1.2.symm (by rw [t.1.2, h.2.2]; exact p) (by omega) below
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  let P₁ := P.set a C.headAt C.bigHead c.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let P₂ := P₁.set a L.rows.sizeAt info (by rw [e₁]; exact c.2.1)
  have e₂ : P₂.bytes.out = _ := Pool.set_out ..
  let P₃ := P₂.set a C.roomAt (a + BitVec.ofNat 64 C.bigAt) (by rw [e₂, e₁, hi]; exact c.2.2.1)
  have e₃ : P₃.bytes.out = _ := Pool.set_out ..
  ⟨P₃, by rw [e₃, e₂, e₁, hi]; exact c.2.2.2⟩

/-- **The same number with another sign.** If nobody else has the block, the sign changes right there. Otherwise there's a copy. -/
def signBlock (C : Counts L) (desk w : Word) (below : Bool) (m m' : Erased Made) (n : Erased Nat) (old : Bool) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ (HasBlock L m.out n.out old ∧ HasBlock L m'.out n.out below) ∧ b.out + numberNeed 0 C.bigAt C.bigMost 0 (wordsFor n.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk m'.out R.out b.out N.out r} :=
  have t := h.1.digits_says (.head _) h.2.1.1
  have real := (h.1.digits_in (.head _) h.2.1.1).1
  have can := h.1.can_head real
  let info := P.get w L.rows.sizeAt t.1
  have hi : info = P.bytes.out.num (w.toNat + L.rows.sizeAt) := Pool.get_eq ..
  let k := countDigits C info n old (by rw [hi]; exact ⟨t.2.2.1, t.2.2.2.1.2⟩)
  if one : C.count.get (P.get w C.headAt can) = 1 then
    have c := h.1.resign h.2.1.1 h.2.1.2 (by rw [← Pool.get_eq]; exact one)
    let P' := P.set w L.rows.sizeAt (infoOf C (C.bigRoom.get info) k.1 below) t.1
    have e : P'.bytes.out = P.bytes.out.putNum (BitVec.ofNat 64 (w.toNat + L.rows.sizeAt)) (C.bigWord (C.bigRoom.get (P.bytes.out.num (w.toNat + L.rows.sizeAt))).toNat (wordsFor n.out) below) := by
      simp only [P']; rw [Pool.set_out, infoOf_is rfl k.2 (wordsFor_pos _) t.2.2.2.1.2, hi]
    ⟨(w, P'), .done (by rw [e]; exact c.1) rfl (by rw [e, c.2]; have := h.2.2; omega)⟩
  else
    let new := newBig C desk k.1 (.mk (.value w m.out :: R.out)) P (by rw [Erased.out_mk, k.2]; exact ⟨h.1, wordsFor_pos _⟩)
    have o : NewBig C desk (wordsFor n.out) P (.value w m.out :: R.out) new.1 := new.2.same k.2 (Erased.out_mk _)
    if z : new.1.1 = 0 then
      let P₁ := letGo C desk w m (.mk 0) R new.1.2.2 ⟨(o.none z).1, by rw [Erased.out_mk]; exact Nat.zero_le _⟩
      ⟨(0, P₁.1), .fail P₁.2.fine (by have := (o.none z).2; have := h.2.2; omega)⟩
    else
      have q := o.ok z
      let P₁ := copyDigits C (.mk desk) new.1.1 w 0 k.1 (.mk new.1.2.1.toNat) (.mk (o.still z)) n m (.mk old) (.mk (.value w m.out :: R.out)) new.1.2.2 (by
        simp only [Erased.out_mk]
        exact ⟨⟨(SoFar.start q.1).same (by simp [Nat.mod_one]), .head _, h.2.1.1⟩, Nat.zero_le _, k.2, by have := k.2; have := q.2.1; omega⟩)
      let P₂ := closeDigits C (.mk desk) new.1.1 new.1.2.1 k.1 below (.mk (o.still z)) n m' (.mk (.value w m.out :: R.out)) P₁.1 (by
        have p := P₁.2; simp only [Erased.out_mk] at p ⊢; exact ⟨p, h.2.1.2, k.2⟩)
      have f : Fine C desk P₂.1.bytes.out (.value new.1.1 m'.out :: .value w m.out :: R.out) ∧ P₂.1.bytes.out.left desk = o.still z := by
        have p := P₂.2; simpa only [Erased.out_mk] using p
      let P₃ := letGo C desk w m (.mk (o.still z)) (.mk (.value new.1.1 m'.out :: R.out)) P₂.1 (by
        simp only [Erased.out_mk]; exact ⟨f.1.perm (List.Perm.swap ..), Nat.le_of_eq f.2.symm⟩)
      ⟨(new.1.1, P₃.1), by
        have p := P₃.2; simp only [Erased.out_mk] at p
        exact .done p.fine rfl (by have := p.left; have := q.2.2; have := h.2.2; omega)⟩

/-- **A block with one word in it.** -/
def oneWord (C : Counts L) (desk x : Word) (below : Bool) (m : Erased Made) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ HasBlock L m.out x.toNat below ∧ b.out + numberNeed 0 C.bigAt C.bigMost 0 1 ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk m.out R.out b.out N.out r} :=
  let new := newBig C desk 1 R P ⟨h.1, by decide⟩
  have o : NewBig C desk 1 P R.out new.1 := new.2
  if z : new.1.1 = 0 then ⟨(0, new.1.2.2), .fail (o.none z).1 (by have := (o.none z).2; have := h.2.2; omega)⟩
  else
    have q := o.ok z
    have p := (SoFar.start q.1).push x (by have := q.2.1; omega)
    let P₁ := closeDigits C (.mk desk) new.1.1 new.1.2.1 1 below (.mk (o.still z)) (.mk x.toNat) m R (new.1.2.2.set new.1.1 (C.bigAt + 8 * 0) x p.1) (by
      rw [Pool.set_out]; simp only [Erased.out_mk]
      exact ⟨p.2.same (by simp), h.2.1, (wordsFor_small x.isLt).symm⟩)
    ⟨(new.1.1, P₁.1), by
      have p := P₁.2; simp only [Erased.out_mk] at p
      exact .done p.1 rfl (by have := p.2; have := q.2.2; have := h.2.2; omega)⟩

/-! ## From one kind of number to another

These are what `Whole.lean` is made of. Each one takes a number and gives another one. -/

theorem HasBlock.ofNat (big : L.intMost ≤ n) : HasBlock L (.int (.ofNat n)) n false := by
  have h : ¬ L.Holds (.ofNat n) := by rw [L.holds_iff]; have := L.int_bits; simp only [Layout.intMost, Int.ofNat_eq_natCast] at *; omega
  have k := HasBlock.int h
  rwa [show (Int.ofNat n).natAbs = n from rfl, show decide (Int.ofNat n < 0) = false by simp] at k
theorem HasBlock.below (big : L.intMost < n) : HasBlock L (.int (intBelow n)) n true := by
  have h : ¬ L.Holds (intBelow n) := by rw [L.holds_iff]; have := L.int_bits; simp only [Layout.intMost, intBelow] at *; omega
  have k := HasBlock.int h
  have neg : intBelow n < 0 := by simp only [intBelow]; omega
  rwa [show (intBelow n).natAbs = n by simp [intBelow], decide_eq_true neg] at k

theorem HasBlock.far (h : HasBlock L m n s) (e : m = .int i := by rfl) : ¬ L.Holds i := by cases h with | nat => cases e | int big => cases e; exact big

theorem need_int {b N : Nat} (h : ¬ L.Holds i) : intNeed L.intMost b N i k = numberNeed 0 b N 0 k := by
  have pos := L.int_bits
  have far : ¬(i.toNat < L.intMost ∧ (-i).toNat ≤ L.intMost) := fun t => h (by rw [L.holds_iff]; simp only [Layout.intMost] at *; omega)
  rw [intNeed, numberNeed, ite_eq_right far, ite_eq_right (Nat.lt_irrefl _)]
theorem half_le (C : Counts L) : L.intMost ≤ L.nat.limit ∧ L.intHalf.toNat = L.intMost ∧ L.intMost < 2 ^ 32 := by
  have := C.int_range; have := L.int_bits; have := Nat.pow_pos (n := L.intBits) (show 0 < 2 by decide); rw [Layout.intMost]; omega

/-- **`(n : Int)`**, for a pool. From 2⁶³ on, that's the same block. -/
def plainInt (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: R.out) ∧ b.out + intNeed L.intMost C.bigAt C.bigMost (.ofNat n.out) 1 ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.int (.ofNat n.out)) R.out b.out N.out r} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then ⟨(w, P), by
    have big := Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 real))
    exact .done (h.1.same_block (.nat big) (.ofNat (Nat.le_trans (half_le C).1 big))) rfl (by have := h.2; omega)⟩
  else
    have real := fun e => real (C.real_test.2 e)
    have a := h.1.small_is (.head _) real
    if small : (w >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨(w, P), by
      rw [a.1, (half_le C).2.1] at small
      have hold : L.Holds (.ofNat n.out) := by rw [L.holds_iff]; simp only [Layout.intMost, Int.ofNat_eq_natCast] at *; omega
      refine .done ((h.1.forget real).addInt ⟨hold, ?_⟩) rfl (by have := h.2; omega)
      rw [(h.1.nat_word (.head _)).2 (L.nat.small_iff.2 a.2.1), Layout.intOf]
      rcases L.int_is hold with ⟨_, e⟩ | ⟨lt, _⟩
      · rw [show (BitVec.ofInt L.intBits (.ofNat n.out)).toNat = n.out from Int.ofNat.inj e]
      · exact absurd lt (Int.not_lt.2 (Int.natCast_nonneg _))⟩
    else
      have d : HasBlock L (.int (.ofNat n.out)) n.out false := .ofNat (by rw [a.1, (half_le C).2.1] at small; omega)
      have r := oneWord C desk (w >>> L.nat.shift) false (.mk (.int (.ofNat n.out))) R b N P (by
        rw [Erased.out_mk, a.1]
        have t := h.2; rw [need_int d.far] at t
        exact ⟨h.1.forget real, d, t⟩)
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- **`-n`**, for a pool and a natural number. -/
def belowInt (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: R.out) ∧ b.out + intNeed L.intMost C.bigAt C.bigMost (intBelow n.out) (wordsFor n.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.int (intBelow n.out)) R.out b.out N.out r} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have big := Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 real))
    have d : HasBlock L (.int (intBelow n.out)) n.out true := .below (by
      have := C.int_range; have := L.int_bits; have := (half_le C).1; simp only [Layout.intMost] at *; omega)
    have r := signBlock C desk w true (.mk (.nat n.out)) (.mk (.int (intBelow n.out))) n false R b N P (by
      simp only [Erased.out_mk]
      have t := h.2; rw [need_int d.far] at t
      exact ⟨h.1, ⟨.nat big, d⟩, t⟩)
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have real := fun e => real (C.real_test.2 e)
    have a := h.1.small_is (.head _) real
    if small : (w >>> L.nat.shift).toNat ≤ L.intHalf.toNat then ⟨(smallWord L (0 - w >>> L.nat.shift), P), by
      rw [a.1, (half_le C).2.1] at small
      have hold : L.Holds (intBelow n.out) := by rw [L.holds_iff]; have := L.int_bits; simp only [Layout.intMost, intBelow] at *; omega
      refine .done ((h.1.forget real).addInt (smallWord_is C hold _ ?_)) rfl (by have := h.2; omega)
      rw [intBelow, BitVec.ofInt_neg, BitVec.ofInt_natCast, ← a.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact BitVec.zero_sub _⟩
    else
      have d : HasBlock L (.int (intBelow n.out)) n.out true := .below (by rw [a.1, (half_le C).2.1] at small; omega)
      have r := oneWord C desk (w >>> L.nat.shift) true (.mk (.int (intBelow n.out))) R b N P (by
        rw [Erased.out_mk, a.1]
        have t := h.2; rw [need_int d.far, wordsFor_small a.2.2] at t
        exact ⟨h.1.forget real, d, t⟩)
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- **An `Int` from a register** with a sign. -/
def signedInt (C : Counts L) (desk x : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ b.out + intNeed L.intMost C.bigAt C.bigMost (intSigned ⟨x⟩) 1 ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.int (intSigned ⟨x⟩)) R.out b.out N.out r} :=
  have q : intSigned ⟨x⟩ = if x.toNat < 9223372036854775808 then (x.toNat : Int) else (x.toNat : Int) - 18446744073709551616 := by
    have := x.isLt
    show x.toInt = _; rw [BitVec.toInt_eq_toNat_cond]
    show (if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Nat)) = _
    split <;> split <;> omega
  have m := half_le C
  have top : x >>> 63 = 0 ↔ x.toNat < 9223372036854775808 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; show _ / 9223372036854775808 = 0 ↔ _; omega
  have near (hold : L.Holds (intSigned ⟨x⟩)) : Gives C desk (.int (intSigned ⟨x⟩)) R.out b.out N.out (smallWord L x, P) :=
    .done (h.1.addInt (smallWord_is C hold _ (BitVec.ofInt_toInt).symm)) rfl (by have := h.2; omega)
  if pos : x >>> 63 = 0 then
    have q : intSigned ⟨x⟩ = x.toNat := q.trans (ite_eq_left (top.1 pos))
    if small : x.toNat < L.intHalf.toNat then ⟨(smallWord L x, P), near (by rw [L.holds_iff, q]; rw [m.2.1] at small; simp only [Layout.intMost] at *; omega)⟩
    else
      have far : ¬ L.Holds (intSigned ⟨x⟩) := by rw [L.holds_iff, q]; rw [m.2.1] at small; simp only [Layout.intMost] at *; omega
      have r := oneWord C desk x false (.mk (.int (intSigned ⟨x⟩))) R b N P (by
        have d := HasBlock.int far
        rw [Erased.out_mk]
        rw [show (intSigned ⟨x⟩).natAbs = x.toNat by omega, show decide (intSigned ⟨x⟩ < 0) = false by simp; omega] at d
        exact ⟨h.1, d, need_int (b := C.bigAt) (N := C.bigMost) (k := 1) far ▸ h.2⟩)
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have big := mt top.2 pos
    have q : intSigned ⟨x⟩ = x.toNat - 18446744073709551616 := q.trans (ite_eq_right big)
    let y := 0 - x
    have e : y.toNat = 18446744073709551616 - x.toNat := by
      have := x.isLt
      rw [show y = 0 - x from rfl, BitVec.toNat_sub]; show (18446744073709551616 - _ + 0) % 18446744073709551616 = _; omega
    have lt := x.isLt
    if small : y.toNat ≤ L.intHalf.toNat then ⟨(smallWord L x, P), near (by rw [L.holds_iff, q]; rw [m.2.1, e] at small; simp only [Layout.intMost] at *; omega)⟩
    else
      have far : ¬ L.Holds (intSigned ⟨x⟩) := by rw [L.holds_iff, q]; rw [m.2.1, e] at small; simp only [Layout.intMost] at *; omega
      have r := oneWord C desk y true (.mk (.int (intSigned ⟨x⟩))) R b N P (by
        have d := HasBlock.int far
        rw [Erased.out_mk]
        rw [show (intSigned ⟨x⟩).natAbs = y.toNat by omega, show decide (intSigned ⟨x⟩ < 0) = true by simp; omega] at d
        exact ⟨h.1, d, need_int (b := C.bigAt) (N := C.bigMost) (k := 1) far ▸ h.2⟩)
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- A number with more than one digit, or whose one digit doesn't fit into a word, is too large for a word. -/
theorem Layout.not_near {k y : Word} (hk : k.toNat = wordsFor n) (hy : y.toNat = n % 2 ^ 64) (far : ¬(k = 1 ∧ L.nat.over y = 0)) : L.nat.limit ≤ n := by
  by_cases e : k = 1
  · have o := mt (L.nat.over_iff y).2 fun o => far ⟨e, o⟩
    have q := hk; rw [e] at q; have lt : n < 2 ^ 64 := by have t := lt_wordsFor n; rw [← q] at t; exact t
    rw [hy, Nat.mod_eq_of_lt lt] at o; omega
  · refine Nat.le_trans L.nat.limit_le (Nat.le_of_not_lt fun lt => e (BitVec.eq_of_toNat_eq ?_))
    rw [hk, wordsFor_small lt]; rfl

/-- `i.natAbs`, if `i` has a block. `neg` says whether it's below 0. -/
def sizeBlock (C : Counts L) (desk : Word) (i : Erased Int) (w : Word) (neg : Bool) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : (Fine C desk P.bytes.out (.value w (.int i.out) :: R.out) ∧ L.real w ∧ neg = decide (i.out < 0)) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost i.out.natAbs (wordsFor i.out.natAbs) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat i.out.natAbs) R.out b.out N.out r} :=
  have d : HasBlock L (.int i.out) i.out.natAbs neg := h.1.2.2 ▸ h.1.1.int_big (.head _) h.1.2.1
  have t := h.1.1.digits_says (.head _) d
  have p := t.2.2.2.2 0 (wordsFor_pos _)
  let k := countDigits C (P.get w L.rows.sizeAt t.1) (.mk i.out.natAbs) neg (by rw [Erased.out_mk, Pool.get_eq]; exact ⟨t.2.2.1, t.2.2.2.1.2⟩)
  have hk : k.1.toNat = wordsFor i.out.natAbs := k.2.trans (by rw [Erased.out_mk])
  let y := P.next w 0 C.bigAt p.1
  have hy : y.toNat = i.out.natAbs % 2 ^ 64 := by simp only [y]; rw [Pool.next_eq]; refine p.2.trans ?_; rw [wordOf]; show _ / 1 % _ = _; rw [Nat.div_one]
  have one (e : k.1 = 1) : i.out.natAbs < 2 ^ 64 := by
    have q := hk; rw [e] at q; have := lt_wordsFor i.out.natAbs; rw [← q] at this; exact this
  if small : k.1 = 1 ∧ L.nat.over y = 0 then
    let P₁ := letGo C desk w (.mk (.int i.out)) (.mk (P.bytes.out.left desk)) R P (by simp only [Erased.out_mk]; exact ⟨h.1.1, Nat.le_refl _⟩)
    ⟨(natOf L y, P₁.1), by
      have q := P₁.2; simp only [Erased.out_mk] at q
      have e : i.out.natAbs = y.toNat := by rw [hy, Nat.mod_eq_of_lt (one small.1)]
      rw [e]
      exact .done (q.fine.addSmall ((L.nat.over_iff _).1 small.2)) rfl (by have := q.left; have := h.2; omega)⟩
  else
    if neg' : neg = true then
      have r := signBlock C desk w false (.mk (.int i.out)) (.mk (.nat i.out.natAbs)) (.mk i.out.natAbs) true R b N P (by
        simp only [Erased.out_mk]
        have big := Layout.not_near hk hy small
        have t := h.2; rw [← need_big big] at t
        exact ⟨h.1.1, ⟨neg' ▸ d, .nat big⟩, t⟩)
      ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
    else ⟨(w, P), .done (h.1.1.same_block d (Bool.eq_false_iff.2 neg' ▸ .nat (Layout.not_near hk hy small))) rfl (by have := h.2; omega)⟩

/-- **`i.natAbs`**, for a pool: how far it is from 0. -/
def sizeInt (C : Counts L) (desk : Word) (i : Erased Int) (w : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.int i.out) :: R.out) ∧ b.out + numberNeed L.nat.limit C.bigAt C.bigMost i.out.natAbs (wordsFor i.out.natAbs) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat i.out.natAbs) R.out b.out N.out r} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    let neg := negInt C (.mk desk) w i (.mk (.value w (.int i.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
    sizeBlock C desk i w neg.1 R b N P ⟨⟨h.1, C.real_test.1 real, by rw [Bool.eq_iff_iff, neg.2, decide_eq_true_iff]⟩, h.2⟩
  else
    have real := fun e => real (C.real_test.2 e)
    have a := h.1.int_near (.head _) real
    have r := C.int_range
    have b' := L.int_bits
    if less : (w >>> L.nat.shift).toNat < L.intHalf.toNat then ⟨(natOf L (w >>> L.nat.shift), P), by
      rw [a.1.num, r.2.2.1] at less
      have e : i.out.natAbs = (w >>> L.nat.shift).toNat := by rw [a.1.num]; rcases L.int_is a.1.1 with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
      rw [e]; exact .done ((h.1.forget real).addSmall (by rw [a.1.num]; omega)) rfl (by have := h.2; omega)⟩
    else ⟨(natOf L (L.intTop - w >>> L.nat.shift), P), by
      have lt := (BitVec.ofInt L.intBits i.out).isLt
      rw [a.1.num, r.2.2.1] at less
      have e : (L.intTop - w >>> L.nat.shift).toNat = i.out.natAbs := by
        rw [BitVec.toNat_sub, a.1.num, r.2.2.2.2]
        rcases L.int_is a.1.1 with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
      rw [← e]; exact .done ((h.1.forget real).addSmall (by rw [e]; omega)) rfl (by have := h.2; omega)⟩

end LeanLean
