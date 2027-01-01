import LeanLean.Runtime.Alloc.BigDivide

/-! # Layer 5: the bits of big numbers

`n &&& m`, `n ||| m` and `n ^^^ m` for numbers of any size, word by word. No word needs anything from another one. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w v a b : Word} {n m s r i j k l left : Nat}

attribute [local instance] lowestFirst

/-- What to do with two words. `op` is 0 for `&&&`, 1 for `|||`, and anything else for `^^^`. -/
def bitsOf (op x y : Word) : Word := if op = 0 then x &&& y else if op = 1 then x ||| y else x ^^^ y
/-- The same for two numbers. -/
def natBits (op : Word) (n m : Nat) : Nat := if op = 0 then n &&& m else if op = 1 then n ||| m else n ^^^ m

theorem bitsOf_is (op x y : Word) : (bitsOf op x y).toNat = natBits op x.toNat y.toNat := by
  unfold bitsOf natBits; split
  · exact BitVec.toNat_and ..
  · split
    · exact BitVec.toNat_or ..
    · exact BitVec.toNat_xor ..

theorem natBits_mod (op : Word) (n m k : Nat) : natBits op n m % 2 ^ k = natBits op (n % 2 ^ k) (m % 2 ^ k) := by
  unfold natBits; split
  · exact Nat.and_mod_two_pow
  · split
    · exact Nat.or_mod_two_pow
    · exact Nat.xor_mod_two_pow
theorem natBits_div (op : Word) (n m k : Nat) : natBits op n m / 2 ^ k = natBits op (n / 2 ^ k) (m / 2 ^ k) := by
  unfold natBits; split
  · exact Nat.and_div_two_pow ..
  · split
    · exact Nat.or_div_two_pow ..
    · exact Nat.xor_div_two_pow ..
theorem wordOf_bits (op : Word) (n m i : Nat) : wordOf (natBits op n m) i = natBits op (wordOf n i) (wordOf m i) := by
  rw [wordOf, natBits_div, natBits_mod]; rfl
theorem natBits_lt (op : Word) (hn : n < 2 ^ k) (hm : m < 2 ^ k) : natBits op n m < 2 ^ k := by
  unfold natBits; split
  · exact Nat.and_lt_two_pow _ hm
  · split
    · exact Nat.or_lt_two_pow hn hm
    · exact Nat.xor_lt_two_pow hn hm

/-- One word of the answer. -/
def bitWord (C : Counts L) (desk : Erased Word) (a w v j op : Word) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out j.toNat (natBits op n.out m.out % 2 ^ (64 * j.toNat)) R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) ∧
      C.bigAt + 8 * (j.toNat + 1) ≤ r.out) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (j.toNat + 1) (natBits op n.out m.out % 2 ^ (64 * (j.toNat + 1))) R.out} :=
  have small := h.1.1.few
  let x := readWord C desk w j n (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.1.fine, .tail _ h.1.2.1⟩, small⟩)
  let y := readWord C desk v j m (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.1.fine, .tail _ h.1.2.2⟩, small⟩)
  have p := h.1.1.push (bitsOf op x.1 y.1) h.2
  ⟨P.setNext a j C.bigAt (bitsOf op x.1 y.1) p.1, by rw [Pool.setNext_out]; exact p.2.same (by rw [mod_word, bitsOf_is, x.2, y.2, wordOf_bits])⟩

/-- **Word by word**, from number `j` on. -/
def bitWords (C : Counts L) (desk : Erased Word) (a w v j k op : Word) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out j.toNat (natBits op n.out m.out % 2 ^ (64 * j.toNat)) R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) ∧
      j.toNat ≤ k.toNat ∧ C.bigAt + 8 * k.toNat ≤ r.out) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.toNat (natBits op n.out m.out % 2 ^ (64 * k.toNat)) R.out} :=
  if z : j = k then ⟨P, by rw [← z]; exact h.1.1⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.2.1 fun e => z (BitVec.eq_of_toNat_eq e)
    let P₁ := bitWord C desk a w v j op r left n m R P ⟨h.1, by omega⟩
    bitWords C desk a w v (j + 1) k op r left n m R P₁.1 (by
      rw [word_next more k.isLt]; exact ⟨⟨P₁.2, h.1.2⟩, more, h.2.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-- The bits of two numbers, when one of them doesn't fit in a word. -/
def bitBig (C : Counts L) (desk w v op : Word) (n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ L.nat.limit ≤ max n.out m.out ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (max n.out m.out) (max (wordsFor n.out) (wordsFor m.out)) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (natBits op n.out m.out)) R.out b.out N.out r} :=
  let i := countWords C (.mk desk) w n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
  let j := countWords C (.mk desk) v m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .tail _ (.head _)⟩)
  let k := (biggerOf ⟨i.1⟩ ⟨j.1⟩).toBitVec
  have hk : k.toNat = max (wordsFor n.out) (wordsFor m.out) := by rw [← i.2.1, ← j.2.1]; exact biggerOf_is ⟨i.1⟩ ⟨j.1⟩
  have pos := wordsFor_pos n.out
  let new := newBig C desk k (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, by omega⟩)
  have o : NewBig C desk (max (wordsFor n.out) (wordsFor m.out)) P (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) new.1 := new.2.same hk (Erased.out_mk _)
  have e := need_big (C := C) (k := max (wordsFor n.out) (wordsFor m.out)) h.2.1
  if z : new.1.1 = 0 then
    let r := noBig C desk w v n m (.mk (.nat (natBits op n.out m.out))) R b N new.1.2.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have t := o.ok z
    let P₁ := bitWords C (.mk desk) new.1.1 w v 0 k op (.mk new.1.2.1.toNat) (.mk (o.still z)) n m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) new.1.2.2 (by
      simp only [Erased.out_mk]
      exact ⟨⟨(SoFar.start t.1).same (by simp [Nat.mod_one]), .head _, .tail _ (.head _)⟩, Nat.zero_le _, by have := t.2.1; omega⟩)
    let x := endBig C desk new.1.1 new.1.2.1 k w v (.mk (o.still z)) n m (.mk (natBits op n.out m.out)) R b N P₁.1 (by
      have p := P₁.2
      simp only [Erased.out_mk] at p ⊢
      refine ⟨p.same (Nat.mod_eq_of_lt (natBits_lt op ?_ ?_)), by have := t.2.2; have := h.2.2; omega⟩
      · exact Nat.lt_of_lt_of_le (lt_wordsFor _) (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.lt_of_lt_of_le (lt_wordsFor _) (Nat.pow_le_pow_right (by decide) (by omega)))
    ⟨x.1, by have t := x.2; simp only [Erased.out_mk] at t; exact t⟩

/-- **The bits of two numbers**, for a pool. `op` says what to do with them. -/
def bitNat (C : Counts L) (desk op : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (max n.out m.out) (max (wordsFor n.out) (wordsFor m.out)) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (natBits op n.out m.out)) R.out b.out N.out r} :=
  if hw : w &&& BitVec.ofNat 64 C.mask = 0 then bitBig C desk w v op n m R b N P ⟨h.1, by
    have := Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)); omega, h.2⟩
  else if hv : v &&& BitVec.ofNat 64 C.mask = 0 then bitBig C desk w v op n m R b N P ⟨h.1, by
    have := Nat.le_of_not_lt (mt (h.1.real_iff (.tail _ (.head _))).2 fun e => e (C.real_test.1 hv)); omega, h.2⟩
  else
    have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
    have rv' : ¬ L.real v := fun e => hv (C.real_test.2 e)
    have a := h.1.small_is (.head _) rw'
    have b' := h.1.small_is (.tail _ (.head _)) rv'
    let t := bitsOf op (w >>> L.nat.shift) (v >>> L.nat.shift)
    have ht : t.toNat = natBits op n.out m.out := by simp only [t]; rw [bitsOf_is, a.1, b'.1]
    ⟨(natOf L t, P), by
      rw [← ht]
      exact .done (((h.1.forget rw').forget rv').addSmall (by rw [ht]; exact natBits_lt op a.2.1 b'.2.1)) rfl (by have := h.2; omega)⟩

/-- **`n &&& m`**, for a pool. -/
def andNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (max n.out m.out) (max (wordsFor n.out) (wordsFor m.out)) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out &&& m.out)) R.out b.out N.out r} := bitNat C desk 0 n w m v R b N P h
/-- **`n ||| m`**, for a pool. -/
def orNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (max n.out m.out) (max (wordsFor n.out) (wordsFor m.out)) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out ||| m.out)) R.out b.out N.out r} := bitNat C desk 1 n w m v R b N P h
/-- **`n ^^^ m`**, for a pool. -/
def xorNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (max n.out m.out) (max (wordsFor n.out) (wordsFor m.out)) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out ^^^ m.out)) R.out b.out N.out r} := bitNat C desk 2 n w m v R b N P h

/-- **The lowest word** of a number: `n % 2 ^ 64`. -/
def lowWord (C : Counts L) (desk : Erased Word) (w : Word) (n : Erased Nat) (R : Erased (List Holder)) (P : @& Pool) (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out) :
    {x : Word // x.toNat = n.out % 2 ^ 64} :=
  let x := readWord C desk w 0 n R P ⟨h, by decide⟩
  ⟨x.1, by rw [x.2, wordOf]; simp⟩

end LeanLean
