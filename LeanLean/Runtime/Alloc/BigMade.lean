import LeanLean.Runtime.Alloc.BigTimes
import LeanLean.Runtime.Alloc.Text

/-! # Layer 5: `n + m`, `n - m` and `n * m` for numbers of any size

If both numbers and the answer fit in a word, it takes a few instructions and no memory. Otherwise there's a new block for the answer. Either way, whoever calls these hands in both numbers, and gets the answer. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w v a : Word} {n m s k x left b N : Nat}

attribute [local instance] lowestFirst

/-- The number in a word that isn't an address. -/
theorem Fine.small_is (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (real : ¬ L.real w) : (w >>> L.nat.shift).toNat = n ∧ n < L.nat.limit ∧ n < 2 ^ 64 := by
  have small := (h.nat_word mem).1.2 real
  have lt := Nat.lt_of_le_of_lt (L.nat.le n) small
  exact ⟨by rw [(h.nat_word mem).2 small, L.nat.back small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt], L.nat.small_iff.1 small, lt⟩

/-- For a number that needs a block, it doesn't matter which one it is. -/
theorem need_big (big : L.nat.limit ≤ n) : numberNeed 0 C.bigAt C.bigMost 0 k = numberNeed L.nat.limit C.bigAt C.bigMost n k := by
  rw [numberNeed, numberNeed, ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.not_lt.2 big)]

/-! ## The last steps -/

/-- **There's no room.** Let go of both numbers, and the answer is 0. -/
def noBig (C : Counts L) (desk w v : Word) (n m : Erased Nat) (y : Erased Made) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ b.out < N.out) : {r : Word × Pool // Gives C desk y.out R.out b.out N.out r} :=
  let P₁ := letGoBoth C desk w v (.mk (.nat n.out)) (.mk (.nat m.out)) (.mk 0) R P (by simp only [Erased.out_mk]; exact ⟨h.1, Nat.zero_le _⟩)
  ⟨(0, P₁.1), .fail P₁.2.fine h.2⟩

/-- **All the words are there**, `k` of them in the block `a`. Finish the answer, and let go of both numbers. -/
def endBig (C : Counts L) (desk a r k w v : Word) (left n m s : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : SoFar C desk left.out P.bytes.out a r.toNat k.toNat s.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ b.out ≤ left.out + N.out) :
    {x : Word × Pool // Gives C desk (.nat s.out) R.out b.out N.out x} :=
  let x := finishNat C desk a r k left s (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk]; exact h.1)
  let P₁ := letGoBoth C desk w v (.mk (.nat n.out)) (.mk (.nat m.out)) left (.mk (.value x.1.1 (.nat s.out) :: R.out)) x.1.2 (by
    have t := x.2
    simp only [Erased.out_mk] at t ⊢
    exact ⟨t.fine.perm ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)), t.left⟩)
  ⟨(x.1.1, P₁.1), by
    have t := P₁.2; simp only [Erased.out_mk] at t
    exact .done t.fine rfl (by have := t.left; have := h.2; omega)⟩

/-! ## The functions -/

/-- **A number from a word.** -/
def wordNat (C : Counts L) (desk x : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ b.out + numberNeed L.nat.limit C.bigAt C.bigMost x.toNat 1 ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat x.toNat) R.out b.out N.out r} :=
  if small : L.nat.over x = 0 then ⟨(natOf L x, P), .done (h.1.addSmall ((L.nat.over_iff _).1 small)) rfl (by have := h.2; omega)⟩
  else
    have e : numberNeed 0 C.bigAt C.bigMost 0 1 = numberNeed L.nat.limit C.bigAt C.bigMost x.toNat 1 := need_big (Nat.le_of_not_lt (mt (L.nat.over_iff _).2 small))
    let new := newBig C desk 1 R P ⟨h.1, by decide⟩
    have o : NewBig C desk 1 P R.out new.1 := new.2
    if z : new.1.1 = 0 then ⟨(0, new.1.2.2), .fail (o.none z).1 (by have := (o.none z).2; have := h.2; omega)⟩
    else
      have t := o.ok z
      have p := (SoFar.start t.1).push x t.2.1
      let y := finishNat C desk new.1.1 new.1.2.1 1 (.mk (o.still z)) (.mk x.toNat) R (new.1.2.2.set new.1.1 (C.bigAt + 8 * 0) x p.1) (by
        rw [Pool.set_out, Erased.out_mk, Erased.out_mk]; exact p.2.same (by simp))
      ⟨(y.1.1, y.1.2), by
        have k := y.2; simp only [Erased.out_mk] at k
        exact .done k.fine rfl (by have := k.left; have := t.2.2; have := h.2; omega)⟩

/-- `n + m`, once there's a block for it. `k` is how many words the longer number has. -/
def addInto (C : Counts L) (desk a r w v k : Word) (left n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : (Building C desk left.out P.bytes.out a r.toNat [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * (k.toNat + 1) ≤ r.toNat) ∧
      (wordsFor n.out ≤ k.toNat ∧ wordsFor m.out ≤ k.toNat) ∧ b.out ≤ left.out + N.out) : {r : Word × Pool // Gives C desk (.nat (n.out + m.out)) R.out b.out N.out r} :=
  let P₁ := addFrom C (.mk desk) a w v 0 k 0 (.mk r.toNat) left n m (.mk 0) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by
    simp only [Erased.out_mk]
    exact ⟨⟨.start h.1.1, .head _, .tail _ (.head _), h.1.2, Nat.zero_le _, by simp [Nat.mod_one], Nat.zero_le _⟩, h.2.1⟩)
  have p : SoFar C desk left.out P₁.1.bytes.out a r.toNat (k.toNat + 1) (n.out + m.out) (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) := by
    have p := P₁.2; simpa only [Erased.out_mk] using p
  let r := endBig C desk a r (k + 1) w v left n m (.mk (n.out + m.out)) R b N P₁.1 (by
    simp only [Erased.out_mk]; exact ⟨p.count (word_next (n := 2 ^ 61) (by have := p.few; omega) (by decide)).symm, h.2.2⟩)
  ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- `n + m`, when the answer doesn't fit in a word. -/
def addBig (C : Counts L) (desk w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ L.nat.limit ≤ n.out + m.out ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (n.out + m.out) (max (wordsFor n.out) (wordsFor m.out) + 1) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out + m.out)) R.out b.out N.out r} :=
  let i := countWords C (.mk desk) w n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
  let j := countWords C (.mk desk) v m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .tail _ (.head _)⟩)
  let k := (biggerOf ⟨i.1⟩ ⟨j.1⟩).toBitVec
  have hk : k.toNat = max (wordsFor n.out) (wordsFor m.out) := by rw [← i.2.1, ← j.2.1]; exact biggerOf_is ⟨i.1⟩ ⟨j.1⟩
  have hk' : (k + 1).toNat = max (wordsFor n.out) (wordsFor m.out) + 1 := (word_next (n := 2 ^ 61) (by have := i.2.2; have := j.2.2; omega) (by decide)).trans (congrArg (· + 1) hk)
  let new := newBig C desk (k + 1) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, by omega⟩)
  have o : NewBig C desk (max (wordsFor n.out) (wordsFor m.out) + 1) P (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) new.1 := new.2.same hk' (Erased.out_mk _)
  have e := need_big (C := C) (k := max (wordsFor n.out) (wordsFor m.out) + 1) h.2.1
  if z : new.1.1 = 0 then
    let r := noBig C desk w v n m (.mk (.nat (n.out + m.out))) R b N new.1.2.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have t := o.ok z
    addInto C desk new.1.1 new.1.2.1 w v k (.mk (o.still z)) n m R b N new.1.2.2 (by
      rw [Erased.out_mk]; exact ⟨⟨t.1, by have := t.2.1; omega⟩, ⟨by omega, by omega⟩, by have := t.2.2; have := h.2.2; omega⟩)

/-- **`n + m`**, for a pool. -/
def addNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (n.out + m.out) (max (wordsFor n.out) (wordsFor m.out) + 1) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out + m.out)) R.out b.out N.out r} :=
  if hw : w &&& BitVec.ofNat 64 C.mask = 0 then addBig C desk w v n m R b N P ⟨h.1, by
    have := Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)); omega, h.2⟩
  else if hv : v &&& BitVec.ofNat 64 C.mask = 0 then addBig C desk w v n m R b N P ⟨h.1, by
    have := Nat.le_of_not_lt (mt (h.1.real_iff (.tail _ (.head _))).2 fun e => e (C.real_test.1 hv)); omega, h.2⟩
  else
    have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
    have rv' : ¬ L.real v := fun e => hv (C.real_test.2 e)
    have a := h.1.small_is (.head _) rw'
    have b' := h.1.small_is (.tail _ (.head _)) rv'
    let t := addWords ⟨w >>> L.nat.shift⟩ ⟨v >>> L.nat.shift⟩ 0
    have ht := (addWords_is ⟨w >>> L.nat.shift⟩ ⟨v >>> L.nat.shift⟩ 0 (by decide)).1
    have ht : t.1.toBitVec.toNat + 2 ^ 64 * t.2.toBitVec.toNat = n.out + m.out := by rw [← a.1, ← b'.1]; exact ht
    if small : t.2 = 0 ∧ L.nat.over t.1.toBitVec = 0 then ⟨(natOf L t.1.toBitVec, P), by
      have e : n.out + m.out = t.1.toBitVec.toNat := by rw [← ht, small.1]; rfl
      rw [e]
      exact .done (((h.1.forget rw').forget rv').addSmall ((L.nat.over_iff _).1 small.2)) rfl (by have := h.2; omega)⟩
    else addBig C desk w v n m R b N P ⟨h.1, by
      by_cases z : t.2 = 0
      · have : ¬ t.1.toBitVec.toNat < L.nat.limit := fun k => small ⟨z, (L.nat.over_iff _).2 k⟩
        omega
      · have : t.2.toBitVec.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.1 e)
        have := L.nat.limit_le; omega, h.2⟩

/-- `n - m`, once there's a block for it. `k` is how many words `n` has. -/
def subInto (C : Counts L) (desk a r w v k : Word) (left n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : (Building C desk left.out P.bytes.out a r.toNat [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * k.toNat ≤ r.toNat) ∧
      (wordsFor n.out ≤ k.toNat ∧ m.out ≤ n.out) ∧ b.out ≤ left.out + N.out) : {r : Word × Pool // Gives C desk (.nat (n.out - m.out)) R.out b.out N.out r} :=
  let P₁ := subFrom C (.mk desk) a w v 0 k 0 (.mk r.toNat) left n m (.mk 0) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by
    simp only [Erased.out_mk]
    exact ⟨⟨.start h.1.1, .head _, .tail _ (.head _), h.1.2, Nat.zero_le _, by simp [Nat.mod_one], Nat.zero_le _⟩, h.2.1⟩)
  have p : SoFar C desk left.out P₁.1.bytes.out a r.toNat k.toNat (n.out - m.out) (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) := by
    have p := P₁.2; simpa only [Erased.out_mk] using p
  let r := endBig C desk a r k w v left n m (.mk (n.out - m.out)) R b N P₁.1 (by simp only [Erased.out_mk]; exact ⟨p, h.2.2⟩)
  ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- `n - m`, when `n` doesn't fit in a word and is the larger one. -/
def subBig (C : Counts L) (desk w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ (L.nat.limit ≤ n.out ∧ m.out ≤ n.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost n.out (wordsFor n.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out - m.out)) R.out b.out N.out r} :=
  let k := countWords C (.mk desk) w n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
  let new := newBig C desk k.1 (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk, k.2.1]; exact ⟨h.1, wordsFor_pos _⟩)
  have o : NewBig C desk (wordsFor n.out) P (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) new.1 := new.2.same k.2.1 (Erased.out_mk _)
  have e := need_big (C := C) (k := wordsFor n.out) h.2.1.1
  if z : new.1.1 = 0 then
    let r := noBig C desk w v n m (.mk (.nat (n.out - m.out))) R b N new.1.2.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have t := o.ok z
    subInto C desk new.1.1 new.1.2.1 w v k.1 (.mk (o.still z)) n m R b N new.1.2.2 (by
      rw [Erased.out_mk]; exact ⟨⟨t.1, by have := k.2.1; have := t.2.1; omega⟩, ⟨Nat.le_of_eq k.2.1.symm, h.2.1.2⟩, by have := t.2.2; have := h.2.2; omega⟩)

/-- **`n - m`**, for a pool. If `m` is larger, that's 0. -/
def subNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost n.out (wordsFor n.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out - m.out)) R.out b.out N.out r} :=
  let x := orderNat C (.mk desk) w v n m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _, .tail _ (.head _)⟩)
  if more : x.1 = 2 then
    have lt := x.2.2.2.1 more
    if hw : w &&& BitVec.ofNat 64 C.mask = 0 then subBig C desk w v n m R b N P ⟨h.1, ⟨Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)), Nat.le_of_lt lt⟩, h.2⟩
    else
      have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
      have a := h.1.small_is (.head _) rw'
      have rv' : ¬ L.real v := (h.1.real_iff (.tail _ (.head _))).2 (Nat.lt_trans lt a.2.1)
      have b' := h.1.small_is (.tail _ (.head _)) rv'
      let t := (w >>> L.nat.shift) - (v >>> L.nat.shift)
      have ht : t.toNat = n.out - m.out := by simp only [t]; rw [BitVec.toNat_sub, a.1, b'.1]; omega
      ⟨(natOf L t, P), by
        rw [← ht]
        exact .done (((h.1.forget rw').forget rv').addSmall (by omega)) rfl (by have := h.2; omega)⟩
  else
    have le : n.out ≤ m.out := Nat.le_of_not_lt fun k => more (x.2.2.2.2 k)
    let P₁ := letGoBoth C desk w v (.mk (.nat n.out)) (.mk (.nat m.out)) (.mk (P.bytes.out.left desk)) R P (by simp only [Erased.out_mk]; exact ⟨h.1, Nat.le_refl _⟩)
    ⟨(natOf L 0, P₁.1), by
      have t := P₁.2; simp only [Erased.out_mk] at t
      rw [show n.out - m.out = (0 : Word).toNat by show _ = 0; omega]
      exact .done (t.fine.addSmall L.nat.limit_pos) rfl (by have := t.left; have := h.2; omega)⟩

/-- `n * m`, word by word into the block `a`. `j` and `k` are how many words the numbers have. -/
def mulInto (C : Counts L) (desk : Erased Word) (a w v j k : Word) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (Building C desk.out left.out P.bytes.out a r.out [] (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ C.bigAt + 8 * (k.toNat + j.toNat) ≤ r.out) ∧
      wordsFor n.out ≤ j.toNat ∧ wordsFor m.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (k.toNat + j.toNat) (n.out * m.out) (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)} :=
  let P₁ := zerosFrom C desk a 0 j r left (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by
    simp only [Erased.out_mk]; exact ⟨.start h.1.1, Nat.zero_le _, by have := h.1.2; omega⟩)
  let P₂ := mulFrom C desk a w v 0 j k r left n m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P₁.1 (by
    have p := P₁.2
    simp only [Erased.out_mk] at p ⊢
    exact ⟨⟨(p.count (Nat.zero_add _).symm).same (by simp [Nat.mod_one]), .head _, .tail _ (.head _)⟩, Nat.zero_le _, h.1.2, h.2⟩)
  ⟨P₂.1, by have p := P₂.2; simpa only [Erased.out_mk] using p⟩

/-- `n * m`, when the answer doesn't fit in a word. -/
def mulBig (C : Counts L) (desk w v : Word) (n m : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ L.nat.limit ≤ n.out * m.out ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (n.out * m.out) (wordsFor n.out + wordsFor m.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out * m.out)) R.out b.out N.out r} :=
  let j := countWords C (.mk desk) w n (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .head _⟩)
  let k := countWords C (.mk desk) v m (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, .tail _ (.head _)⟩)
  have hk : (j.1 + k.1).toNat = wordsFor n.out + wordsFor m.out := by rw [BitVec.toNat_add, j.2.1, k.2.1]; have := j.2.2; have := k.2.2; omega
  let new := newBig C desk (j.1 + k.1) (.mk (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, by have := wordsFor_pos n.out; omega⟩)
  have o : NewBig C desk (wordsFor n.out + wordsFor m.out) P (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) new.1 := new.2.same hk (Erased.out_mk _)
  have e := need_big (C := C) (k := wordsFor n.out + wordsFor m.out) h.2.1
  if z : new.1.1 = 0 then
    let r := noBig C desk w v n m (.mk (.nat (n.out * m.out))) R b N new.1.2.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have t := o.ok z
    let P₁ := mulInto C (.mk desk) new.1.1 w v j.1 k.1 (.mk new.1.2.1.toNat) (.mk (o.still z)) n m R new.1.2.2 (by
      simp only [Erased.out_mk]; exact ⟨⟨t.1, by have := j.2.1; have := k.2.1; have := t.2.1; omega⟩, Nat.le_of_eq j.2.1.symm, Nat.le_of_eq k.2.1.symm⟩)
    have p : SoFar C desk (o.still z) P₁.1.bytes.out new.1.1 new.1.2.1.toNat (k.1.toNat + j.1.toNat) (n.out * m.out) (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) := by
      have p := P₁.2; simpa only [Erased.out_mk] using p
    let r := endBig C desk new.1.1 new.1.2.1 (j.1 + k.1) w v (.mk (o.still z)) n m (.mk (n.out * m.out)) R b N P₁.1 (by
      simp only [Erased.out_mk]; exact ⟨p.count (by have := j.2.1; have := k.2.1; omega), by have := t.2.2; have := h.2.2; omega⟩)
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩

/-- One of the two numbers is 0, so the answer is too. Let go of the other one. -/
def zeroNat (C : Counts L) (desk w v : Word) (n m : Erased Nat) (y : Erased Nat) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧ y.out = 0 ∧ b.out ≤ P.bytes.out.left desk + N.out) : {r : Word × Pool // Gives C desk (.nat y.out) R.out b.out N.out r} :=
  let P₁ := letGoBoth C desk w v (.mk (.nat n.out)) (.mk (.nat m.out)) (.mk (P.bytes.out.left desk)) R P (by simp only [Erased.out_mk]; exact ⟨h.1, Nat.le_refl _⟩)
  ⟨(natOf L 0, P₁.1), by
    have t := P₁.2; simp only [Erased.out_mk] at t
    rw [show y.out = (0 : Word).toNat from h.2.1]
    exact .done (t.fine.addSmall L.nat.limit_pos) rfl (by have := t.left; have := h.2.2; omega)⟩

/-- **`n * m`**, for a pool. -/
def mulNat (C : Counts L) (desk : Word) (n : Erased Nat) (w : Word) (m : Erased Nat) (v : Word) (R : Erased (List Holder)) (b N : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out) ∧
      b.out + numberNeed L.nat.limit C.bigAt C.bigMost (n.out * m.out) (wordsFor n.out + wordsFor m.out) ≤ P.bytes.out.left desk + N.out) :
    {r : Word × Pool // Gives C desk (.nat (n.out * m.out)) R.out b.out N.out r} :=
  have zero {x : Word} {k : Nat} (mem : .value x (.nat k) ∈ (.value w (.nat n.out) :: .value v (.nat m.out) :: R.out : List Holder)) : x = natOf L 0 ↔ k = 0 := by
    have k0 := h.1.nat_word mem
    have z : natOf L 0 = BitVec.ofNat 64 (L.nat.of 0) := natOf_is (L := L) (x := 0) L.nat.limit_pos
    constructor
    · intro e
      have real : ¬ L.real x := by rw [e, z]; exact C.nat_unreal 0 (L.nat.small_iff.2 L.nat.limit_pos)
      rw [← (h.1.small_is mem real).1, e, z, L.nat.back (L.nat.small_iff.2 L.nat.limit_pos)]; rfl
    · rintro rfl; rw [k0.2 (L.nat.small_iff.2 L.nat.limit_pos), z]
  if w0 : w = natOf L 0 then
    let r := zeroNat C desk w v n m (.mk (n.out * m.out)) R b N P (by rw [Erased.out_mk]; exact ⟨h.1, by rw [(zero (.head _)).1 w0, Nat.zero_mul], by have := h.2; omega⟩)
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else if v0 : v = natOf L 0 then
    let r := zeroNat C desk w v n m (.mk (n.out * m.out)) R b N P (by rw [Erased.out_mk]; exact ⟨h.1, by rw [(zero (.tail _ (.head _))).1 v0, Nat.mul_zero], by have := h.2; omega⟩)
    ⟨r.1, by have t := r.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have n0 : 0 < n.out := Nat.pos_of_ne_zero fun e => w0 ((zero (.head _)).2 e)
    have m0 : 0 < m.out := Nat.pos_of_ne_zero fun e => v0 ((zero (.tail _ (.head _))).2 e)
    if hw : w &&& BitVec.ofNat 64 C.mask = 0 then mulBig C desk w v n m R b N P ⟨h.1, by
      have := Nat.le_of_not_lt (mt (h.1.real_iff (.head _)).2 fun e => e (C.real_test.1 hw)); exact Nat.le_trans this (Nat.le_mul_of_pos_right _ m0), h.2⟩
    else if hv : v &&& BitVec.ofNat 64 C.mask = 0 then mulBig C desk w v n m R b N P ⟨h.1, by
      have := Nat.le_of_not_lt (mt (h.1.real_iff (.tail _ (.head _))).2 fun e => e (C.real_test.1 hv)); exact Nat.le_trans this (Nat.le_mul_of_pos_left _ n0), h.2⟩
    else
      have rw' : ¬ L.real w := fun e => hw (C.real_test.2 e)
      have rv' : ¬ L.real v := fun e => hv (C.real_test.2 e)
      have a := h.1.small_is (.head _) rw'
      have b' := h.1.small_is (.tail _ (.head _)) rv'
      let t := mulWords ⟨w >>> L.nat.shift⟩ ⟨v >>> L.nat.shift⟩ 0 0
      have ht : t.1.toBitVec.toNat + 2 ^ 64 * t.2.toBitVec.toNat = n.out * m.out := by
        have ht := mulWords_is ⟨w >>> L.nat.shift⟩ ⟨v >>> L.nat.shift⟩ 0 0
        rw [← a.1, ← b'.1]; exact ht
      if small : t.2 = 0 ∧ L.nat.over t.1.toBitVec = 0 then ⟨(natOf L t.1.toBitVec, P), by
        have e : n.out * m.out = t.1.toBitVec.toNat := by rw [← ht, small.1]; rfl
        rw [e]
        exact .done (((h.1.forget rw').forget rv').addSmall ((L.nat.over_iff _).1 small.2)) rfl (by have := h.2; omega)⟩
      else mulBig C desk w v n m R b N P ⟨h.1, by
        by_cases z : t.2 = 0
        · have : ¬ t.1.toBitVec.toNat < L.nat.limit := fun k => small ⟨z, (L.nat.over_iff _).2 k⟩
          omega
        · have : t.2.toBitVec.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.1 e)
          have := L.nat.limit_le; omega, h.2⟩

end LeanLean
