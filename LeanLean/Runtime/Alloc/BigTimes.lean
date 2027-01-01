import LeanLean.Runtime.Alloc.BigSum

/-! # Layer 5: multiplying big numbers

Every word of one number gets multiplied by every word of the other one, row by row, and each row is added to what's there so far. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w v a b : Word} {n m s r i j k l left : Nat}

attribute [local instance] lowestFirst

/-- **Start with zeros**, from number `i` up to `k`. -/
def zerosFrom (C : Counts L) (desk : Erased Word) (a i k : Word) (r left : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : SoFar C desk.out left.out P.bytes.out a r.out i.toNat 0 R.out ∧ i.toNat ≤ k.toNat ∧ C.bigAt + 8 * k.toNat ≤ r.out) : {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out k.toNat 0 R.out} :=
  if z : i = k then ⟨P, by rw [← z]; exact h.1⟩
  else
    have more : i.toNat < k.toNat := Nat.lt_of_le_of_ne h.2.1 fun e => z (BitVec.eq_of_toNat_eq e)
    have p := h.1.push 0 (by omega)
    zerosFrom C desk a (i + 1) k r left R (P.setNext a i C.bigAt 0 p.1) (by
      rw [Pool.setNext_out, word_next more k.isLt]; exact ⟨p.2.same (by simp), more, h.2.2⟩)
termination_by k.toNat - i.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-- **What's true each time around the inner loop.** `l` is what was there before this row, which starts at word `i` of the answer. The first `j` words of the row are in, and `x` is what's left over. `b` is where the row
starts. -/
structure Row (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a b w : Word) (r n y l s i j k x : Nat) (R : List Holder) : Prop where
  sofar : SoFar C desk left c a r (i + k) s R
  first : .value w (.nat n) ∈ R
  start : b.toNat = a.toNat + 8 * i
  room  : C.bigAt + 8 * (i + k + 1) ≤ r
  upto  : j ≤ k
  is    : s + 2 ^ (64 * (i + j)) * x = l + 2 ^ (64 * i) * (n % 2 ^ (64 * j) * y)

theorem at_row (h : b.toNat = a.toNat + 8 * i) (j : Nat) : b.toNat + (C.bigAt + 8 * j) = a.toNat + (C.bigAt + 8 * (i + j)) := by omega

theorem Row.next {y x x' : Nat} (h : Row C desk left c a b w r n y l s i j k x R) (more : j < k) :
    Can c b (C.bigAt + 8 * j) ∧ ∀ t : Word, t.toNat + 2 ^ 64 * x' = wordOf n j * y + (c.num (b.toNat + (C.bigAt + 8 * j))).toNat + x →
      ∃ s', Row C desk left (c.putNum (BitVec.ofNat 64 (b.toNat + (C.bigAt + 8 * j))) t) a b w r n y l s' i (j + 1) k x' R := by
  have at_ := at_row (C := C) h.start j
  have can := (h.sofar.set 0 (i := i + j) (by omega)).1
  refine ⟨⟨can.narrow, by have := can.room; omega, fun q hq => can.has q (by rw [← at_]; exact hq)⟩, fun t is => ?_⟩
  rw [at_] at is ⊢
  obtain ⟨-, s', e, p⟩ := h.sofar.set t (i := i + j) (by omega)
  refine ⟨_, p, h.first, h.start, h.room, more, ?_⟩
  have old := h.is
  have := congrArg (2 ^ (64 * (i + j)) * ·) is
  rw [mod_word, ← Nat.add_assoc, pow_word, Nat.mul_assoc, Nat.add_mul, Nat.mul_add (2 ^ (64 * i)), Nat.mul_assoc (2 ^ (64 * j)), ← Nat.mul_assoc (2 ^ (64 * i)) (2 ^ (64 * j)), ← pow_words]
  generalize 2 ^ (64 * (i + j)) = B at *
  generalize (c.num (a.toNat + (C.bigAt + 8 * (i + j)))).toNat = q at *
  simp only [Nat.mul_add] at this; omega

/-- One word of a row. What's left over for the next one comes back too. -/
def rowTurn (C : Counts L) (desk : Erased Word) (b w y j x : Word) (a : Erased Word) (r left n l s i k : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Row C desk.out left.out P.bytes.out a.out b w r.out n.out y.toNat l.out s.out i.out j.toNat k.out x.toNat R.out ∧ j.toNat < k.out) :
    {z : Word × Pool // ∃ s', Row C desk.out left.out z.2.bytes.out a.out b w r.out n.out y.toNat l.out s' i.out (j.toNat + 1) k.out z.1.toNat R.out} :=
  have small := h.1.sofar.below; have room := h.1.room; have more := h.2
  let p := readWord C desk w j n (.mk (.room a.out r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.sofar.fine, .tail _ h.1.first⟩, by omega⟩)
  have can := (h.1.next (x' := 0) more).1
  let d := P.next b j C.bigAt can
  let t := mulWords ⟨p.1⟩ ⟨y⟩ ⟨d⟩ ⟨x⟩
  have next := (h.1.next (x' := t.2.toNat) more).2 t.1.toBitVec (by
    have k := mulWords_is ⟨p.1⟩ ⟨y⟩ ⟨d⟩ ⟨x⟩
    rw [← p.2, ← Pool.next_eq P b j C.bigAt can]; exact k)
  ⟨(t.2.toBitVec, P.setNext b j C.bigAt t.1.toBitVec can), next.choose, by rw [Pool.setNext_out]; exact next.choose_spec⟩

/-- **One row**: add the number `w`, multiplied by the word `y`, to what's there. `j` is the next word of it, `k` is how many there are, and `x` is what's left over from the last one. -/
def rowFrom (C : Counts L) (desk : Erased Word) (b w y j k x : Word) (a : Erased Word) (r left n l s i : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Row C desk.out left.out P.bytes.out a.out b w r.out n.out y.toNat l.out s.out i.out j.toNat k.toNat x.toNat R.out ∧ wordsFor n.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a.out r.out (i.out + k.toNat + 1) (l.out + 2 ^ (64 * i.out) * (n.out * y.toNat)) R.out} :=
  have small := h.1.sofar.below; have room := h.1.room; have start := h.1.start; have at_ := at_row (C := C) start j.toNat
  if z : j = k then
    have p := h.1.sofar.push x (by omega)
    ⟨P.setNext b j C.bigAt x (by rw [← z] at p; exact ⟨p.1.narrow, by have := p.1.room; omega, fun q hq => p.1.has q (by rw [← at_]; exact hq)⟩), by
      rw [Pool.setNext_out, at_, z]
      refine p.2.same ?_
      have := h.1.is; rw [z, mod_wordsFor h.2] at this; exact this⟩
  else
    have more : j.toNat < k.toNat := Nat.lt_of_le_of_ne h.1.upto fun e => z (BitVec.eq_of_toNat_eq e)
    let t := rowTurn C desk b w y j x a r left n l s i (.mk k.toNat) R P (by rw [Erased.out_mk]; exact ⟨h.1, more⟩)
    rowFrom C desk b w y (j + 1) k t.1.1 a r left n l (.mk t.2.choose) i R t.1.2 (by
      rw [word_next more k.isLt]; have p := t.2.choose_spec; simp only [Erased.out_mk] at p ⊢; exact ⟨p, h.2⟩)
termination_by k.toNat - j.toNat
decreasing_by rw [word_next more k.isLt]; omega

/-- **All the rows**, from number `i` on. `j` is how many words the first number has, and `k` how many the second one has. -/
def mulFrom (C : Counts L) (desk : Erased Word) (a w v i j k : Word) (r left n m : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (SoFar C desk.out left.out P.bytes.out a r.out (i.toNat + j.toNat) (n.out * (m.out % 2 ^ (64 * i.toNat))) R.out ∧ .value w (.nat n.out) ∈ R.out ∧ .value v (.nat m.out) ∈ R.out) ∧
      i.toNat ≤ k.toNat ∧ C.bigAt + 8 * (k.toNat + j.toNat) ≤ r.out ∧ wordsFor n.out ≤ j.toNat ∧ wordsFor m.out ≤ k.toNat) :
    {P' : Pool // SoFar C desk.out left.out P'.bytes.out a r.out (k.toNat + j.toNat) (n.out * m.out) R.out} :=
  if z : i = k then ⟨P, by have t := h.1.1; rw [z, mod_wordsFor h.2.2.2.2] at t; exact t⟩
  else
    have more : i.toNat < k.toNat := Nat.lt_of_le_of_ne h.2.1 fun e => z (BitVec.eq_of_toNat_eq e)
    have small := h.1.1.below; have room := h.2.2.1
    let y := readWord C desk v i m (.mk (.room a r.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨⟨h.1.1.fine, .tail _ h.1.2.2⟩, by omega⟩)
    let P₁ := rowFrom C desk (i * 8 + a) w y.1 0 j 0 (.mk a) r left n (.mk (n.out * (m.out % 2 ^ (64 * i.toNat)))) (.mk (n.out * (m.out % 2 ^ (64 * i.toNat)))) (.mk i.toNat) R P (by
      simp only [Erased.out_mk]
      refine ⟨⟨h.1.1, h.1.2.1, ?_, by omega, Nat.zero_le _, by simp [Nat.mod_one]⟩, h.2.2.2.1⟩
      rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : Word).toNat = 8 from rfl]; omega)
    mulFrom C desk a w v (i + 1) j k r left n m R P₁.1 (by
      have t := P₁.2
      simp only [Erased.out_mk] at t
      rw [word_next more k.isLt]
      refine ⟨⟨?_, h.1.2⟩, more, h.2.2⟩
      refine (t.count (Nat.add_right_comm ..)).same ?_
      rw [mod_word, y.2, Nat.mul_add, Nat.mul_left_comm])
termination_by k.toNat - i.toNat
decreasing_by rw [word_next more k.isLt]; omega

end LeanLean
