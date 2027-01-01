import LeanLean.Runtime.Alloc.Text
import LeanLean.Machine.Decimal

/-! # Layer 5: strings from the program, and from numbers

A string literal is written word by word, and the words are in the machine code. A number becomes text one digit at a time, from the front. And two strings are the same if their bytes are. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {m : Made} {n r l k left : Nat} {bs cs : List UInt8}

attribute [local instance] lowestFirst

/-! ## Literals -/

/-- The word with the eight bytes from number `i` on. -/
def textWord (all : List UInt8) (i : Nat) : Word := BitVec.ofNat 64 (bytesWord ((all.dropAtMost i).takeAtMost 8))

/-- The next word of a literal. -/
theorem Writing.next {all : List UInt8} {i : Nat} (h : Writing C desk left c a r (all.take i) R) (hi : i ≤ all.length) (more : L.rows.textAt + i + 8 ≤ r) {v : Word} (hv : v = textWord all i) :
    Can c a (L.rows.textAt + i) ∧ Writing C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + i))) v) a r (all.take (i + 8)) R := by
  have len : (all.take i).length = i := by rw [List.length_take]; omega
  have k := h.word ((all.drop i).take 8) (by rw [List.length_take]; omega) (by rw [len]; exact more)
  rw [len] at k
  subst hv
  exact ⟨k.1, k.2.same (by rw [List.take_add])⟩

/-- That was the last one. -/
theorem Writing.all {all : List UInt8} {i : Nat} (h : Writing C desk left c a r (all.take i) R) (hi : all.length ≤ i) : Writing C desk left c a r all R := h.same (List.take_of_length_le hi)

/-- Are these the words of a literal, from byte `i` on? And do they fit in `n` boxes? -/
def wordsOk (at_ n : Nat) (all : List UInt8) (i : Nat) : List Word → Bool
  | [] => all.length ≤ i
  | v :: ws => i ≤ all.length && at_ + i + 8 ≤ n && v == textWord all i && wordsOk at_ n all (i + 8) ws

/-- Write these words, one after the other. There's no loop left in the machine code, only one store for each. -/
def Pool.putWords (C : Counts L) (desk a : Word) (r : Nat) (all : List UInt8) (left : Erased Nat) (R : Erased (List Holder)) : (ws : List Word) → (i : Nat) → (P : Pool) →
    (h : Writing C desk left.out P.bytes.out a r (all.takeAtMost i) R.out ∧ wordsOk L.rows.textAt r all i ws = true) → {P' : Pool // Writing C desk left.out P'.bytes.out a r all R.out}
  | [], _, P, h => ⟨P, h.1.all (by simpa [wordsOk] using h.2)⟩
  | v :: ws, i, P, h =>
    have ok : ((i ≤ all.length ∧ L.rows.textAt + i + 8 ≤ r) ∧ v = textWord all i) ∧ wordsOk L.rows.textAt r all (i + 8) ws = true := by simpa [wordsOk] using h.2
    have k := h.1.next ok.1.1.1 ok.1.1.2 ok.1.2
    putWords C desk a r all left R ws (i + 8) (P.set a (L.rows.textAt + i) v k.1) ⟨by rw [Pool.set_out]; exact k.2, ok.2⟩

/-- **A string literal**, in the empty block `a`. -/
def Pool.text (C : Counts L) (desk a : Word) (r : Nat) (bs : List UInt8) (l : Nat) (ws : List Word)
    (ok : ((r % 8 = 0 ∧ 16 ≤ r ∧ r < cellTop) ∧ L.rows.textAt ≤ r ∧ l < 2 ^ 64) ∧ wordsOk L.rows.textAt r (bs ++ L.rows.ends) 0 ws = true) (left : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.room a r :: R.out) ∧ a ≠ 0 ∧ P.bytes.out.left desk = left.out) : {P' : Pool // Took C desk left.out (.value a (.text bs l) :: R.out) P'} :=
  have st := Writing.start h.1 h.2.1 (.inl ok.1.1) ok.1.2.1
  let P₁ := putWords C desk a r (bs ++ L.rows.ends) left R ws 0 (P.set a C.roomAt (BitVec.ofNat 64 (r - L.rows.textAt)) st.1) ⟨by rw [Pool.set_out]; have k := st.2; rw [h.2.2] at k; exact k, ok.2⟩
  let P₂ := closeText C desk a (BitVec.ofNat 64 (bs ++ L.rows.ends).length) (BitVec.ofNat 64 l) (.mk r) (.mk l) left (.mk bs) R P₁.1 (⟨by simp only [Erased.out_mk]; exact P₁.2, by rw [Erased.out_mk], by rw [Erased.out_mk], by rw [Erased.out_mk]; exact ok.1.2.2⟩)
  ⟨P₂.1, by have t := P₂.2; simpa only [Erased.out_mk] using t⟩

/-! ## Numbers -/

/-- The digits of a number, but none for 0. -/
def digitsBefore (n : Nat) : List UInt8 := if n = 0 then [] else digitBytes n

theorem digits_next (n : Nat) : digitBytes n = digitsBefore (n / 10) ++ [48 + .ofNat (n % 10)] := by
  by_cases h : n < 10
  · rw [digits_small h, digitsBefore, ite_eq_left (by omega)]; rfl
  · rw [digits_big h, digitsBefore, ite_eq_right (by omega)]

/-- **Math:** powerFor(n, p) = the smallest p · 10ⁱ with n / (p · 10ⁱ) < 10 -/
def powerFor (n p : UInt64) (some_ : p ≠ 0) : UInt64 :=
  if h : n / p < 10 then p else
    have pos : 0 < p.toNat := Nat.pos_of_ne_zero fun e => some_ (UInt64.toNat_inj.1 e)
    have fits : p.toNat * 10 < 2 ^ 64 := by
      have h : ¬ n.toNat / p.toNat < 10 := h
      have := n.toNat_lt; have := (Nat.le_div_iff_mul_le pos).1 (Nat.le_of_not_lt h); omega
    have e : (p * 10).toNat = p.toNat * 10 := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt fits
    have less : n.toNat - (p * 10).toNat < n.toNat - p.toNat := by
      have h : ¬ n.toNat / p.toNat < 10 := h
      have := (Nat.le_div_iff_mul_le pos).1 (Nat.le_of_not_lt h); omega
    powerFor n (p * 10) fun z => by rw [z] at e; have : (0 : UInt64).toNat = 0 := rfl; omega
termination_by n.toNat - p.toNat

theorem powerFor_is (n p : UInt64) (some_ : p ≠ 0) (j : Nat) (hp : p.toNat = 10 ^ j) (low : p.toNat = 1 ∨ p.toNat ≤ n.toNat) :
    ∃ i, (powerFor n p some_).toNat = 10 ^ i ∧ n.toNat / 10 ^ i < 10 ∧ (10 ^ i = 1 ∨ 10 ^ i ≤ n.toNat) := by
  fun_induction powerFor n p some_ generalizing j with
  | case1 p some_ h => exact ⟨j, hp, hp ▸ h, hp ▸ low⟩
  | case2 p some_ h pos fits e less ih =>
    have h : ¬ n.toNat / p.toNat < 10 := h
    have le := (Nat.le_div_iff_mul_le pos).1 (Nat.le_of_not_lt h)
    exact ih (j + 1) (by rw [e, hp, Nat.pow_succ]) (.inr (by rw [e]; omega))

-- `power` says that p is a power of 10, so it isn't 0.
set_option linter.panic false in
/-- What `putDigits` starts with each time. -/
structure Digits (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r n p i : Nat) (R : List Holder) : Prop where
  soFar : Writing C desk left c a r (digitsBefore (n / p / 10)) R
  room  : L.rows.textAt + 20 ≤ r
  small : n < 2 ^ 64
  power : ∃ j, p = 10 ^ j
  low   : p = 1 ∨ p ≤ n
  at_   : i = (digitsBefore (n / p / 10)).length

/-- **Write the digits of `n`**, the first one first. `p` is a power of 10, the one that the next digit counts. -/
def putDigits (C : Counts L) (desk a n p i : Word) (r left : Erased Nat) (R : Erased (List Holder)) (P : Pool) (h : Digits C desk left.out P.bytes.out a r.out n.toNat p.toNat i.toNat R.out) :
    {r' : Word × Pool // Writing C desk left.out r'.2.bytes.out a r.out (digitBytes n.toNat) R.out ∧ r'.1.toNat = (digitBytes n.toNat).length} :=
  have p0 : p ≠ 0 := fun e => by obtain ⟨j, k⟩ := h.power; have := Nat.pow_pos (n := j) (show 0 < 10 by decide); rw [e] at k; have : (0 : Word).toNat = 0 := rfl; omega
  have pos : 0 < p.toNat := Nat.pos_of_ne_zero fun e => p0 (BitVec.eq_of_toNat_eq e)
  let q := n / p
  let b : UInt8 := 48 + (UInt64.ofBitVec (q % 10)).toUInt8
  have hq : q.toNat = n.toNat / p.toNat := BitVec.toNat_udiv
  have hb : b = 48 + UInt8.ofNat (n.toNat / p.toNat % 10) := by
    refine congrArg (48 + ·) ?_
    apply UInt8.toNat_inj.1
    rw [UInt64.toNat_toUInt8]
    show (q % 10).toNat % 2 ^ 8 = _
    rw [BitVec.toNat_umod, hq]; rfl
  have next := digits_next (n.toNat / p.toNat)
  have short : (digitBytes (n.toNat / p.toNat)).length ≤ 20 := digits_short (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h.small)
  have len : i.toNat + 1 = (digitBytes (n.toNat / p.toNat)).length := by rw [next, List.length_append, h.at_]; rfl
  have big : a.toNat + r.out < 2 ^ 64 := (h.soFar.fine.room_has h.soFar.there).1
  have room := h.room
  have k := h.soFar.byte b (by rw [← h.at_]; omega)
  have ha : (a + i).toNat + L.rows.textAt = a.toNat + (L.rows.textAt + (digitsBefore (n.toNat / p.toNat / 10)).length) := by
    rw [BitVec.toNat_add, ← h.at_]; omega
  let P₁ := P.setByte (a + i) L.rows.textAt b ⟨Nat.le_refl _, by rw [ha]; exact k.1⟩
  have w : Writing C desk left.out P₁.bytes.out a r.out (digitBytes (n.toNat / p.toNat)) R.out := by
    rw [Pool.setByte_out, ha]; exact k.2.same (by rw [hb]; exact next.symm)
  have hi : (i + 1).toNat = i.toNat + 1 := word_next (n := 20) (by omega) (by decide)
  if one : p = 1 then ⟨(i + 1, P₁), by subst one; have : (1 : Word).toNat = 1 := rfl; rw [this, Nat.div_one] at w len; exact ⟨w, hi.trans len⟩⟩ else
    have p1 : p.toNat ≠ 1 := fun e => one (BitVec.eq_of_toNat_eq e)
    have hp : (p / 10).toNat = p.toNat / 10 := BitVec.toNat_udiv
    have pn : p.toNat ≤ n.toNat := h.low.resolve_left p1
    have tens : ∃ j, p.toNat = 10 * 10 ^ j := by
      obtain ⟨j, e⟩ := h.power
      cases j with
      | zero => exact absurd e p1
      | succ j => exact ⟨j, by rw [e, Nat.pow_succ, Nat.mul_comm]⟩
    putDigits C desk a n (p / 10) (i + 1) r left R P₁ (by
      obtain ⟨j, e⟩ := tens
      have pos : 0 < 10 ^ j := Nat.pow_pos (by decide)
      have same : digitsBefore (n.toNat / (p / 10).toNat / 10) = digitBytes (n.toNat / p.toNat) := by
        rw [hp, Nat.div_div_eq_div_mul, show p.toNat / 10 * 10 = p.toNat by omega, digitsBefore, ite_eq_right (Nat.ne_of_gt (Nat.div_pos pn (by omega)))]
      exact ⟨w.same same.symm, room, h.small, ⟨j, by rw [hp]; omega⟩, .inr (by omega), by rw [same, hi]; exact len⟩)
termination_by p.toNat
decreasing_by rw [hp]; omega

/-- **The text of a number**, in the empty block `a`. -/
def numberText (C : Counts L) (desk a n cap : Word) (r l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.room a r.out :: R.out) ∧ (a ≠ 0 ∧ P.bytes.out.left desk = l.out) ∧ IsSize r.out ∧ L.rows.textAt + 28 ≤ r.out ∧ L.rows.ends.length ≤ 8 ∧ cap = BitVec.ofNat 64 (r.out - L.rows.textAt)) :
    {P' : Pool // Took C desk l.out (.value a (.text (digitBytes n.toNat) (digitBytes n.toNat).length) :: R.out) P'} :=
  have st := Writing.start h.1 h.2.1.1 h.2.2.1 (by have := h.2.2.2.1; omega)
  let p := (powerFor ⟨n⟩ 1 (by decide)).toBitVec
  let P₁ := P.set a C.roomAt cap st.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let x := putDigits C desk a n p 0 r (.mk (P.bytes.out.left desk)) R P₁ (by
    obtain ⟨i, e, less, low⟩ := powerFor_is ⟨n⟩ 1 (by decide) 0 rfl (.inl rfl)
    have hp : p.toNat = 10 ^ i := e
    have z : n.toNat / p.toNat / 10 = 0 := by rw [hp]; exact Nat.div_eq_of_lt less
    simp only [Erased.out_mk]
    refine ⟨?_, by have := h.2.2.2.1; omega, n.isLt, ⟨i, hp⟩, by rw [hp]; exact low, by rw [z]; rfl⟩
    rw [e₁, z, h.2.2.2.2.2]; exact st.2)
  have w : Writing C desk (P.bytes.out.left desk) x.1.2.bytes.out a r.out (digitBytes n.toNat) R.out := by have := x.2.1; simpa only [Erased.out_mk] using this
  have len : x.1.1.toNat = (digitBytes n.toNat).length := x.2.2
  have short := digits_short n.isLt
  have big := (w.fine.room_has w.there).1
  have k := w.word L.rows.ends h.2.2.2.2.1 (by have := h.2.2.2.1; omega)
  have ha : (a + x.1.1).toNat + L.rows.textAt = a.toNat + (L.rows.textAt + (digitBytes n.toNat).length) := by
    rw [BitVec.toNat_add, len]; have := h.2.2.2.1; omega
  let P₂ := x.1.2.set (a + x.1.1) L.rows.textAt L.endWord ⟨Nat.le_refl _, by rw [ha]; exact k.1.room, fun y hy => k.1.has y (by rw [← ha]; exact hy)⟩
  have e₂ : P₂.bytes.out = _ := Pool.set_out ..
  let P₃ := closeText C desk a (x.1.1 + L.endSize) x.1.1 r (.mk (digitBytes n.toNat).length) (.mk (P.bytes.out.left desk)) (.mk (digitBytes n.toNat)) R P₂ (by
    simp only [Erased.out_mk]
    refine ⟨by rw [e₂, ha]; exact k.2, ?_, BitVec.eq_of_toNat_eq (len.trans (Nat.mod_eq_of_lt (by omega)).symm), by omega⟩
    apply BitVec.eq_of_toNat_eq; rw [Layout.endSize, BitVec.toNat_add, len, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_append]; omega)
  ⟨P₃.1, by have t := P₃.2; simp only [Erased.out_mk] at t; exact ⟨t.fine, t.left.trans h.2.1.2⟩⟩

/-! ## Are they the same? -/

/-- The same from byte `i` on, for two strings that are `n` bytes long. -/
def sameBytesFrom (C : Counts L) (desk w v i n : Word) (bs cs : Erased (List UInt8)) (l k : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk P.bytes.out R.out ∧ .value w (.text bs.out l.out) ∈ R.out ∧ .value v (.text cs.out k.out) ∈ R.out ∧ (n.toNat = bs.out.length ∧ n.toNat = cs.out.length) ∧ i.toNat ≤ n.toNat ∧ bs.out.take i.toNat = cs.out.take i.toNat) :
    {b : Bool // b = true ↔ bs.out = cs.out} :=
  if z : i = n then ⟨true, by
    have := h.2.2.2.2.2
    rw [z, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this; simp [this]⟩ else
    have more : i.toNat < n.toNat := Nat.lt_of_le_of_ne h.2.2.2.2.1 fun k => z (BitVec.eq_of_toNat_eq k)
    have h₁ : i.toNat < bs.out.length := by omega
    have h₂ : i.toNat < cs.out.length := by omega
    have one := h.1.byte_at h.2.1 (i := i.toNat) (by rw [List.length_append]; omega)
    have two := h.1.byte_at h.2.2.1 (i := i.toNat) (by rw [List.length_append]; omega)
    have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt one.1
    have hv : (v + i).toNat = v.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt two.1
    let x := P.getByte (w + i) L.rows.textAt (.mk bs.out[i.toNat]) (by rw [hw, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₁]; exact one.2)
    let y := P.getByte (v + i) L.rows.textAt (.mk cs.out[i.toNat]) (by rw [hv, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₂]; exact two.2)
    have hx : x = bs.out[i.toNat] := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    have hy : y = cs.out[i.toNat] := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    if e : x = y then sameBytesFrom C desk w v (i + 1) n bs cs l k R P (by
      rw [word_next more (by omega)]
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, more, ?_⟩
      rw [← take_more h₁, ← take_more h₂, h.2.2.2.2.2, ← hx, ← hy, e])
    else ⟨false, by simp only [Bool.false_eq_true, false_iff]; intro same; apply e; rw [hx, hy]; simp only [same]⟩
termination_by n.toNat - i.toNat
decreasing_by rw [word_next more (by omega)]; omega

/-- **`s = t`**, for a pool. -/
def sameText (C : Counts L) (desk w v : Word) (bs cs : Erased (List UInt8)) (l k : Erased Nat) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk P.bytes.out R.out ∧ .value w (.text bs.out l.out) ∈ R.out ∧ .value v (.text cs.out k.out) ∈ R.out) : {b : Bool // b = true ↔ bs.out = cs.out} :=
  have cw := (h.1.can_text h.2.1).2.1; have cv := (h.1.can_text h.2.2).2.1
  have sw := h.1.text_says h.2.1; have sv := h.1.text_says h.2.2
  let n := P.get w L.rows.sizeAt cw
  let n' := P.get v L.rows.sizeAt cv
  have hn : n.toNat = bs.out.length + L.rows.ends.length := by simp only [n, Pool.get_eq, sw.1]
  have hn' : n'.toNat = cs.out.length + L.rows.ends.length := by simp only [n', Pool.get_eq, sv.1]
  if e : n = n' then
    have len : bs.out.length = cs.out.length := by rw [← e] at hn'; omega
    have hs : (n - L.endSize).toNat = bs.out.length := by rw [Layout.endSize, BitVec.toNat_sub, BitVec.toNat_ofNat, hn]; omega
    sameBytesFrom C desk w v 0 (n - L.endSize) bs cs l k R P ⟨h.1, h.2.1, h.2.2, ⟨hs, hs.trans len⟩, Nat.zero_le _, rfl⟩
  else ⟨false, by
    simp only [Bool.false_eq_true, false_iff]; intro same
    exact e (BitVec.eq_of_toNat_eq (by rw [hn, hn', same]))⟩

end LeanLean
