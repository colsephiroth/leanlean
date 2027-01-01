import LeanLean.Runtime.Alloc.TextMore
import LeanLean.Runtime.Alloc.TextMade

/-! # Layer 5: a letter as a string

`s.push c` puts one letter at the end of a string. For a letter that's in a register, that's `s ++ t`, where `t` is a new string with only that letter in it. Here's the function that makes `t`. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {left l : Nat} {c : Piece} {a : Word} {r : Nat} {bs : List UInt8} {R : List Holder} {P : Pool}

/-- **Write the bytes of a letter** in the empty block `a`: one to four, and what comes back is how many. `x` is the number of the letter. -/
def putLetter (C : Counts L) (desk a : Word) (x : UInt32) (r left : Erased Nat) (c : Erased Char) (R : Erased (List Holder)) (P : Pool)
    (h : Writing C desk left.out P.bytes.out a r.out [] R.out ∧ L.rows.textAt + 4 ≤ r.out ∧ x = c.out.val) :
    {r' : Word × Pool // Writing C desk left.out r'.2.bytes.out a r.out (String.utf8EncodeChar c.out) R.out ∧ r'.1.toNat = (String.utf8EncodeChar c.out).length} :=
  have is : String.utf8EncodeChar c.out = String.utf8EncodeCharFast c.out := congrFun String.utf8EncodeChar_eq_utf8EncodeCharFast _
  have room := h.2.1
  -- One byte more, at a place that's clear when the program is written.
  let put (P : Pool) (bs : Erased (List UInt8)) (i : Nat) (b : UInt8) (w : Writing C desk left.out P.bytes.out a r.out bs.out R.out ∧ i = bs.out.length ∧ i < 4) :
      {P' : Pool // Writing C desk left.out P'.bytes.out a r.out (bs.out ++ [b]) R.out} :=
    have k := w.1.byte b (by have := w.2; omega)
    ⟨P.setByte a (L.rows.textAt + i) b ⟨Nat.le_refl _, by rw [w.2.1]; exact k.1⟩, by rw [Pool.setByte_out, w.2.1]; exact k.2⟩
  let none_ : Erased (List UInt8) := .mk []
  have start : Writing C desk left.out P.bytes.out a r.out none_.out R.out := h.1.same (Erased.out_mk _).symm
  if h1 : x ≤ 127 then
    let b0 := x.toUInt8Wrapping
    let p := put P none_ 0 b0 ⟨start, by simp [none_], by decide⟩
    have e : String.utf8EncodeChar c.out = [b0] := by rw [is, String.utf8EncodeCharFast, ← h.2.2]; simp only [h1, ite_true]; rfl
    ⟨(1, p.1), p.2.same (by rw [e, Erased.out_mk]; rfl), by rw [e]; rfl⟩
  else if h2 : x ≤ 2047 then
    let b0 := (x >>> 6).toUInt8Wrapping &&& 31 ||| 192
    let b1 := x.toUInt8Wrapping &&& 63 ||| 128
    let p := put P none_ 0 b0 ⟨start, by simp [none_], by decide⟩
    let q := put p.1 (.mk [b0]) 1 b1 ⟨p.2.same (by simp [none_]), by simp, by decide⟩
    have e : String.utf8EncodeChar c.out = [b0, b1] := by rw [is, String.utf8EncodeCharFast, ← h.2.2]; simp only [h1, h2, ite_true, ite_false]; rfl
    ⟨(2, q.1), q.2.same (by rw [e, Erased.out_mk]; rfl), by rw [e]; rfl⟩
  else if h3 : x ≤ 65535 then
    let b0 := (x >>> 12).toUInt8Wrapping &&& 15 ||| 224
    let b1 := (x >>> 6).toUInt8Wrapping &&& 63 ||| 128
    let b2 := x.toUInt8Wrapping &&& 63 ||| 128
    let p := put P none_ 0 b0 ⟨start, by simp [none_], by decide⟩
    let q := put p.1 (.mk [b0]) 1 b1 ⟨p.2.same (by simp [none_]), by simp, by decide⟩
    let s := put q.1 (.mk [b0, b1]) 2 b2 ⟨q.2.same (by simp), by simp, by decide⟩
    have e : String.utf8EncodeChar c.out = [b0, b1, b2] := by rw [is, String.utf8EncodeCharFast, ← h.2.2]; simp only [h1, h2, h3, ite_true, ite_false]; rfl
    ⟨(3, s.1), s.2.same (by rw [e, Erased.out_mk]; rfl), by rw [e]; rfl⟩
  else
    let b0 := (x >>> 18).toUInt8Wrapping &&& 7 ||| 240
    let b1 := (x >>> 12).toUInt8Wrapping &&& 63 ||| 128
    let b2 := (x >>> 6).toUInt8Wrapping &&& 63 ||| 128
    let b3 := x.toUInt8Wrapping &&& 63 ||| 128
    let p := put P none_ 0 b0 ⟨start, by simp [none_], by decide⟩
    let q := put p.1 (.mk [b0]) 1 b1 ⟨p.2.same (by simp [none_]), by simp, by decide⟩
    let s := put q.1 (.mk [b0, b1]) 2 b2 ⟨q.2.same (by simp), by simp, by decide⟩
    let t := put s.1 (.mk [b0, b1, b2]) 3 b3 ⟨s.2.same (by simp), by simp, by decide⟩
    have e : String.utf8EncodeChar c.out = [b0, b1, b2, b3] := by rw [is, String.utf8EncodeCharFast, ← h.2.2]; simp only [h1, h2, h3, ite_false]; rfl
    ⟨(4, t.1), t.2.same (by rw [e, Erased.out_mk]; rfl), by rw [e]; rfl⟩

/-- **A string with only one letter in it**, in the empty block `a`. -/
def oneText (C : Counts L) (desk a : Word) (x : UInt32) (cap : Word) (r l : Erased Nat) (c : Erased Char) (R : Erased (List Holder)) (P : Pool)
    (h : (Fine C desk P.bytes.out (.room a r.out :: R.out) ∧ (a ≠ 0 ∧ P.bytes.out.left desk = l.out) ∧ IsSize r.out ∧ L.rows.textAt + 28 ≤ r.out ∧ L.rows.ends.length ≤ 8 ∧ cap = BitVec.ofNat 64 (r.out - L.rows.textAt)) ∧ x = c.out.val) :
    {P' : Pool // Took C desk l.out (.value a (.text (String.utf8EncodeChar c.out) 1) :: R.out) P'} :=
  have g := h.1
  have st := Writing.start g.1 g.2.1.1 g.2.2.1 (by have := g.2.2.2.1; omega)
  let P₁ := P.set a C.roomAt cap st.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let y := putLetter C desk a x r (.mk (P.bytes.out.left desk)) c R P₁ (by
    simp only [Erased.out_mk]
    exact ⟨by rw [e₁, g.2.2.2.2.2]; exact st.2, by have := g.2.2.2.1; omega, h.2⟩)
  have w : Writing C desk (P.bytes.out.left desk) y.1.2.bytes.out a r.out (String.utf8EncodeChar c.out) R.out := by have := y.2.1; simpa only [Erased.out_mk] using this
  have len : y.1.1.toNat = (String.utf8EncodeChar c.out).length := y.2.2
  have short : (String.utf8EncodeChar c.out).length ≤ 4 := by rw [String.length_utf8EncodeChar]; exact c.out.utf8Size_le_four
  have big := (w.fine.room_has w.there).1
  have k := w.word L.rows.ends g.2.2.2.2.1 (by have := g.2.2.2.1; omega)
  have ha : (a + y.1.1).toNat + L.rows.textAt = a.toNat + (L.rows.textAt + (String.utf8EncodeChar c.out).length) := by
    rw [BitVec.toNat_add, len]; have := g.2.2.2.1; omega
  let P₂ := y.1.2.set (a + y.1.1) L.rows.textAt L.endWord ⟨Nat.le_refl _, by rw [ha]; exact k.1.room, fun z hz => k.1.has z (by rw [← ha]; exact hz)⟩
  have e₂ : P₂.bytes.out = _ := Pool.set_out ..
  let P₃ := closeText C desk a (y.1.1 + L.endSize) 1 r (.mk 1) (.mk (P.bytes.out.left desk)) (.mk (String.utf8EncodeChar c.out)) R P₂ (by
    simp only [Erased.out_mk]
    refine ⟨by rw [e₂, ha]; exact k.2, ?_, rfl, by decide⟩
    apply BitVec.eq_of_toNat_eq; rw [Layout.endSize, BitVec.toNat_add, len, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_append]; omega)
  ⟨P₃.1, by have t := P₃.2; simp only [Erased.out_mk] at t; exact ⟨t.fine, t.left.trans g.2.1.2⟩⟩

/-! What the compiler knows about that step. -/

theorem letter_text_pre {P : Pool} {a : Word} {r l : Nat} {cap : Word} {x : UInt32} {c : Char}
    (h : Fine C desk P.bytes.out (.room a r :: R) ∧ (a ≠ 0 ∧ P.bytes.out.left desk = l) ∧ IsSize r ∧ L.rows.textAt + 28 ≤ r ∧ L.rows.ends.length ≤ 8 ∧ cap = BitVec.ofNat 64 (r - L.rows.textAt)) (is : x = c.val) :
    (Fine C desk P.bytes.out (.room a r :: R) ∧ (a ≠ 0 ∧ P.bytes.out.left desk = l) ∧ IsSize r ∧ L.rows.textAt + 28 ≤ r ∧ L.rows.ends.length ≤ 8 ∧ cap = BitVec.ofNat 64 (r - L.rows.textAt)) ∧ x = c.val := ⟨h, is⟩
theorem letter_took {P' : Pool} {c : Char} (h : Took C desk l (.value a (.text (String.utf8EncodeChar c) 1) :: R) P') : Took C desk l (.value a (MadeOf.made (String.singleton c)) :: R) P' := by
  have : MadeOf.made (String.singleton c) = Made.text (String.utf8EncodeChar c) 1 := by
    rw [String.singleton_eq_ofList, made_text]
    congr 1
    simp [List.utf8Encode]
  rw [this]; exact h
/-- One letter more is the same as a string with that letter behind it. -/
theorem push_letter (s : String) (c : Char) : s.push c = String.append s (String.singleton c) := String.push_eq_append c

end LeanLean
