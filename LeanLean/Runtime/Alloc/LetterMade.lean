import LeanLean.Runtime.TextMade
import LeanLean.Runtime.Letters

/-! # Layer 5: a letter of a string, for functions that make values

The functions of `Letters.lean` get a string that somebody lends them. Here the string is in a pool, and the same steps read its bytes there. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {P : Pool} {w : Word} {s : String} {R : List Holder}

theorem bytes_less {s : String} {i : Nat} (h : i < (textBytes s).length) : i < s.toByteArray.size := h
theorem bytes_get (s : String) (i : Nat) (h : i < (textBytes s).length) : (textBytes s)[i] = s.toByteArray[i]'(bytes_less h) := rfl

/-- `sixMore`, for a string of `n` bytes in a pool. -/
def sixText (C : Counts L) (desk : Erased Word) (w i n : Word) (so : UInt32) (s : Erased String) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.text (textBytes s.out) s.out.length) ∈ R.out ∧ n.toNat = (textBytes s.out).length) : {x : UInt32 // x = sixMore s.out i.toNat so} :=
  if less : i.toNat < n.toNat then
    have h₁ : i.toNat < (textBytes s.out).length := h.2.2 ▸ less
    have one := h.1.byte_at h.2.1 (i := i.toNat) (by rw [List.length_append]; omega)
    have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt one.1
    let b := P.getByte (w + i) L.rows.textAt (.mk (textBytes s.out)[i.toNat]) (by rw [hw, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₁]; exact one.2)
    have hb : b = (textBytes s.out)[i.toNat] := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    ⟨so <<< 6 ||| (b &&& 63).toUInt32, by rw [hb, bytes_get, sixMore_there (bytes_less h₁)]⟩
  else ⟨so, by rw [sixMore, dite_eq_right]; intro k; exact less (h.2.2 ▸ k)⟩

/-- **Is there a letter** with its first byte at place `i`? For a pool. -/
def letterStarts (C : Counts L) (desk : Erased Word) (w i : Word) (s : Erased String) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.text (textBytes s.out) s.out.length) ∈ R.out) : {b : Bool // b = isLetterAt s.out i.toNat} :=
  have cw := (h.1.can_text h.2).2.1
  have sw := h.1.text_says h.2
  let n := P.get w L.rows.sizeAt cw - L.endSize
  have hn : n.toNat = (textBytes s.out).length := by
    rw [show n = P.get w L.rows.sizeAt cw - L.endSize from rfl, Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, sw.1]; omega
  if less : i.toNat < n.toNat then
    have h₁ : i.toNat < (textBytes s.out).length := hn ▸ less
    have one := h.1.byte_at h.2 (i := i.toNat) (by rw [List.length_append]; omega)
    have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt one.1
    let first := P.getByte (w + i) L.rows.textAt (.mk (textBytes s.out)[i.toNat]) (by rw [hw, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₁]; exact one.2)
    have hf : first = s.out.toByteArray[i.toNat]'(bytes_less h₁) := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    have is : isLetterAt s.out i.toNat = (first < 128 || !(first < 192) && first < 248) := by rw [isLetterAt, dite_eq_left (bytes_less h₁), hf]
    if h1 : first < 128 then ⟨true, by simp [is, h1]⟩
    else if h2 : first < 192 then ⟨false, by simp [is, h1, h2]⟩
    else ⟨first < 248, by simp [is, h1, h2]⟩
  else ⟨false, by rw [isLetterAt, dite_eq_right (show ¬ i.toNat < s.out.toByteArray.size from fun k => less (hn ▸ k))]⟩

/-- **The number of the letter** whose first byte is at place `i`, for a pool. If there's nothing at that place, it's an `A`, because that's what Lean says. -/
def letterText (C : Counts L) (desk : Erased Word) (w i : Word) (s : Erased String) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.text (textBytes s.out) s.out.length) ∈ R.out) : {x : UInt32 // x = letterCode s.out i.toNat} :=
  have cw := (h.1.can_text h.2).2.1
  have sw := h.1.text_says h.2
  let n := P.get w L.rows.sizeAt cw - L.endSize
  have hn : n.toNat = (textBytes s.out).length := by
    rw [show n = P.get w L.rows.sizeAt cw - L.endSize from rfl, Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, sw.1]; omega
  if less : i.toNat < n.toNat then
  have h₁ : i.toNat < (textBytes s.out).length := hn ▸ less
  have one := h.1.byte_at h.2 (i := i.toNat) (by rw [List.length_append]; omega)
  have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt one.1
  let first := P.getByte (w + i) L.rows.textAt (.mk (textBytes s.out)[i.toNat]) (by rw [hw, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₁]; exact one.2)
  have hf : first = s.out.toByteArray[i.toNat]'(bytes_less h₁) := (Pool.getByte_eq ..).trans (Erased.out_mk _)
  have small := sw.2.2
  have more (k : Word) (hk : k.toNat < 4) : (i + k).toNat = i.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  have ok := letterCode_at (bytes_less h₁) hf
  if h1 : first < 128 then ⟨first.toUInt32, by rw [ok, ite_eq_left h1]⟩
  else if h2 : first < 192 then ⟨65, by rw [ok, ite_eq_right h1, ite_eq_left h2]⟩
  else
    let more1 (so : UInt32) := sixText C desk w (i + 1) n so s R P ⟨h.1, h.2, hn⟩
    if h3 : first < 224 then ⟨(more1 (first &&& 31).toUInt32).val, by rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, (more1 _).property, more 1 (by decide)]; rfl⟩
    else
      let more2 (so : UInt32) := sixText C desk w (i + 2) n so s R P ⟨h.1, h.2, hn⟩
      if h4 : first < 240 then ⟨(more2 (more1 (first &&& 15).toUInt32).val).val, by
        rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, (more2 _).property, (more1 _).property, more 1 (by decide), more 2 (by decide)]; rfl⟩
      else if h5 : first < 248 then ⟨(sixText C desk w (i + 3) n (more2 (more1 (first &&& 7).toUInt32).val).val s R P ⟨h.1, h.2, hn⟩).val, by
        rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, Subtype.property (sixText ..), (more2 _).property, (more1 _).property, more 1 (by decide), more 2 (by decide), more 3 (by decide)]; rfl⟩
      else ⟨65, by rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]⟩
  else ⟨65, by rw [letterCode, dite_eq_right (show ¬ i.toNat < s.out.toByteArray.size from fun k => less (hn ▸ k))]⟩

/-- The place behind that letter, for a pool. -/
def afterText (C : Counts L) (desk : Erased Word) (w i : Word) (s : Erased String) (R : Erased (List Holder)) (P : @& Pool)
    (h : (Fine C desk.out P.bytes.out R.out ∧ .value w (.text (textBytes s.out) s.out.length) ∈ R.out) ∧ i.toNat < 2 ^ 63) : {x : Word // x.toNat = i.toNat + (letterAt s.out i.toNat).utf8Size} :=
  let x := letterText C desk w i s R P h.1
  have is : (letterAt s.out i.toNat).utf8Size = if x.val ≤ 127 then 1 else if x.val ≤ 2047 then 2 else if x.val ≤ 65535 then 3 else 4 := by rw [x.property]; rfl
  have more (k : Word) (hk : k.toNat ≤ 4) : (i + k).toNat = i.toNat + k.toNat := by have := h.2; rw [BitVec.toNat_add]; omega
  if h1 : x.val ≤ 127 then ⟨i + 1, by rw [is, ite_eq_left h1, more 1 (by decide)]; rfl⟩
  else if h2 : x.val ≤ 2047 then ⟨i + 2, by rw [is, ite_eq_right h1, ite_eq_left h2, more 2 (by decide)]; rfl⟩
  else if h3 : x.val ≤ 65535 then ⟨i + 3, by rw [is, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, more 3 (by decide)]; rfl⟩
  else ⟨i + 4, by rw [is, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, more 4 (by decide)]; rfl⟩

/-! What the compiler knows about those steps. -/

theorem letter_pre (h : Fine C desk P.bytes.out R) (hs : .value w (MadeOf.made s) ∈ R) : Fine C desk P.bytes.out R ∧ .value w (.text (textBytes s) s.length) ∈ R := ⟨h, hs⟩
theorem after_pre (h : Fine C desk P.bytes.out R) (hs : .value w (MadeOf.made s) ∈ R) {i : Nat} {iw : Word} (is : iw = BitVec.ofNat 64 i) (small : i < 2 ^ 63) :
    (Fine C desk P.bytes.out R ∧ .value w (.text (textBytes s) s.length) ∈ R) ∧ iw.toNat < 2 ^ 63 := ⟨⟨h, hs⟩, by rw [is, BitVec.toNat_ofNat]; omega⟩
theorem letter_got {i : Nat} {iw : Word} {x : UInt32} (h : x = letterCode s iw.toNat) (is : iw = BitVec.ofNat 64 i) (small : i < 2 ^ 64) : (letterAt s i).val = x := by
  rw [h, is, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rfl

theorem starts_got {i : Nat} {iw : Word} {x : Bool} (h : x = isLetterAt s iw.toNat) (is : iw = BitVec.ofNat 64 i) (small : i < 2 ^ 64) : isLetterAt s i = x := by
  rw [h, is, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The place behind the letter at `i`. -/
@[noinline] def afterAt (s : String) (i : Nat) : Nat := i + (letterAt s i).utf8Size
theorem next_after (s : String) (p : String.Pos.Raw) : p.next s = ⟨afterAt s p.byteIdx⟩ := by rw [String.Pos.Raw.next, letterAt_is]; rfl
theorem next_after' (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : p.next' s h = ⟨afterAt s p.byteIdx⟩ := next_after s p
theorem after_got {i : Nat} {iw x : Word} (h : x.toNat = iw.toNat + (letterAt s iw.toNat).utf8Size) (is : iw = BitVec.ofNat 64 i) (small : i < 2 ^ 63) : afterAt s i = x.toNat := by
  have : iw.toNat = i := by rw [is, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h, this]; rfl
/-- Behind the end, it's one further. That way nobody has to look at a place that's too far away for a register. -/
theorem afterAt_near (s : String) (i : Nat) : afterAt s i = if i < s.utf8ByteSize then afterAt s i else i + 1 := by
  split
  · rfl
  · rename_i h; rw [afterAt, letterAt_far h]; rfl
/-- It's further on, but not much. -/
theorem after_near (s : String) (i : Nat) : i < afterAt s i ∧ afterAt s i ≤ i + 4 :=
  ⟨Nat.lt_add_of_pos_right (letterAt s i).utf8Size_pos, Nat.add_le_add_left (letterAt s i).utf8Size_le_four i⟩

theorem at_end (s : String) (p : String.Pos.Raw) : (p.atEnd s = true) = (s.utf8ByteSize ≤ p.byteIdx) := decide_eq_true_eq
theorem letter_valid {c : Char} {x : UInt32} (h : c.val = x) : x.toNat.isValidChar := h ▸ c.valid

end LeanLean
