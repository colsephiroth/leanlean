import LeanLean.TextMade
import LeanLean.Letters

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

/-- **The number of the letter** whose first byte is at place `i`, for a pool. -/
def letterText (C : Counts L) (desk : Erased Word) (w i : Word) (s : Erased String) (R : Erased (List Holder)) (P : @& Pool)
    (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.text (textBytes s.out) s.out.length) ∈ R.out ∧ i.toNat < (textBytes s.out).length) : {x : UInt32 // x = letterCode s.out i.toNat} :=
  have cw := (h.1.can_text h.2.1).2.1
  have sw := h.1.text_says h.2.1
  let n := P.get w L.rows.sizeAt cw - L.endSize
  have hn : n.toNat = (textBytes s.out).length := by
    rw [show n = P.get w L.rows.sizeAt cw - L.endSize from rfl, Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, sw.1]; omega
  have h₁ := h.2.2
  have one := h.1.byte_at h.2.1 (i := i.toNat) (by rw [List.length_append]; omega)
  have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt one.1
  let first := P.getByte (w + i) L.rows.textAt (.mk (textBytes s.out)[i.toNat]) (by rw [hw, Erased.out_mk, ← List.getElem_append_left (bs := L.rows.ends) h₁]; exact one.2)
  have hf : first = s.out.toByteArray[i.toNat]'(bytes_less h₁) := (Pool.getByte_eq ..).trans (Erased.out_mk _)
  have small := sw.2.2
  have more (k : Word) (hk : k.toNat < 4) : (i + k).toNat = i.toNat + k.toNat := by rw [BitVec.toNat_add]; omega
  have ok := letterCode_at (bytes_less h₁) hf
  if h1 : first < 128 then ⟨first.toUInt32, by rw [ok, ite_eq_left h1]⟩
  else if h2 : first < 192 then ⟨65, by rw [ok, ite_eq_right h1, ite_eq_left h2]⟩
  else
    let more1 (so : UInt32) := sixText C desk w (i + 1) n so s R P ⟨h.1, h.2.1, hn⟩
    if h3 : first < 224 then ⟨(more1 (first &&& 31).toUInt32).val, by rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, (more1 _).property, more 1 (by decide)]; rfl⟩
    else
      let more2 (so : UInt32) := sixText C desk w (i + 2) n so s R P ⟨h.1, h.2.1, hn⟩
      if h4 : first < 240 then ⟨(more2 (more1 (first &&& 15).toUInt32).val).val, by
        rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, (more2 _).property, (more1 _).property, more 1 (by decide), more 2 (by decide)]; rfl⟩
      else if h5 : first < 248 then ⟨(sixText C desk w (i + 3) n (more2 (more1 (first &&& 7).toUInt32).val).val s R P ⟨h.1, h.2.1, hn⟩).val, by
        rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, Subtype.property (sixText ..), (more2 _).property, (more1 _).property, more 1 (by decide), more 2 (by decide), more 3 (by decide)]; rfl⟩
      else ⟨65, by rw [ok, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]⟩

/-! What the compiler knows about that step. -/

/-- The letter at place `i`, when there's a byte. -/
@[noinline] def letterIn (s : String) (i : Nat) (_ : i < s.utf8ByteSize) : Char := letterAt s i
/-- The same, and the proof is somewhere else. -/
@[noinline] def letterHere (s : String) (i : Nat) : Char := letterAt s i
theorem letterIn_here (s : String) (i : Nat) (h : i < s.utf8ByteSize) : letterIn s i h = letterHere s i := rfl
theorem letterAt_in (s : String) (i : Nat) : letterAt s i = if h : i < s.utf8ByteSize then letterIn s i h else 'A' := by
  split
  · rfl
  · rename_i no; exact Char.ext (by show letterCode s i = _; rw [letterCode, dite_eq_right (show ¬ i < s.toByteArray.size from no)]; rfl)

theorem letter_pre (h : Fine C desk P.bytes.out R) (hs : .value w (MadeOf.made s) ∈ R) {i : Nat} {iw : Word} (is : iw = BitVec.ofNat 64 i) (less : i < s.utf8ByteSize) :
    Fine C desk P.bytes.out R ∧ .value w (.text (textBytes s) s.length) ∈ R ∧ iw.toNat < (textBytes s).length := by
  have := (h.text_says hs).2.2; rw [textBytes_length] at this
  refine ⟨h, hs, ?_⟩; rw [is, BitVec.toNat_ofNat, textBytes_length, Nat.mod_eq_of_lt (by omega)]; exact less
theorem letter_got {i : Nat} {iw : Word} {x : UInt32} (h : x = letterCode s iw.toNat) (is : iw = BitVec.ofNat 64 i) (less : i < s.utf8ByteSize) (small : s.utf8ByteSize < 2 ^ 63) : (letterHere s i).val = x := by
  rw [h, is, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl

theorem letter_valid {c : Char} {x : UInt32} (h : c.val = x) : x.toNat.isValidChar := h ▸ c.valid

end LeanLean
