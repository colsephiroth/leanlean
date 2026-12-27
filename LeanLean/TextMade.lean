import LeanLean.TextMore

/-! # Layer 5: what the compiler knows about strings

What a step like `s ++ t` makes, said in terms of bytes in a block. The compiler uses these facts, one for each step. -/

namespace LeanLean

/-- The bytes of a string. -/
abbrev textBytes (s : String) : List UInt8 := s.toByteArray.data.toList

/-- How many boxes a string of `k` bytes needs, if it gets a block that's a power of 2. `at_` is where the bytes start, and `more` is how many come at the end. -/
def textNeed (at_ more k : Nat) : Nat := rowRoom (at_ + (k + more))

theorem length_le_bytes (s : String) : s.length ≤ s.utf8ByteSize := by
  have each (cs : List Char) : cs.length ≤ cs.utf8Encode.size := by
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      rw [List.utf8Encode_cons, ByteArray.size_append, List.length_cons, List.utf8Encode_singleton]
      have : 0 < (String.utf8EncodeChar c).length := by rw [String.length_utf8EncodeChar]; exact c.utf8Size_pos
      have : (String.utf8EncodeChar c).toByteArray.size = (String.utf8EncodeChar c).length := by simp
      omega
  have := each s.toList
  rwa [← String.toByteArray_ofList, String.ofList_toList] at this

theorem textBytes_length (s : String) : (textBytes s).length = s.utf8ByteSize := rfl

/-- What a literal is made of. -/
theorem made_text (cs : List Char) : MadeOf.made (String.ofList cs) = Made.text cs.utf8Encode.data.toList cs.length := by
  show Made.text _ _ = _
  rw [String.toByteArray_ofList, String.length_ofList]

/-- `s.push c`, with the letter as a string. -/
theorem push_text (s : String) (c : Char) : s.push c = String.append s (String.ofList [c]) := (String.push_eq_append c).trans (congrArg (s ++ ·) String.singleton_eq_ofList)

theorem singleton_text (c : Char) : String.singleton c = String.ofList [c] := String.singleton_eq_ofList

/-- Are these the same? It's what `s = t` asks, with an answer that fits in a register. -/
def textSame (s t : String) : Bool := decide (s = t)
theorem textSame_iff {s t : String} : textSame s t = true ↔ s = t := decide_eq_true_iff
theorem textSame_eq (s t : String) : (s = t) = (textSame s t = true) := (propext textSame_iff).symm
/-- The same question, asked another way. It doesn't matter how somebody finds out. -/
theorem same_question.{u} {β : Sort u} (f : (p : Prop) → Decidable p → β) {p q : Prop} (e : p = q) (i : Decidable p) (j : Decidable q) : f p i = f q j := by subst e; rw [Subsingleton.elim i j]

variable {L : Layout} {C : Counts L} {desk : Word} {R : List Holder} {P : Pool} {w v i : Word} {i' b n l : Nat} {s t : String}

theorem append_pre (fine : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: .value v (MadeOf.made t) :: R))
    (room : b + textNeed L.rows.textAt L.rows.ends.length (s.utf8ByteSize + t.utf8ByteSize) ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.text (textBytes s) s.length) :: .value v (.text (textBytes t) t.length) :: R) ∧ MadeOf.made (String.append s t) = .text (textBytes s ++ textBytes t) (s.length + t.length) ∧
      (s.length ≤ (textBytes s).length ∧ t.length ≤ (textBytes t).length) ∧ b + rowRoom (L.rows.textAt + ((textBytes s).length + ((textBytes t).length + L.rows.ends.length))) ≤ P.bytes.out.left desk + n := by
  refine ⟨fine, ?_, ⟨length_le_bytes s, length_le_bytes t⟩, by rw [textBytes_length, textBytes_length, ← Nat.add_assoc s.utf8ByteSize]; exact room⟩
  show Made.text (textBytes (s ++ t)) (s ++ t).length = _
  simp [textBytes, String.length_append]

theorem took_as {a : Word} {m m' : Made} {P' : Pool} (h : Took C desk l (.value a m :: R) P') (e : m' = m) : Took C desk l (.value a m' :: R) P' := e ▸ h

/-- Is there room for the text of a number in `n` boxes? -/
def NumberRoom (L : Layout) (n : Nat) : Prop := (n % 8 = 0 ∧ 16 ≤ n ∧ n < cellTop) ∧ L.rows.textAt + 28 ≤ n ∧ L.rows.ends.length ≤ 8
instance : Decidable (NumberRoom L n) := inferInstanceAs (Decidable (_ ∧ _))

theorem number_pre (C : Counts L) {a : Word} {r : Nat} (fine : Fine C desk P.bytes.out (.room a r :: R)) (start : a ≠ 0 ∧ P.bytes.out.left desk = l) (ok : NumberRoom L r) :
    Fine C desk P.bytes.out (.room a r :: R) ∧ (a ≠ 0 ∧ P.bytes.out.left desk = l) ∧ IsSize r ∧ L.rows.textAt + 28 ≤ r ∧ L.rows.ends.length ≤ 8 ∧ BitVec.ofNat 64 (r - L.rows.textAt) = BitVec.ofNat 64 (r - L.rows.textAt) :=
  ⟨fine, start, .inl ok.1, ok.2.1, ok.2.2, rfl⟩

/-- A number as text. -/
theorem number_took {a : Word} {P' : Pool} (h : Took C desk l (.value a (.text (digits i.toNat) (digits i.toNat).length) :: R) P') (hi : i = BitVec.ofNat 64 i') (small : i' < 2 ^ 64) :
    Took C desk l (.value a (MadeOf.made (Nat.repr i')) :: R) P' := by
  have e : i.toNat = i' := by rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have : MadeOf.made (Nat.repr i') = Made.text (digits i.toNat) (digits i.toNat).length := by
    rw [e, ← (bytes_number i').2, ← (bytes_number i').1]; rfl
  rw [this]; exact h

/-- `s.utf8ByteSize` is in the block, with what comes at the end. -/
theorem bytes_can (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) : Can P.bytes.out w L.rows.sizeAt := (h.can_text (.head _)).2.1
theorem bytes_got (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) (can) : s.utf8ByteSize = (P.get w L.rows.sizeAt can - L.endSize).toNat := by
  have := h.text_says (.head _)
  rw [Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, this.1, textBytes_length]
  have := this.2.2; rw [textBytes_length] at this; omega
theorem bytes_small (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) : s.utf8ByteSize < 2 ^ 63 := by
  have := (h.text_says (.head _)).2.2; have f := C.row_first.2.2; rw [textBytes_length] at this; omega
/-- And so is `s.length`. -/
theorem letters_can (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) : Can P.bytes.out w L.rows.lettersAt := (h.can_text (.head _)).2.2.2
theorem letters_got (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) (can) : s.length = (P.get w L.rows.lettersAt can).toNat := by
  rw [Pool.get_eq, (h.text_says (.head _)).2.1]
theorem letters_small (h : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) : s.length < 2 ^ 63 := Nat.lt_of_le_of_lt (length_le_bytes s) (bytes_small h)

theorem same_pre (h : Fine C desk P.bytes.out R) (hs : .value w (MadeOf.made s) ∈ R) (ht : .value v (MadeOf.made t) ∈ R) :
    Fine C desk P.bytes.out R ∧ .value w (.text (textBytes s) s.length) ∈ R ∧ .value v (.text (textBytes t) t.length) ∈ R := ⟨h, hs, ht⟩
theorem same_got {x : Bool} (h : x = true ↔ textBytes s = textBytes t) : textSame s t = x := by
  rw [Bool.eq_iff_iff, textSame_iff, h]
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  rw [← String.toByteArray_inj]
  exact ByteArray.ext (Array.toList_inj.1 e)

end LeanLean
