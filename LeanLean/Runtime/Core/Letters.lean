import LeanLean.Machine.Permission
import Init.Data.String.Lemmas.Search

/-! # The letters of a string

In a string, a letter takes one byte to four. The first byte says how many, and each of the others has six bits of the letter's number. Lean's own functions work with a list of all the letters, which is right and slow.
Here's one that only looks at the bytes of one letter, as an ordinary function with the proof that it's the same. When a function asks for a letter, the reader calls this one. `LeanLean/Programs/Rows.lean` has the machine code for it. -/

namespace LeanLean

/-- Six more bits, from the byte at place `i`. -/
@[noinline] def sixMore (s : @& String) (i : Nat) (so : UInt32) : UInt32 := if h : i < s.toByteArray.size then so <<< 6 ||| (s.toByteArray[i] &&& 63).toUInt32 else so

/-- The number of the letter whose first byte is at place `i`. If there's none, it's 65, because that's what Lean says. -/
def letterCode (s : @& String) (i : Nat) : UInt32 :=
  if h : i < s.toByteArray.size then
    let first := s.toByteArray[i]
    if first < 128 then first.toUInt32
    else if first < 192 then 65
    else if first < 224 then sixMore s (i + 1) (first &&& 31).toUInt32
    else if first < 240 then sixMore s (i + 2) (sixMore s (i + 1) (first &&& 15).toUInt32)
    else if first < 248 then sixMore s (i + 3) (sixMore s (i + 2) (sixMore s (i + 1) (first &&& 7).toUInt32))
    else 65
  else 65

theorem letterCode_at {s : String} {i : Nat} {first : UInt8} (h : i < s.toByteArray.size) (is : first = s.toByteArray[i]) : letterCode s i =
    if first < 128 then first.toUInt32
    else if first < 192 then 65
    else if first < 224 then sixMore s (i + 1) (first &&& 31).toUInt32
    else if first < 240 then sixMore s (i + 2) (sixMore s (i + 1) (first &&& 15).toUInt32)
    else if first < 248 then sixMore s (i + 3) (sixMore s (i + 2) (sixMore s (i + 1) (first &&& 7).toUInt32))
    else 65 := by subst is; rw [letterCode, dite_eq_left h]

/-- What the first byte says, as a question about 256 numbers. Lean can just try them all. -/
private def kindOk (a : UInt8) : Bool := match ByteArray.utf8DecodeChar?.parseFirstByte a with
    | .done => a < 128
    | .oneMore => ¬ a < 128 ∧ ¬ a < 192 ∧ a < 224
    | .twoMore => ¬ a < 128 ∧ ¬ a < 192 ∧ ¬ a < 224 ∧ a < 240
    | .threeMore => ¬ a < 128 ∧ ¬ a < 192 ∧ ¬ a < 224 ∧ ¬ a < 240 ∧ a < 248
    | .invalid => ¬ a < 128 ∧ (a < 192 ∨ ¬ a < 192 ∧ ¬ a < 224 ∧ ¬ a < 240 ∧ ¬ a < 248)
set_option maxRecDepth 100000 in
private theorem kinds : ∀ n : Fin 256, kindOk (UInt8.ofBitVec ⟨n⟩) = true := by decide
open ByteArray.utf8DecodeChar? in
private theorem kind_of (a : UInt8) : match parseFirstByte a with
    | .done => a < 128
    | .oneMore => ¬ a < 128 ∧ ¬ a < 192 ∧ a < 224
    | .twoMore => ¬ a < 128 ∧ ¬ a < 192 ∧ ¬ a < 224 ∧ a < 240
    | .threeMore => ¬ a < 128 ∧ ¬ a < 192 ∧ ¬ a < 224 ∧ ¬ a < 240 ∧ a < 248
    | .invalid => ¬ a < 128 ∧ (a < 192 ∨ ¬ a < 192 ∧ ¬ a < 224 ∧ ¬ a < 240 ∧ ¬ a < 248) := by
  have h : kindOk a = true := kinds a.toFin
  unfold kindOk at h
  split at h <;> exact of_decide_eq_true h
private theorem shift_or (x y k : UInt32) : (x ||| y) <<< k = x <<< k ||| y <<< k := UInt32.shiftLeft_or
private theorem shift_12 (x : UInt32) : x <<< 6 <<< 6 = x <<< 12 := UInt32.toBitVec_inj.1 (by simp [← BitVec.shiftLeft_add])
private theorem shift_6_12 (x : UInt32) : x <<< 6 <<< 12 = x <<< 18 := UInt32.toBitVec_inj.1 (by simp [← BitVec.shiftLeft_add])
private theorem three_is (a b c : UInt8) : ((a &&& 15).toUInt32 <<< 6 ||| (b &&& 63).toUInt32) <<< 6 ||| (c &&& 63).toUInt32 = ByteArray.utf8DecodeChar?.assemble₃Unchecked a b c := by
  rw [shift_or, shift_12]; rfl
private theorem four_is (a b c d : UInt8) :
    (((a &&& 7).toUInt32 <<< 6 ||| (b &&& 63).toUInt32) <<< 6 ||| (c &&& 63).toUInt32) <<< 6 ||| (d &&& 63).toUInt32 = ByteArray.utf8DecodeChar?.assemble₄Unchecked a b c d := by
  rw [shift_or, shift_12, shift_or, shift_6_12]; rfl

theorem sixMore_there {s : String} {i : Nat} (h : i < s.toByteArray.size) (so : UInt32) : sixMore s i so = so <<< 6 ||| (s.toByteArray[i] &&& 63).toUInt32 := by
  rw [sixMore, dite_eq_left h]

theorem code_of_letter {s : String} {i : Nat} {c : Char} (h : s.toByteArray.utf8DecodeChar? i = some c) : letterCode s i = c.val := by
  have there := ByteArray.lt_size_of_isSome_utf8DecodeChar? (h ▸ rfl : (s.toByteArray.utf8DecodeChar? i).isSome)
  rw [letterCode, dite_eq_left there]
  simp only [ByteArray.utf8DecodeChar?, dite_eq_left there] at h
  have kind := kind_of s.toByteArray[i]
  split at h
  · cases h
  · rename_i is
    simp only [is] at kind
    simp only [ByteArray.utf8DecodeChar?.assemble₁, Option.some.injEq] at h
    subst h; simp [kind]
  · rename_i is
    simp only [is] at kind
    split at h
    · rename_i h1
      simp only [ByteArray.utf8DecodeChar?.assemble₂] at h
      repeat' split at h
      all_goals first | cases h | skip
      simp [kind, sixMore_there h1, ByteArray.utf8DecodeChar?.assemble₂Unchecked]
    · cases h
  · rename_i is
    simp only [is] at kind
    split at h
    · rename_i h2
      simp only [ByteArray.utf8DecodeChar?.assemble₃] at h
      repeat' split at h
      all_goals first | cases h | skip
      simp only [kind, sixMore_there h2, sixMore_there (Nat.lt_of_succ_lt h2), ite_false, ite_true]
      exact three_is ..
    · cases h
  · rename_i is
    simp only [is] at kind
    split at h
    · rename_i h3
      simp only [ByteArray.utf8DecodeChar?.assemble₄] at h
      repeat' split at h
      all_goals first | cases h | skip
      simp only [kind, sixMore_there h3, sixMore_there (Nat.lt_of_succ_lt h3), sixMore_there (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3)), ite_false, ite_true]
      exact four_is ..
    · cases h

private theorem kind_of_none {s : String} {i : Nat} (h : s.toByteArray.utf8DecodeChar? i = none) (there : i < s.toByteArray.size) :
    ByteArray.utf8DecodeChar?.parseFirstByte s.toByteArray[i] = .invalid := by
  have bad : ¬ String.Pos.Raw.IsValid s ⟨i⟩ := fun ok => by
    rcases String.Pos.Raw.isValid_iff_isSome_utf8DecodeChar?.1 ok with e | e
    · exact Nat.ne_of_lt there (congrArg String.Pos.Raw.byteIdx e)
    · rw [h] at e; cases e
  false_or_by_contra
  rename_i first
  exact bad (String.Pos.Raw.isValid_iff_isUTF8FirstByte.2 (.inr ⟨there, by
    simp only [ByteArray.utf8DecodeChar?.parseFirstByte] at first
    show UInt8.IsUTF8FirstByte s.toByteArray[i]
    generalize s.toByteArray[i] = a at first ⊢
    simp only [UInt8.IsUTF8FirstByte]
    repeat' split at first
    all_goals simp_all⟩))

theorem code_of_none {s : String} {i : Nat} (h : s.toByteArray.utf8DecodeChar? i = none) : letterCode s i = 65 := by
  rw [letterCode]
  split
  · rename_i there
    have kind := kind_of s.toByteArray[i]
    have no := kind_of_none h there
    simp only [no] at kind
    rcases kind with ⟨h1, h2 | ⟨h2, h3, h4, h5⟩⟩
    · simp only [h1, h2, ite_false, ite_true]
    · simp only [h1, h2, h3, h4, h5, ite_false]
  · rfl

/-! What Lean does: it goes through the list of all letters, and counts bytes. -/

private theorem size_one (c : Char) : [c].utf8Encode.size = c.utf8Size := by rw [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]

private theorem in_the_middle {c : Char} {b : ByteArray} {k : Nat} (pos : 0 < k) (less : k < c.utf8Size) : ([c].utf8Encode ++ b).utf8DecodeChar? k = none := by
  false_or_by_contra
  rename_i some_
  have ok : (([c].utf8Encode ++ b).utf8DecodeChar? k).isSome := Option.isSome_iff_ne_none.2 some_
  have first := ByteArray.isUTF8FirstByte_of_isSome_utf8DecodeChar? ok
  have size : k < [c].utf8Encode.size := (size_one c).symm ▸ less
  rw [ByteArray.getElem_append_left size] at first
  exact Nat.ne_of_gt pos (List.isUTF8FirstByte_getElem_utf8Encode_singleton.1 first)

private theorem aux?_is (cs : List Char) (i p : String.Pos.Raw) (le : i.byteIdx ≤ p.byteIdx) :
    String.Pos.Raw.utf8GetAux? cs i p = cs.utf8Encode.utf8DecodeChar? (p.byteIdx - i.byteIdx) := by
  induction cs generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux?, ByteArray.utf8DecodeChar?]
  | cons c cs ih =>
    rw [String.Pos.Raw.utf8GetAux?]
    split
    · rename_i e; subst e
      rw [Nat.sub_self, List.utf8DecodeChar?_utf8Encode_cons]
    · rename_i ne
      have lt : i.byteIdx < p.byteIdx := Nat.lt_of_le_of_ne le fun e => ne (String.Pos.Raw.ext e)
      rw [List.utf8Encode_cons]
      by_cases mid : p.byteIdx - i.byteIdx < c.utf8Size
      · rw [in_the_middle (by omega) mid]
        exact behind (by simp; omega)
      · have size := size_one c
        rw [ih _ (by simp; omega), ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract (i := p.byteIdx - i.byteIdx)]
        rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract (i := p.byteIdx - (i + c).byteIdx)]
        congr 1
        have e : p.byteIdx - i.byteIdx = [c].utf8Encode.size + (p.byteIdx - (i + c).byteIdx) := by rw [size]; simp; omega
        rw [e, ByteArray.size_append, ByteArray.extract_append_size_add]
where
  behind {cs : List Char} {i p : String.Pos.Raw} (h : p.byteIdx < i.byteIdx) : String.Pos.Raw.utf8GetAux? cs i p = none := by
    induction cs generalizing i with
    | nil => rfl
    | cons c cs ih =>
      rw [String.Pos.Raw.utf8GetAux?, ite_eq_right (fun e => by subst e; exact Nat.lt_irrefl _ h)]
      exact ih (by simp; omega)

private theorem aux_is (cs : List Char) (i p : String.Pos.Raw) : String.Pos.Raw.utf8GetAux cs i p = (String.Pos.Raw.utf8GetAux? cs i p).getD 'A' := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => rw [String.Pos.Raw.utf8GetAux, String.Pos.Raw.utf8GetAux?]; split; rfl; exact ih _

theorem get?_is (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get? s p = s.toByteArray.utf8DecodeChar? p.byteIdx := by
  have := aux?_is s.toList 0 p (Nat.zero_le _)
  rw [String.utf8Encode_toList] at this
  exact this

/-- **Math:** get(s, i) = the letter with the number letterCode(s, i) -/
theorem getLetter_is (s : String) (p : String.Pos.Raw) : (String.Pos.Raw.get s p).val = letterCode s p.byteIdx := by
  have : String.Pos.Raw.get s p = (s.toByteArray.utf8DecodeChar? p.byteIdx).getD 'A' := by
    rw [← get?_is]; exact aux_is ..
  rw [this]
  cases h : s.toByteArray.utf8DecodeChar? p.byteIdx with
  | none => rw [code_of_none h]; rfl
  | some c => rw [code_of_letter h]; rfl

/-- The letter at place `i`. -/
@[noinline] def letterAt (s : @& String) (i : Nat) : Char := ⟨letterCode s i, by rw [← getLetter_is s ⟨i⟩]; exact (String.Pos.Raw.get s ⟨i⟩).valid⟩
/-- **Math:** get(s, p) = the letter that the bytes of s from p on say, or A if no letter starts there

**English:** the machine code may look right at the place, and the answer is still Lean's.

**Goal:** Lean reads its source letter by letter, and going through the text from the start for each of them would take far too long. This says that looking right at the place gives the same letter.

**Proof:** a string `s` and a place `p` in it. The first byte of a letter says how many bytes the letter has.
- `get?_is`: Lean's way is the same as reading the bytes at that place.
  Why: go through the letters. If the place is where a letter starts, its bytes are the ones at that place. If it's further on, skip the letter with all of its bytes. If it's in the middle of a
  letter, Lean finds nothing. And nothing can be read there either, because a byte in the middle never looks like the first byte of a letter.
- `code_of_letter`: if there's a letter, our code puts it together from its bytes.
  Why: the first byte says if there are one, two, three or four. Each of the others gives six bits. That's the same sum as in Lean's library, only in another order.
- `code_of_none`: if there's none, both give an A.
  Why: that's what Lean's function says for a place without a letter. Our code sees it at the first byte, or because the place is behind the end.
- `getLetter_is`: our code gives the number of the letter that Lean finds.
  Why: that's the last three put together.
- `end`: so the number of the letter is always the same, and the letter is too.
  Why: a letter in Lean is nothing but its number.

So the machine code may look right at the place, and never goes through the whole string. -/
theorem letterAt_is (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get s p = letterAt s p.byteIdx := Char.ext (getLetter_is s p)

theorem letterAt_is' (s : String) (p : String.Pos.Raw) (h : ¬ String.Pos.Raw.atEnd s p) : String.Pos.Raw.get' s p h = letterAt s p.byteIdx := letterAt_is s p
theorem letterAt_is! (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get! s p = letterAt s p.byteIdx := letterAt_is s p
theorem letterAt_decodes (s : String) (i : Nat) (h : (s.toByteArray.utf8DecodeChar? i).isSome) : s.decodeChar i h = letterAt s i :=
  Char.ext (code_of_letter (Option.some_get h).symm).symm

theorem front_is (s : String) : s.front = letterAt s 0 := by
  have h : letterAt s 0 = String.Pos.Raw.get s 0 := (letterAt_is s 0).symm
  rw [h, String.front_eq, String.front?_eq, String.Pos.Raw.get]
  cases s.toList with
  | nil => rfl
  | cons c cs => simp [String.Pos.Raw.utf8GetAux]

set_option maxRecDepth 100000 in
private theorem firsts : ∀ n : Fin 256, (UInt8.ofBitVec ⟨n⟩).IsUTF8FirstByte → (UInt8.ofBitVec ⟨n⟩) < 128 ∨ ¬ (UInt8.ofBitVec ⟨n⟩) < 192 ∧ (UInt8.ofBitVec ⟨n⟩) < 248 := by decide

/-- Is there a letter with its first byte at place `i`? -/
def isLetterAt (s : @& String) (i : Nat) : Bool := if h : i < s.toByteArray.size then s.toByteArray[i] < 128 || !(s.toByteArray[i] < 192) && s.toByteArray[i] < 248 else false
theorem isLetterAt_is (s : String) (i : Nat) : isLetterAt s i = (s.toByteArray.utf8DecodeChar? i).isSome := by
  rw [isLetterAt]
  split
  · rename_i there
    have kind := kind_of s.toByteArray[i]
    cases h : s.toByteArray.utf8DecodeChar? i with
    | some c =>
      have first := ByteArray.isUTF8FirstByte_of_isSome_utf8DecodeChar? (h ▸ rfl : (s.toByteArray.utf8DecodeChar? i).isSome)
      simp only [Option.isSome_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact firsts _ first
    | none =>
      simp only [kind_of_none h there] at kind
      simp only [Option.isSome_none, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨kind.1, kind.2.imp id (·.2.2.2)⟩
  · rename_i no
    cases h : s.toByteArray.utf8DecodeChar? i with
    | some c => exact absurd (ByteArray.lt_size_of_isSome_utf8DecodeChar? (h ▸ rfl : (s.toByteArray.utf8DecodeChar? i).isSome)) no
    | none => rfl

theorem letterAt_is? (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get? s p = if isLetterAt s p.byteIdx then some (letterAt s p.byteIdx) else none := by
  rw [get?_is, isLetterAt_is]
  cases h : s.toByteArray.utf8DecodeChar? p.byteIdx with
  | some c => simp only [Option.isSome_some, ite_true]; exact congrArg some (Char.ext (code_of_letter h).symm)
  | none => rfl

/-- Behind the end there's no letter, and there Lean says 'A'. -/
theorem letterAt_far {s : String} {i : Nat} (h : ¬ i < s.utf8ByteSize) : letterAt s i = 'A' := by
  refine Char.ext (code_of_none ?_)
  cases e : s.toByteArray.utf8DecodeChar? i with
  | none => rfl
  | some c => exact absurd (ByteArray.lt_size_of_isSome_utf8DecodeChar? (e ▸ rfl : (s.toByteArray.utf8DecodeChar? i).isSome)) h

/-- A place can be too far away for a register. This asks first if it's behind the end. -/
theorem letterAt_near (s : String) (i : Nat) : letterAt s i = if i < s.utf8ByteSize then letterAt s i else 'A' := by
  split
  · rfl
  · rename_i h; exact letterAt_far h

/-! With `some` around both sides, a question is about what's in there. -/

theorem some_same {α : Type} {x y : α} (h : x = y) : some x = some y := congrArg some h
theorem some_other {α : Type} {x y : α} (h : ¬ x = y) : ¬ some x = some y := fun k => h (Option.some.inj k)

/-- Behind the end there's no letter. This way nobody has to look at a place that's too far away for a register. -/
theorem letterIn_is? (s : String) (p : String.Pos.Raw) :
    String.Pos.Raw.get? s p = if p.byteIdx < s.utf8ByteSize then (if isLetterAt s p.byteIdx then some (letterAt s p.byteIdx) else none) else none := by
  rw [letterAt_is?]
  split
  · rename_i is
    rw [ite_eq_left]
    rw [isLetterAt] at is; split at is
    · rename_i h; exact h
    · contradiction
  · simp

theorem front?_is (s : String) : s.front? = if isLetterAt s 0 then some (letterAt s 0) else none := by
  have h : String.Pos.Raw.get? s 0 = s.front? := by
    rw [String.front?_eq, String.Pos.Raw.get?]
    cases s.toList with
    | nil => rfl
    | cons c cs => simp [String.Pos.Raw.utf8GetAux?]
  rw [← h, letterAt_is? s 0]; rfl

/-- The letter with this number, for a number that's small. If there's none, it's the one with number 0, because that's what Lean says. -/
def letterBelow (n : Nat) : Char := if h : n < 55296 ∨ 57343 < n ∧ n < 1114112 then ⟨UInt32.ofNat n, by
  have : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (show n < 4294967296 by omega)
  show (UInt32.ofNat n).toNat.isValidChar
  rw [this]; exact h⟩ else '\x00'
/-- The same for any number. -/
def letterOf (n : Nat) : Char := if n < 1114112 then letterBelow n else '\x00'
theorem letterOf_is (n : Nat) : Char.ofNat n = letterOf n := by
  have : Char.ofNat n = letterBelow n := by
    rw [Char.ofNat, letterBelow]
    split
    · rename_i h
      have : n < 4294967296 := by have : n < 55296 ∨ 57343 < n ∧ n < 1114112 := h; omega
      exact Char.ext (UInt32.toNat_inj.1 (UInt32.toNat_ofNat_of_lt' this).symm)
    · rfl
  rw [this, letterOf]
  split
  · rfl
  · rw [letterBelow, dite_eq_right (by omega)]

/-! ## The next letter -/

/-- The place behind the letter at `i`. -/
@[noinline] def afterAt (s : String) (i : Nat) : Nat := i + (letterAt s i).utf8Size
theorem next_after (s : String) (p : String.Pos.Raw) : p.next s = ⟨afterAt s p.byteIdx⟩ := by rw [String.Pos.Raw.next, letterAt_is]; rfl
theorem next_after' (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : p.next' s h = ⟨afterAt s p.byteIdx⟩ := next_after s p
/-- Behind the end, it's one further. That way nobody has to look at a place that's too far away for a register. -/
theorem afterAt_near (s : String) (i : Nat) : afterAt s i = if i < s.utf8ByteSize then afterAt s i else i + 1 := by
  split
  · rfl
  · rename_i h; rw [afterAt, letterAt_far h]; rfl
/-- It's further on, but not much. -/
theorem after_near (s : String) (i : Nat) : i < afterAt s i ∧ afterAt s i ≤ i + 4 :=
  ⟨Nat.lt_add_of_pos_right (letterAt s i).utf8Size_pos, Nat.add_le_add_left (letterAt s i).utf8Size_le_four i⟩
theorem at_end (s : String) (p : String.Pos.Raw) : (p.atEnd s = true) = (s.utf8ByteSize ≤ p.byteIdx) := decide_eq_true_eq

end LeanLean
