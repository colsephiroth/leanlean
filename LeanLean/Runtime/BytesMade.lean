import LeanLean.Runtime.Bytes
import LeanLean.Runtime.TextMade
import LeanLean.Runtime.RowWays

/-! # Layer 5: what the compiler knows about a `ByteArray`

What a step like `b.push x` makes, said in terms of bytes in a block. The compiler uses these facts, one for each step. -/

namespace LeanLean

/-- The bytes of a `ByteArray`. -/
abbrev allBytes (b : ByteArray) : List UInt8 := b.data.toList

theorem allBytes_length (b : ByteArray) : (allBytes b).length = b.size := rfl

/-! ## The steps, without a proof in them

As for arrays, `b[i]` and `b.set i x` have a proof in them that `i` is in range, and these don't. -/

/-- `b[i]`. -/
def byteIn (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b.get i h else 0
/-- `b.set i x`. -/
def setByteAt (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := if h : i < b.size then b.set i x h else b
/-- `b.extract i j`. -/
def bytesPart (b : ByteArray) (i j : Nat) : ByteArray := b.extract i j

/-- Byte `i` of a string. -/
def textByte (s : String) (i : Nat) : UInt8 := byteIn s.toByteArray i

theorem byteIn_eq {b : ByteArray} {i : Nat} (h : i < b.size) : b.get i h = byteIn b i := (dite_eq_left h).symm
theorem setByteAt_eq {b : ByteArray} {i : Nat} (x : UInt8) (h : i < b.size) : b.set i x h = setByteAt b i x := (dite_eq_left h).symm
@[simp] theorem size_setByteAt (b : ByteArray) (i : Nat) (x : UInt8) : (setByteAt b i x).size = b.size := by
  rw [setByteAt]; split <;> rename_i h
  · show (b.set i x h).data.size = _; rw [ByteArray.data_set, Array.size_set]; rfl
  · rfl
@[simp] theorem size_bytesPart (b : ByteArray) (i j : Nat) : (bytesPart b i j).size = min j b.size - i := ByteArray.size_extract

/-- What Lean does when `i` is too far: nothing. -/
theorem set_or_same (b : ByteArray) (i : Nat) (x : UInt8) : b.set! i x = if h : i < b.size then b.set i x h else b := by
  obtain ⟨xs⟩ := b
  show ByteArray.mk (xs.setIfInBounds i x) = if h : i < xs.size then ByteArray.mk (xs.set i x h) else ⟨xs⟩
  rw [Array.setIfInBounds]; split <;> rfl

/-- A place that may be too large for a register. If it's behind the end, then so is the end. -/
theorem bytesPart_near (b : ByteArray) (i j : Nat) : bytesPart b i j = if j < b.size then bytesPart b i j else bytesPart b i b.size := by
  split
  · rfl
  · ext1; simp only [bytesPart, ByteArray.data_extract]
    rw [Array.extract_eq_extract_right]; simp only [ByteArray.size_data]; omega
theorem bytesPart_from (b : ByteArray) (i j : Nat) : bytesPart b i j = if i < b.size then bytesPart b i j else ByteArray.empty := by
  split
  · rfl
  · exact ByteArray.extract_eq_empty_iff.2 (by omega)

/-- `copySlice` puts a part of `src` into `dest`, over what's there or behind it. That's the same as putting three parts together. -/
theorem slice_parts (src : ByteArray) (i : Nat) (dest : ByteArray) (j n : Nat) (exact_ : Bool) : src.copySlice i dest j n exact_ =
    ((dest.extract 0 j).append (src.extract i (i + n))).append (dest.extract (j + min n (src.size - i)) dest.size) := ByteArray.copySlice_eq_append

/-- `ByteArray.mk xs`: one byte after the other, behind nothing. -/
theorem bytes_of_array (xs : Array UInt8) : ByteArray.mk xs = goOver ByteArray.push xs 0 ByteArray.empty := by
  rw [goOver_is, List.drop_zero]
  have all (l : List UInt8) (b : ByteArray) : (l.foldl ByteArray.push b).data = b.data ++ l.toArray := by
    induction l generalizing b with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih, ByteArray.data_push]; simp
  ext1; rw [all]; simp

section
variable {β : Type} {m : Type → Type} [Monad m]
/-- **Math:** eachByte(f, b, i, a) = a if i ≥ |b|, and otherwise f(bᵢ, a) >>= (yield(a) ↦ eachByte(f, b, i + 1, a), done(a) ↦ pure(a))

**English:** `for x in b do …`, from place `i` on. -/
def eachByte (f : UInt8 → β → m (ForInStep β)) (b : ByteArray) (i : Nat) (a : β) : m β :=
  if h : i < b.size then have x := b.get i h; f x a >>= fun | .yield a => eachByte f b (i + 1) a | .done a => pure a else pure a
termination_by b.size - i

theorem byte_way (f : UInt8 → β → m (ForInStep β)) (b : ByteArray) (a : β) : ByteArray.forIn b a f = eachByte f b 0 a := by
  have go (n : Nat) (h : n ≤ b.size) (a : β) : ByteArray.forIn.loop b f n h a = eachByte f b (b.size - n) a := by
    induction n generalizing a with
    | zero => rw [eachByte, dite_eq_right (by omega)]; rfl
    | succ n ih =>
      rw [eachByte, dite_eq_left (by omega)]
      simp only [ByteArray.forIn.loop]
      have e : b.size - 1 - n = b.size - (n + 1) := by omega
      simp only [e]
      refine bind_congr fun s => ?_
      cases s with
      | done => rfl
      | yield a => exact (ih (by omega) a).trans (by rw [show b.size - n = b.size - (n + 1) + 1 by omega])
  exact (go b.size (Nat.le_refl _) a).trans (by rw [Nat.sub_self])
end

/-! ## What each step needs, and what it makes -/

variable {L : Layout} {C : Counts L} {desk : Word} {R : List Holder} {P : Pool} {w v i j : Word} {i' j' k n : Nat} {b d : ByteArray} {s : String}

/-- `b.size` is in the block. -/
theorem many_can (h : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) : Can P.bytes.out w L.rows.sizeAt := (h.can_bytes (.head _)).2.1
theorem many_got (h : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) (can) : b.size = (P.get w L.rows.sizeAt can).toNat := by rw [Pool.get_eq, (h.bytes_says (.head _)).1, allBytes_length]
/-- The bytes have to fit in memory. -/
theorem many_small (h : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) : b.size < 2 ^ 63 := by
  have := (h.bytes_says (.head _)).2.1; have f := C.row_first.2.1; rw [allBytes_length] at this; omega

/-- Byte `i` is there. -/
theorem byteIn_can (h : Fine C desk P.bytes.out R) (mem : .value w (MadeOf.made b) ∈ R) (hi : i = BitVec.ofNat 64 i') (less : i' < b.size) :
    (w + i).toNat + L.rows.bytesAt < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 ((w + i).toNat + L.rows.bytesAt)) = some (Erased.mk (byteIn b i')).out.toBitVec := by
  obtain ⟨-, n, a, -⟩ := h.bytes_at (bs := allBytes b) mem
  have fits := a.fits; have below := a.below; rw [allBytes_length] at fits
  have e : (w + i).toNat = w.toNat + i' := by rw [BitVec.toNat_add, hi, BitVec.toNat_ofNat]; omega
  rw [e, Erased.out_mk, ← byteIn_eq less]
  exact ⟨by omega, by rw [show w.toNat + i' + L.rows.bytesAt = w.toNat + (L.rows.bytesAt + i') by omega]; exact a.items i' less⟩

/-- Byte `i` of a string is there. -/
theorem textByte_can (h : Fine C desk P.bytes.out R) (mem : .value w (MadeOf.made s) ∈ R) (hi : i = BitVec.ofNat 64 i') (less : i' < s.utf8ByteSize) :
    (w + i).toNat + L.rows.textAt < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 ((w + i).toNat + L.rows.textAt)) = some (Erased.mk (textByte s i')).out.toBitVec := by
  have less' : i' < (textBytes s).length := less
  have a := h.byte_at (cs := textBytes s) (k := s.length) mem (i := i') (by rw [List.length_append]; omega)
  have e : (w + i).toNat = w.toNat + i' := by rw [BitVec.toNat_add, hi, BitVec.toNat_ofNat]; omega
  have same : textByte s i' = (textBytes s)[i'] := (byteIn_eq (b := s.toByteArray) less).symm
  rw [e, Erased.out_mk, same, ← List.getElem_append_left (bs := L.rows.ends) less']
  exact a.2

theorem emptied_pre (fine : Fine C desk P.bytes.out R) (room : k + bytesNeed L.rows.bytesAt 0 ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out R ∧ MadeOf.made ByteArray.empty = .bytes [] ∧ k + rowRoom L.rows.bytesAt ≤ P.bytes.out.left desk + n := ⟨fine, rfl, room⟩

theorem pushed_pre (x : UInt8) (fine : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) (room : k + bytesNeed L.rows.bytesAt (b.size + 1) ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.bytes (allBytes b)) :: R) ∧ MadeOf.made (b.push x) = .bytes (allBytes b ++ [x]) ∧ k + rowRoom (L.rows.bytesAt + ((allBytes b).length + 1)) ≤ P.bytes.out.left desk + n :=
  ⟨fine, by show Made.bytes (b.push x).data.toList = _; rw [ByteArray.data_push, Array.toList_push], room⟩

theorem put_pre (x : UInt8) (fine : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) (hi : i = BitVec.ofNat 64 i') (less : i' < b.size) (room : k + bytesNeed L.rows.bytesAt b.size ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.bytes (allBytes b)) :: R) ∧ MadeOf.made (setByteAt b i' x) = .bytes ((allBytes b).set i' x) ∧ k + rowRoom (L.rows.bytesAt + (allBytes b).length) ≤ P.bytes.out.left desk + n ∧
      i = BitVec.ofNat 64 i' ∧ i' < (allBytes b).length :=
  ⟨fine, by show Made.bytes (setByteAt b i' x).data.toList = _; rw [← setByteAt_eq x less, ByteArray.data_set, Array.toList_set], room, hi, less⟩

theorem joined_pre (fine : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: .value v (MadeOf.made d) :: R)) (room : k + bytesNeed L.rows.bytesAt (b.size + d.size) ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.bytes (allBytes b)) :: .value v (.bytes (allBytes d)) :: R) ∧ MadeOf.made (ByteArray.append b d) = .bytes (allBytes b ++ allBytes d) ∧
      k + rowRoom (L.rows.bytesAt + ((allBytes b).length + (allBytes d).length)) ≤ P.bytes.out.left desk + n :=
  ⟨fine, by show Made.bytes (b ++ d).data.toList = _; rw [ByteArray.toList_data_append], room⟩

theorem part_pre (fine : Fine C desk P.bytes.out (.value w (MadeOf.made b) :: R)) (hi : i = BitVec.ofNat 64 i') (si : i' < 2 ^ 64) (hj : j = BitVec.ofNat 64 j') (sj : j' < 2 ^ 64)
    (room : k + bytesNeed L.rows.bytesAt (min j' b.size - i') ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.bytes (allBytes b)) :: R) ∧ MadeOf.made (bytesPart b i' j') = .bytes (((allBytes b).takeAtMost j').dropAtMost i') ∧
      k + rowRoom (L.rows.bytesAt + (min j' (allBytes b).length - i')) ≤ P.bytes.out.left desk + n ∧ (i = BitVec.ofNat 64 i' ∧ i' < 2 ^ 64) ∧ j = BitVec.ofNat 64 j' ∧ j' < 2 ^ 64 :=
  ⟨fine, by show Made.bytes (b.extract i' j').data.toList = _; rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ← List.drop_take]; rfl, room, ⟨hi, si⟩, hj, sj⟩

theorem spelled_pre (fine : Fine C desk P.bytes.out (.value w (MadeOf.made s) :: R)) (room : k + bytesNeed L.rows.bytesAt s.utf8ByteSize ≤ P.bytes.out.left desk + n) :
    Fine C desk P.bytes.out (.value w (.text (textBytes s) s.length) :: R) ∧ MadeOf.made s.toByteArray = .bytes (textBytes s) ∧ k + rowRoom (L.rows.bytesAt + (textBytes s).length) ≤ P.bytes.out.left desk + n := ⟨fine, rfl, room⟩

end LeanLean
