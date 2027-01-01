import Tests.X86.Bytes

/-! What the claims about `ByteArray`s look like, how much memory some of the functions need, and two ways to cheat with bytes that can't work. -/

namespace Tests.Making.Bytes
open LeanLean Compile LeanLean.X86

/-! ## How much memory -/

/-- **Math:** need(k) is the size of a block with room for k bytes: the first power of two from 24 + k on, and at least 32. Then room(glue, a, b) = need(|a| + |b|) and room(spelled, s) = need(the number of bytes in s). -/
theorem one_block (a b : ByteArray) (s : String) : glue.room a b = bytesNeed 24 (a.size + b.size) ∧ spelled.room s = bytesNeed 24 s.utf8ByteSize := ⟨rfl, rfl⟩

/-- Each push may need a new block, and with up to eight bytes in it that's 32 boxes. It counts all of them. In truth the first block has room for all eight. -/
theorem eightOf_room (x : UInt64) : eightOf.room x = 288 := by
  show bytesNeed 24 0 + lowBytes.room 8 x ByteArray.empty = 288
  simp [lowBytes.room.does]
  decide +kernel

/-! ## The claims -/

example (s : String) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made s) :: others)) :
    Makes linux spelled.code leanCounts desk (desk, w, P) s.toUTF8 others P (bytesNeed 24 s.utf8ByteSize) 320 := spelled.compiled s desk w others P h

/-! ## What can't be right

These hold for any code. They're about what it leaves in memory. -/

variable {desk w : Word} {c : Piece} {R : List Holder}

/-- **A shared `ByteArray` that's changed anyway.** Then two have the same word for two different values. So `beside` has to make a copy. -/
theorem nobody_changes_shared_bytes {a b : ByteArray} (h : Fine leanCounts desk c (.value w (made a) :: .value w (made b) :: R)) : a = b := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h
  have x : Is leanLayout M w (.bytes a.data.toList) := is w _ (.head _)
  have y : Is leanLayout M w (.bytes b.data.toList) := is w _ (.tail _ (.head _))
  cases x with
  | bytes o _ ho at_ form =>
  cases y with
  | bytes o' _ ho' at_' form' =>
  obtain rfl := same_obj r.once ho ho' (at_.trans at_'.symm)
  exact ByteArray.ext (Array.toList_inj.1 (Form.bytes.inj (form.symm.trans form')).2)

/-- **A string for its bytes.** The bytes of `s.toUTF8` are there already, in the block of the string. But that block says something else about itself, and there's a 0 at the end. So whatever code answers with
the string itself keeps no promise, if somebody else still has the string. -/
theorem nobody_hands_out_the_string {s : String} {b n : Nat} {r : Word × Pool} (same : r.1 = w) (real : w ≠ 0) : ¬ Gives leanCounts desk (made s.toUTF8) (.value w (made s) :: R) b n r := by
  intro gives
  obtain ⟨⟨M, free, lo, hi, g, k, is⟩, -⟩ := gives.found (same ▸ real)
  rw [same] at is
  have x : Is leanLayout M w (.bytes s.toUTF8.data.toList) := is w _ (.head _)
  have y : Is leanLayout M w (made s) := is w _ (.tail _ (.head _))
  cases x with
  | bytes o _ ho at_ form =>
  cases y with
  | text o' _ ho' at_' form' =>
  obtain rfl := same_obj k.once ho ho' (at_.trans at_'.symm)
  cases form.symm.trans form'

end Tests.Making.Bytes
