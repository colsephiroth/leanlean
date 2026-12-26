import Tests.X86.Rows

/-! What it means that an array or a string is in memory, tried out on real bytes. -/

namespace Tests.Rows
open LeanLean Compile LeanLean.X86

/-! This is `#[77]`, the way Lean has it. The row at 200 has a 1 at 208: that's how many things are in it. How much room there is would be at 216, and nobody may count on that. The one link is at 224, and
goes to 240, where the number is. The string `"hi"` is at 300: it has 3 boxes with the 0 at the end, 2 letters, and the bytes start at 332. -/

def rowMem : Mem 64 := fun a =>
  if a = 207 then 246 else if a = 208 then 1 else if a = 224 then 240 else if a = 248 then 77 else
  if a = 307 then 249 else if a = 308 then 3 else if a = 324 then 2 else if a = 332 then 104 else if a = 333 then 105 else 0

/-- Only the boxes that `leanLayout` says something about. -/
def given : Piece 64 := fun a =>
  if (a - 208).toNat < 8 ∨ (a - 224).toNat < 8 ∨ (a - 247).toNat < 9 ∨ (a - 308).toNat < 8 ∨ (a - 324).toNat < 11 then some (rowMem a) else none

instance {c : Piece 64} {a : Word} {o s n : Nat} : Decidable (Says c a o s n) := by unfold Says; infer_instance

/-- **Math:** 200 ↦ made(#[77]) in these boxes

**English:** the definition isn't empty. Here is an array that's really there. -/
theorem array_is_there : Stands leanLayout given 200 (made #[(77 : UInt64)]) := by
  refine .array (by decide) (by decide +kernel) (fun _ => 240) (fun i m h => ?_) (fun j h => ?_)
  · match i, h with
    | 0, h =>
    cases h
    exact .boxed rfl (show 240 % 2 = 0 by decide) (by decide) (by
      intro x v hv
      have h : (x - 240).toNat < 16 := by
        have has : (leanLayout.bytes ((240 : Word).setWidth 64) ⟨0, [.inside 8 77]⟩).Has x := fun none_ => absurd (none_.symm.trans hv) nofun
        exact Layout.bytes_inside leanLayout _ _ x has
      have e : (240 : Word) + BitVec.ofNat 64 (x - 240).toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have all : ∀ k < 16, (leanLayout.bytes ((240 : Word).setWidth 64) ⟨0, [.inside 8 77]⟩) (240 + BitVec.ofNat 64 k) = none ∨
        given (240 + BitVec.ofNat 64 k) = (leanLayout.bytes ((240 : Word).setWidth 64) ⟨0, [.inside 8 77]⟩) (240 + BitVec.ofNat 64 k) := by decide +kernel
      have := all _ h
      rw [e] at this
      rcases this with h | h
      · exact absurd (h.symm.trans hv) nofun
      · exact h.trans hv)
  · match j, h with | 0, _ => decide +kernel

/-- **Math:** 300 ↦ made("hi") in these boxes -/
theorem string_is_there : Stands leanLayout given 300 (made "hi") :=
  .text (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fun j b h => by
    have all : ∀ j (h : j < ("hi".toByteArray.data.toList ++ leanLayout.rows.ends).length),
        Says given ((300 : Word).setWidth 64) (leanLayout.rows.textAt + j) 1 (("hi".toByteArray.data.toList ++ leanLayout.rows.ends)[j]).toNat := by decide +kernel
    obtain ⟨h, is⟩ := List.getElem?_eq_some_iff.1 h
    exact is ▸ all j h

/-- **English:** and it doesn't say yes to everything. With these boxes, 200 can't stand for an array of two, or for one with another number in it, and 300 can't stand for another string of two bytes. -/
theorem not_two : ¬ Stands leanLayout given 200 (made #[(77 : UInt64), 78]) := by
  intro h
  have := (Stands.array_size h (by decide) rfl).1 208 2 (by decide +kernel)
  exact absurd this (by decide +kernel)
theorem not_another_string : ¬ Stands leanLayout given 300 (made "ha") := by
  intro h
  have := Stands.text_byte h 1 (b := 97) (by decide +kernel) (o := 32) rfl 333 97 (by decide +kernel)
  exact absurd this (by decide +kernel)

end Tests.Rows
