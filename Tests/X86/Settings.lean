import Tests.Settings
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Settings.lean`, as machine code, and what's in a cell with answers in it. -/

namespace Tests.Settings
open LeanLean Compile LeanLean.X86

compile_def deeper
compile_def noNames
compile_def turned
compile_def ask
compile_def withKey
compile_def inMode
compile_def switchOff
compile_def swapped
compile_def later
compile_def fresh
compile_def answers
compile_def which

/-! ## What's in memory

A copy is only right if it has the same answers in the same places. This is how a cell with `asked` and `loud` looks at 200: the tag at 207, and then one box for each answer. -/

/-- A cell with these two bytes. -/
def twoAnswers (asked loud : Byte) : Piece 64 := fun a => if a = 207 then some 0 else if a = 208 then some asked else if a = 209 then some loud else none

/-- The boxes of the cell that Lean means, one by one. -/
theorem boxes (a l : Bool) : let c := leanLayout.bytes (200 : Word) ⟨0, [.inside 1 a.toNat, .inside 1 l.toNat]⟩; c 208 = some (BitVec.ofNat 8 a.toNat) ∧ c 209 = some (BitVec.ofNat 8 l.toNat) := by
  revert a l; decide +kernel

/-- If the word 200 stands for this value, then 208 and 209 have what it says. -/
theorem answers_say {asked loud : Byte} {b : Both} (h : Stands leanLayout (twoAnswers asked loud) 200 (made b)) : asked = BitVec.ofNat 8 b.asked.on.toNat ∧ loud = BitVec.ofNat 8 b.loud.toNat := by
  obtain ⟨⟨a⟩, l⟩ := b
  cases h with
  | cell some_ small real room words links reads there =>
    have there : (leanLayout.bytes (200 : Word) ⟨0, [.inside 1 a.toNat, .inside 1 l.toNat]⟩).PartOf (twoAnswers asked loud) := there
    exact ⟨Option.some.inj (there 208 _ (boxes a l).1), Option.some.inj (there 209 _ (boxes a l).2)⟩

/-- **Math:** 200 ↦ made(⟨true, false⟩) in these boxes

**English:** and the right bytes are such a cell, so all of this isn't about nothing. -/
theorem answers_stand : Stands leanLayout (twoAnswers 1 0) 200 (made (⟨⟨true⟩, false⟩ : Both)) := by
  refine .cell (by nofun) (by decide) (show 200 % 2 = 0 by decide) (by decide) (fun _ => 0) (fun j m h => ?_) (fun j _ _ h => ?_) ?_
  · match j, h with | 0, h => cases h | 1, h => cases h
  · match j, h with | 0, h => cases h | 1, h => cases h
  · -- There's nothing outside of its 16 boxes, and inside, Lean can go through them.
    intro x v hv
    have hv : leanLayout.bytes (200 : Word) ⟨0, [.inside 1 1, .inside 1 0]⟩ x = some v := hv
    have h : (x - 200).toNat < 16 := Nat.lt_of_lt_of_le (Layout.bytes_inside leanLayout 200 ⟨0, [.inside 1 1, .inside 1 0]⟩ x (by rw [Piece.Has, hv]; nofun)) (by decide +kernel)
    have e : 200 + BitVec.ofNat 64 (x - 200).toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have all : ∀ k < 16, let c := leanLayout.bytes (200 : Word) ⟨0, [.inside 1 1, .inside 1 0]⟩; c (200 + BitVec.ofNat 64 k) = none ∨ twoAnswers 1 0 (200 + BitVec.ofNat 64 k) = c (200 + BitVec.ofNat 64 k) := by decide +kernel
    rcases all _ h with g | g <;> rw [e] at g
    · exact absurd (g.symm.trans hv) nofun
    · exact g.trans hv

/-- Wrong code for a copy: it writes 2 for yes, as some C does, or the two change places. Neither of them is that value any more, so no proof about the copy could go through. -/
theorem two_is_no_answer (b : Both) : ¬ Stands leanLayout (twoAnswers 2 0) 200 (made b) := fun h => by
  have h := (answers_say h).1
  revert h; cases b.asked.on <;> decide
theorem not_the_other_way : ¬ Stands leanLayout (twoAnswers 0 1) 200 (made (⟨⟨true⟩, false⟩ : Both)) := fun h => absurd (answers_say h).1 (by decide)

end Tests.Settings
