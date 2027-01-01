import Tests.X86.Trees
import Tests.X86.ValueCheats

/-! Code that cheats with a tree map. A tree with nothing in it is only a word, 3, and there's no cell behind it. So code that looks for a key has to ask that first, each time it goes down. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86 Std

/-- What `hasWord.code` has: it's right for every tree map, whatever order its cells are in. -/
def HasWord (code : List Byte) : Prop := ∀ (m : TreeMap UInt64 Bool) (k : UInt64) (m_at : At leanLayout m), Returns linux code (m_at, k) (Trees.hasWord m k) 32
theorem hasWord_is : HasWord Trees.hasWord.code := Trees.hasWord.compiled

/-- Nothing in it, so there's nothing to look at. The constructor for that is the second one, and 2 · 1 + 1 = 3. -/
def nothingYet : At leanLayout (∅ : TreeMap UInt64 Bool) := ⟨.empty, 3, .bare 1 (by decide) rfl⟩

/-- For this call, the stack that the code may use is the 32 boxes below 300. -/
theorem on_the_stack (code : List Byte) (a : Word) (h : linux.Free (nothingYet, (5 : UInt64)) (tryValue code 3).1 32 a) : 0 < depth 300 a ∧ depth 300 a ≤ 32 := by
  have h := (onLinux.free (x := (nothingYet, (5 : UInt64))) (show 2 ≤ 6 by decide)).1 h
  have := (row_depth (sp := 300) (a := a) (Nat.le_refl 32) (by decide)).1 h; omega

/-- That's a proper call, if there's room for the code. -/
theorem is_a_call_with_nothing (code : List Byte) (short : code.length ≤ 100) : Call linux code 0 100 (nothingYet, (5 : UInt64)) (tryValue code 3) 32 := by
  have small := is_a_value_call short nothingYet (fun _ _ h => by cases h) (slip_there short)
  refine ⟨small.1, small.2, small.3, small.4, small.5, small.6, fun a h => ?_, fun _ _ => trivial, small.9⟩
  have h := on_the_stack code a h
  refine ⟨fun h' => ?_, fun ⟨l, hl, h'⟩ => ?_, fun h' => ?_, fun h' => h' (by simp [Passed.memory, Piece.join, Piece.empty])⟩
  · have h' : (a - 0).toNat < code.length := h'
    unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
  · cases List.mem_singleton.1 hl; exact h' rfl
  · have h' : (a - 300).toNat < 8 := h'
    unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-- The right answer is no. -/
def SaysNo (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = 0
instance (t : chip.S) : Decidable (SaysNo t) := by unfold SaysNo; infer_instance
example : SaysNo (runs 20 (tryValue Trees.hasWord.code 3)) := by decide +kernel

/-! ## Machine code that cheats -/

/-- It never looks, and says yes. -/
def alwaysYes : List Byte := assemble [.num rax 1, .ret]
theorem always_yes : ¬ HasWord alwaysYes := by
  intro keeps
  obtain ⟨t, run, back, has, -⟩ := (keeps _ 5 nothingYet).answers _ _ _ (is_a_call_with_nothing alwaysYes (by decide))
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs 2 (tryValue alwaysYes 3) := by
    have r := one_end (runFor_reaches 2 _) (Option.isNone_iff_eq_none.1 (by decide +kernel)) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact absurd (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1))⟩ : SaysNo (runs 2 (tryValue alwaysYes 3))) (by decide +kernel)

/-- It looks for the key right away, where the cell would have it, and doesn't ask if there's a cell. -/
def looksAnyway : List Byte := assemble [.loadWord rax rdi 16, .ret]
theorem looks_anyway : ¬ HasWord looksAnyway := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps _ 5 nothingYet).safe _ _ _ (is_a_call_with_nothing looksAnyway (by decide))
  rcases (safe.blind _ .here).1 19 (by decide +kernel) ⟨.loadWord rax rdi 16, by decide +kernel, .inr (by decide +kernel : ((19 : Word) - (3 + 16)).toNat < 8)⟩ with h | h | h | h
  · rcases safe.owns_only .here 19 h with h | h
    · refine h.elim (fun h => by simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at h) fun h => ?_
      exact absurd (on_the_stack looksAnyway 19 h) (by decide)
    · exact h
  · exact absurd (show row _ _ _ from h) (by unfold row; decide)
  · obtain ⟨c, hc, h⟩ := h
    cases List.mem_singleton.1 hc; exact h rfl
  · exact absurd (show ((19 : Word) - 300).toNat < 8 from h) (by decide)

end Tests.X86
