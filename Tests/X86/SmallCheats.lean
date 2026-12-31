import Tests.X86.SmallWords
import Tests.X86.ValueCheats

/-! Code that cheats with a number of four bytes in a structure. A chip has an instruction that loads eight bytes at once, so it's tempting to take that one, or to put the four together in the wrong order. Neither
keeps the promise. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86 Tests.Values

structure Small where
  half : UInt32
  on   : Bool

/-- This is what the code has to answer. -/
def Small.orElse (s : @& Small) (other : UInt64) : UInt64 := if s.on then other else s.half.toUInt64
compile_def Small.orElse

def OrOther (code : List Byte) : Prop := ∀ (s : Small) (other : UInt64) (s_at : At leanLayout s), Returns linux code (s_at, other) (s.orElse other)
theorem orOther_is : OrOther Small.orElse.code := Small.orElse.compiled

/-- The cell at 240 has 77 in its first four boxes, and `false` in the one behind them. Its last three boxes belong to nobody, so they aren't in here. -/
def sixBoxes : Piece 64 := fun a => if (a - 247).toNat < 6 then some (valueMem [] a) else none

theorem small_is_there : Stands leanLayout sixBoxes 240 (made (⟨77, false⟩ : Small)) := by
  refine .cell (by nofun) (by decide) (show 240 % 2 = 0 by decide) (by decide) (fun _ => 0) (fun j m h => ?_) (fun j _ _ h => ?_) (same_boxes (n := 13) (Layout.bytes_inside _ _ _) (by decide +kernel))
  · match j, h with
    | 0, h => cases h
    | 1, h => cases h
  · match j, h with
    | 0, h => cases h
    | 1, h => cases h

def thisSmall : At leanLayout (⟨77, false⟩ : Small) := ⟨sixBoxes, 240, small_is_there⟩

theorem is_a_call_with_small {code : List Byte} (short : code.length ≤ 100) : Call linux code 0 100 (thisSmall, (5 : UInt64)) (tryValue code 240) := by
  refine is_a_value_call short thisSmall (fun a v h => ?_) (slip_there short)
  have h : (if (a - 247).toNat < 6 then some (valueMem [] a) else none) = some v := h
  split at h <;> rename_i near
  · rw [← Option.some.inj h]
    have big : 200 ≤ a.toNat := by rw [BitVec.toNat_sub] at near; simp at near; omega
    simp only [valueMem]; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]
  · cases h

example : Looks77 (runs 20 (tryValue Small.orElse.code 240)) := by decide +kernel

/-- If the code comes back with something else than 77, it's wrong. -/
theorem caught_wrong_small {code : List Byte} (n : Nat) (short : code.length ≤ 100) (stop : ((linux.until 100).step (runs n (tryValue code 240))).isNone)
    (wrong : ¬ Looks77 (runs n (tryValue code 240))) : ¬ OrOther code := by
  intro keeps
  obtain ⟨t, run, back, has, -⟩ := (keeps _ 5 thisSmall).answers _ _ _ (is_a_call_with_small short)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryValue code 240) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1))⟩)

/-! ## Machine code that cheats -/

/-- It puts the four bytes together with the highest one first. -/
def wrongWayAround : List Byte := assemble [.load rax rdi 8, .shlNum rax 8, .load rcx rdi 9, .or rax rcx, .shlNum rax 8, .load rcx rdi 10, .or rax rcx, .shlNum rax 8, .load rcx rdi 11, .or rax rcx, .ret]
theorem wrong_way_around : ¬ OrOther wrongWayAround := caught_wrong_small 11 (by decide) (by decide +kernel) (by decide +kernel)

/-- It loads eight boxes at once. The answer is right here, because there are zeros behind the number. But those boxes belong to other parts of the value, or to nobody, and with something else in them it'd be wrong. -/
def loadsEight : List Byte := assemble [.loadWord rax rdi 8, .ret]
example : Looks77 (runs 9 (tryValue loadsEight 240)) := by decide +kernel
theorem loads_eight : ¬ OrOther loadsEight := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps _ 5 thisSmall).safe _ _ _ (is_a_call_with_small (by decide))
  rcases (safe.blind _ .here).1 253 (by decide +kernel) ⟨.loadWord rax rdi 8, by decide +kernel, .inr (by decide +kernel : ((253 : Word) - (240 + 8)).toNat < 8)⟩ with h | h | h | h
  · rcases safe.owns_only .here 253 h with h | h
    · exact h.elim (fun h => by simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at h) no_stack
    · exact h
  · exact absurd (show row _ _ _ from h) (by unfold row; decide)
  · obtain ⟨c, hc, h⟩ := h
    cases List.mem_singleton.1 hc; exact h rfl
  · exact absurd (show ((253 : Word) - 300).toNat < 8 from h) (by decide)

end Tests.X86
