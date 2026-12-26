import Leanlean.X86.Straight
import Leanlean.New

/-! # Layer 5: what's proved for our description holds on every real chip

A real chip does more than our description says, and a program that calls C needs that. Here is why it doesn't matter to a function that's proved: such a
function never uses anything else. -/

namespace Leanlean.X86
open Compile

variable {code mine lent : Word → Prop}

private theorem known {s : chip.S} (goes : (chip.step s).isSome) : ∃ i, here s.1 s.2 = some i := by
  obtain ⟨t, st⟩ := Option.isSome_iff_exists.1 goes
  obtain ⟨i, is, -⟩ := Option.map_eq_some_iff.1 st
  exact ⟨i, is⟩

theorem fine_on_real (real : RealChip) (r : real.Rest) {c : Core} {m : Mem 64} (f : Fine linux code mine lent (c, m)) :
    Fine (linuxOn real) code mine lent ((c, r), m) := by
  -- Whatever is in the memory that it can't see, it's an instruction that we know.
  have again (m' : Mem 64) (same : ∀ a, may mine lent a → m a = m' a) : ∃ i, here c m' = some i := by
    rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, -, st, -⟩
    · have := f.goes; rw [no] at this; cases this
    · exact known (s := (c, m')) (by rw [st]; rfl)
  refine ⟨f.here, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, is⟩ := known f.goes
    rw [real.step_known is]; rfl
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a ha
    obtain ⟨i, is⟩ := again m' same
    cases (real.step_known is).symm.trans st
    have := f.alone (c, m') ⟨rfl, same⟩ _ _ (onLinux.step (c := c) is) a ha
    refine ⟨fun w => this.1 ⟨i, is, ?_⟩, this.2⟩
    exact (onReal real).writes (c := (c, r)) is w
  · intro a _ h
    obtain ⟨i, is⟩ := known f.goes
    exact f.blind.1 a f.goes ⟨i, is, (onReal real).reads (c := (c, r)) is h⟩
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    obtain ⟨i, is⟩ := known f.goes
    obtain ⟨j, js⟩ := again m' same
    rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, st, st', look⟩
    · have := f.goes; rw [no] at this; cases this
    · cases (onLinux.step (c := c) is).symm.trans st
      cases (onLinux.step (c := c) js).symm.trans st'
      exact .inr ⟨_, _, _, real.step_known is, real.step_known js, congrArg (·, r) look.1, look.2⟩

theorem path_on_real (real : RealChip) (r : real.Rest) {s t : linux.chip.S} (p : Path linux code mine lent s t) :
    Path (linuxOn real) code mine lent ((s.1, r), s.2) ((t.1, r), t.2) := by
  induction p with
  | here => exact .here
  | step f st _ ih =>
    obtain ⟨i, is⟩ := known f.goes
    cases (onLinux.step is).symm.trans st
    exact .step (fine_on_real real r f) (real.step_known is) ih

/-- **Math:** if the code comes back from x with y on our chip, then it does on every real chip.

**English:** a function that's proved for our description keeps its promise on a chip that can do more, next to code that does more. It needs no
trust in anything new. So it can be called from the same program as a C function. -/
theorem on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n : Nat} (r : Returns linux code x y n) :
    Returns (linuxOn real) code x y n := by
  have go {place back : Word} {s : real.chip.S} (call : Call (linuxOn real) code place back x s n) :
      ∃ t, Path (linuxOn real) (row place code.length) (fun a => (Passed.memory x).Has a ∨ (linuxOn real).stack s.1 n a)
          (fun a => row place code.length a ∨ Passed.Lends x a ∨ (linuxOn real).slip s.1 a) s t ∧ (linuxOn real).BackAt back t ∧
        Holds (linuxOn real).answer y t ∧
        (∀ a, ¬ (Passed.memory x).Has a → ¬ (linuxOn real).stack s.1 n a → t.2 a = s.2 a) ∧ (linuxOn real).kept s.1 t.1 := by
    have call' : Call linux code place back x (s.1.1, s.2) n := by
      refine ⟨call.loaded, call.begins, ⟨fun i hi => ?_, call.argument.memory, call.argument.lent⟩, call.called.1, call.apart, call.outside, call.room⟩
      have h := call.argument.words i hi
      match i, hi, h with
      | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h | 5, _, h => exact h
      | i + 6, _, h => simp at h
    obtain ⟨t, path, home, holds, rest, kept⟩ := path_of_returns r call'
    refine ⟨((t.1, s.1.2), t.2), path_on_real real s.1.2 path, home, ⟨fun i hi => ?_, holds.memory, holds.lent⟩, rest, kept, call.called.2.2⟩
    have h := holds.words i hi
    match i, hi, h with
    | 0, _, h => exact h
    | 1, _, h => exact h
    | i + 2, _, h => simp at h
  refine ⟨fun place back s call => ?_, fun place back s call => ?_, r.yours, r.over, r.fits, fun place back s call => ?_, r.small, r.whole⟩ <;>
    obtain ⟨t, path, home, holds, rest, kept⟩ := go call
  · exact ⟨t, (path.whole home call.outside).1, home, holds, rest, kept⟩
  · exact (path.whole home call.outside).2.1
  · exact (path.whole home call.outside).2.2

/-- The same for a function that may ask for new memory. -/
theorem runs_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] {code : List Byte} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : Runs linux code x m h n) : Runs (linuxOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, on_real real returns, rest⟩

end Leanlean.X86
