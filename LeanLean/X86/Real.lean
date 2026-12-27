import LeanLean.X86.Straight
import LeanLean.Real

/-! # Layer 5: what's proved for our description of x86-64 holds on every real chip

`Real.lean` has the proof, and says why. -/

namespace LeanLean.X86
open Compile

/-- `linux` does what our description says, and nothing else. -/
def exact : Exact onLinux where
  make k := k
  get_make _ := rfl
  known {c m} go := by
    obtain ⟨t, st⟩ := Option.isSome_iff_exists.1 go
    obtain ⟨i, is, -⟩ := Option.map_eq_some_iff.1 st
    exact ⟨i, is⟩
  reads is h := ⟨_, is, h⟩
  writes is h := ⟨_, is, h⟩
  ready _ := trivial
  args := rfl

/-- **Math:** if the code comes back from x with y on our chip, then it does on every real chip.

**English:** a function that's proved for our description keeps its promise on a chip that can do more, next to code that does more. It needs no
trust in anything new. So it can be called from the same program as a C function. -/
theorem on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n : Nat} (r : Returns linux code x y n) :
    Returns (linuxOn real) code x y n := returns_on exact (onReal real) rfl ⟨rfl, rfl⟩ rfl
    (fun _ _ e i => match i with | 0 | 1 => congrArg (fun c : Core => some (c.r _)) e | _ + 2 => rfl) (fun _ _ => trivial) (fun _ h => h) r

/-- The same for a function that may ask for new memory. -/
theorem runs_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] [CanFail.Tells β] {code : List Byte} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : Runs linux code x m h n) : Runs (linuxOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, on_real real returns, rest⟩

end LeanLean.X86
