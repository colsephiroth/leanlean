import LeanLean.Compiler.Arm.Straight
import LeanLean.Compiler.Real

/-! # Layer 5: what's proved for our description of Arm holds on every real chip

`Real.lean` has the proof, and says why. -/

namespace LeanLean.Arm
open Compile

/-- `bare` does what our description says, and nothing else. -/
def exact : Exact onBare where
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
theorem on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n : Nat} (r : Returns bare code x y n) :
    Returns (bareOn real) code x y n := by
  refine returns_on exact (onReal real) rfl ⟨rfl, rfl⟩ rfl (fun c c' e i => ?_) (fun _ h => h)
    (show ∀ q ∈ ([19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Reg), q ∈ theirs by decide) r
  have e : c = c'.1 := e
  subst e
  simp only [List.getElem?_map, Option.map_map]; rfl

/-- The same for a function that starts anywhere in its code. -/
theorem from_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : Entry} {x : α} {y : β} {n : Nat} (r : ComesFrom bare code x y n) :
    ComesFrom (bareOn real) code x y n := by
  refine comes_on exact (onReal real) rfl ⟨rfl, rfl⟩ rfl (fun c c' e i => ?_) (fun _ h => h)
    (show ∀ q ∈ ([19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] : List Reg), q ∈ theirs by decide) r
  have e : c = c'.1 := e
  subst e
  simp only [List.getElem?_map, Option.map_map]; rfl

/-- The same for a function that may ask for new memory. -/
theorem runs_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] [CanFail.Tells β] {code : List Byte} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : Runs bare code x m h n) : Runs (bareOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, on_real real returns, rest⟩

theorem runs_from_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] [CanFail.Tells β] {code : Entry} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : RunsFrom bare code x m h n) : RunsFrom (bareOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, from_on_real real returns, rest⟩

end LeanLean.Arm
