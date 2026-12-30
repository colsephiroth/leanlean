import LeanLean.Compiler.X86.Straight
import LeanLean.Compiler.Real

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

**English:** a function that's proved for our description keeps its promise on a chip that can do more, next to code that does more. It needs no trust in anything new. So it can be called from the
same program as a C function.

**Goal:** a real chip has many more instructions than the ones that we describe. Without this theorem, the claims about Lean's code would only hold on a chip that can do nothing else.

**If:**
- `r`: the code comes back from `x` with `y` on our chip.

**Proof:** the claim that some code is right on the chip from our description. And another chip, which does the same as ours for each of our instructions. What it does with all the others, nobody
knows.
- `Compile.Exact`: proved code only uses instructions that we know.
  Why: the claim says that the run is safe, so there's always a next step. On our chip, only an instruction from the description has one.
- `Compile.fine_on`: each step is a step on the other chip too. It does the same there, and it's allowed there.
  Why: for these instructions the two agree. That's what makes it one of the chips that this is about. Each step touches the same boxes as on our chip, so it only touches what it may.
- `Compile.path_on`: follow the whole run.
  Why: if the two are the same before a step, they're the same after it. So they are at the end.
- `end`: so the code comes back with the same answer.
  Why: the end of the run is the same on both chips, and that's where the answer is.

So the code keeps its promise next to code that nobody proved, like a C function. What that C function does is not proved. When your function calls it, the claim gets a condition that says what it
should do, and that's what you trust. Real chips do what our description says is something else that we test and don't prove. -/
theorem on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n : Nat} (r : Returns linux code x y n) :
    Returns (linuxOn real) code x y n := returns_on exact (onReal real) rfl ⟨rfl, rfl⟩ rfl
    (fun _ _ e i => match i with | 0 | 1 => congrArg (fun c : Core => some (c.r _)) e | _ + 2 => rfl) (fun _ _ => trivial) (fun _ h => h) r

/-- The same for a function that starts anywhere in its code. -/
theorem from_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] {code : Entry} {x : α} {y : β} {n : Nat} (r : ComesFrom linux code x y n) :
    ComesFrom (linuxOn real) code x y n := comes_on exact (onReal real) rfl ⟨rfl, rfl⟩ rfl
    (fun _ _ e i => match i with | 0 | 1 => congrArg (fun c : Core => some (c.r _)) e | _ + 2 => rfl) (fun _ _ => trivial) (fun _ h => h) r

/-- The same for a function that may ask for new memory. -/
theorem runs_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] [CanFail.Tells β] {code : List Byte} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : Runs linux code x m h n) : Runs (linuxOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, on_real real returns, rest⟩

theorem runs_from_on_real (real : RealChip) {α β : Type} [Passed α] [Passed β] [CanFail β] [CanFail.Tells β] {code : Entry} {x : α} {m : New β} {h : Heap} {n : Nat}
    (r : RunsFrom linux code x m h n) : RunsFrom (linuxOn real) code x m h n :=
  let ⟨y, h', goes, returns, rest⟩ := r.ends
  ⟨y, h', goes, from_on_real real returns, rest⟩

end LeanLean.X86
