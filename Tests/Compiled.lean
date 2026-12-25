import Tests.Functions

/-! `double`, all the way from Lean to the bytes that an Arm core runs. -/

namespace Tests
open Leanlean Compile

compile_def double

/-- Eight bytes: `add x0, x0, x0` and `ret`. -/
example : double.code = [0x00, 0x00, 0x00, 0x8b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every x, calling the code with x always comes back, with double(x)

**English:** the machine code of `double` does what `double` does, and it's Safe. `BackAt` is what counts as done here: the core is
back at whoever called it. -/
theorem double_compiled (x : UInt64) : Returns double.code x (double x) := double.compiled x

/-- What's proved about the Lean function holds for the machine code too. -/
theorem double_code_doubles (x : UInt64) : Returns double.code x (2 * x) := double_eq x ▸ double_compiled x

/-! ## The claim isn't empty -/

/-- There is a way to call it: the code at address 0, and the caller at 100. -/
theorem can_be_called (x : UInt64) : ∃ s, Call double.code 0 100 x s := by
  refine ⟨(⟨fun r => if r = 0 then x.toBitVec else 100, 0⟩, fun a => double.code[a.toNat]?.getD 0),
    ?_, rfl, rfl, rfl, rfl, by unfold row; decide⟩
  intro i h
  have : i < 8 := h
  have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
  show double.code[_]?.getD 0 = _
  rw [e, List.getElem?_eq_getElem h]; rfl

/-- Where the code is and where it's called from, when we try a claim out. -/
def tryAt (code : List Byte) (x : UInt64) : arm.S :=
  (⟨fun r => if r = 0 then x.toBitVec else 100, 0⟩, fun a => code[a.toNat]?.getD 0)

/-- Running into garbage isn't "done". Four zero bytes aren't an instruction, so nobody can prove anything about them. -/
theorem garbage_never_passes (x y : UInt64) : ¬ Returns [0, 0, 0, 0] x y := by
  intro h
  have call : Call [0, 0, 0, 0] 0 100 x (tryAt [0, 0, 0, 0] x) := by
    refine ⟨fun i h => ?_, rfl, rfl, rfl, rfl, by unfold row; decide⟩
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨own, safe⟩ := h.safe 0 100 _ call
  rcases safe.goesOn _ .here with h | h
  · exact absurd (show (0 : Word) = 100 from h) (by decide)
  · have garbage : Instr.decode (fetch (tryAt [0, 0, 0, 0] x).2 0) = none := by
      show Instr.decode (fetch (fun a => ([0, 0, 0, 0] : List Byte)[a.toNat]?.getD 0) 0) = none
      decide
    have stuck : (armUntil 100).step (tryAt [0, 0, 0, 0] x) = none := by
      show (Instr.decode (fetch (tryAt [0, 0, 0, 0] x).2 0)).map _ = none
      rw [garbage]; rfl
    rw [stuck] at h; cases h

/-- Code that comes back with the wrong answer doesn't pass either: this one is only a `ret`. -/
theorem only_ret_never_passes : ¬ Returns [0xc0, 0x03, 0x5f, 0xd6] 1 (double 1) := by
  intro h
  let first := tryAt [0xc0, 0x03, 0x5f, 0xd6] 1
  have call : Call [0xc0, 0x03, 0x5f, 0xd6] 0 100 1 first := by
    refine ⟨fun i h => ?_, rfl, rfl, rfl, rfl, by unfold row; decide⟩
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨t, run, _, answer, _⟩ := h.answers 0 100 _ call
  have same : t.1.x = first.1.x := by
    have : t = first ∨ t = ({ first.1 with pc := 100 }, first.2) := by
      refine run.induct (h := armUntil 100)
        (motive := fun t => t = first ∨ t = ({ first.1 with pc := 100 }, first.2)) (.inl rfl) ?_
      rintro s t es - step (rfl | rfl)
      · have : (armUntil 100).step first = some (({ first.1 with pc := 100 }, first.2), []) := rfl
        rw [this] at step; cases step; exact .inr rfl
      · have : (armUntil 100).step ({ first.1 with pc := 100 }, first.2) = none := rfl
        rw [this] at step; cases step
    rcases this with rfl | rfl <;> rfl
  rw [same] at answer
  exact absurd answer (by decide)

/-! ## Other functions -/

/-- It uses `double`, and a name for something on the way. -/
def quadruple (x : UInt64) : UInt64 :=
  let y := double x
  y + y
compile_def quadruple
example (x : UInt64) : Returns quadruple.code x (quadruple x) := quadruple.compiled x

def triple (x : UInt64) : UInt64 := 3 * x
/--
error: I can't turn this into Arm code yet:
  3 * x
So far I only know the function's own argument and +.
-/
#guard_msgs in
compile_def triple

end Tests
