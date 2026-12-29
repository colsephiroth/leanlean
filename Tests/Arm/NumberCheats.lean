import Tests.Arm.Numbers
import Tests.Arm.StackCheats

/-! Wrong Arm code for functions that multiply, divide, and work with bits. None of it gets past the promise, and most of it is right nearly always.

As before, "not `Returns`" means that nobody can prove it, whatever they try. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## A way to try code out -/

/-- Is it back at the caller, with this answer, and with the stack pointer and `x19` as they should be? -/
def Answers (v : Word) (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.x 0 = v ∧ t.1.sp = 2048 ∧ t.1.x 19 = 100
instance (v : Word) (t : chip.S) : Decidable (Answers v t) := by unfold Answers; infer_instance

/-- If the code stops somewhere, and that isn't the right answer, then it breaks the promise. It also stops if it comes to an instruction that has no meaning. -/
theorem caught_on {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {s : chip.S} {v : Word} (keeps : Returns bare code x y) (n : Nat) (call : Call bare code 0 100 x s)
    (sp : s.1.sp = 2048) (theirs : s.1.x 19 = 100) (long : 0 < (Passed.words 64 y).length) (gives : (Passed.words 64 y)[0] = v)
    (stop : ((bare.until 100).step (runs n s)).isNone) (wrong : ¬ Answers v (runs n s)) : False := by
  obtain ⟨t, run, back, has, -, kept⟩ := keeps.answers _ _ _ call
  have stop' : (bare.until 100).step t = none := ite_eq_left (c := bare.BackAt 100 t) back
  have same : t = runs n s := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, (Option.some.inj (has.words 0 long)).trans gives, kept.1.trans sp, (kept.2 19 (by decide) (by decide)).trans theirs⟩)

/-- For a function on two machine numbers. -/
def Does (f : UInt64 → UInt64 → UInt64) (code : List Byte) : Prop := ∀ x y, Returns bare code (x, y) (f x y)
theorem caught_on_two {f : UInt64 → UInt64 → UInt64} {code : List Byte} (x y : UInt64) (n : Nat) (short : code.length ≤ 100)
    (stop : ((bare.until 100).step (runs n (tryTwo code x y))).isNone) (wrong : ¬ Answers (f x y).toBitVec (runs n (tryTwo code x y))) :
    ¬ Does f code := fun keeps => caught_on (keeps x y) n (is_a_call_with_two code short x y) rfl rfl Nat.one_pos rfl stop wrong

/-- This way to try things out lets the right code through. -/
example : Answers 35 (runs 9 (tryTwo area.arm.code 7 5)) ∧ Answers 3 (runs 9 (tryTwo divide.arm.code 17 5)) := by decide +kernel

/-! ## Division -/

/-- It thinks that dividing by zero needs care, and says that nothing is left over then. In Lean, 17 % 0 is 17. -/
def leavesNothing : List Byte := assemble [.mov 9 0, .cmp 1 9, .bne 3, .mov 0 0, .ret 30, .udiv 9 0 1, .msub 0 9 1 0, .ret 30]
example : Answers 2 (runs 9 (tryTwo leavesNothing 17 5)) := by decide +kernel
theorem leaves_nothing : ¬ Does (· % ·) leavesNothing := caught_on_two 17 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It puts the first answer where the first number still has to be. So it takes 15 away from 3, and not from 17. -/
theorem loses_the_first_number : ¬ Does (· % ·) (assemble [.udiv 0 0 1, .msub 0 0 1 0, .ret 30]) := caught_on_two 17 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- Half of each number, and then the sum. That's one too few if both of them are odd. -/
def halvesFirst : List Byte := assemble [.mov 9 2, .udiv 0 0 9, .udiv 1 1 9, .add 0 0 1, .ret 30]
example : Answers 5 (runs 9 (tryTwo halvesFirst 4 6)) ∧ Answers 5 (runs 9 (tryTwo halvesFirst 5 6)) := by decide +kernel
theorem halves_first : ¬ Does (fun a b => (a + b) / 2) halvesFirst := caught_on_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Numbers inside of an instruction -/

/-- There's room for 12 bits, and 4096 has 13. What's left of it is 0. -/
theorem adds_nothing : ¬ Does (fun x _ => x + 4096) (assemble [.addNum 0 0 (BitVec.ofNat 12 4096), .ret 30]) := caught_on_two 5 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- In most instructions number 31 is always zero, but in this one it's the stack pointer. -/
theorem adds_to_the_stack_pointer : ¬ Does (fun _ _ => 5) (assemble [.addNum 0 31 5, .ret 30]) := caught_on_two 1 2 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- Bits 0 to 3 are the lowest four, so that's the rest after dividing by 16, and not by 8. It's right for 0 to 7, for 16 to 23 and so on. -/
def takesOneTooMany : List Byte := assemble [.ubfm 0 0 0 3, .ret 30]
example : Answers 5 (runs 9 (tryTwo takesOneTooMany 21 0)) := by decide +kernel
theorem takes_one_too_many : ¬ Does (fun x _ => x % 8) takesOneTooMany := caught_on_two 13 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Bits -/

/-- It adds the bits instead of putting them together. That's the same as long as no bit is in both numbers. -/
def addsTheBits : List Byte := assemble [.add 0 0 1, .ret 30]
example : Answers 5 (runs 9 (tryTwo addsTheBits 1 4)) := by decide +kernel
theorem adds_the_bits : ¬ Does (· ||| ·) addsTheBits := caught_on_two 1 3 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- Turning all the bits around is one less than the number with a minus in front. -/
theorem forgets_the_one : ¬ Does (fun x _ => -x) (assemble [.mvn 0 0, .ret 30]) := caught_on_two 5 0 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- For a `UInt64`, this is just what Lean says: 64 places are the same as none. For a `Nat` it's wrong, because there nothing is left after 64 places. -/
def movesAroundInCircles : List Byte := assemble [.lsr 0 0 1, .ret 30]
example : Answers (1 >>> (64 : UInt64) : UInt64).toBitVec (runs 9 (tryTwo movesAroundInCircles 1 64)) := by decide +kernel
theorem moves_around_in_circles : ¬ ∀ (a n : Nat), a < 2 ^ 64 → n < 2 ^ 64 → Returns bare movesAroundInCircles (a, n) (a >>> n) := by
  intro keeps
  refine caught_on (v := 0) (s := tryTwo movesAroundInCircles 1 64) (keeps 1 64 (by decide) (by decide)) 9 ?_ rfl rfl Nat.one_pos rfl (by decide +kernel) (by decide +kernel)
  refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h,
    outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  match i, hi with | 0, _ | 1, _ => rfl

/-- For two bytes, 16 · 16 is 0. This code says 256, which isn't a byte at all. -/
def forgetsToWrap : List Byte := assemble [.mul 0 0 1, .ret 30]
theorem forgets_to_wrap : ¬ ∀ a b : UInt8, Returns bare forgetsToWrap (a, b) (a * b) := by
  intro keeps
  refine caught_on (v := 0) (s := tryTwo forgetsToWrap 16 16) (keeps 16 16) 9 ?_ rfl rfl Nat.one_pos rfl (by decide +kernel) (by decide +kernel)
  refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, nofun, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h,
    outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  match i, hi with | 0, _ | 1, _ => rfl

end Tests.Arm
