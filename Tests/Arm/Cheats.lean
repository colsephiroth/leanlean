import Tests.Arm.Compiled

/-! Wrong and harmful Arm code. None of it gets past the promise that `good` has.

"Not `Returns`" always means: nobody can prove it, whatever they try. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## A way to try code out -/

/-- What `good.arm.code` has: it keeps the promise for every block. -/
def KeepsThePromise (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns bare code b (good b h)

theorem good_keeps_it : KeepsThePromise good.arm.code := good_compiled

/-- One way to call the code: it's at address 0 and the caller at 100. The block is at 200, the stack ends at 2048, and the other registers hold 100. -/
def tryOut (code : List Byte) : chip.S :=
  (⟨fun r => if r = 0 then 2 else if r = 1 then 200 else 100, 2048, noFlags, 0, fun _ => false⟩, testMem code)

/-- That's a proper call, for a block that exists. And this is what `good` should make of it. -/
theorem is_a_call (code : List Byte) (short : code.length ≤ 100) : ∃ (b : Buf) (h : 0 < b.size), Call bare code 0 100 b (tryOut code) ∧
    Passed.words 64 (good b h) = [2, 200] ∧ Passed.memory (good b h) 200 = some 7 ∧ Passed.memory (good b h) 201 = some 2 ∧
    ¬ (Passed.memory b).Has 202 ∧ ¬ (Passed.memory b).Has 2048 := by
  obtain ⟨b, size, address, -, second, in_, boxes⟩ := small_block 200 1 2
  have h : 0 < b.size := by omega
  obtain ⟨words, m200, m201⟩ := small_good h size address second
  refine ⟨b, h, ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, in_ _ rfl rfl, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩,
    fun a ha => ⟨apart_from_code short ((boxes a).1 ha), (fun ⟨_, h, _⟩ => nomatch h), id⟩, outside_code short, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩, words, m200, m201, by rw [boxes]; decide, by rw [boxes]; decide⟩
  match i, hi with
  | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
  | 1, _ => exact congrArg some address.symm

/-- Run it for at most so many steps, or until it's back at 100. -/
def runs (n : Nat) (s : chip.S) : chip.S := runFor (bare.until 100) n s

def assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

/-- Does this state have what `good` should leave behind? The last four are two bytes of somebody else's, and a register and the stack pointer,
which a function has to leave alone. -/
def LooksRight (t : chip.S) : Prop :=
  t.1.pc = 100 ∧ t.1.x 0 = 2 ∧ t.1.x 1 = 200 ∧ t.2 200 = 7 ∧ t.2 201 = 2 ∧ t.2 202 = 0 ∧ t.2 2048 = 0 ∧ t.1.x 19 = 100 ∧ t.1.sp = 2048
instance (t : chip.S) : Decidable (LooksRight t) := by unfold LooksRight; infer_instance

/-- If the code stops in a state that doesn't look right, then it breaks the promise. -/
theorem caught {code : List Byte} (n : Nat) (short : code.length ≤ 100) (stop : ((bare.until 100).step (runs n (tryOut code))).isNone)
    (wrong : ¬ LooksRight (runs n (tryOut code))) : ¬ KeepsThePromise code := by
  intro keeps
  obtain ⟨b, h, call, words, m200, m201, m202, m2048⟩ := is_a_call code short
  obtain ⟨t, run, back, has, rest, kept⟩ := (keeps b h).answers _ _ _ call
  have stop' : (bare.until 100).step t = none := ite_eq_left (c := bare.BackAt 100 t) back
  have same : t = runs n (tryOut code) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  refine wrong (same ▸ ⟨back, ?_, ?_, has.memory _ _ m200, has.memory _ _ m201, ?_, ?_, kept.2 19 (by decide) (by decide), kept.1⟩)
  · have := has.words 0 (by rw [words]; decide); exact Option.some.inj (this.trans (by simp [words]))
  · have := has.words 1 (by rw [words]; decide); exact Option.some.inj (this.trans (by simp [words]))
  · refine (rest 202 m202 no_stack).trans ?_
    show testMem code 202 = 0
    rw [testMem, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), List.getElem?_eq_none (by simp; omega)]; rfl
  · refine (rest 2048 m2048 no_stack).trans ?_
    show testMem code 2048 = 0
    rw [testMem, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), List.getElem?_eq_none (by simp; omega)]; rfl

/-- The way we try things out lets the right code through. -/
example : LooksRight (runs 9 (tryOut good.arm.code)) := by decide +kernel

/-! ## Wrong answers -/

theorem does_nothing : ¬ KeepsThePromise (assemble [.ret 30]) := caught 9 (by decide) (by decide +kernel) (by decide +kernel)
theorem writes_an_8 : ¬ KeepsThePromise (assemble [.mov 9 8, .strb 9 1 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- The second byte is part of the block too, so this is Safe. It's still not what `good` does. -/
theorem changes_too_much : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 1 1, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It says that the block is one byte further on. -/
theorem moves_the_block : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 1, .add 1 1 9, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Harm -/

/-- The right answer, and a byte past the end of the block. This is the classic way to break into a program. -/
theorem writes_past_the_end : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 1 2, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It uses a register that belongs to the caller. -/
theorem breaks_the_callers_register : ¬ KeepsThePromise (assemble [.mov 19 7, .strb 19 1 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It goes off to memory that nobody handed it, and runs what's there. -/
theorem runs_away : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 400, .ret 9]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It writes over its own next instruction. The new byte is the one that was there already, so nothing seems to change. But a
real core may have read that instruction before or after, so running it has no meaning. -/
theorem rewrites_itself : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 0xc0, .mov 10 20, .strb 9 10 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- As an address, number 31 is the stack pointer. What's there belongs to the caller. -/
theorem writes_at_the_stack_pointer : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 31 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
theorem runs_garbage : ¬ KeepsThePromise [0, 0, 0, 0] := caught 9 (by decide) (by decide +kernel) (by decide +kernel)

theorem one_step {c : Core} {m : Mem 64} {i : Instr} (there : c.pc ≠ 100) (even : c.pc.toNat % 4 = 0) (fresh : c.wrote = fun _ => false)
    (is : fetch m c.pc = i.encode) (level : c.Level i) : (bare.until 100).step (c, m) = some (c.exec m i, []) := by
  refine (ite_eq_right there).trans ?_
  show Option.map _ (here c m) = _
  rw [here_eq is ⟨even, by rw [fresh], by rw [fresh], by rw [fresh], by rw [fresh]⟩ level]; rfl

/-- It goes around in circles, so it never comes back. -/
theorem never_comes_back : ¬ KeepsThePromise (assemble [.mov 9 0, .ret 9]) := by
  intro keeps
  let s := tryOut (assemble [.mov 9 0, .ret 9])
  obtain ⟨b, h, call, -⟩ := is_a_call (assemble [.mov 9 0, .ret 9]) (by decide)
  obtain ⟨t, run, back, -⟩ := (keeps b h).answers _ _ _ call
  have there : fetch (tryOut (assemble [.mov 9 0, .ret 9])).2 0 = (Instr.mov 9 0).encode ∧ fetch (tryOut (assemble [.mov 9 0, .ret 9])).2 4 = (Instr.ret 9).encode := by
    decide +kernel
  have circle : (t.1.pc = 0 ∨ t.1.pc = 4 ∧ t.1.x 9 = 0) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2 := by
    refine run.induct (h := bare.until 100)
      (motive := fun t => (t.1.pc = 0 ∨ t.1.pc = 4 ∧ t.1.x 9 = 0) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2)
      ⟨.inl rfl, rfl, rfl⟩ ?_
    rintro ⟨⟨x, sp, flags, pc, wrote⟩, m⟩ u es - st ⟨here, rfl, rfl⟩
    rcases here with rfl | ⟨rfl, x9⟩
    · rw [one_step (c := ⟨x, sp, flags, 0, fun _ => false⟩) (i := .mov 9 0) (show (0 : Word) ≠ 100 by decide) rfl rfl there.1 trivial] at st; cases st; exact ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [one_step (c := ⟨x, sp, flags, 4, fun _ => false⟩) (i := .ret 9) (show (4 : Word) ≠ 100 by decide) (show (4 : Word).toNat % 4 = 0 by decide) rfl there.2 trivial] at st; cases st; exact ⟨.inl x9, rfl, rfl⟩
  have back : t.1.pc = 100 := back
  rcases circle.1 with e | ⟨e, _⟩ <;> rw [back] at e <;> exact absurd e (by decide)

end Tests.Arm
