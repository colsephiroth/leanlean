import Tests.Arm.Choices

/-! Wrong and harmful Arm code with the new instructions: calls, the stack, choices, loops and eight bytes at once. None of it gets past the promise. `Cheats.lean` has the older ones.

As before, "not `Returns`" means that nobody can prove it, whatever they try. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## The stack

Each of these says that it doubles a number with at most `n` boxes of stack. -/

def Doubles (n : Nat) (code : List Byte) : Prop := ∀ x, Returns bare code x (double x) n
theorem double_doubles : Doubles 0 double.arm.code := double_compiled

/-- What `double` should leave behind for a 5: also the caller's registers, and the stack pointer. -/
def IsTen (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.x 0 = 10 ∧ t.1.x 19 = 100 ∧ t.1.x 30 = 100 ∧ t.1.sp = 2048
instance (t : chip.S) : Decidable (IsTen t) := by unfold IsTen; infer_instance
def tryFive (code : List Byte) : chip.S := callWith code 5 0

/-- If the code stops in a state that doesn't look right, then it breaks the promise. -/
theorem caught_with_5 {code : List Byte} (stack n : Nat) (short : code.length ≤ 100) (small : stack ≤ 1000)
    (stop : ((bare.until 100).step (runs n (tryFive code))).isNone) (wrong : ¬ IsTen (runs n (tryFive code))) : ¬ Doubles stack code := by
  intro keeps
  obtain ⟨t, run, back, has, -, kept⟩ := (keeps 5).answers _ _ _ (is_a_call_with 5 code short stack small)
  have stop' : (bare.until 100).step t = none := ite_eq_left (c := bare.BackAt 100 t) back
  have same : t = runs n (tryFive code) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1)), kept.2 19 (by decide) (by decide), kept.2 30 (by decide) (by decide), kept.1⟩)

/-- If the code writes to a box that isn't one of its `stack` boxes, it breaks the promise. -/
theorem caught_on_the_stack {code : List Byte} (stack n : Nat) (short : code.length ≤ 100) (small : stack ≤ 1000) (a : Word)
    (off : ¬ (a - (2048 - BitVec.ofNat 64 stack)).toNat < stack) (goes : ((bare.until 100).step (runs n (tryFive code))).isSome)
    (writes : chip.writes (runs n (tryFive code)) a) : ¬ Doubles stack code := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps 5).safe _ _ _ (is_a_call_with 5 code short stack small)
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => h rfl) (mt (onBare.free (x := (5 : UInt64)) (show 1 ≤ 8 by decide)).1 off)) id

instance (c : Core) (i : Instr) (a : Word) : Decidable (c.stores i a) := by
  cases i <;> simp only [Core.stores, row] <;> infer_instance
/-- Does this instruction store something at `a`? Lean can work that out. -/
def storesAt (c : Core) (i : Instr) (a : Word) : Bool := c.stores i a
theorem stores_of {c : Core} {i : Instr} {a : Word} (h : storesAt c i a = true) : c.stores i a := of_decide_eq_true h

/-- A right one, which calls the last two lines of itself. It puts its own way back on the stack first, and gets it back after that. -/
def callsItsEnd : List Byte := assemble [.down 16, .str 30 31 0, .bl 4, .ldr 30 31 0, .up 16, .ret 30, .add 0 0 0, .ret 30]
example : IsTen (runs 20 (tryFive callsItsEnd)) := by decide +kernel

/-- It needs 16 boxes, and it says that it needs none. Somebody else could have something there. -/
theorem says_nothing_about_the_stack : ¬ Doubles 0 callsItsEnd :=
  caught_on_the_stack 0 1 (by decide) (by decide) 2032 (by decide) (by decide +kernel) (writes_at (.str 30 31 0) (by decide +kernel) (stores_of (by decide +kernel)))
/-- 8 is too little as well, because it uses the lower half. -/
theorem says_too_little : ¬ Doubles 8 callsItsEnd :=
  caught_on_the_stack 8 1 (by decide) (by decide) 2032 (by decide) (by decide +kernel) (writes_at (.str 30 31 0) (by decide +kernel) (stores_of (by decide +kernel)))

/-- It never gives the 16 boxes back. The caller would look for its own things in the wrong place. -/
theorem loses_the_stack : ¬ Doubles 16 (assemble [.down 16, .add 0 0 0, .ret 30]) := caught_with_5 16 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It writes above the stack pointer. What's there belongs to the caller. -/
theorem writes_over_the_callers_stack : ¬ Doubles 16 (assemble [.str 0 31 0, .add 0 0 0, .ret 30]) :=
  caught_on_the_stack 16 0 (by decide) (by decide) 2048 (by decide) (by decide +kernel) (writes_at (.str 0 31 0) (by decide +kernel) (stores_of (by decide +kernel)))

/-- `sp` isn't at a multiple of 16 when it stores something there. A real core stops. -/
theorem stands_at_an_angle : ¬ Doubles 16 (assemble [.down 8, .str 30 31 0, .add 0 0 0, .ldr 30 31 0, .up 8, .ret 30]) :=
  caught_with_5 16 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The answer is right and it comes back, but `x30` isn't what it was. Our rules say that a function leaves it alone. -/
theorem forgets_x30 : ¬ Doubles 0 (assemble [.add 9 30 31, .add 0 0 0, .mov 30 0, .ret 9]) := caught_with_5 0 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Code that never comes back -/

/-- If something is true at the start, and stays true with every step, and says that the core isn't at 100, then it never gets there. -/
theorem never_gets_home {s : chip.S} (Always : chip.S → Prop) (start : Always s) (away : ∀ t, Always t → t.1.pc ≠ 100)
    (stays : ∀ t i, Always t → here t.1 t.2 = some i → Always (t.1.exec t.2 i)) {t : chip.S} (run : (bare.until 100).Reaches s t) : ¬ bare.BackAt 100 t := by
  refine fun back => away t (run.induct (h := bare.until 100) (motive := Always) start ?_) back
  intro u v es _ st h
  have st := (ite_eq_right (c := bare.BackAt 100 u) (away u h)).symm.trans st
  obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
  cases e; exact stays u i h is

/-- What `here` finds, if `pc` and the bytes there are known. -/
theorem only_this {c : Core} {m : Mem 64} {i : Instr} (is : here c m = some i) (p : Word) (at_ : c.pc = p) (j : Instr) (known : fetch m p = j.encode) : i = j :=
  Instr.encode_inj ((here_facts is).1.symm.trans (at_ ▸ known))

/-- **The mistake that a chip with a register for this invites.** It calls the last two lines of itself, and doesn't put its own way back away first. The call puts another address in
`x30`, so the `ret` in the third place goes to itself, forever. -/
def forgetsTheWayBack : List Byte := assemble [.bl 3, .ret 30, .ret 30, .add 0 0 0, .ret 30]
theorem forgets_the_way_back : ¬ Doubles 0 forgetsTheWayBack := by
  intro keeps
  let s := tryFive forgetsTheWayBack
  obtain ⟨t, run, back, -⟩ := (keeps 5).answers _ _ _ (is_a_call_with 5 forgetsTheWayBack (by decide) 0 (by decide))
  refine never_gets_home (s := s) (fun t => t.2 = s.2 ∧ (t.1.pc = 0 ∨ t.1.x 30 = 4 ∧ (t.1.pc = 12 ∨ t.1.pc = 16 ∨ t.1.pc = 4)))
    ⟨rfl, .inl rfl⟩ (fun t h => ?_) ?_ run back
  · rcases h.2 with h | ⟨-, h | h | h⟩ <;> rw [h] <;> decide
  have known : fetch s.2 0 = (Instr.bl 3).encode ∧ fetch s.2 12 = (Instr.add 0 0 0).encode ∧ fetch s.2 16 = (Instr.ret 30).encode ∧ fetch s.2 4 = (Instr.ret 30).encode := by
    decide +kernel
  rintro ⟨⟨x, sp, flags, pc, wrote⟩, m⟩ i ⟨rfl, at_⟩ is
  rcases at_ with h | ⟨w, h | h | h⟩ <;> cases h
  · cases only_this (m := s.2) is 0 rfl _ known.1; exact ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩
  · cases only_this (m := s.2) is 12 rfl _ known.2.1; exact ⟨rfl, .inr ⟨w, .inr (.inl rfl)⟩⟩
  · cases only_this (m := s.2) is 16 rfl _ known.2.2.1; exact ⟨rfl, .inr ⟨w, .inr (.inr w)⟩⟩
  · cases only_this (m := s.2) is 4 rfl _ known.2.2.2; exact ⟨rfl, .inr ⟨w, .inr (.inr w)⟩⟩

/-! ## Choices -/

/-- What `larger.arm.code` has: it finds the larger one of any two numbers. -/
def FindsTheLarger (code : List Byte) : Prop := ∀ x y, Returns bare code (x, y) (larger x y)
theorem larger_finds_it : FindsTheLarger larger.arm.code := larger_compiled

def tryTwo (code : List Byte) (x y : UInt64) : chip.S := callWith code x.toBitVec y.toBitVec

theorem is_a_call_with_two (code : List Byte) (short : code.length ≤ 100) (x y : UInt64) : Call bare code 0 100 (x, y) (tryTwo code x y) := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h, outside_code short,
    fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  match i, hi with | 0, _ | 1, _ => rfl

/-- What should be there in the end. -/
def IsLarger (x y : UInt64) (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.x 0 = (larger x y).toBitVec ∧ t.1.sp = 2048
instance (x y : UInt64) (t : chip.S) : Decidable (IsLarger x y t) := by unfold IsLarger; infer_instance

/-- If the code stops in a state that doesn't look right, for any two numbers, then it breaks the promise. -/
theorem caught_with_two {code : List Byte} (x y : UInt64) (n : Nat) (short : code.length ≤ 100)
    (stop : ((bare.until 100).step (runs n (tryTwo code x y))).isNone) (wrong : ¬ IsLarger x y (runs n (tryTwo code x y))) : ¬ FindsTheLarger code := by
  intro keeps
  obtain ⟨t, run, back, has, -, kept⟩ := (keeps x y).answers _ _ _ (is_a_call_with_two code short x y)
  have stop' : (bare.until 100).step t = none := ite_eq_left (c := bare.BackAt 100 t) back
  have same : t = runs n (tryTwo code x y) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1)), kept.1⟩)

example : IsLarger 3 5 (runs 9 (tryTwo larger.arm.code 3 5)) ∧ IsLarger 5 3 (runs 9 (tryTwo larger.arm.code 5 3)) := by decide +kernel

/-- The two sides are the wrong way around. That's right if both numbers are the same. -/
def takesTheOtherSide : List Byte := assemble [.cmp 0 1, .bhs 2, .ret 30, .add 0 1 31, .ret 30]
example : IsLarger 4 4 (runs 9 (tryTwo takesTheOtherSide 4 4)) := by decide +kernel
theorem takes_the_other_side : ¬ FindsTheLarger takesTheOtherSide := caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It asks if they're different, and not which one is larger. -/
theorem asks_something_else : ¬ FindsTheLarger (assemble [.cmp 0 1, .bne 3, .add 0 1 31, .ret 30, .ret 30]) :=
  caught_with_two 3 5 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- It never compares. The jump goes by whatever the caller compared last, and nobody promised what that was. -/
theorem goes_by_an_old_answer : ¬ FindsTheLarger (assemble [.bhs 3, .add 0 1 31, .ret 30, .ret 30]) :=
  caught_with_two 5 3 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Loops -/

/-- What `fill.arm.code` has. -/
def Fills (code : List Byte) : Prop := ∀ (b : Buf) (i : Nat) (v : UInt8), i < 2 ^ 64 → b.size < 2 ^ 64 → Returns bare code (b, i, v) (fill b i v)
theorem fill_fills : Fills fill.arm.code := fill_compiled

/-- **The classic mistake.** The loop asks if `i` is at most the length, and not if it's below it. So it writes one byte too many, past the end of the block. -/
def fillsTooMuch : List Byte := assemble [.cmp 0 2, .bhs 2, .ret 30, .add 9 1 2, .strb 3 9 0, .mov 9 1, .add 2 2 9, .b (-7)]

theorem fills_too_much : ¬ Fills fillsTooMuch := by
  intro keeps
  obtain ⟨b, size, address, -, -, in_, boxes⟩ := small_block 200 1 2
  let s : chip.S := (⟨fun r => if r = 0 then 2 else if r = 1 then 200 else if r = 2 then 0 else if r = 3 then 7 else 100, 2048, noFlags, 0, fun _ => false⟩, testMem fillsTooMuch)
  have only : Passed.memory (b, (0 : Nat), (7 : UInt8)) = Passed.memory b := only_first b ((0 : Nat), (7 : UInt8)) rfl (only_first _ _ rfl rfl)
  have call : Call bare fillsTooMuch 0 100 (b, 0, (7 : UInt8)) s := by
    refine ⟨testMem_loaded (by decide), rfl, ⟨fun i hi => ?_, ?_, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun a ha => ?_, outside_code (by decide),
      fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    · match i, hi with
      | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
      | 1, _ => exact congrArg some address.symm
      | 2, _ | 3, _ => rfl
    · rw [only]; exact in_ _ rfl rfl
    · rw [only] at ha; exact ⟨apart_from_code (by decide) ((boxes a).1 ha), (fun ⟨_, h, _⟩ => nomatch h), id⟩
  obtain ⟨own, safe⟩ := (keeps b 0 7 (by decide) (by omega)).safe _ _ _ call
  -- After 17 steps it's about to write at 202, and that's the first byte after the block.
  have goes : ((bare.until 100).step (runs 17 s)).isSome := by decide +kernel
  have writes : chip.writes (runs 17 s) 202 := writes_at (.strb 3 9 0) (by decide +kernel) (stores_of (by decide +kernel))
  rcases safe.never_writes (runFor_reaches 17 _) goes 202 writes with (h | h) | h
  · rw [only] at h; exact absurd ((boxes 202).1 h) (by decide)
  · exact no_stack h
  · exact h

end Tests.Arm
