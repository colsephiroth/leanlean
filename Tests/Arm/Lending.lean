import Tests.Arm.Cheats

/-! Lending: functions that look at memory they don't own, all the way to Arm code, and everything we tried to get around it.

The loan is Lean's own `@&`. In what the machine code promises, it shows up as `Lent`. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## Functions that only look -/

compile_def first for arm

/-- Twelve bytes: `ldrb w9, [x1]`, `add x0, x9, xzr` and `ret`. -/
example : first.arm.code = [0x29, 0x00, 0x40, 0x39,  0x20, 0x01, 0x1f, 0x8b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b on loan always comes back, with b₀. Nothing in memory changes.

**English:** the machine code of `first` does what `first` does. It gets the block only to look at, so it can't change it. -/
theorem first_compiled (b : Buf) (h : 0 < b.size) : Returns bare first.arm.code (Lent.mk b) (first b h) := first.arm.compiled b h

/-- The same, without any of our own words for memory.

**Math:** the run ends in a state t with mem(t) = mem(s) and x0(t) = mem(s)(x1(s)).

**English:** when it comes back, `x0` has the byte that was at the block's address, and all of memory is what it was. -/
theorem first_only_looks (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S) (call : Call bare first.arm.code place back (Lent.mk b) s) :
    ∃ t, (bare.until back).Reaches s t ∧ t.1.pc = back ∧ t.1.x 0 = (s.2 (s.1.x 1)).setWidth 64 ∧ t.2 = s.2 := by
  obtain ⟨t, run, back, has, rest, -⟩ := (first_compiled b h).answers place back s call
  refine ⟨t, run, back, (Option.some.inj (has.words 0 (by decide : 0 < 1))).trans ?_, funext fun a => rest a (fun h => h rfl) no_stack⟩
  have x1 : s.1.x 1 = b.address := Option.some.inj (call.argument.words 1 (by decide : 1 < 2))
  have : s.2 (s.1.x 1) = (first b h).toBitVec := by
    refine Lent.in_.1 call.argument.lent _ _ ?_
    show Passed.memory b _ = _
    have : (b.address - b.address).toNat = 0 := by simp
    simp only [Buf.memory_at, x1, this]
    exact (dite_eq_left h).trans (congrArg (some ∘ UInt8.toBitVec) (first_eq b h).symm)
  rw [this]; rfl

compile_def sumOfThree for arm
compile_def lengthOf for arm
compile_def lendsThenWrites for arm
compile_def swapTwo for arm
compile_def countUp for arm
compile_def Flag.isRaised for arm
example (b : Buf) (h : 2 < b.size) : Returns bare sumOfThree.arm.code (Lent.mk b) (sumOfThree b h) := sumOfThree.arm.compiled b h
example (b : Buf) (h : 1 < b.size) : Returns bare swapTwo.arm.code b (swapTwo b h) := swapTwo.arm.compiled b h
example (b : Buf) (h : 0 < b.size) : Returns bare countUp.arm.code b (countUp b h) := countUp.arm.compiled b h
example (f : Flag) : Returns bare Flag.isRaised.arm.code (Lent.mk f) f.isRaised := Flag.isRaised.arm.compiled f

/-! ## Its own code

A program may look at its own code, but it can never write there. -/

/-- One way to call it: the code is at 0 and the caller at 100. The block is at `x1`, two bytes long. The other registers hold 100. -/
def lookOut (code : List Byte) (block : Word) : chip.S :=
  (⟨fun r => if r = 0 then 2 else if r = 1 then block else 100, 2048, noFlags, 0, fun _ => false⟩, testMem code)

/-- That's a proper call, for any place where the two bytes are. -/
theorem is_a_look (code : List Byte) (short : code.length ≤ 100) (block : Word) (x y : UInt8)
    (hx : (lookOut code block).2 block = x.toBitVec) (hy : (lookOut code block).2 (block + 1) = y.toBitVec) :
    ∃ (b : Buf), b.size = 2 ∧ b.address = block ∧ (∀ h : 0 < b.size, b[0] = x) ∧ Call bare code 0 100 (Lent.mk b) (lookOut code block) := by
  obtain ⟨b, size, address, one, -, in_, -⟩ := small_block block x y
  refine ⟨b, size, address, fun h => (Buf.getElem_eq b 0 h).trans (one h),
    ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, Lent.in_.2 (in_ _ hx hy)⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h, outside_code short,
      fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩⟩
  match i, hi with
  | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
  | 1, _ => exact congrArg some address.symm

/-- **English:** lend `first` its own code. It comes back with 0x29, which is the first byte of its first instruction. -/
theorem first_reads_its_own_code : ∃ (b : Buf) (h : 0 < b.size), b.address = 0 ∧ Call bare first.arm.code 0 100 (Lent.mk b) (lookOut first.arm.code 0) ∧
    first b h = 0x29 := by
  obtain ⟨b, size, address, is, call⟩ := is_a_look first.arm.code (by decide) 0 0x29 0 rfl rfl
  exact ⟨b, by omega, address, call, is _⟩

/-! ## Any number of readers -/

/-- **Math:** let every i ∈ ι start with a proper call of the same code, with b on loan. If they reach a state together where core i is back,
then x0 of core i is b₀.

**English:** let any number of cores run `first` on the same block, all at once, in any order. They can even share one copy of the code. Every
one that comes back has the right byte. -/
theorem any_number_of_readers {ι : Type} (b : Buf) (h : 0 < b.size) (place back : ι → Word) (cores : ι → Core) (m : Mem 64)
    (calls : ∀ i, Call bare first.arm.code (place i) (back i) (Lent.mk b) (cores i, m)) {now : (ι → Core) × Mem 64}
    (run : Together (fun i => bare.until (back i)) (cores, m) now) (i : ι) (home : (now.1 i).pc = back i) :
    (now.1 i).x 0 = (first b h).toBitVec.setWidth 64 := by
  have safe := fun i => (first_compiled b h).safe _ _ _ (calls i)
  obtain ⟨m', alone, -⟩ := side_by_side (h := fun i => bare.until (back i)) (start := (cores, m)) (now := now)
    (fun i => (safe i).choose_spec) (fun _ _ _ _ mine => mine.elim (absurd rfl) (no_stack · |>.elim)) run i
  obtain ⟨t, run', back', has, -⟩ := (first_compiled b h).answers _ _ _ (calls i)
  -- It's in the only place where this core can stop.
  have stop : (bare.until (back i)).step (now.1 i, m') = none := ite_eq_left (c := bare.BackAt (back i) (now.1 i, m')) home
  have stop' : (bare.until (back i)).step t = none := ite_eq_left (c := bare.BackAt (back i) t) back'
  have same : t = (now.1 i, m') := by
    have r := one_end run' stop' alone
    refine (r.induct (motive := fun u => u = (now.1 i, m')) rfl ?_)
    rintro v w es - st rfl; exact absurd (stop.symm.trans st) (by simp)
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this; exact this

/-! ### And why there may be no writer until they're done

One core runs `first` on the block at 200, which starts with 1. The other one owns the same block, and runs `good` on it. That breaks the rule,
and if `good` goes first, `first` comes back with 7. Its own proof said 1. -/

/-- The reader's code is at 0, the writer's at 40, and both go back to 100. -/
def readerAndWriter : (Bool → Core) × Mem 64 :=
  (fun writer => ⟨fun r => if r = 0 then 2 else if r = 1 then 200 else 100, 2048, noFlags, if writer then 40 else 0, fun _ => false⟩,
    fun a => if a = 200 then 1 else if a.toNat < 40 then first.arm.code[a.toNat]?.getD 0 else good.arm.code[a.toNat - 40]?.getD 0)

/-- Let one of them run for at most `n` steps. -/
def letRun (who : Bool) : Nat → (Bool → Core) × Mem 64 → (Bool → Core) × Mem 64
  | 0, s => s
  | n + 1, (c, m) => match (bare.until 100).step (c who, m) with
    | some ((d, m'), _) => letRun who n (fun j => if j = who then d else c j, m')
    | none => (c, m)

theorem letRun_together {start : (Bool → Core) × Mem 64} (who : Bool) (n : Nat) (s : (Bool → Core) × Mem 64)
    (h : Together (fun _ => bare.until 100) start s) : Together (fun _ => bare.until 100) start (letRun who n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, m⟩ := s
    rw [letRun]; split
    · rename_i d m' es st
      exact ih _ (.next h who (st.trans (congrArg (fun q => some ((q, m'), es)) (ite_eq_left rfl).symm)) fun j ne => ite_eq_right ne)
    · exact h

theorem a_writer_disturbs_a_reader : ∃ now, Together (fun _ => bare.until 100) readerAndWriter now ∧
    (now.1 false).pc = 100 ∧ readerAndWriter.2 200 = 1 ∧ (now.1 false).x 0 = 7 :=
  ⟨letRun false 9 (letRun true 9 readerAndWriter), letRun_together _ _ _ (letRun_together _ _ _ .here), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## Machine code that cheats

Each of these comes back with the right byte in `x0`, and memory is just as it was. So comparing before and after doesn't catch them. -/

/-- What `first.arm.code` has: it keeps the promise for every block. -/
def LooksOnly (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns bare code (Lent.mk b) (first b h)
theorem first_keeps_it : LooksOnly first.arm.code := first_compiled

/-- The answer looks right, and memory at the block is what it was. -/
def SeemsFine (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.x 0 = 1 ∧ t.2 200 = 1 ∧ t.2 201 = 2 ∧ t.2 202 = 0
instance (t : chip.S) : Decidable (SeemsFine t) := by unfold SeemsFine; infer_instance
example : SeemsFine (runs 9 (lookOut first.arm.code 200)) := by decide +kernel

/-- If the code writes anywhere after `n` steps, it breaks the promise, because nothing here is its own. -/
theorem caught_writing {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word)
    (goes : ((bare.until 100).step (runs n (lookOut code 200))).isSome) (writes : chip.writes (runs n (lookOut code 200)) a) : ¬ LooksOnly code := by
  intro keeps
  obtain ⟨b, size, -, -, call⟩ := is_a_look code short 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => h rfl) no_stack) id

/-- Does the next instruction store something at `a`? -/
theorem writes_at {s : chip.S} {a : Word} (i : Instr) (is : here s.1 s.2 = some i) (at_ : s.1.stores i a) : chip.writes s a := ⟨i, is, at_⟩

/-- It reads the byte and puts it back. -/
def putsBack : List Byte := assemble [.ldrb 9 1 0, .strb 9 1 0, .add 0 9 31, .ret 30]
example : SeemsFine (runs 9 (lookOut putsBack 200)) := by decide +kernel
theorem puts_the_byte_back : ¬ LooksOnly putsBack :=
  caught_writing 1 (by decide) 200 (by decide +kernel) (writes_at (.strb 9 1 0) (by decide +kernel) (by decide +kernel : (_ : Word) = _))

/-- It writes a 7, and cleans up after itself. Somebody else who's looking could see the 7. -/
def changesForAMoment : List Byte := assemble [.ldrb 9 1 0, .mov 10 7, .strb 10 1 0, .strb 9 1 0, .add 0 9 31, .ret 30]
example : SeemsFine (runs 9 (lookOut changesForAMoment 200)) := by decide +kernel
theorem changes_it_for_a_moment : ¬ LooksOnly changesForAMoment :=
  caught_writing 2 (by decide) 200 (by decide +kernel) (writes_at (.strb 10 1 0) (by decide +kernel) (by decide +kernel : (_ : Word) = _))

/-- It writes over its own first instruction, which has run already, with the very same byte. -/
def rewritesItsStart : List Byte := assemble [.ldrb 0 1 0, .mov 10 0, .mov 9 0x20, .strb 9 10 0, .ret 30]
example : SeemsFine (runs 9 (lookOut rewritesItsStart 200)) := by decide +kernel
example : ∀ i < 20, (runs 9 (lookOut rewritesItsStart 200)).2 (BitVec.ofNat 64 i) = rewritesItsStart[i]?.getD 0 := by decide +kernel
theorem changes_its_own_code : ¬ LooksOnly rewritesItsStart :=
  caught_writing 3 (by decide) 0 (by decide +kernel) (writes_at (.strb 9 10 0) (by decide +kernel) (by decide +kernel : (_ : Word) = _))

/-- It looks at a byte after the block, which belongs to somebody else, and forgets it again. -/
def looksPastTheEnd : List Byte := assemble [.ldrb 31 1 2, .ldrb 0 1 0, .ret 30]
example : SeemsFine (runs 9 (lookOut looksPastTheEnd 200)) := by decide +kernel
theorem looks_past_the_end : ¬ LooksOnly looksPastTheEnd := by
  intro keeps
  obtain ⟨b, size, address, -, call⟩ := is_a_look looksPastTheEnd (by decide) 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  rcases (safe.blind _ .here).1 202 (by decide +kernel) ⟨.ldrb 31 1 2, by decide +kernel, .inr (by decide +kernel : (202 : Word) = 200 + 2)⟩ with h | h | h | h
  · exact (safe.begins _ h).elim (fun h => h rfl) no_stack
  · exact absurd (show row _ _ _ from h) (by unfold row; decide)
  · have h : (Passed.memory b).Has 202 := Lent.lends.1 h
    rw [Piece.Has, Buf.memory_at, address] at h
    exact h (dite_eq_right (by rw [size]; decide))
  · exact h

end Tests.Arm
