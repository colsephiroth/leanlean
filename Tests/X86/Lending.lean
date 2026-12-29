import Tests.X86.Cheats

/-! Lending: functions that look at memory they don't own, all the way to x86-64 code, and everything we tried to get around it.

The loan is Lean's own `@&`. In what the machine code promises, it shows up as `Lent`. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## Functions that only look -/

compile_def first

/-- Nine bytes: `movzx eax, byte [rsi]` and `ret`. -/
example : first.code = [0x40, 0x0f, 0xb6, 0x86, 0x00, 0x00, 0x00, 0x00,  0xc3] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b on loan always comes back, with b₀. Nothing in memory changes.

**English:** the machine code of `first` does what `first` does. It gets the block only to look at, so it can't change it. -/
theorem first_compiled (b : Buf) (h : 0 < b.size) : Returns linux first.code (Lent.mk b) (first b h) := first.compiled b h

/-- The same, without any of our own words for memory.

**Math:** the run ends in a state t with mem(t) = mem(s) and rax(t) = mem(s)(rsi(s)).

**English:** when it comes back, `rax` has the byte that was at the block's address, and all of memory is what it was. -/
theorem first_only_looks (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S) (call : Call linux first.code place back (Lent.mk b) s) :
    ∃ t, (linux.until back).Reaches s t ∧ t.1.pc = back ∧ t.1.r rax = (s.2 (s.1.r rsi)).setWidth 64 ∧ t.2 = s.2 := by
  obtain ⟨t, run, back, has, rest, -⟩ := (first_compiled b h).answers place back s call
  refine ⟨t, run, back, (Option.some.inj (has.words 0 (by decide : 0 < 1))).trans ?_, funext fun a => rest a (fun h => h rfl) no_stack⟩
  have at_ : s.1.r rsi = b.address := Option.some.inj (call.argument.words 1 (by decide : 1 < 2))
  have : s.2 (s.1.r rsi) = (first b h).toBitVec := by
    refine Lent.in_.1 call.argument.lent _ _ ?_
    show Passed.memory b _ = _
    have : (b.address - b.address).toNat = 0 := by simp
    simp only [Buf.memory_at, at_, this]
    exact (dite_eq_left h).trans (congrArg (some ∘ UInt8.toBitVec) (first_eq b h).symm)
  rw [this]; rfl

compile_def sumOfThree
compile_def lengthOf
compile_def lendsThenWrites
compile_def swapTwo
compile_def countUp
compile_def Flag.isRaised
theorem sumOfThree_compiled (b : Buf) (h : 2 < b.size) : Returns linux sumOfThree.code (Lent.mk b) (sumOfThree b h) := sumOfThree.compiled b h
theorem lengthOf_compiled (b : Buf) : Returns linux lengthOf.code (Lent.mk b) (lengthOf b) := lengthOf.compiled b
theorem lendsThenWrites_compiled (b : Buf) (h : 2 < b.size) : Returns linux lendsThenWrites.code b (lendsThenWrites b h) :=
  lendsThenWrites.compiled b h
theorem swapTwo_compiled (b : Buf) (h : 1 < b.size) : Returns linux swapTwo.code b (swapTwo b h) := swapTwo.compiled b h
theorem countUp_compiled (b : Buf) (h : 0 < b.size) : Returns linux countUp.code b (countUp b h) := countUp.compiled b h
example (f : Flag) : Returns linux Flag.isRaised.code (Lent.mk f) f.isRaised := Flag.isRaised.compiled f

/-! ## Looking at its own code, and at the way back

A program may look at its own code, but it can never write there. -/

/-- That's a proper call, for any place where the two bytes are. It could even be the code, or the slip with the return address. -/
theorem is_a_look (code : List Byte) (short : code.length ≤ 100) (block : Word) (x y : UInt8)
    (hx : testMem code block = x.toBitVec) (hy : testMem code (block + 1) = y.toBitVec) :
    ∃ (b : Buf), b.size = 2 ∧ b.address = block ∧ (∀ h : 0 < b.size, b[0] = x) ∧ Call linux code 0 100 (Lent.mk b) (callWith code 2 block) := by
  obtain ⟨b, size, address, one, -, in_, -⟩ := small_block block x y
  refine ⟨b, size, address, fun h => (Buf.getElem_eq b 0 h).trans (one h),
    ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, Lent.in_.2 (in_ _ hx hy)⟩, slip_is_right short 2 block, fun _ h => absurd rfl h, outside_code short,
      fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩⟩
  match i, hi with
  | 0, _ => show some (2 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
  | 1, _ => exact congrArg some address.symm

/-- **English:** lend `first` its own code. It comes back with 0x40, which is the first byte of its first instruction. -/
theorem first_reads_its_own_code : ∃ (b : Buf) (h : 0 < b.size), b.address = 0 ∧
    Call linux first.code 0 100 (Lent.mk b) (callWith first.code 2 0) ∧ first b h = 0x40 := by
  obtain ⟨b, size, address, is, call⟩ := is_a_look first.code (by decide) 0 0x40 0x0f rfl rfl
  exact ⟨b, by omega, address, call, is _⟩

/-! ## Any number of readers -/

/-- **Math:** let every i ∈ ι start with a proper call of the same code, with b on loan. If they reach a state together where core i is back,
then rax of core i is b₀.

**English:** let any number of cores run `first` on the same block, all at once, in any order. They can even share one copy of the code. Every
one that comes back has the right byte. -/
theorem any_number_of_readers {ι : Type} (b : Buf) (h : 0 < b.size) (place back : ι → Word) (cores : ι → Core) (m : Mem 64)
    (calls : ∀ i, Call linux first.code (place i) (back i) (Lent.mk b) (cores i, m)) {now : (ι → Core) × Mem 64}
    (run : Together (fun i => linux.until (back i)) (cores, m) now) (i : ι) (home : (now.1 i).pc = back i) :
    (now.1 i).r rax = (first b h).toBitVec.setWidth 64 := by
  have safe := fun i => (first_compiled b h).safe _ _ _ (calls i)
  obtain ⟨m', alone, -⟩ := side_by_side (h := fun i => linux.until (back i)) (start := (cores, m)) (now := now)
    (fun i => (safe i).choose_spec) (fun _ _ _ _ mine => mine.elim (absurd rfl) (no_stack · |>.elim)) run i
  obtain ⟨t, run', back', has, -⟩ := (first_compiled b h).answers _ _ _ (calls i)
  -- It's in the only place where this core can stop.
  have stop : (linux.until (back i)).step (now.1 i, m') = none := ite_eq_left (c := linux.BackAt (back i) (now.1 i, m')) home
  have stop' : (linux.until (back i)).step t = none := ite_eq_left (c := linux.BackAt (back i) t) back'
  have same : t = (now.1 i, m') := by
    have r := one_end run' stop' alone
    refine (r.induct (motive := fun u => u = (now.1 i, m')) rfl ?_)
    rintro v w es - st rfl; exact absurd (stop.symm.trans st) (by simp)
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this; exact this

/-! ## Machine code that cheats

Each of these comes back with the right byte in `rax`, and memory is just as it was. So comparing before and after doesn't catch them. -/

/-- What `first.code` has: it keeps the promise for every block. -/
def LooksOnly (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns linux code (Lent.mk b) (first b h)
theorem first_keeps_it : LooksOnly first.code := first_compiled

/-- The answer looks right, and memory at the block is what it was. -/
def SeemsFine (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = 1 ∧ t.1.r rsp = 308 ∧ t.2 200 = 1 ∧ t.2 201 = 2 ∧ t.2 202 = 0
instance (t : chip.S) : Decidable (SeemsFine t) := by unfold SeemsFine; infer_instance
example : SeemsFine (runs 9 (tryOut first.code)) := by decide +kernel

/-- If the code writes anywhere after `n` steps, it breaks the promise, because nothing here is its own. -/
theorem caught_changing {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word)
    (goes : ((linux.until 100).step (runs n (tryOut code))).isSome) (writes : chip.writes (runs n (tryOut code)) a) : ¬ LooksOnly code := by
  intro keeps
  obtain ⟨b, size, -, -, call⟩ := is_a_look code short 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => h rfl) no_stack) id

/-- It reads the byte and puts it back. -/
def putsBack : List Byte := assemble [.load rax rsi 0, .store rsi 0 rax, .ret]
example : SeemsFine (runs 9 (tryOut putsBack)) := by decide +kernel
theorem puts_the_byte_back : ¬ LooksOnly putsBack :=
  caught_changing 1 (by decide) 200 (by decide +kernel) (writes_at (.store rsi 0 rax) (by decide +kernel) (by decide +kernel))

/-- It writes a 7, and cleans up after itself. Somebody else who's looking could see the 7. -/
def changesForAMoment : List Byte := assemble [.load rax rsi 0, .num rcx 7, .store rsi 0 rcx, .store rsi 0 rax, .ret]
example : SeemsFine (runs 9 (tryOut changesForAMoment)) := by decide +kernel
theorem changes_it_for_a_moment : ¬ LooksOnly changesForAMoment :=
  caught_changing 2 (by decide) 200 (by decide +kernel) (writes_at (.store rsi 0 rcx) (by decide +kernel) (by decide +kernel))

/-- If the next instruction after `n` steps looks at a box that's neither code, nor the block, nor the slip, it breaks the promise. -/
theorem caught_looking {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word) (goes : ((linux.until 100).step (runs n (tryOut code))).isSome)
    (i : Instr) (is : here (runs n (tryOut code)).1 (runs n (tryOut code)).2 = some i) (at_ : (runs n (tryOut code)).1.loads i a)
    (off : ¬ row 0 code.length a ∧ ¬ (a - 200).toNat < 2 ∧ ¬ (a - 300).toNat < 8) : ¬ LooksOnly code := by
  intro keeps
  obtain ⟨b, size, address, -, call⟩ := is_a_look code short 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  rcases (safe.blind _ (runFor_reaches n _)).1 a goes ⟨i, is, .inr at_⟩ with h | h | h | h
  · rcases safe.owns_only (runFor_reaches n _) a h with h | h
    · exact h.elim (fun h => h rfl) no_stack
    · exact h
  · exact off.1 h
  · have h : (Passed.memory b).Has a := Lent.lends.1 h
    rw [Piece.Has, Buf.memory_at, address] at h
    exact h (dite_eq_right (by rw [size]; exact off.2.1))
  · exact off.2.2 h

/-- It looks at a byte after the block, which belongs to somebody else, and forgets it again. -/
def looksPastTheEnd : List Byte := assemble [.load rax rsi 2, .load rax rsi 0, .ret]
example : SeemsFine (runs 9 (tryOut looksPastTheEnd)) := by decide +kernel
theorem looks_past_the_end : ¬ LooksOnly looksPastTheEnd :=
  caught_looking 0 (by decide) 202 (by decide +kernel) (.load rax rsi 2) (by decide +kernel) (by decide +kernel : (202 : Word) = 200 + 2)
    (by unfold row; decide)

/-- It looks at what its caller keeps on the stack, right above the address to go back to. -/
def looksAtTheStack : List Byte := assemble [.load rax rsp 8, .load rax rsi 0, .ret]
example : SeemsFine (runs 9 (tryOut looksAtTheStack)) := by decide +kernel
theorem looks_at_the_stack : ¬ LooksOnly looksAtTheStack :=
  caught_looking 0 (by decide) 308 (by decide +kernel) (.load rax rsp 8) (by decide +kernel) (by decide +kernel : (308 : Word) = 300 + 8)
    (by unfold row; decide)

end Tests.X86
