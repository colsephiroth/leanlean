import Tests.Cheats

/-! Lending: functions that look at memory they don't own, all the way to machine code, and everything we tried to get around it.

The loan is Lean's own `@&`. In what the machine code promises, it shows up as `Lent`. -/

namespace Tests
open Leanlean Compile

/-! ## Functions that only look -/

/-- **Math:** first(b) = b₀

**English:** the first byte of a block that belongs to somebody else. -/
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]
compile_def first

theorem first_eq (b : Buf) (h : 0 < b.size) : first b h = b.items.out[0] := Buf.getElem_eq b 0 h

/-- Twelve bytes: `ldrb w9, [x1]`, `add x0, x9, xzr` and `ret`. -/
example : first.code = [0x29, 0x00, 0x40, 0x39,  0x20, 0x01, 0x1f, 0x8b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b on loan always comes back, with b₀. Nothing in memory changes.

**English:** the machine code of `first` does what `first` does. It gets the block only to look at, so it can't change it. -/
theorem first_compiled (b : Buf) (h : 0 < b.size) : Returns first.code (Lent.mk b) (first b h) := first.compiled b h

/-- The same, without any of our own words for memory.

**Math:** the run ends in a state t with mem(t) = mem(s) and x0(t) = mem(s)(x1(s)).

**English:** when it comes back, `x0` has the byte that was at the block's address, and all of memory is what it was. -/
theorem first_only_looks (b : Buf) (h : 0 < b.size) (place back : Word) (s : arm.S) (call : Call first.code place back (Lent.mk b) s) :
    ∃ t, (armUntil back).Reaches s t ∧ t.1.pc = back ∧ t.1.x 0 = (s.2 (s.1.x 1)).setWidth 64 ∧ t.2 = s.2 := by
  obtain ⟨t, run, back, has, rest, -⟩ := (first_compiled b h).answers place back s call
  refine ⟨t, run, back, (has.words 0 (by decide : 0 < 1)).trans ?_, funext fun a => rest a (fun h => h rfl)⟩
  have x1 : s.1.x 1 = b.address := call.argument.words 1 (by decide : 1 < 2)
  have : s.2 (s.1.x 1) = (first b h).toBitVec := by
    refine call.argument.lent _ _ ?_
    show Passed.memory b _ = _
    have : (b.address - b.address).toNat = 0 := by simp
    simp only [Buf.memory_at, x1, this]
    exact (dite_eq_left h).trans (congrArg (some ∘ UInt8.toBitVec) (first_eq b h).symm)
  rw [this]; rfl

/-- Any number of looks, one after the other. -/
def sumOfThree (b : @& Buf) (h : 2 < b.size) : UInt64 := b[0].toUInt64 + b[1].toUInt64 + b[2].toUInt64
compile_def sumOfThree
example (b : Buf) (h : 2 < b.size) : Returns sumOfThree.code (Lent.mk b) (sumOfThree b h) := sumOfThree.compiled b h

/-- How long is it? That needs no look at memory at all. -/
def lengthOf (b : @& Buf) : UInt64 := .ofNat b.size
compile_def lengthOf
example : lengthOf.code = [0xc0, 0x03, 0x5f, 0xd6] := rfl

/-! ## Back to one writer

Here the function owns the block. It lends it out, gets it back, and then it writes. -/

/-- `first` looks at the block, and then we look at it ourselves. After that it's still ours, so we can write. -/
def lendsThenWrites (b : Buf) (h : 2 < b.size) : Buf :=
  let x := first b (by omega)
  let y := b[2]
  b.set 0 (x + y)
compile_def lendsThenWrites
example (b : Buf) (h : 2 < b.size) : Returns lendsThenWrites.code b (lendsThenWrites b h) := lendsThenWrites.compiled b h

/-- It has to load both bytes before it stores the first one. -/
def swapTwo (b : Buf) (h : 1 < b.size) : Buf :=
  let x := b[0]
  let y := b[1]
  (b.set 0 y).set 1 x
compile_def swapTwo
theorem swapTwo_compiled (b : Buf) (h : 1 < b.size) : Returns swapTwo.code b (swapTwo b h) := swapTwo.compiled b h
theorem swapTwo_swaps (b : Buf) (h : 1 < b.size) :
    (swapTwo b h)[0]'(Nat.lt_of_succ_lt h) = b[1] ∧ (swapTwo b h)[1]'h = b[0] := by
  have h0 : 0 < b.size := by omega
  constructor
  · exact (Buf.getElem_set (b.set 0 b[1]) 1 0 b[0] h h0).trans (Buf.getElem_set b 0 0 b[1] h0 h0)
  · exact Buf.getElem_set (b.set 0 b[1]) 1 1 b[0] h h

/-- Look and write in one line, the way you'd write it. -/
def countUp (b : Buf) (h : 0 < b.size) : Buf := b.set 0 (b[0] + 1)
compile_def countUp
example (b : Buf) (h : 0 < b.size) : Returns countUp.code b (countUp b h) := countUp.compiled b h

/-- The compiler never heard of this one. A single byte, lent. -/
def Flag.isRaised (f : @& Flag) : UInt8 := f.place.read f.own
compile_def Flag.isRaised
example (f : Flag) : Returns Flag.isRaised.code (Lent.mk f) f.isRaised := Flag.isRaised.compiled f

/-! ## Its own code

A program may look at its own code, but it can never write there. -/

/-- One way to call it: the code is at 0 and the caller at 100. The block is at `x1`, two bytes long. The other registers hold 100. -/
def lookOut (code : List Byte) (block : Word) : arm.S :=
  (⟨fun r => if r = 0 then 2 else if r = 1 then block else 100, 0, fun _ => false⟩,
    fun a => if a = 200 then 1 else if a = 201 then 2 else code[a.toNat]?.getD 0)

theorem there_and_back (a block : Word) : a = block + BitVec.ofNat 64 (a - block).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- That's a proper call, for any place where the two bytes are. -/
theorem is_a_look (code : List Byte) (short : code.length ≤ 100) (block : Word) (x y : UInt8)
    (hx : (lookOut code block).2 block = x.toBitVec) (hy : (lookOut code block).2 (block + 1) = y.toBitVec) :
    ∃ (b : Buf), b.size = 2 ∧ b.address = block ∧ (∀ h : 0 < b.size, b[0] = x) ∧ Call code 0 100 (Lent.mk b) (lookOut code block) := by
  obtain ⟨b, size, address, items⟩ := block_exists #v[x, y] block (by decide)
  have each : ∀ (n : Nat) (xs : Vector UInt8 n), n = 2 → HEq xs #v[x, y] → ∀ i (hi : i < n), xs[i] = if i = 0 then x else y := by
    rintro _ _ rfl ⟨⟩ i hi
    match i, hi with | 0, _ | 1, _ => rfl
  have each := each _ _ size items
  refine ⟨b, size, address, fun h => (Buf.getElem_eq b 0 h).trans (each 0 h),
    ?_, fun _ _ => rfl, rfl, rfl, ⟨?_, nofun, ?_⟩, fun _ h => absurd rfl h, rfl, ?_⟩
  · intro i hi
    have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
    have (n : Nat) (hn : 100 ≤ n) (hn' : n < 2 ^ 64) : 0 + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := by
      intro h; have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_ofNat] at this; omega
    refine (ite_eq_right (this 200 (by decide) (by decide))).trans ((ite_eq_right (this 201 (by decide) (by decide))).trans ?_)
    rw [e, List.getElem?_eq_getElem hi]; rfl
  · intro i hi
    match i, hi with
    | 0, _ => show (2 : Word) = BitVec.ofNat 64 b.size; rw [size]; rfl
    | 1, _ => exact address.symm
  · intro a v hv
    have hv : Passed.memory b a = some v := hv
    rw [Buf.memory_at, address] at hv
    split at hv
    · rename_i ha
      rw [each] at hv; cases hv
      have at_ := there_and_back a block
      generalize (a - block).toNat = n at *
      rw [at_]
      match n, size ▸ ha with
      | 0, _ => rw [show block + BitVec.ofNat 64 0 = block from BitVec.add_zero _]; exact hx
      | 1, _ => exact hy
    · cases hv
  · unfold row; simp; omega

/-- **English:** lend `first` its own code. It comes back with 0x29, which is the first byte of its first instruction. -/
theorem first_reads_its_own_code : ∃ (b : Buf) (h : 0 < b.size), b.address = 0 ∧ Call first.code 0 100 (Lent.mk b) (lookOut first.code 0) ∧
    first b h = 0x29 := by
  obtain ⟨b, size, address, is, call⟩ := is_a_look first.code (by decide) 0 0x29 0 rfl rfl
  exact ⟨b, by omega, address, call, is _⟩

/-- **Math:** for every s that a call can reach, writes(s) ∩ (code ∪ lent(x)) = ∅

**English:** whatever has been compiled, it never writes to its own code or to what it was lent, not even the bytes that are there already. -/
theorem never_writes_to_a_loan {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (r : Returns code x y)
    {place back : Word} {s t : arm.S} (call : Call code place back x s) (run : (armUntil back).Reaches s t)
    (goes : ((armUntil back).step t).isSome) (a : Word) (loan : row place code.length a ∨ (Passed.lent x).Has a) : ¬ arm.writes t a := by
  intro writes
  obtain ⟨own, safe⟩ := r.safe _ _ _ call
  have mine := (safe.never_writes run goes a writes).elim id False.elim
  exact loan.elim (call.apart a mine).1 (call.apart a mine).2

/-! ## Any number of readers -/

/-- **Math:** let every i ∈ ι start with a proper call of the same code, with b on loan. If they reach a state together where core i is back,
then x0 of core i is b₀.

**English:** let any number of cores run `first` on the same block, all at once, in any order. They can even share one copy of the code. Every
one that comes back has the right byte. -/
theorem any_number_of_readers {ι : Type} (b : Buf) (h : 0 < b.size) (place back : ι → Word) (cores : ι → ArmCore) (m : Mem)
    (calls : ∀ i, Call first.code (place i) (back i) (Lent.mk b) (cores i, m)) {now : (ι → ArmCore) × Mem}
    (run : Together (fun i => armUntil (back i)) (cores, m) now) (i : ι) (home : (now.1 i).pc = back i) :
    (now.1 i).x 0 = (first b h).toBitVec.setWidth 64 := by
  have safe := fun i => (first_compiled b h).safe _ _ _ (calls i)
  obtain ⟨m', alone, -⟩ := side_by_side (h := fun i => armUntil (back i)) (start := (cores, m)) (now := now)
    (fun i => (safe i).choose_spec) (fun _ _ _ _ mine => absurd rfl mine) run i
  obtain ⟨t, run', back', has, -⟩ := (first_compiled b h).answers _ _ _ (calls i)
  -- It's in the only place where this core can stop.
  have stop : (armUntil (back i)).step (now.1 i, m') = none := ite_eq_left (c := BackAt (back i) (now.1 i, m')) home
  have stop' : (armUntil (back i)).step t = none := ite_eq_left (c := BackAt (back i) t) back'
  have same : t = (now.1 i, m') := by
    have r := one_end run' stop' alone
    refine (r.induct (motive := fun u => u = (now.1 i, m')) rfl ?_)
    rintro v w es - st rfl; exact absurd (stop.symm.trans st) (by simp)
  have := has.words 0 (by decide : 0 < 1)
  rw [same] at this; exact this

/-! ### And why there may be no writer until they're done

One core runs `first` on the block at 200, which starts with 1. The other one owns the same block, and runs `good` on it. That breaks the rule,
and if `good` goes first, `first` comes back with 7. Its own proof said 1. -/

/-- The reader's code is at 0, the writer's at 40, and both go back to 100. -/
def readerAndWriter : (Bool → ArmCore) × Mem :=
  (fun writer => ⟨fun r => if r = 0 then 2 else if r = 1 then 200 else 100, if writer then 40 else 0, fun _ => false⟩,
    fun a => if a = 200 then 1 else if a.toNat < 40 then first.code[a.toNat]?.getD 0 else good.code[a.toNat - 40]?.getD 0)

/-- Let one of them run for at most `n` steps. -/
def letRun (who : Bool) : Nat → (Bool → ArmCore) × Mem → (Bool → ArmCore) × Mem
  | 0, s => s
  | n + 1, (c, m) => match (armUntil 100).step (c who, m) with
    | some ((d, m'), _) => letRun who n (fun j => if j = who then d else c j, m')
    | none => (c, m)

theorem letRun_together {start : (Bool → ArmCore) × Mem} (who : Bool) (n : Nat) (s : (Bool → ArmCore) × Mem)
    (h : Together (fun _ => armUntil 100) start s) : Together (fun _ => armUntil 100) start (letRun who n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, m⟩ := s
    rw [letRun]; split
    · rename_i d m' es st
      exact ih _ (.next h who (st.trans (congrArg (fun q => some ((q, m'), es)) (ite_eq_left rfl).symm)) fun j ne => ite_eq_right ne)
    · exact h

theorem a_writer_disturbs_a_reader : ∃ now, Together (fun _ => armUntil 100) readerAndWriter now ∧
    (now.1 false).pc = 100 ∧ readerAndWriter.2 200 = 1 ∧ (now.1 false).x 0 = 7 :=
  ⟨letRun false 9 (letRun true 9 readerAndWriter), letRun_together _ _ _ (letRun_together _ _ _ .here), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## Machine code that cheats

Each of these comes back with the right byte in `x0`, and memory is just as it was. So comparing before and after doesn't catch them. -/

/-- What `first.code` has: it keeps the promise for every block. -/
def LooksOnly (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns code (Lent.mk b) (first b h)
theorem first_keeps_it : LooksOnly first.code := first_compiled

/-- The answer looks right, and memory at the block is what it was. -/
def SeemsFine (t : arm.S) : Prop := t.1.pc = 100 ∧ t.1.x 0 = 1 ∧ t.2 200 = 1 ∧ t.2 201 = 2 ∧ t.2 202 = 0
instance (t : arm.S) : Decidable (SeemsFine t) := by unfold SeemsFine; infer_instance
example : SeemsFine (runFor 9 (lookOut first.code 200)) := by decide +kernel

/-- If the code writes anywhere after `n` steps, it breaks the promise, because nothing here is its own. -/
theorem caught_writing {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word)
    (goes : ((armUntil 100).step (runFor n (lookOut code 200))).isSome) (writes : arm.writes (runFor n (lookOut code 200)) a) : ¬ LooksOnly code := by
  intro keeps
  obtain ⟨b, size, -, -, call⟩ := is_a_look code short 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (fun h => h rfl) id

/-- Does the next instruction store something at `a`? -/
theorem writes_at {s : arm.S} {a : Word} (i : Instr) (is : Instr.decode (fetch s.2 s.1.pc) = some i) (at_ : a ∈ (stores s.1 i).map (·.1)) :
    arm.writes s a := by
  obtain ⟨v, hv, e⟩ := List.mem_map.1 at_
  exact ⟨i, is, mem_stores.2 ⟨v, hv, e⟩⟩

/-- It reads the byte and puts it back. -/
def putsBack : List Byte := assemble [.ldrb 9 1 0, .strb 9 1 0, .add 0 9 31, .ret 30]
example : SeemsFine (runFor 9 (lookOut putsBack 200)) := by decide +kernel
theorem puts_the_byte_back : ¬ LooksOnly putsBack :=
  caught_writing 1 (by decide) 200 (by decide +kernel) (writes_at (.strb 9 1 0) (by decide +kernel) (by decide +kernel))

/-- It writes a 7, and cleans up after itself. Somebody else who's looking could see the 7. -/
def changesForAMoment : List Byte := assemble [.ldrb 9 1 0, .mov 10 7, .strb 10 1 0, .strb 9 1 0, .add 0 9 31, .ret 30]
example : SeemsFine (runFor 9 (lookOut changesForAMoment 200)) := by decide +kernel
theorem changes_it_for_a_moment : ¬ LooksOnly changesForAMoment :=
  caught_writing 2 (by decide) 200 (by decide +kernel) (writes_at (.strb 10 1 0) (by decide +kernel) (by decide +kernel))

/-- It writes over its own first instruction, which has run already, with the very same byte. -/
def rewritesItsStart : List Byte := assemble [.ldrb 0 1 0, .mov 10 0, .mov 9 0x20, .strb 9 10 0, .ret 30]
example : SeemsFine (runFor 9 (lookOut rewritesItsStart 200)) := by decide +kernel
example : ∀ i < 20, (runFor 9 (lookOut rewritesItsStart 200)).2 (BitVec.ofNat 64 i) = rewritesItsStart[i]?.getD 0 := by decide +kernel
theorem changes_its_own_code : ¬ LooksOnly rewritesItsStart :=
  caught_writing 3 (by decide) 0 (by decide +kernel) (writes_at (.strb 9 10 0) (by decide +kernel) (by decide +kernel))

/-- It looks at a byte after the block, which belongs to somebody else, and forgets it again. -/
def looksPastTheEnd : List Byte := assemble [.ldrb 31 1 2, .ldrb 0 1 0, .ret 30]
example : SeemsFine (runFor 9 (lookOut looksPastTheEnd 200)) := by decide +kernel
theorem looks_past_the_end : ¬ LooksOnly looksPastTheEnd := by
  intro keeps
  obtain ⟨b, size, address, -, call⟩ := is_a_look looksPastTheEnd (by decide) 200 1 2 rfl rfl
  obtain ⟨own, safe⟩ := (keeps b (by omega)).safe _ _ _ call
  rcases (safe.blind _ .here).1 202 (by decide +kernel) (.inr ⟨.ldrb 31 1 2, by decide +kernel, (by decide +kernel : (202 : Word) = 200 + 2)⟩) with h | h | h
  · exact safe.begins _ h rfl
  · exact absurd h (by unfold row; decide)
  · have h : (Passed.memory b).Has 202 := h
    rw [Piece.Has, Buf.memory_at, address] at h
    exact h (dite_eq_right (by rw [size]; decide))

/-- **Nobody can keep a loan.** `ret` alone leaves the block's numbers in the registers and its bytes in memory. So it would seem to give the
block back as its own. But no code can promise that. -/
theorem nobody_keeps_a_loan (code : List Byte) (b : Buf) (h : 0 < b.size) : ¬ Returns code (Lent.mk b) b := by
  intro r
  refine r.yours b.address ?_ rfl
  have : (b.address - b.address).toNat = 0 := by simp
  rw [Piece.Has, Buf.memory_at, dite_eq_left (by rw [this]; exact h)]; nofun

/-- It can't be given back as a loan either, because the loan is over by then. -/
theorem nobody_lends_it_on (code : List Byte) (b : Buf) (h : 0 < b.size) : ¬ Returns code (Lent.mk b) (Lent.mk b) := by
  intro r
  have : Passed.memory b b.address = none := congrFun r.over b.address
  have e : (b.address - b.address).toNat = 0 := by simp
  rw [Buf.memory_at, dite_eq_left (by rw [e]; exact h)] at this; cases this

/-! ## Functions that cheat

Lean refuses each of these where it's written. The function is still there after the error, and then the compiler says no by itself. -/

/--
error: `b` is only lent to this function, so it can't be used up.
There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def writesToLoan (b : @& Buf) (h : 0 < b.size) : UInt8 := let c := b.set 0 7; c[0]'h
/--
error: This is only lent to the function:
  b
It may look at it, but not change it or keep it.
-/
#guard_msgs in
compile_def writesToLoan

#guard_msgs (drop error) in
def keepsLoan (b : @& Buf) : Buf := b
/--
error: This is only lent to the function:
  b
It may look at it, but not change it or keep it.
-/
#guard_msgs in
compile_def keepsLoan

/-- One argument to look at, and one to change. That's fine, as long as they aren't the same block. -/
def copyFirst (from_ : @& Buf) (to : Buf) (h : 0 < from_.size) (h' : 0 < to.size) : Buf := to.set 0 from_[0]

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def writesWhileLent (b : Buf) (h : 0 < b.size) : Buf := copyFirst b (b.set 0 7) h h
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def writesWhileLent

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def bothAtOnce (b : Buf) (h : 0 < b.size) : Buf := copyFirst b b h h

/--
error: `b` is gone here.
It was already used up on line 351. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def looksTooLate (b : Buf) (h : 0 < b.size) : Buf :=
  let c := b.set 0 7
  c.set 0 (first b h) h
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def looksTooLate

/-! ### A task that keeps looking

A task runs on the side. If it only borrowed the block, nobody could tell when it's done. So it has to take what it looks at. -/

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def looksOnTheSide (b : Buf) (h : 0 < b.size) : Task UInt8 × Buf := let t := Task.spawn fun _ => b[0]; (t, b.set 0 7)

def onTheSide (f : Unit → UInt8) : Task UInt8 := Task.spawn f
/--
error: `b` is only lent to this function, and this task could still look at it when that's over.
Nobody could tell when it's safe to write there again.
-/
#guard_msgs in
def lendsToATask (b : @& Buf) (h : 0 < b.size) : Task UInt8 := onTheSide fun _ => b[0]

/-- Handing the block over for good is fine. -/
def givesToATask (b : Buf) (h : 0 < b.size) : Task Buf := Task.spawn fun _ => b.set 0 b[0]

/-! ### Fine, and it stays fine -/

def lendsTwice (b : Buf) (h : 0 < b.size) : UInt8 × UInt8 × Buf := (first b h, first b h, b)
def lendsInTheSameLine (b : Buf) (h : 0 < b.size) : Buf := b.set 0 (first b h)
def lendsOn (b : @& Buf) (h : 0 < b.size) : UInt8 := first b h + first b h
def maybeFirst (b : @& Buf) : Option UInt8 := b[0]?

/-- A function that calls itself can go through the whole block. The compiler can't do this one yet. -/
def total (b : @& Buf) (sum : UInt64 := 0) (i : Nat := 0) : UInt64 :=
  if h : i < b.size then total b (sum + b[i].toUInt64) (i + 1) else sum
termination_by b.size - i

/-! ### Where it says no, and you'd want a yes

Lending doesn't settle these. `@&` marks an argument, and what a loop does with each round isn't one. -/

/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def totalLoop (b : @& Buf) : Nat := Id.run do
  let mut sum := 0
  for h : i in [0:b.size] do
    sum := sum + b[i].toNat
  return sum

end Tests
