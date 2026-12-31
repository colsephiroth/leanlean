import Tests.X86.Lending
import LeanLean.Compiler.Trusts

/-! Functions that call other functions, each with one proof for all of it, and code that cheats with the stack. For calling C, see `CallsC.lean`. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## A call -/

compile_def tripled
example (x : UInt64) : Returns linux tripled.code x (tripled x) := tripled.compiled x

compile_def nineTimes

/-- **Math:** for every x, calling the code with x and 32 free boxes of stack always comes back, with nineTimes(x)

**English:** the machine code of `nineTimes` does what `nineTimes` does, and it's Safe. The 32 is how much of the stack it needs: three registers that it
saves, and the address to go back to. The proof takes nothing about `tripled` but its promise. -/
theorem nineTimes_compiled (x : UInt64) : Returns linux nineTimes.code x (nineTimes x) 32 := nineTimes.compiled x

/-- **Math:** let whole be any bytes where the part of `nineTimes` begins at byte at_, and `tripled` somewhere behind it. Then a call to byte at_ always comes back from x with 9x mod 2⁶⁴

**English:** the proof is for any place that a function can stand in. So functions that call the same one can share it. -/
theorem nineTimes_anywhere (whole : List Byte) (at_ : Nat) (there : nineTimes.linked whole at_) (x : UInt64) :
    Compile.ComesFrom linux ⟨whole, at_⟩ x (nineTimes x) 32 := nineTimes.anywhere whole at_ there x

/-- The function's own code, 44 bytes, and then all of `tripled`. The first call goes 33 bytes on, and the second one 13. -/
example : nineTimes.code = assemble [
    .push rdi, .push rsi, .push rdi, .call 33, .pop rdi, .pop rsi, .pop rdi,
    .push rdi, .push rsi, .push rax, .mov rdi rax, .call 13, .mov rcx rax, .pop rax, .pop rsi, .pop rdi,
    .mov rax rcx, .ret] ++ tripled.code := by decide +kernel

/-- The same, without any of our own words for memory.

**Math:** let s be any state that calls the code with x. The run ends in a state t with rax(t) = 9x mod 2⁶⁴, rsp(t) = rsp(s) + 8, and mem(t)(a) = mem(s)(a)
for every a but rsp(s) - 32, …, rsp(s) - 1.

**English:** when it comes back, the answer is 9 times `x`, the stack pointer is right, and in all of memory only 32 bytes may have changed. Those are the ones
right below the stack pointer, where nobody keeps anything. -/
theorem nineTimes_in_plain_words (x : UInt64) (place back : Word) (s : chip.S) (call : Call linux nineTimes.code place back x s 32) :
    ∃ t, (linux.until back).Reaches s t ∧ t.1.pc = back ∧ t.1.r rax = 9 * x.toBitVec ∧ t.1.r rsp = s.1.r rsp + 8 ∧
      ∀ a, ¬ (a - (s.1.r rsp - 32)).toNat < 32 → t.2 a = s.2 a := by
  obtain ⟨t, run, back, has, rest, kept⟩ := (nineTimes_compiled x).answers place back s call
  refine ⟨t, run, back, ?_, kept.1, fun a h => rest a (fun h => h rfl) (mt (onLinux.free (x := x) (show 1 ≤ 6 by decide)).1 h)⟩
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  exact this.trans (congrArg UInt64.toBitVec (nineTimes_eq x))

/-- The promise isn't empty: there is a way to call it. -/
theorem nineTimes_can_be_called (x : UInt64) : Call linux nineTimes.code 0 100 x (callWith nineTimes.code x.toBitVec 0) 32 := by
  refine ⟨testMem_loaded (by decide), rfl, ⟨?_, nofun, nofun⟩,
    ⟨fun _ _ => rfl, (by decide +kernel : wordAt (testMem nineTimes.code) 300 = 100)⟩, fun _ h => absurd rfl h, outside_code (by decide), fun a h => ?_, fun _ _ => trivial, trivial⟩
  · intro i hi
    match i, hi with | 0, _ => rfl
  · have h := (onLinux.free (x := x) (show 1 ≤ 6 by decide)).1 h
    have h : (a - (300 - BitVec.ofNat 64 32)).toNat < 32 := h
    refine ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), fun h' => ?_, fun h => h rfl⟩
    · have h' : (a - 0).toNat < 54 := h'
      rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
    · have h' : (a - 300).toNat < 8 := h'
      rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-! What a function keeps for itself survives a call, and calls can go deeper. The stack that all of them need is added up. -/

compile_def thirteenTimes
theorem thirteenTimes_compiled (x : UInt64) : Returns linux thirteenTimes.code x (thirteenTimes x) 32 := thirteenTimes.compiled x
compile_def eightyOneTimes
theorem eightyOneTimes_compiled (x : UInt64) : Returns linux eightyOneTimes.code x (eightyOneTimes x) 64 := eightyOneTimes.compiled x

/-- What's proved about the Lean function holds for the machine code too, with everything that it calls. -/
theorem eightyOneTimes_code (x : UInt64) : Returns linux eightyOneTimes.code x (81 * x) 64 := eightyOneTimes_eq x ▸ eightyOneTimes_compiled x

/-- info: 'Tests.eightyOneTimes' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts eightyOneTimes

/-! ## Loans that start and end in the middle

A call is all that it takes. The function owns a block. While another one runs, that block is only lent to it. When that one is back, the loan is over, and the
owner can write again. `Safe` for the whole run knows nothing about a loan: to it, everything happens in memory that the first function owns. -/

compile_def peek
compile_def mark
compile_def lendsInBetween
theorem lendsInBetween_compiled (b : Buf) (h : 1 < b.size) : Returns linux lendsInBetween.code b (lendsInBetween b h) 48 := lendsInBetween.compiled b h
compile_def lendsItOn
theorem lendsItOn_compiled (b : Buf) (h : 1 < b.size) : Returns linux lendsItOn.code (Lent.mk b) (lendsItOn b h) 48 := lendsItOn.compiled b h

/-! ## What it says no to -/

@[noinline] def notYet (x : UInt64) : UInt64 := x.wrappingAdd 1
def callsNotYet (x : UInt64) : UInt64 := notYet x
/-- error: 'Tests.X86.notYet' is marked @[noinline], so I have to call it, and it has no machine code yet. Compile it first, with compile_def. -/
#guard_msgs in
compile_def callsNotYet

/-! Memory that was handed to another function is gone, and a block that's only lent can't be handed over. Lean's check says so first, and the compiler says no by itself. -/

#guard_msgs (drop error) in
def usesItAfterwards (b : Buf) (h : 0 < b.size) : Buf := let _c := mark b h; b
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def usesItAfterwards

#guard_msgs (drop error) in
def handsOverALoan (b : @& Buf) (h : 0 < b.size) : UInt8 := let c := mark b h; peek c h
/--
error: This is only lent to the function:
  b
It may look at it, but not change it or keep it.
-/
#guard_msgs in
compile_def handsOverALoan

/-! ## `rsp` at a call

Linux wants it at a multiple of 16 before each `call`, so it's 8 more than that where a function starts. If ours starts that way, so does each one that it calls. -/

/-- Run until the core is at `pc`, for at most `n` steps. -/
def until_ (pc : Word) : Nat → chip.S → chip.S
  | 0, s => s
  | n + 1, s => if s.1.pc = pc then s else match chip.step s with | some (t, _) => until_ pc n t | none => s

def startsWell (code : List Byte) (inner : Word) : Bool :=
  let s := callWith code 5 0
  let s : chip.S := ({ s.1 with r := fun q => if q = rsp then 296 else s.1.r q }, s.2)
  let t := until_ inner 30 s
  t.1.pc = inner && (t.1.r rsp).toNat % 16 = 8
example : startsWell nineTimes.code 44 := by decide +kernel

/-! ## Nobody can hand back a piece of the stack -/

/-- What's on the stack is gone once a function is back. So it can't give that away as a block, whatever code it is. -/
theorem nobody_gives_back_the_stack (T : Target 64) (code : List Byte) (x : UInt64) (b : Buf) (h : 0 < b.size) (n : Nat) : ¬ Returns T code x b n := by
  intro r
  refine r.yours b.address ?_ rfl
  have : (b.address - b.address).toNat = 0 := by simp
  rw [Piece.Has, Buf.memory_at, dite_eq_left (by rw [this]; exact h)]; nofun

/-! ## Code that cheats with the stack

Each of these says that it doubles a number with at most `n` boxes of stack. -/

def Doubles (n : Nat) (code : List Byte) : Prop := ∀ x, Returns linux code x (double x) n
theorem double_doubles : Doubles 0 double.code := double_compiled

/-- One way to call the code, with a 5. The stack pointer is at 300. -/
def tryFive (code : List Byte) : chip.S := callWith code 5 0

/-- That's a proper call, if there's room for the code and the stack. -/
theorem is_a_call_with_5 (code : List Byte) (short : code.length ≤ 100) (n : Nat) (small : n ≤ 150) : Call linux code 0 100 (5 : UInt64) (tryFive code) n := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right short 5 0, fun _ h => absurd rfl h, outside_code short, fun a h => ?_, fun _ _ => trivial, trivial⟩
  · match i, hi with | 0, _ => rfl
  · have h := (onLinux.free (x := (5 : UInt64)) (show 1 ≤ 6 by decide)).1 h
    have h : 0 < depth 300 a ∧ depth 300 a ≤ n := by
      have := (row_depth (sp := 300) (a := a) (Nat.le_refl n) (by omega)).1 h; omega
    refine ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), fun h' => ?_, fun h => h rfl⟩
    · have h' : (a - 0).toNat < code.length := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
    · have h' : (a - 300).toNat < 8 := h'
      unfold depth at h; rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-- What `double` should leave behind. -/
def IsTen (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = 10 ∧ t.1.r rsp = 308 ∧ t.1.r rbx = 0
instance (t : chip.S) : Decidable (IsTen t) := by unfold IsTen; infer_instance

/-- If the code stops in a state that doesn't look right, then it breaks the promise. -/
theorem caught_with_5 {code : List Byte} (stack n : Nat) (short : code.length ≤ 100) (small : stack ≤ 150)
    (stop : ((linux.until 100).step (runs n (tryFive code))).isNone) (wrong : ¬ IsTen (runs n (tryFive code))) : ¬ Doubles stack code := by
  intro keeps
  obtain ⟨t, run, back, has, -, kept⟩ := (keeps 5).answers _ _ _ (is_a_call_with_5 code short stack small)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryFive code) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1)), kept.1, kept.2 rbx (by decide)⟩)

/-- If the code writes to a box that isn't one of its `stack` boxes, it breaks the promise. -/
theorem caught_on_the_stack {code : List Byte} (stack n : Nat) (short : code.length ≤ 100) (small : stack ≤ 150) (a : Word)
    (off : ¬ (a - (300 - BitVec.ofNat 64 stack)).toNat < stack) (goes : ((linux.until 100).step (runs n (tryFive code))).isSome)
    (writes : chip.writes (runs n (tryFive code)) a) : ¬ Doubles stack code := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps 5).safe _ _ _ (is_a_call_with_5 code short stack small)
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => h rfl) (mt (onLinux.free (x := (5 : UInt64)) (show 1 ≤ 6 by decide)).1 off)) id

def answersTen : List Instr := [.mov rax rdi, .add rax rdi, .ret]

/-- It's right in every way, but it uses eight boxes of the stack that it says nothing about. If the caller had only a little left, this would write over
somebody else's memory. -/
def usesMoreThanItSays : List Byte := assemble ([.push rdi, .pop rdi] ++ answersTen)
example : IsTen (runs 9 (tryFive usesMoreThanItSays)) := by decide +kernel
theorem uses_more_than_it_says : ¬ Doubles 0 usesMoreThanItSays :=
  caught_on_the_stack 0 0 (by decide) (by decide) 292 (by decide) (by decide +kernel) (writes_at (.push rdi) (by decide +kernel) (by decide +kernel))

/-- The same mistake with a bigger number: it says 8, and needs 16. -/
theorem says_too_little : ¬ Doubles 8 (assemble ([.push rdi, .push rdi, .pop rdi, .pop rdi] ++ answersTen)) :=
  caught_on_the_stack 8 1 (by decide) (by decide) 284 (by decide) (by decide +kernel) (writes_at (.push rdi) (by decide +kernel) (by decide +kernel))

/-- It writes to what its caller keeps on the stack, right above the address to go back to. -/
theorem writes_over_its_caller : ¬ Doubles 64 (assemble ([.store rsp 8 rdi] ++ answersTen)) :=
  caught_on_the_stack 64 0 (by decide) (by decide) 308 (by decide) (by decide +kernel) (writes_at (.store rsp 8 rdi) (by decide +kernel) (by decide +kernel))

/-- It takes the address to go back to off the stack and puts it there again. Everything ends up right, but that memory is only lent. -/
def borrowsTheSlip : List Byte := assemble ([.pop rcx, .push rcx] ++ answersTen)
example : IsTen (runs 9 (tryFive borrowsTheSlip)) := by decide +kernel
theorem borrows_the_slip : ¬ Doubles 64 borrowsTheSlip :=
  caught_on_the_stack 64 1 (by decide) (by decide) 300 (by decide) (by decide +kernel) (writes_at (.push rcx) (by decide +kernel) (by decide +kernel))

/-- It leaves something on the stack, so `ret` takes that for the address to go back to. -/
theorem leaves_something_behind : ¬ Doubles 64 (assemble ([.push rdi] ++ answersTen)) :=
  caught_with_5 64 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It calls itself, again and again. That takes eight more boxes each time, so no number would be enough. -/
theorem calls_itself_forever : ¬ Doubles 64 (assemble [.call (-5)]) :=
  caught_on_the_stack 64 8 (by decide) (by decide) 235 (by decide) (by decide +kernel) (writes_at (.call (-5)) (by decide +kernel) (by decide +kernel))

/-- It jumps to an address of its own choice, in memory that isn't its code. -/
theorem goes_somewhere_else : ¬ Doubles 64 (assemble ([.num rcx 400, .push rcx, .ret])) :=
  caught_with_5 64 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-! A caller that forgets what a call may do. The inner function here is right by itself: it uses `rcx`, as any function may. The outer one counts on `rcx`
staying as it was, and then its answer is wrong. That's why the compiler saves everything that it still needs. -/

def usesRcx : List Instr := [.num rcx 0, .mov rax rdi, .ret]
def forgetsToSave : List Byte := assemble ([.mov rcx rdi, .call 4, .add rax rcx, .ret] ++ usesRcx)
theorem forgets_to_save : ¬ Doubles 8 forgetsToSave := caught_with_5 8 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Tests.X86
