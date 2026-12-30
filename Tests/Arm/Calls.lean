import Tests.Arm.Lending
import LeanLean.Compiler.Trusts

/-! Functions that call other functions on Arm, each with one proof for all of it: Lean functions, and C. They're the same functions as in `Tests/X86`. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## A call -/

compile_def tripled for arm
example (x : UInt64) : Returns bare tripled.arm.code x (tripled x) := tripled.arm.compiled x

compile_def nineTimes for arm

/-- **Math:** for every x, calling the code with x and 32 free boxes of stack always comes back, with nineTimes(x)

**English:** the machine code of `nineTimes` does what `nineTimes` does, and it's Safe. The 32 is how much of the stack it needs. For the second call that's three registers that it
saves, and eight boxes that stay empty, because `sp` has to be a multiple of 16. The proof takes nothing about `tripled` but its promise. -/
theorem nineTimes_compiled (x : UInt64) : Returns bare nineTimes.arm.code x (nineTimes x) 32 := nineTimes.arm.compiled x

/-- The function's own code, 84 bytes, and then all of `tripled`. A call puts the address to go back to in `x30`. That's where this function's own one was, so it goes on the stack first. -/
example : nineTimes.arm.code = assemble [
    .down 16, .str 0 31 0, .str 30 31 1, .bl 18, .add 9 0 31, .ldr 0 31 0, .ldr 30 31 1, .up 16,
    .down 32, .str 9 31 1, .str 0 31 2, .str 30 31 3, .add 0 9 31, .bl 8, .add 10 0 31, .ldr 9 31 1, .ldr 0 31 2, .ldr 30 31 3, .up 32,
    .add 0 10 31, .ret 30] ++ tripled.arm.code := by decide +kernel

/-- The same, without any of our own words for memory.

**Math:** let s be any state that calls the code with x. The run ends in a state t with x0(t) = 9x mod 2⁶⁴, sp(t) = sp(s), and mem(t)(a) = mem(s)(a)
for every a but sp(s) - 32, …, sp(s) - 1.

**English:** when it comes back, the answer is 9 times `x`, the stack pointer is right, and in all of memory only 32 bytes may have changed. Those are the ones
right below the stack pointer, where nobody keeps anything. -/
theorem nineTimes_in_plain_words (x : UInt64) (place back : Word) (s : chip.S) (call : Call bare nineTimes.arm.code place back x s 32) :
    ∃ t, (bare.until back).Reaches s t ∧ t.1.pc = back ∧ t.1.x 0 = 9 * x.toBitVec ∧ t.1.sp = s.1.sp ∧
      ∀ a, ¬ (a - (s.1.sp - 32)).toNat < 32 → t.2 a = s.2 a := by
  obtain ⟨t, run, back, has, rest, kept⟩ := (nineTimes_compiled x).answers place back s call
  refine ⟨t, run, back, ?_, kept.1, fun a h => rest a (fun h => h rfl) (mt (onBare.free (x := x) (show 1 ≤ 8 by decide)).1 h)⟩
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  exact this.trans (congrArg UInt64.toBitVec (nineTimes_eq x))

/-- One way to call some code: it's at address 0 and the caller at 100. The stack ends at 2048. -/
def callWith (code : List Byte) (first second : Word) : chip.S :=
  (⟨fun r => if r = 0 then first else if r = 1 then second else 100, 2048, noFlags, 0, fun _ => false⟩, testMem code)

/-- That's a proper call with one number, if there's room for the code and the stack. -/
theorem is_a_call_with (x : UInt64) (code : List Byte) (short : code.length ≤ 100) (n : Nat) (small : n ≤ 1000) : Call bare code 0 100 x (callWith code x.toBitVec 0) n := by
  refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h, outside_code short,
    fun a h => ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), id, fun h => h rfl⟩, fun _ _ => trivial, trivial⟩
  · match i, hi with | 0, _ => rfl
  · have h := (onBare.free (x := x) (show 1 ≤ 8 by decide)).1 h
    have h : (a - (2048 - BitVec.ofNat 64 n)).toNat < n := h
    have h' : (a - 0).toNat < code.length := h'
    rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

/-- The promise isn't empty: there is a way to call it. -/
theorem nineTimes_can_be_called (x : UInt64) : Call bare nineTimes.arm.code 0 100 x (callWith nineTimes.arm.code x.toBitVec 0) 32 :=
  is_a_call_with x _ (by decide) 32 (by decide)

/-! What a function keeps for itself survives a call, and calls can go deeper. The stack that all of them need is added up. -/

compile_def thirteenTimes for arm
theorem thirteenTimes_compiled (x : UInt64) : Returns bare thirteenTimes.arm.code x (thirteenTimes x) 32 := thirteenTimes.arm.compiled x
compile_def eightyOneTimes for arm
theorem eightyOneTimes_compiled (x : UInt64) : Returns bare eightyOneTimes.arm.code x (eightyOneTimes x) 64 := eightyOneTimes.arm.compiled x

/-- What's proved about the Lean function holds for the machine code too, with everything that it calls. -/
theorem eightyOneTimes_code (x : UInt64) : Returns bare eightyOneTimes.arm.code x (81 * x) 64 := eightyOneTimes_eq x ▸ eightyOneTimes_compiled x

/-- info: 'Tests.eightyOneTimes' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts eightyOneTimes for arm

/-! A block can be lent to another function for a while. -/

compile_def peek for arm
compile_def mark for arm
compile_def lendsInBetween for arm
theorem lendsInBetween_compiled (b : Buf) (h : 1 < b.size) : Returns bare lendsInBetween.arm.code b (lendsInBetween b h) 48 := lendsInBetween.arm.compiled b h
compile_def lendsItOn for arm
theorem lendsItOn_compiled (b : Buf) (h : 1 < b.size) : Returns bare lendsItOn.arm.code (Lent.mk b) (lendsItOn b h) 48 := lendsItOn.arm.compiled b h

/-! The other function needs machine code for the same kind of computer. -/

@[noinline] def onlyThere (x : UInt64) : UInt64 := x.wrappingAdd 1
def callsOnlyThere (x : UInt64) : UInt64 := (onlyThere x).wrappingAdd 1
compile_def onlyThere
/-- error: 'Tests.Arm.onlyThere' is marked @[noinline], so I have to call it, and it has no machine code yet. Compile it first, with compile_def for arm. -/
#guard_msgs in
compile_def callsOnlyThere for arm

/-! ## `sp` at a call

Arm's rules want it at a multiple of 16 at every call, and the core stops at anything else as soon as somebody loads or stores there. -/

/-- Run until the core is at `pc`, for at most `n` steps. -/
def until_ (pc : Word) : Nat → chip.S → chip.S
  | 0, s => s
  | n + 1, s => if s.1.pc = pc then s else match chip.step s with | some (t, _) => until_ pc n t | none => s

def startsWell (code : List Byte) (inner : Word) : Bool :=
  let t := until_ inner 30 (callWith code 5 0)
  t.1.pc = inner && t.1.sp.toNat % 16 = 0 && t.1.sp ≠ 2048
example : startsWell nineTimes.arm.code 84 := by decide +kernel

/-! ## C

C comes with no proof, so what it should do is a condition of the claim, just as on x86-64. The chip there is a real one, which does what our description says and more. -/

c_code square for arm stack 0 := "uint64_t square(uint64_t x) { return x * x; }"

/-- Eight bytes: `mul x0, x0, x0` and `ret`. -/
example : square.arm.code = [0x00, 0x7c, 0x00, 0x9b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/--
error: 'Tests.square' is C, and nobody has proved what it does.
To use it anyway, say so: compile_def Tests.polynomial for arm trusting Tests.square. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def polynomial for arm

compile_def polynomial for arm trusting square

/-- **Math:** (∀x, square.arm.code comes back from x with square(x)) ⇒ (∀x, polynomial.arm.code comes back from x with x² + 5x + 1)

**English:** if the C squares a number, as it should, then `polynomial`'s machine code does what `polynomial` does. The condition is about the eight bytes above, on any real chip. -/
theorem polynomial_compiled (real : RealChip) (trust_square : ∀ x, Returns (bareOn real) square.arm.code x (square x)) (x : UInt64) :
    Returns (bareOn real) polynomial.arm.code x (x * x + 5 * x + 1) 32 := polynomial_eq x ▸ polynomial.arm.compiled real trust_square x

/-- info: 'Tests.polynomial' trusts this code to do what it should, without a proof: Tests.square -/
#guard_msgs in
#trusts polynomial for arm

c_code checksum for arm stack 0 := "
  uint64_t checksum(uint64_t size, const uint8_t* address) {
    uint8_t sum = 0;
    for (uint64_t i = 0; i < size; i++) sum += address[i];
    return sum;
  }"
compile_def stamp for arm trusting checksum
theorem stamp_compiled (real : RealChip) (trust_checksum : ∀ (b : Buf) (small : b.size < 2 ^ 64), Returns (bareOn real) checksum.arm.code (Lent.mk b) (checksum b small))
    (b : Buf) (h : 0 < b.size) (small : b.size < 2 ^ 64) : Returns (bareOn real) stamp.arm.code b (stamp b h small) 32 := stamp.arm.compiled real trust_checksum b h small

/-! ### Small numbers

On Arm, too, C may leave anything in the part of a register that a small number doesn't fill, so `c_code` lets the C compiler clear it. `Tests/X86/CallsC.lean` has more about that. Alone, `lowByte` would be nothing
but `ret` here, because the number is already where the answer goes. -/

c_code lowByte for arm stack 0 := "uint8_t lowByte(uint64_t x) { return x; }"
c_code lowTwo for arm stack 0 := "uint16_t lowTwo(uint64_t x) { return x; }"
c_code lowFour for arm stack 0 := "uint32_t lowFour(uint64_t x) { return x; }"
c_code atMost64 for arm stack 0 := "_Bool atMost64(uint64_t x, uint64_t y) { return x <= y; }"
c_code nextByte for arm stack 0 := "uint8_t nextByte(uint8_t x) { return x + 1; }"
c_code withSign for arm stack 0 := "uint64_t withSign(signed char x) { return x; }"

/-- `and x0, x0, 0xff` and `ret`. -/
example : lowByte.arm.code = [0x00, 0x1c, 0x40, 0x92,  0xc0, 0x03, 0x5f, 0xd6] := rfl

compile_def lowOnes for arm trusting lowByte lowTwo lowFour
compile_def smallOnes for arm trusting lowByte atMost64 nextByte withSign

/-! ### Structures

Arm packs two `uint32_t` into one register too, and a structure of three `uint64_t` comes behind an address. -/

c_code addTwo for arm stack 0 := "struct two { uint32_t a, b; }; uint64_t addTwo(struct two t) { return (uint64_t)t.a + t.b; }"
c_code lineOf for arm stack 0 := "typedef struct { uint64_t a, b, c; } line; uint64_t lineOf(line t) { return t.a * t.b + t.c; }"
c_code mixed for arm stack 0 := "
  struct inside { uint64_t b; uint16_t c; };
  struct outside { uint8_t a; struct inside in; };
  uint64_t mixed(const struct outside t, uint64_t d, _Bool e) { return t.a + t.in.b * 3 + t.in.c * 5 + d * 7 + e; }"

compile_def plusFive for arm trusting addTwo
compile_def structures for arm trusting lineOf mixed

/-! ### C with a lot of data of its own

It touches the stack on its way down, so that it can't step over the end of it. `Tests/X86/CallsC.lean` has more about that. -/

c_code roomy for arm stack 200016 := "uint64_t roomy(uint64_t x) { uint8_t t[200000]; uint8_t* volatile p = t; p[8] = 77; return p[8] + x; }"

/-- 2,048 boxes at a time: `sub sp, sp, 2048`, `ldr xzr, [sp]`, `cmp sp, x9` and `b.ne` back to the first of them. -/
example : (roomy.arm.code.drop 12).take 16 = [0xff, 0x03, 0x20, 0xd1,  0xff, 0x03, 0x40, 0xf9,  0xff, 0x63, 0x29, 0xeb,  0xa1, 0xff, 0xff, 0x54] := rfl

c_code handsLots for arm stack 100048 := "
  struct big { uint8_t t[100000]; };
  static __attribute__((noinline)) uint64_t sum(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint64_t g, uint64_t h) { return a + b * c + d * e + f * g + h; }
  static __attribute__((noinline)) uint64_t get(uint64_t i, struct big b) { return b.t[i & 1023]; }
  uint64_t handsLots(uint64_t x) {
    struct big b;
    for (uint64_t i = 0; i < 1024; i++) { __asm__(\"\"); b.t[i] = 7; }
    return sum(x, 1, 2, 3, 4, 5, 6, 0) + get(x, b) + sum(1, 2, 3, 4, 5, 6, 7, x);
  }"

@[noinline] def growing (x : UInt64) : UInt64 := x.wrappingAdd 77
/--
error: Its piece of the stack grows while it runs, like for an array with a size that isn't fixed. Then nobody can say beforehand how much it needs, and it could go past the end of the stack without anybody noticing. Give the array a fixed size.
-/
#guard_msgs in
c_code growing for arm stack 4096 := "uint64_t growing(uint64_t x) { uint8_t t[x % 99 + 9]; uint8_t* volatile p = t; p[8] = 77; return p[8] + x; }"

/-- A function that's proved for our description of the chip keeps its promise on every real one, with no trust in anything new. -/
example (real : RealChip) (x : UInt64) : Returns (bareOn real) nineTimes.arm.code x (nineTimes x) 32 := Arm.on_real real (nineTimes_compiled x)

end Tests.Arm
