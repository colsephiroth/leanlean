import Tests.X86.Calls

/-! Functions that call C. C comes with no proof, so what it should do is a condition of the claim. This file shows what that looks like, what gets refused,
and what a condition is worth when it's true, false or impossible. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## Two bits of C -/

c_code square stack 0 := "uint64_t square(uint64_t x) { return x * x; }"

/-- Eight bytes: `mov rax, rdi`, `imul rax, rdi` and `ret`. -/
example : square.code = [0x48, 0x89, 0xf8,  0x48, 0x0f, 0xaf, 0xc7,  0xc3] := rfl

/-! This one has a loop, and it reads a block that's lent to it. `Choices.lean` has the same checksum without C. -/

c_code checksum stack 0 := "
  uint64_t checksum(uint64_t size, const uint8_t* address) {
    uint8_t sum = 0;
    for (uint64_t i = 0; i < size; i++) sum += address[i];
    return sum;
  }"

/-! ## Unproved C is refused, unless you say that you trust it -/

/--
error: 'Tests.square' is C, and nobody has proved what it does.
To use it anyway, say so: compile_def Tests.polynomial trusting Tests.square. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def polynomial

compile_def polynomial trusting square

/-- **Math:** (∀x, square.code comes back from x with square(x)) ⇒ (∀x, polynomial.code comes back from x with polynomial(x))

**English:** if the C squares a number, as it should, then `polynomial`'s machine code does what `polynomial` does. The condition is the second line. It's about the
eight bytes above, on any real chip that does what our description says and more. -/
theorem polynomial_compiled (real : RealChip)
    (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x))
    (x : UInt64) : Returns (linuxOn real) polynomial.code x (polynomial x) 32 := polynomial.compiled real trust_square x

/-- The proof still goes all the way: with the same condition, the code works out x² + 5x + 1. -/
theorem polynomial_code (real : RealChip) (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x)) (x : UInt64) :
    Returns (linuxOn real) polynomial.code x (x * x + 5 * x + 1) 32 := polynomial_eq x ▸ polynomial.compiled real trust_square x

compile_def stamp trusting checksum

/-- Here the C is lent a block that the function owns. The condition says that the C only looks, and never writes there. -/
theorem stamp_compiled (real : RealChip)
    (trust_checksum : ∀ (b : Buf) (small : b.size < 2 ^ 64), Returns (linuxOn real) checksum.code (Lent.mk b) (checksum b small))
    (b : Buf) (h : 0 < b.size) (small : b.size < 2 ^ 64) : Returns (linuxOn real) stamp.code b (stamp b h small) 32 :=
  stamp.compiled real trust_checksum b h small

/-! ## Seeing it at a glance

A function that's proved all the way down has a claim about `linux`, with nothing in front. One that calls C has a claim about `linuxOn real`, with a `trust_…` for
each bit of C. `#trusts` reads the claim and says which. `Tests/Trusts.lean` has more about that. -/

/-- info: 'Tests.polynomial' trusts this code to do what it should, without a proof: Tests.square -/
#guard_msgs in
#trusts polynomial
/-- info: 'Tests.thirteenTimes' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts thirteenTimes
/-- info: 'Tests.square' is C itself. Nobody has proved what it does. -/
#guard_msgs in
#trusts square

/-! A condition can't hide behind another name either. -/

def innocent (x : UInt64) : UInt64 := x.wrappingAdd x
abbrev innocent.code := plusTen.code
def Harmless : Prop := ∀ x, Returns linux innocent.code x (innocent x)
theorem innocent.compiled (h : Harmless) (x : UInt64) : Returns linux innocent.code x (innocent x) := h x
/--
info: The claim about 'Tests.X86.innocent' has a condition that I don't know. If it can never hold, then the claim is worth nothing:
- `Harmless`
I couldn't prove that it never holds. That doesn't mean that it ever does.
-/
#guard_msgs in
#trusts innocent

/-! It gets passed on. A function that calls `polynomial` rests on the same C, even if it never mentions it. -/

@[noinline] def polynomialOnce (x : UInt64) : UInt64 := polynomial x
compile_def polynomialOnce trusting square
def polynomialTwice (x : UInt64) : UInt64 := polynomialOnce (polynomialOnce x)
/--
error: 'Tests.X86.polynomialOnce' calls 'Tests.square'. That's C, and nobody has proved what it does.
To use it anyway, say so: compile_def Tests.X86.polynomialTwice trusting Tests.square. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def polynomialTwice
compile_def polynomialTwice trusting square
/-- info: 'Tests.X86.polynomialTwice' trusts this code to do what it should, without a proof: Tests.square -/
#guard_msgs in
#trusts polynomialTwice

/-! You can't trust more than there is. -/

def plain (x : UInt64) : UInt64 := (tripled x).wrappingAdd 1
/-- error: 'Tests.X86.plain' doesn't call 'Tests.square', so there's nothing to trust. -/
#guard_msgs in
compile_def plain trusting square
/-- error: 'Tests.tripled' isn't C, so there's nothing to trust. -/
#guard_msgs in
compile_def plain trusting tripled

/-! ## C that the condition would be false for

A condition about some bytes makes sense only if the bytes are all there is. C that has a variable of its own, or that calls something else, like `malloc`, is
more than its bytes. Nobody hands it that memory in a call, so `Returns` would be false for it. These don't get through. -/

@[noinline] def nextNumber (x : UInt64) : UInt64 := x.wrappingAdd 1

/-- error: It has memory of its own (.bss). Nobody hands that over in a call, so the condition would be false. -/
#guard_msgs in
c_code nextNumber stack 0 := "static uint64_t last; uint64_t nextNumber(uint64_t x) { last += x; return last; }"
/-- error: It uses something that isn't in here, like another function or a variable of its own. So these bytes alone can't do what it does. -/
#guard_msgs in
c_code nextNumber stack 64 := "void* malloc(uint64_t); uint64_t nextNumber(uint64_t x) { return (uint64_t)malloc(x); }"
/-- error: There should be one function in it, called 'nextNumber', and this has 'other'. -/
#guard_msgs in
c_code nextNumber stack 0 := "uint64_t other(uint64_t x) { return x + 1; }"

/-! That check only saves you from mistakes. What counts is the condition itself: if it's false, the claim that rests on it is empty. Two examples, with C that's
simple enough to know what it does on every chip. -/

/-- A run on our chip is a run on every real one. -/
theorem reach_on_real (real : RealChip) (r : real.Rest) {back : Word} {s t : chip.S} (run : (linux.until back).Reaches s t) :
    ((linuxOn real).until back).Reaches ((s.1, r), s.2) ((t.1, r), t.2) := by
  refine run.induct (h := linux.until back) (motive := fun t => ((linuxOn real).until back).Reaches ((s.1, r), s.2) ((t.1, r), t.2)) .here ?_
  intro u v es _ st ih
  have away : ¬ linux.BackAt back u := fun h => by rw [show (linux.until back).step u = none from ite_eq_left (c := linux.BackAt back u) h] at st; cases st
  rw [until_same away] at st
  obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
  cases e
  exact .next ih ((until_same (T := linuxOn real) (s := ((u.1, r), u.2)) away).trans (real.step_known is))

/-- That's a proper call on a real chip too. The stack pointer is at 296 here, because Linux wants it at 8 more than a multiple of 16. -/
def tryReal (code : List Byte) : chip.S := ({ (tryFive code).1 with r := fun q => if q = rsp then 296 else (tryFive code).1.r q },
  fun a => if a = 296 then 100 else if a = 300 then 0 else testMem code a)

theorem is_a_real_call (real : RealChip) (r : real.Rest) (ready : real.ready r) {code : List Byte} (short : code.length ≤ 100)
    (loaded : ∀ i (h : i < code.length), (tryReal code).2 (0 + BitVec.ofNat 64 i) = code[i]) (slip : wordAt (tryReal code).2 296 = 100) :
    Call (linuxOn real) code 0 100 (5 : UInt64) (((tryReal code).1, r), (tryReal code).2) := by
  refine ⟨loaded, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, ⟨⟨fun _ _ => rfl, slip⟩, (by decide : (296 : Word).toNat % 16 = 8), ready⟩, fun _ h => absurd rfl h, outside_code short,
    fun _ h => (Nat.not_lt_zero _ (((onReal real).free (x := (5 : UInt64)) (show 1 ≤ 6 by decide)).1 h)).elim, fun _ _ => trivial, trivial⟩
  match i, hi with | 0, _ => rfl

/-- If it comes back with something other than `y`, then no real chip makes it right. -/
theorem wrong_on_every_chip {code : List Byte} (n : Nat) (short : code.length ≤ 100) {y : UInt64}
    (loaded : ∀ i (h : i < code.length), (tryReal code).2 (0 + BitVec.ofNat 64 i) = code[i]) (slip : wordAt (tryReal code).2 296 = 100)
    (home : (runs n (tryReal code)).1.pc = 100) (wrong : (runs n (tryReal code)).1.r rax ≠ y.toBitVec)
    (real : RealChip) (r : real.Rest) (ready : real.ready r) : ¬ Returns (linuxOn real) code (5 : UInt64) y := by
  intro keeps
  obtain ⟨t, run, back, has, -⟩ := keeps.answers _ _ _ (is_a_real_call real r ready short loaded slip)
  have stop {u : real.chip.S} (h : u.1.1.pc = 100) : ((linuxOn real).until 100).step u = none := ite_eq_left (c := (linuxOn real).BackAt 100 u) h
  have ours := reach_on_real real r (runFor_reaches (h := linux.until 100) n (tryReal code))
  have r' := one_end run (stop back) ours
  have same : t = (((runs n (tryReal code)).1, r), (runs n (tryReal code)).2) := by
    refine r'.induct (motive := fun u => u = (((runs n (tryReal code)).1, r), (runs n (tryReal code)).2)) rfl ?_
    rintro v w es - st rfl
    exact nomatch (stop (u := (((runs n (tryReal code)).1, r), (runs n (tryReal code)).2)) home).symm.trans st
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this; exact wrong this

/-- **C that's simply wrong.** The Lean function doubles, and the C gives back the number as it is. The compiler can't know. -/
@[noinline] def doubled (x : UInt64) : UInt64 := x.wrappingAdd x
c_code doubled stack 0 := "uint64_t doubled(uint64_t x) { return x; }"
def quadrupled (x : UInt64) : UInt64 := doubled (doubled x)
compile_def quadrupled trusting doubled

/-- The claim about `quadrupled` is there, and it's proved. But its condition is false, on every real chip. So the claim says nothing: it's "if pigs could fly". Anybody
who reads it sees which bytes should do what, and can find out. -/
theorem doubled_is_wrong (real : RealChip) (r : real.Rest) (ready : real.ready r) :
    ¬ ∀ x, Returns (linuxOn real) doubled.code x (doubled x) := fun trust =>
  wrong_on_every_chip 9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) real r ready (trust 5)

/-- **C that has a variable of its own.** Here it sits at 400, and the code writes the number there on the way. The answer is right. But nobody handed it that memory, so
its promise is false on every real chip. That's why `c_code` lets no such C through. -/
def keepsNotes : List Byte := assemble [.num rcx 400, .store rcx 0 rdi, .mov rax rdi, .ret]
example : (runs 9 (tryReal keepsNotes)).1.pc = 100 ∧ (runs 9 (tryReal keepsNotes)).1.r rax = 5 := by decide +kernel
theorem keeps_notes (real : RealChip) (r : real.Rest) (ready : real.ready r) : ¬ ∀ x : UInt64, Returns (linuxOn real) keepsNotes x x := by
  intro trust
  obtain ⟨own, safe⟩ := (trust 5).safe _ _ _ (is_a_real_call real r ready (code := keepsNotes) (by decide) (by decide +kernel) (by decide +kernel))
  have there := reach_on_real real r (runFor_reaches (h := linux.until 100) 1 (tryReal keepsNotes))
  have is : here (runs 1 (tryReal keepsNotes)).1 (runs 1 (tryReal keepsNotes)).2 = some (.store rcx 0 rdi) := by decide +kernel
  have away : (runs 1 (tryReal keepsNotes)).1.pc ≠ 100 := by decide +kernel
  have w := safe.never_writes there (by
    refine (congrArg Option.isSome (until_same (T := linuxOn real) (back := 100) (s := (((runs 1 (tryReal keepsNotes)).1, r), (runs 1 (tryReal keepsNotes)).2)) away)).trans ?_
    rw [real.step_known is]; rfl) 400 (by
    show real.chip.writes (((runs 1 (tryReal keepsNotes)).1, r), (runs 1 (tryReal keepsNotes)).2) 400
    simp only [RealChip.chip, is]
    exact stores_of (by decide +kernel : storesAt (runs 1 (tryReal keepsNotes)).1 (.store rcx 0 rdi) 400 = true))
  exact w.elim (·.elim (fun h => h rfl) fun h => Nat.not_lt_zero _ (((onReal real).free (x := (5 : UInt64)) (show 1 ≤ 6 by decide)).1 h)) id

/-! ## C with small numbers

A `uint8_t` leaves 56 bits of a register over. On both chips the rules for calls say that those can be anything, and `C.lean` has the words. But `Returns` says that the answer fills the register, with
zeros in front. So for the plain bytes of such a function the condition is false, though the C is right. `lowByte` gives the lowest byte of a number: -/

/-- What the C compiler makes of `uint8_t lowByte(uint64_t x) { return x; }` alone: `mov rax, rdi` and `ret`. All 64 bits come back, and C may do that. -/
def lowBytePlain : List Byte := [0x48, 0x89, 0xf8, 0xc3]

/-- A proper call with 300. -/
def try300 (code : List Byte) : chip.S := ({ (tryReal code).1 with r := fun q => if q = rdi then 300 else (tryReal code).1.r q }, (tryReal code).2)

/-- **Math:** on every real chip, there's an x for which lowBytePlain doesn't come back with x mod 2⁸

**English:** for 300, the register has all of 300 in it, and the byte is 44. So with these bytes, a claim that trusts them would be empty, and our code would go on with the 300. -/
theorem plain_bytes_leave_something (real : RealChip) (r : real.Rest) (ready : real.ready r) : ¬ ∀ x, Returns (linuxOn real) lowBytePlain x (lowByte x) := by
  intro trust
  have call : Call (linuxOn real) lowBytePlain 0 100 (300 : UInt64) (((try300 lowBytePlain).1, r), (try300 lowBytePlain).2) := by
    refine ⟨(by decide +kernel : ∀ i (h : i < lowBytePlain.length), (try300 lowBytePlain).2 (0 + BitVec.ofNat 64 i) = lowBytePlain[i]), rfl, ⟨fun i hi => ?_, nofun, nofun⟩,
      ⟨⟨fun _ _ => rfl, (by decide +kernel : wordAt (try300 lowBytePlain).2 296 = 100)⟩, (by decide : (296 : Word).toNat % 16 = 8), ready⟩, fun _ h => absurd rfl h, outside_code (by decide),
      fun _ h => (Nat.not_lt_zero _ (((onReal real).free (x := (300 : UInt64)) (show 1 ≤ 6 by decide)).1 h)).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ => rfl
  obtain ⟨t, run, back, has, -⟩ := (trust 300).answers _ _ _ call
  have stop {u : real.chip.S} (h : u.1.1.pc = 100) : ((linuxOn real).until 100).step u = none := ite_eq_left (c := (linuxOn real).BackAt 100 u) h
  have home : (runs 9 (try300 lowBytePlain)).1.pc = 100 := by decide +kernel
  have wrong : (runs 9 (try300 lowBytePlain)).1.r rax ≠ (44 : Word) := by decide +kernel
  have r' := one_end run (stop back) (reach_on_real real r (runFor_reaches (h := linux.until 100) 9 (try300 lowBytePlain)))
  have same : t = (((runs 9 (try300 lowBytePlain)).1, r), (runs 9 (try300 lowBytePlain)).2) := by
    refine r'.induct (motive := fun u => u = (((runs 9 (try300 lowBytePlain)).1, r), (runs 9 (try300 lowBytePlain)).2)) rfl ?_
    rintro v w es - st rfl
    exact nomatch (stop (u := (((runs 9 (try300 lowBytePlain)).1, r), (runs 9 (try300 lowBytePlain)).2)) home).symm.trans st
  have := Option.some.inj (has.words 0 (by decide : 0 < 1))
  rw [same] at this; exact wrong this

/-! So `c_code` lets the C compiler put a function around it that gives a whole register. The C stays the way anybody would write it. -/

c_code lowByte stack 0 := "uint8_t lowByte(uint64_t x) { return x; }"
c_code lowTwo stack 0 := "uint16_t lowTwo(uint64_t x) { return x; }"
c_code lowFour stack 0 := "uint32_t lowFour(uint64_t x) { return x; }"
c_code atMost64 stack 0 := "_Bool atMost64(uint64_t x, uint64_t y) { return x <= y; }"
c_code nextByte stack 0 := "uint8_t nextByte(uint8_t x) { return x + 1; }"
c_code withSign stack 0 := "uint64_t withSign(signed char x) { return x; }"

/-- Now it's `movzx eax, dil` and `ret`. That puts the zeros there. -/
example : lowByte.code = [0x40, 0x0f, 0xb6, 0xc7, 0xc3] := rfl

/-- Our own compiler makes the very same bytes, so here it's proved that the condition holds, on every real chip. -/
def lowByteToo (x : UInt64) : UInt8 := x.toUInt8Wrapping
compile_def lowByteToo
example : lowByteToo.code = lowByte.code := rfl
theorem lowByte_is_right (real : RealChip) (x : UInt64) : Returns (linuxOn real) lowByte.code x (lowByte x) := on_real real (lowByteToo.compiled x)

/-! `withSign` is about what goes in. Clang takes it for granted that a `signed char` comes with its sign in front, and ours come with zeros. Alone it would be `movsxd rax, edi`, which gives 255 for 255.
With the function around it, it's `movsx rax, dil`, and that looks only at the byte. -/
example : withSign.code = [0x48, 0x0f, 0xbe, 0xc7, 0xc3] := rfl

compile_def lowOnes trusting lowByte lowTwo lowFour
compile_def smallOnes trusting lowByte atMost64 nextByte withSign

/-! ## C with structures

Ours puts each number in a register of its own. C packs two `uint32_t` into one register, and a structure of three `uint64_t` goes on the stack. So the function around it gets the numbers one by one and lets C put
the structures together. Without that, `plusFive 40` was 40, and not 45. -/

c_code addTwo stack 0 := "struct two { uint32_t a, b; }; uint64_t addTwo(struct two t) { return (uint64_t)t.a + t.b; }"
c_code lineOf stack 0 := "typedef struct { uint64_t a, b, c; } line; uint64_t lineOf(line t) { return t.a * t.b + t.c; }"
c_code mixed stack 0 := "
  struct inside { uint64_t b; uint16_t c; };
  struct outside { uint8_t a; struct inside in; };
  uint64_t mixed(const struct outside t, uint64_t d, _Bool e) { return t.a + t.in.b * 3 + t.in.c * 5 + d * 7 + e; }"

/-- This is what a function of two numbers would be too: `mov ecx, esi`, `mov eax, edi`, `add rax, rcx` and `ret`. -/
example : addTwo.code = [0x89, 0xf1,  0x89, 0xf8,  0x48, 0x01, 0xc8,  0xc3] := rfl

compile_def plusFive trusting addTwo
compile_def structures trusting lineOf mixed

/-- A block as a structure: its size, and the address of the first box. -/
@[noinline] def startOf (b : @& Buf) (h : 0 < b.size) (_ : b.size < 2 ^ 64) : UInt8 := b.get 0 h
c_code startOf stack 0 := "struct block { uint64_t size; const uint8_t* address; }; uint8_t startOf(struct block b) { return b.address[0]; }"

/-! C has to take as many numbers as the Lean function has, and answer with as many. With one more, it would calculate with whatever is in that register. -/

@[noinline] def other (x : UInt64) : UInt64 := x
/-- error: This C gets 2 numbers, and 'Tests.X86.other' gets 1. An address counts as one, and a block as two: how long it is, and where it is. -/
#guard_msgs in
c_code other stack 0 := "uint64_t other(uint64_t x, uint64_t y) { return x + y; }"
/-- error: This C gets 0 numbers, and 'Tests.X86.other' gets 1. An address counts as one, and a block as two: how long it is, and where it is. -/
#guard_msgs in
c_code other stack 0 := "uint64_t other(void) { return 0; }"
/-- error: This C answers with 2 numbers, and 'Tests.X86.other' with 1. -/
#guard_msgs in
c_code other stack 0 := "struct two { uint64_t a, b; }; struct two other(uint64_t x) { return (struct two){x, x}; }"
/-- error: This C answers with 0 numbers, and 'Tests.X86.other' with 1. -/
#guard_msgs in
c_code other stack 0 := "void other(uint64_t x) { }"
/-- error: 'other' can get any number of things. So far C can only get a fixed number of them. -/
#guard_msgs in
c_code other stack 0 := "uint64_t other(uint64_t x, ...) { return x; }"
/-- error: 'other' gets a 'unsigned __int128'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those. -/
#guard_msgs in
c_code other stack 0 := "uint64_t other(unsigned __int128 x) { return x; }"
/-- error: 'other' gets a 'struct rows'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those. -/
#guard_msgs in
c_code other stack 0 := "struct rows { uint8_t* row[2]; }; uint64_t other(struct rows x) { return x.row[1] - x.row[0]; }"

/-! The number of numbers isn't enough. A part of a structure can also be of a kind that nothing here knows, and then there's an error too. -/

/-- error: 'other' gets a 'struct bits'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those. -/
#guard_msgs in
c_code other stack 0 := "struct bits { uint64_t low : 5; }; uint64_t other(struct bits x) { return x.low; }"
/--
error: 'other' answers with a 'struct bits'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, a double, an address, or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t.
-/
#guard_msgs in
c_code other stack 0 := "struct bits { uint64_t low : 5; }; struct bits other(uint64_t x) { return (struct bits){x}; }"
/--
error: 'other' answers with a 'union either'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, a double, an address, or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t.
-/
#guard_msgs in
c_code other stack 0 := "union either { uint64_t all; uint8_t low; }; union either other(uint64_t x) { return (union either){.low = x}; }"

/-! If C answers with a larger number than the Lean function, C itself makes it smaller, the way it always does. Here that's `movzx eax, dil` and `ret` again. -/
@[noinline] def lowAgain (x : UInt64) : UInt8 := x.toUInt8Wrapping
c_code lowAgain stack 0 := "uint64_t lowAgain(uint64_t x) { return x; }"
example : lowAgain.code = lowByte.code := rfl

/-! ## Other C that gets an error -/

/-- error: It has memory of its own (.bss). Nobody hands that over in a call, so the condition would be false. -/
#guard_msgs in
c_code other stack 0 := "uint64_t last[9]; uint64_t other(uint64_t x) { return x; }"
/-- error: There should be one function in it, called 'other', and this has 'another'. -/
#guard_msgs in
c_code other stack 0 := "uint64_t another(uint64_t x) { return x; } uint64_t other(uint64_t x) { return x; }"
/--
error: The C compiler says:
/code.c:1:39: error: unused variable 'y' [-Werror,-Wunused-variable]
    1 | uint64_t other(uint64_t x) { uint64_t y; return x; }
      |                                       ^
1 error generated.
-/
#guard_msgs in
c_code other stack 0 := "uint64_t other(uint64_t x) { uint64_t y; return x; }"
/-- error: That's more stack than a function may ask for. -/
#guard_msgs in
c_code other stack 2147483648 := "uint64_t other(uint64_t x) { return x; }"
/-- error: 'Tests.square' has machine code already. -/
#guard_msgs in
c_code square stack 0 := "uint64_t square(uint64_t x) { return x * x; }"

/-! ## What C can't answer with

Not everything can be cleared like that. If an answer is made of two numbers, C puts each in a register of its own only if they take 8 bytes each. For anything else, there's an error. -/

@[noinline] def bothOf (x : UInt64) : UInt64 × UInt8 := (x, x.toUInt8Wrapping)
/--
error: 'bothOf' answers with a 'struct two'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, a double, an address, or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t.
-/
#guard_msgs in
c_code bothOf stack 0 := "struct two { uint64_t x; uint8_t low; }; struct two bothOf(uint64_t x) { return (struct two){x, x}; }"
/--
error: 'bothOf' answers with a 'struct three'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, a double, an address, or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t.
-/
#guard_msgs in
c_code bothOf stack 0 := "struct three { uint64_t x, low, more; }; struct three bothOf(uint64_t x) { return (struct three){x, x, x}; }"
c_code bothOf stack 0 := "typedef struct { uint64_t x, low; } two; two bothOf(uint64_t x) { return (two){x, (uint8_t)x}; }"

@[noinline] def halfOf (x : UInt64) : UInt64 := x >>> 1
/-- error: 'halfOf' gets a 'float'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those. -/
#guard_msgs in
c_code halfOf stack 0 := "uint64_t halfOf(float x) { return (int)x; }"

/-! ## C with a lot of data of its own

This one takes 200,000 boxes of the stack in one step. Linux keeps a page of 4,096 boxes below every stack that nobody may touch, and stops whoever does. A step of 200,000 goes right over it. So `c_code` has
the C compiler touch the stack on its way down: `C.lean` has more about that. `NativeStack.lean` runs these very bytes where there isn't enough stack. -/

c_code roomy stack 200016 := "uint64_t roomy(uint64_t x) { uint8_t t[200000]; uint8_t* volatile p = t; p[8] = 77; return p[8] + x; }"

/-- It goes down 2,048 boxes at a time, and writes a 0 there each time, before it goes any further: `sub rsp, 2048`, `mov qword ptr [rsp], 0`, `cmp rsp, r11` and `jne` back to the first of them. -/
example : (roomy.code.drop 10).take 20 = [0x48, 0x81, 0xec, 0x00, 0x08, 0x00, 0x00,  0x48, 0xc7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00,  0x4c, 0x39, 0xdc,  0x75, 0xec] := rfl

/-! C can also go down later: when it hands over a big structure, it puts a copy of it on the stack. If some other call in the same function has more than six numbers, Clang used to go down for each call by itself, and
didn't touch the stack on the way to the copy. `c_code` tells it to go down for all calls at once, at the beginning. `NativeStack.lean` runs this one too. -/

c_code handsLots stack 200032 := "
  struct big { uint8_t t[100000]; };
  static __attribute__((noinline)) uint64_t sum(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f, uint64_t g, uint64_t h) { return a + b * c + d * e + f * g + h; }
  static __attribute__((noinline)) uint64_t get(uint64_t i, struct big b) { return b.t[i & 1023]; }
  uint64_t handsLots(uint64_t x) {
    struct big b;
    for (uint64_t i = 0; i < 1024; i++) { __asm__(\"\"); b.t[i] = 7; }
    return sum(x, 1, 2, 3, 4, 5, 6, 0) + get(x, b) + sum(1, 2, 3, 4, 5, 6, 7, x);
  }"

/-! The number after `stack` is somebody's word. But it can't be less than what the C compiler itself says that a function in there takes. -/

@[noinline] def tooDeep (x : UInt64) : UInt64 := x.wrappingAdd 77
/--
error: That's too little stack. The C compiler says that one function in there takes 2888 boxes for itself. If it calls others, those need some too, and 8 more for each call.
-/
#guard_msgs in
c_code tooDeep stack 0 := "uint64_t tooDeep(uint64_t x) { uint8_t t[3000]; uint8_t* volatile p = t; p[8] = 77; return p[8] + x; }"

/-! And `#cost` says what its numbers rest on. -/

/-- info: 'Tests.polynomial' costs 78 bytes of code, 32 boxes of stack, no new memory. That's proved if 'Tests.square' needs at most 0 boxes of stack. It's C, and that number is somebody's word, so nobody has proved it. -/
#guard_msgs in
#cost polynomial
/-- info: 'Tests.square' is C itself. Nobody has proved what it costs. -/
#guard_msgs in
#cost square

/-! A cost that somebody wrote down by hand isn't proved, whatever its name is. -/

def slow (x : UInt64) : UInt64 := x.wrappingAdd 1
def slow.cost (_ : UInt64) : Cost := ⟨1, 0, some 0⟩
/-- error: There's no x86-64 machine code of 'Tests.X86.slow'. -/
#guard_msgs in
#cost slow
def quick (x : UInt64) : UInt64 := x.wrappingAdd 1
def quick.code : List Byte := plusTen.code
theorem quick.compiled (x : UInt64) : Returns linux quick.code x (plusTen x) := plusTen.compiled x
def quick.cost (_ : UInt64) : Cost := ⟨1, 0, some 0⟩
theorem quick.cost_holds : True := trivial
/--
error: There's a 'Tests.X86.quick.cost', but it isn't what the claim about the machine code says, so somebody wrote it by hand. Only compile_def makes one that's proved.
-/
#guard_msgs in
#cost quick

/-! If a function's piece of the stack grows while it runs, the C compiler doesn't always touch all of it. And `stack` is one number for every argument. So there's an error. -/

@[noinline] def growing (x : UInt64) : UInt64 := x.wrappingAdd 77
/--
error: Its piece of the stack grows while it runs, like for an array with a size that isn't fixed. Then nobody can say beforehand how much it needs, and it could go past the end of the stack without anybody noticing. Give the array a fixed size.
-/
#guard_msgs in
c_code growing stack 4096 := "uint64_t growing(uint64_t x) { uint8_t t[x % 99 + 9]; uint8_t* volatile p = t; p[8] = 77; return p[8] + x; }"
/--
error: Its piece of the stack grows while it runs, like for an array with a size that isn't fixed. Then nobody can say beforehand how much it needs, and it could go past the end of the stack without anybody noticing. Give the array a fixed size.
-/
#guard_msgs in
c_code growing stack 65536 := "uint64_t growing(uint64_t x) { uint8_t* volatile p = __builtin_alloca_with_align(x % 99 + 9, 8 * 16384); p[8] = 77; return p[8] + x; }"

/-! ## A condition can be proved away

`square` is simple, and our compiler makes the very same bytes for it as the C compiler. So the proof that comes with ours is about the C too. Then nothing is left to trust. -/

def timesItself (x : UInt64) : UInt64 := x.wrappingMul x
compile_def timesItself
example : timesItself.code = square.code := rfl
theorem square_is_right (x : UInt64) : Returns linux square.code x (square x) := timesItself.compiled x

theorem polynomial_with_everything_proved (real : RealChip) (x : UInt64) : Returns (linuxOn real) polynomial.code x (polynomial x) 32 :=
  polynomial.compiled real (fun x => on_real real (square_is_right x)) x

/-! ## Why the condition is about `linuxOn real`

C also uses instructions that our description doesn't have. For `linux`, our own forty-nine instructions, the condition would be false for such C, because it has no meaning there. The
claim would be empty, and nobody would notice: the C is right. -/

@[noinline] def negative (x : UInt64) : UInt64 := x.wrappingNeg
c_code negative stack 0 := "uint64_t negative(uint64_t x) { return 0 - x; }"
/-- Seven bytes: `mov rax, rdi`, `neg rax` and `ret`. Our description of the chip doesn't know `neg`. -/
example : negative.code = [0x48, 0x89, 0xf8,  0x48, 0xf7, 0xd8,  0xc3] := rfl

def minusOne (x : UInt64) : UInt64 := negative (x.wrappingAdd 1)
compile_def minusOne trusting negative

theorem negative_gets_stuck_on_ours : ¬ ∀ x, Returns linux negative.code x (negative x) := by
  intro trust
  obtain ⟨t, run, back, -⟩ := (trust 5).answers _ _ _ (is_a_call_with_5 negative.code (by decide) 0 (by decide))
  have stop : (linux.until 100).step (runs 9 (tryFive negative.code)) = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs 9 (tryFive negative.code) := by
    refine ((one_end (runFor_reaches 9 _) stop run).induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  have back : t.1.pc = 100 := back
  rw [same] at back
  exact absurd back (by decide +kernel)

/-! A condition that no chip could meet would be as bad as a false one. Here is a chip that knows one instruction more, `neg rax`. On that chip, the C is proved right, and
then `minusOne` needs no trust at all. So this is the other way to use C: describe the instructions that it needs, and prove its machine code. -/

def IsNeg (c : Core) (m : Mem 64) : Prop := m c.pc = 0x48 ∧ m (c.pc + 1) = 0xf7 ∧ m (c.pc + 2) = 0xd8
instance (c : Core) (m : Mem 64) : Decidable (IsNeg c m) := by unfold IsNeg; infer_instance
def neg (c : Core) : Core := { c.set rax (0 - c.r rax) with pc := c.pc + 3 }

def knowsNeg : RealChip where
  Rest := Unit
  ready _ := True
  usual _ := false
  step := fun ((c, r), m) => if IsNeg c m then some ((neg c, r), m) else none
  reads := fun ((c, _), _) a => row c.pc 3 a
  writes _ _ := False
  notes := by
    rintro ⟨⟨c, r⟩, m⟩ t a st h
    dsimp only at st
    split at st <;> cases st; exact .inl h

private theorem high_ne : ∀ (h : BitVec 5) (l : BitVec 3), h = 0b10111#5 ∨ h = 0b01010#5 ∨ h = 0b01011#5 → (0xf7 : Byte) ≠ h ++ l := by decide +kernel
private theorem wide_ne : ∀ r b : Reg, (0x48 : Byte) ≠ Instr.front false r b := by decide +kernel

private theorem what_ne : ∀ what r : Reg, what = 6 ∨ what = 2 → (0xd8 : Byte) ≠ Instr.regs 3 what r := by decide +kernel

theorem neg_is_new {c : Core} {m : Mem 64} (is : IsNeg c m) : here c m = none := by
  obtain ⟨h0, h1, h2⟩ := is
  cases e : here c m with
  | none => rfl
  | some i =>
    have fits := (Instr.decode_iff _ i).1 (Option.filter_eq_some_iff.1 e).1
    have f0 : m c.pc = i.bytes[0]'(bytes_pos i) := by simpa using fits 0 (bytes_pos i)
    rw [h0] at f0
    cases i with
    | ret | jmp | jne | jae | toPoint | ofPoint | reckon | ask | order | ofWhole | toWhole => exact absurd f0 (by simp [Instr.bytes])
    | jmpReg s =>
      have f1 : m (c.pc + 1) = _ := fits 1 (by simp [Instr.bytes])
      rw [h1] at f1; simp [Instr.bytes] at f1
    | call => exact absurd f0 (by simp [Instr.bytes])
    | mov | add | sub | cmp | store | loadWord | storeWord | mul | and | or | xor | shl | shr | movne | movp | addNum | subNum | andNum | orNum | cmpNum | shlNum | shrNum =>
      have f1 : m (c.pc + 1) = _ := fits 1 (by simp [Instr.bytes])
      rw [h1] at f1; simp [Instr.bytes] at f1
    | num d | push d | pop d =>
      have f1 : m (c.pc + 1) = _ := fits 1 (by simp [Instr.bytes])
      rw [h1] at f1; simp only [Instr.bytes, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero] at f1
      exact (high_ne _ _ (by simp) f1).elim
    | div d | not d =>
      have f2 : m (c.pc + 2) = _ := fits 2 (by simp [Instr.bytes])
      rw [h2] at f2; simp only [Instr.bytes, List.getElem_cons_succ, List.getElem_cons_zero] at f2
      exact (what_ne _ _ (by simp) f2).elim
    | load d b | low d b | low32 b d =>
      simp only [Instr.bytes, List.cons_append, List.nil_append, List.getElem_cons_zero] at f0
      exact (wide_ne _ _ f0).elim

theorem negative_is_right (x : UInt64) : Returns (linuxOn knowsNeg) negative.code x (negative x) := by
  let K := onReal knowsNeg
  have go {place back : Word} {s : knowsNeg.chip.S} (call : Call (linuxOn knowsNeg) negative.code place back x s) :
      Path (linuxOn knowsNeg) (row place negative.code.length) (fun a => (Passed.memory x).Has a ∨ (linuxOn knowsNeg).Free x s.1 0 a)
        (fun a => row place negative.code.length a ∨ Passed.Lends x a ∨ (linuxOn knowsNeg).slip s.1 a) s
        ((((neg (s.1.1.exec s.2 (.mov rax rdi)).1).exec s.2 .ret).1, ()), s.2) := by
    obtain ⟨⟨c, ⟨⟩⟩, m⟩ := s
    have room : Room negative.code place (fun a => (Passed.memory x).Has a ∨ (linuxOn knowsNeg).Free x (c, ()) 0 a)
        (fun a => row place negative.code.length a ∨ Passed.Lends x a ∨ (linuxOn knowsNeg).slip (c, ()) a) :=
      ⟨fun _ h => .inl h, fun a h => h.elim (absurd rfl) fun h => (Nat.not_lt_zero _ ((K.free (x := x) (show 1 ≤ 6 by decide)).1 h)).elim⟩
    have l : Loaded asChip negative.code place c m := ⟨call.loaded, call.called.1.1, Nat.one_dvd _⟩
    have pc : c.pc = place := call.begins
    have sits (a b : List Byte) (part : List Byte) (e : negative.code = a ++ (part ++ b)) : Sits negative.code part a.length := ⟨a, b, e, rfl⟩
    obtain ⟨p₁, l₁⟩ := one_of K room (c := (c, ())) (m := m) (i := .mov rax rdi) (off := 0) (sits [] [0x48, 0xf7, 0xd8, 0xc3] _ rfl) (Nat.one_dvd _) l
      (pc.trans (BitVec.add_zero _).symm) trivial (fun _ h => h.elim) fun _ h => h.elim
    let c₁ := (c.exec m (.mov rax rdi)).1
    have pc₁ : c₁.pc = place + BitVec.ofNat 64 3 := congrArg (· + _) pc
    have byte (k : Nat) (hk : k < 4) : m (c₁.pc + BitVec.ofNat 64 k) = negative.code[3 + k]'(by show 3 + k < 7; omega) := by
      rw [pc₁, BitVec.add_assoc, ← BitVec.ofNat_add]; exact l.bytes (3 + k) (by show 3 + k < 7; omega)
    have near (a : Word) (h : row c₁.pc 3 a) : row place negative.code.length a := by
      obtain ⟨i, hi, rfl⟩ := of_row h
      rw [pc₁, BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by show 3 + i < 7; omega)
    have is : IsNeg c₁ m := ⟨by have h := byte 0 (by decide); rw [show c₁.pc + BitVec.ofNat 64 0 = c₁.pc from BitVec.add_zero _] at h; exact h, byte 1 (by decide), byte 2 (by decide)⟩
    have step {m' : Mem 64} (is : IsNeg c₁ m') : knowsNeg.chip.step ((c₁, ()), m') = some (((neg c₁, ()), m'), []) := by
      simp only [RealChip.chip, knowsNeg, hereIn_false, neg_is_new is, ite_eq_left is, Option.map_some]
    have again {m' : Mem 64} (same : ∀ a, row place negative.code.length a → m a = m' a) : IsNeg c₁ m' := by
      have at_ (k : Nat) (hk : k < 3) := same (c₁.pc + BitVec.ofNat 64 k) (near _ (in_row _ 3 k hk))
      have h0 : m c₁.pc = m' c₁.pc := by simpa using at_ 0 (by decide)
      exact ⟨h0 ▸ is.1, (at_ 1 (by decide)) ▸ is.2.1, (at_ 2 (by decide)) ▸ is.2.2⟩
    have fine : Fine (linuxOn knowsNeg) (row place negative.code.length) (fun a => (Passed.memory x).Has a ∨ (linuxOn knowsNeg).Free x (c, ()) 0 a)
        (fun a => row place negative.code.length a ∨ Passed.Lends x a ∨ (linuxOn knowsNeg).slip (c, ()) a) ((c₁, ()), m) := by
      refine ⟨near _ (by have := in_row c₁.pc 3 0 (by decide); simpa using this), by rw [step is]; rfl, ?_, ?_, ?_⟩
      · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a _
        cases (step (again fun a h => same a (.inr (.inl h)))).symm.trans st
        refine ⟨fun w => ?_, rfl⟩
        simp only [RealChip.chip, show knowsNeg.usual () = false from rfl, hereIn_false, neg_is_new (again fun a h => same a (.inr (.inl h)))] at w; exact w
      · intro a _ h
        simp only [RealChip.chip, show knowsNeg.usual () = false from rfl, hereIn_false, neg_is_new is] at h; exact .inr (.inl (near a h))
      · rintro ⟨_, m'⟩ ⟨rfl, same⟩
        exact .inr ⟨_, _, _, step is, step (again fun a h => same a (.inr (.inl h))), rfl, same⟩
    have l₂ : Loaded asChip negative.code place (neg c₁) m := ⟨l.bytes, l₁.fresh, Nat.one_dvd _⟩
    obtain ⟨p₃, -⟩ := one_of K room (c := (neg c₁, ())) (m := m) (i := .ret) (off := 6) (sits [0x48, 0x89, 0xf8, 0x48, 0xf7, 0xd8] [] _ rfl) (Nat.one_dvd _) l₂
      (by show c₁.pc + 3 = _; rw [pc₁, BitVec.add_assoc]; rfl) trivial (fun a h => .inr (.inr (.inr h))) fun _ h => h.elim
    exact (p₁.alone rfl).trans (.step fine (step is) (p₃.alone rfl))
  have home {place back : Word} {s : knowsNeg.chip.S} (call : Call (linuxOn knowsNeg) negative.code place back x s) :
      ((neg (s.1.1.exec s.2 (.mov rax rdi)).1).exec s.2 .ret).1.pc = back := call.called.1.2
  refine ⟨fun place back s call => ⟨_, ((go call).whole (home call) call.outside).1, home call, ⟨fun i hi => ?_, nofun, nofun⟩, fun _ _ _ => rfl, ⟨rfl, fun q hq => ?_⟩, trivial⟩,
    fun place back s call => ((go call).whole (home call) call.outside).2.1, fun _ h => absurd rfl h, rfl, .regs (by decide : 1 ≤ 6),
    fun place back s call => ((go call).whole (home call) call.outside).2.2, by decide, ⟨trivial, trivial⟩, trivial⟩
  · match i, hi with
    | 0, _ =>
      have : s.1.1.r rdi = x.toBitVec := Option.some.inj (call.argument.words 0 (by decide : 0 < 1))
      show some (0 - s.1.1.r rdi) = some (0 - x).toBitVec
      rw [this]; rfl
  · have : q ≠ rsp ∧ q ≠ rax := by constructor <;> rintro rfl <;> revert hq <;> decide
    exact (set_other _ _ this.1).trans ((set_other _ _ this.2).trans (set_other _ _ this.2))

/-- With the C proved, nothing is left to trust. -/
theorem minusOne_with_everything_proved (x : UInt64) : Returns (linuxOn knowsNeg) minusOne.code x (minusOne x) 32 :=
  minusOne.compiled knowsNeg negative_is_right x

/-! C can also count on something that no code of ours looks at. A register for numbers with a point has 128 bits, and `movq` clears the upper 64. Our description once left those alone. Then this C didn't keep its promise
there, though it's right on every chip, and a claim that trusts it would have said nothing. -/

/-- The upper half of a register that just got `x`. That's 0. -/
@[noinline] def upperHalf (_ : UInt64) : UInt64 := 0
c_code upperHalf stack 0 := "
  typedef uint64_t two __attribute__((vector_size(16)));
  uint64_t upperHalf(uint64_t x) {
    two v = {x, 0};
    __asm__(\"punpckhqdq %0, %0\" : \"+x\"(v));
    return v[0];
  }"

/-- A chip that knows one instruction more: `punpckhqdq xmm0, xmm0` copies the upper half of `xmm0` to the lower one. -/
def knowsUpper : RealChip where
  Rest := Unit
  ready _ := True
  usual _ := false
  step := fun ((c, r), m) => if m c.pc = 0x66 ∧ m (c.pc + 1) = 0x0f ∧ m (c.pc + 2) = 0x6d ∧ m (c.pc + 3) = 0xc0 then some (({ c.setPoint 0 (c.upper 0) with pc := c.pc + 4 }, r), m) else none
  reads := fun ((c, _), _) a => row c.pc 4 a
  writes _ _ := False
  notes := by
    rintro ⟨⟨c, r⟩, m⟩ t a st h
    dsimp only at st
    split at st <;> cases st; exact .inl h

/-- `n` steps on a real chip. -/
def runsOn (real : RealChip) : Nat → real.chip.S → real.chip.S
  | 0, s => s
  | n + 1, s => match real.chip.step s with
    | some (t, _) => runsOn real n t
    | none => s

/-- All the upper halves have a 7 in them when it gets called, and it comes back with 0. -/
example : let t := runsOn knowsUpper 4 (({ (tryReal upperHalf.code).1 with upper := fun _ => 7 }, ()), (tryReal upperHalf.code).2)
    t.1.1.pc = 100 ∧ t.1.1.r rax = 0 := by decide +kernel

/-- What's proved for our own description holds on every real chip, with no condition. So a proved function can sit next to C. -/
theorem nineTimes_on_every_chip (real : RealChip) (x : UInt64) : Returns (linuxOn real) nineTimes.code x (nineTimes x) 32 :=
  on_real real (nineTimes_compiled x)

end Tests.X86
