import Tests.X86.CallsC
import Tests.Refused

/-! Functions with several arguments, functions that choose, and functions that go around in circles, all the way from Lean to the bytes. `LoopCheats.lean` tries to get wrong code
past the same promise. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## Several arguments -/

compile_def addThree

/-- **Math:** for all x, y and z, calling the code with (x, y, z) always comes back, with addThree(x, y, z)

**English:** `x` is in `rdi`, `y` in `rsi` and `z` in `rdx`, as Linux wants it, and the answer is in `rax`. -/
theorem addThree_compiled (x y z : UInt64) : Returns linux addThree.code (x, y, z) (addThree x y z) := addThree.compiled x y z
example : addThree.code = assemble [.mov rax rdi, .add rax rsi, .add rax rdx, .ret] := rfl

compile_def copyByte
/-- One block is lent, and the other one is the function's own for a while. The promise says for both of them what may happen: nothing at all to the first one, and
nothing outside the second one. -/
theorem copyByte_compiled (from_ to : Buf) (i j : Nat) (hi : i < from_.size) (hj : j < to.size) (i_fits : i < 2 ^ 64) (j_fits : j < 2 ^ 64) :
    Returns linux copyByte.code (Lent.mk from_, to, i, j) (copyByte from_ to i j hi hj) := copyByte.compiled from_ to i j hi hj i_fits j_fits

compile_def sixNumbers
compile_def turnsThemAround
theorem turnsThemAround_compiled (a b c d e f : UInt64) :
    Returns linux turnsThemAround.code (a, b, c, d, e, f) (f - e + d - c + b) 104 := turnsThemAround_eq a b c d e f ▸ turnsThemAround.compiled a b c d e f

/-! ## Choices -/

compile_def larger

/-- Compare, and jump over the first answer if it isn't that one. Each side has its own `ret`. -/
example : larger.code = assemble [.cmp rdi rsi, .jae 4, .mov rax rsi, .ret, .mov rax rdi, .ret] := by decide +kernel

/-- **Math:** for all x and y, calling the code with (x, y) always comes back, with max(x, y)

**English:** there's one claim for both ways through the code. Whoever reads it doesn't have to know that there are two. -/
theorem larger_compiled (x y : UInt64) : Returns linux larger.code (x, y) (larger x y) := larger.compiled x y

compile_def inOrder
example (x y : UInt64) : Returns linux inOrder.code (x, y) (min x y, max x y) := inOrder.compiled x y
compile_def describe
example (x : UInt64) : Returns linux describe.code x (describe x) := describe.compiled x
compile_def isLetter
example (c : UInt8) : Returns linux isLetter.code c (isLetter c) := isLetter.compiled c

compile_def byteOr
/-- Two conditions: the index and the length have to fit in a register, because the code compares them there. A length of 2⁶⁴ would look like 0. -/
theorem byteOr_compiled (b : Buf) (i : Nat) (other : UInt8) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns linux byteOr.code (Lent.mk b, i, other) (if h : i < b.size then b[i] else other) :=
  byteOr_eq b i other ▸ byteOr.compiled b i other i_fits b_size_fits

compile_def maybe
example (b : Buf) (h : 0 < b.size) (b_size_fits : b.size < 2 ^ 64) : Returns linux maybe.code b (maybe b h) := maybe.compiled b h b_size_fits
compile_def chooseThenWrite
example (b : Buf) (x : UInt64) (h : 1 < b.size) : Returns linux chooseThenWrite.code (b, x) (chooseThenWrite b x h) := chooseThenWrite.compiled b x h

/-! ## Around in circles

The claim says that the code always comes back. For these, that rests on the proof that Lean asked for when the function was written: something gets smaller each time. -/

compile_def gcd

/-- **Math:** for all a, b < 2⁶⁴, calling the code with (a, b) always comes back, with gcd(a, b)

**English:** it's Lean's own `Nat.gcd` here, the one from the math library. The code finds it by taking the smaller number away from the bigger one, again and
again. It uses no stack at all, however long that takes.

**Goal:** this is what we want to be able to say about each function of Lean: these bytes do what the word means, and not only what we wrote down for it.

**If:**
- `a_fits`: `a` fits in a register. A `Nat` can be as large as you like, and a register can't.
- `b_fits`: `b` fits in a register too.

**Proof:** put two claims together. `gcd.compiled` says that the code answers what our `gcd` says, and `gcd_eq` says that this is `Nat.gcd`.

**Refuses:**
- `forgets_the_zero`: the same code without the two questions about 0. It's right for nearly all numbers, but with a 0 it goes around forever, and the claim says that it always comes back.
-/
theorem gcd_compiled (a b : Nat) (a_fits : a < 2 ^ 64) (b_fits : b < 2 ^ 64) : Returns linux gcd.code (a, b) (Nat.gcd a b) := gcd_eq a b ▸ gcd.compiled a b a_fits b_fits

compile_def total
theorem total_compiled (b : Buf) (sum : UInt64) (i : Nat) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns linux total.code (Lent.mk b, sum, i) (total b sum i) := total.compiled b sum i i_fits b_size_fits

compile_def equalFrom
compile_def equal
example (a b : Buf) (small : a.size < 2 ^ 64) (small' : b.size < 2 ^ 64) : Returns linux equal.code (Lent.mk a, Lent.mk b) (equal a b small small') 80 :=
  equal.compiled a b small small'

compile_def fill
theorem fill_compiled (b : Buf) (i : Nat) (v : UInt8) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns linux fill.code (b, i, v) (fill b i v) := fill.compiled b i v i_fits b_size_fits
compile_def countDown
example (x steps : UInt64) : Returns linux countDown.code (x, steps) (countDown x steps) := countDown.compiled x steps

/-! ### When it needs the stack

Each call that isn't done yet keeps something on the stack. How many there are depends on the argument, so the claim can't say it with one number. It uses what gets
smaller: that's an upper bound for how deep it goes. -/

compile_def sumTo

/-- **Math:** for every n < 2⁶⁴ with 32n < 2³¹, calling the code with n and 32n free boxes of stack always comes back, with sumTo(n)

**English:** 32 boxes for each call. And there have to be that many: `room` says that it's less than 2 GB. Without that line, the claim would be about calls that nobody can
make. -/
theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns linux sumTo.code n (sumTo n) (32 * n) := sumTo.compiled n n_fits room

compile_def fib
/-- It calls itself twice, but not at the same time. So the stack is the same as if it did that once. -/
theorem fib_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns linux fib.code n (fib n) (32 * n) := fib.compiled n n_fits room

compile_def sumBoth
/-- And a function that calls one like that says so too: `32 * m` for the first call, `32 * n` for the second one, and a bit for itself. -/
theorem sumBoth_compiled (m n : Nat) (m_fits : m < 2 ^ 64) (n_fits : n < 2 ^ 64) (room : max (32 + 32 * m) (max (32 + 32 * n) 48) < 2 ^ 31) :
    Returns linux sumBoth.code (m, n) (sumBoth m n) (max (32 + 32 * m) (max (32 + 32 * n) 48)) := sumBoth.compiled m n m_fits n_fits room

/-! ## C with several arguments

The C compiler puts them in the same registers, because it goes by the same rules. -/

c_code product stack 0 := "uint64_t product(uint64_t x, uint64_t y) { return x * y; }"
c_code dots stack 0 := "
  uint64_t dots(uint64_t a_size, const uint8_t* a, uint64_t b_size, const uint8_t* b, uint64_t n) {
    uint64_t sum = 0;
    for (uint64_t i = 0; i < n; i++) sum += (uint64_t)a[i] * b[i];
    return sum;
  }"

compile_def factorial trusting product
/-- **Math:** (∀x y, product.code comes back from (x, y) with x · y) ⇒ (∀n < 2⁶⁴ with 32n + 32 < 2³¹, factorial.code comes back from n with factorial(n))

**English:** if the C multiplies, then this is right for every `n`, however often it calls the C on the way. -/
theorem factorial_compiled (real : RealChip) (trust : ∀ x y : UInt64, Returns (linuxOn real) product.code (x, y) (x * y)) (n : Nat) (n_fits : n < 2 ^ 64)
    (room : 32 * n + 32 < 2 ^ 31) : Returns (linuxOn real) factorial.code n (factorial n) (32 * n + 32) := factorial.compiled real trust n n_fits room

compile_def dotted trusting dots
/-- info: 'Tests.dotted' trusts this code to do what it should, without a proof: Tests.dots -/
#guard_msgs in
#trusts dotted

/-! ## `for` -/

compile_def totalFor
theorem totalFor_compiled (b : Buf) (b_size_fits : b.size < 2 ^ 64) : Returns linux totalFor.code (Lent.mk b) (totalFor b) 56 := totalFor.compiled b b_size_fits
compile_def firstFew
example (n : Nat) (x : UInt64) (n_fits : n < 2 ^ 64) : Returns linux firstFew.code (n, x) (firstFew n x) 56 := firstFew.compiled n x n_fits
compile_def countFirst
example (b : Buf) (h : 0 < b.size) (b_size_fits : b.size < 2 ^ 64) : Returns linux countFirst.code (Lent.mk b) (countFirst b h) 64 := countFirst.compiled b h b_size_fits
compile_def fillFor
example (b : Buf) (v : UInt8) (b_size_fits : b.size < 2 ^ 64) : Returns linux fillFor.code (b, v) (fillFor b v) 64 := fillFor.compiled b v b_size_fits

/-! ## The checksum, without trust

`CallsC.lean` has the same checksum in C. There, the claim about `stamp` needs a condition: that the C does what it should. Nobody has proved that. This one was a Lean function
all along, and now it's compiled from that, so there's nothing to trust. -/

compile_def sumFrom
compile_def checksumToo
theorem checksumToo_compiled (b : Buf) (small : b.size < 2 ^ 64) : Returns linux checksumToo.code (Lent.mk b) (checksum b small) 56 := checksumToo.compiled b small

/-- info: 'Tests.checksumToo' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts checksumToo

/-- So the condition that `stamp` had can be met, with other bytes. -/
theorem checksum_can_be_proved : ∃ code, ∀ (b : Buf) (small : b.size < 2 ^ 64), Returns linux code (Lent.mk b) (checksum b small) 56 := ⟨_, checksumToo_compiled⟩

/-! ## None of this is empty

A claim about a call is worth something only if there is such a call. Here's one with two numbers, and one that needs stack. -/

theorem larger_can_be_called (x y : UInt64) : Call linux larger.code 0 100 (x, y) (callWith larger.code x.toBitVec y.toBitVec) := by
  refine ⟨testMem_loaded (by decide), rfl, ⟨?_, nofun, nofun⟩, slip_is_right (by decide) _ _, fun _ h => absurd rfl h, outside_code (by decide), fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  intro i hi
  match i, hi with | 0, _ | 1, _ => rfl

theorem sumTo_can_be_called : Call linux sumTo.code 0 100 (3 : Nat) (callWith sumTo.code 3 0) 96 := by
  refine ⟨testMem_loaded (by decide), rfl, ⟨?_, nofun, nofun⟩, slip_is_right (by decide) _ _, fun _ h => absurd rfl h, outside_code (by decide), fun a h => ?_, fun _ _ => trivial, trivial⟩
  · intro i hi
    match i, hi with | 0, _ => rfl
  · have h := (onLinux.free (x := (3 : Nat)) (show 1 ≤ 6 by decide)).1 h
    have h : (a - (300 - BitVec.ofNat 64 96)).toNat < 96 := h
    refine ⟨fun h' => ?_, (fun ⟨_, h, _⟩ => nomatch h), fun h' => ?_, fun h => h rfl⟩
    · have h' : (a - 0).toNat < sumTo.code.length := h'
      rw [show sumTo.code.length = 60 by decide +kernel] at h'
      rw [BitVec.toNat_sub] at h h'; simp at h h'; omega
    · have h' : (a - 300).toNat < 8 := h'
      rw [BitVec.toNat_sub] at h h'; simp at h h'; omega

end Tests.X86
