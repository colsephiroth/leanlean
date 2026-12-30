import Tests.Arm.Calls
import Tests.Refused

/-! Functions with several arguments, functions that choose, and functions that go around in circles, all the way from Lean to Arm code. They're the same functions as in
`Tests/X86/Choices.lean`. `StackCheats.lean` tries to get wrong code past the same promise. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## Numbers -/

/-- A number up to 65535 takes one instruction, and one up to 4294967295 takes two. -/
def plusMany (x : UInt64) : UInt64 := x.wrappingAdd 4294967295
compile_def plusMany for arm
example : plusMany.arm.code = assemble [.mov 10 65535, .movk 10 65535, .add 0 0 10, .ret 30] := by decide +kernel
example (x : UInt64) : Returns bare plusMany.arm.code x (plusMany x) := plusMany.arm.compiled x

/-! ## Several arguments -/

compile_def addThree for arm
theorem addThree_compiled (x y z : UInt64) : Returns bare addThree.arm.code (x, y, z) (addThree x y z) := addThree.arm.compiled x y z
compile_def copyByte for arm
theorem copyByte_compiled (from_ to : Buf) (i j : Nat) (hi : i < from_.size) (hj : j < to.size) (i_fits : i < 2 ^ 64) (j_fits : j < 2 ^ 64) :
    Returns bare copyByte.arm.code (Lent.mk from_, to, i, j) (copyByte from_ to i j hi hj) := copyByte.arm.compiled from_ to i j hi hj i_fits j_fits
compile_def sixNumbers for arm
compile_def turnsThemAround for arm
theorem turnsThemAround_compiled (a b c d e f : UInt64) :
    Returns bare turnsThemAround.arm.code (a, b, c, d, e, f) (f - e + d - c + b) 112 := turnsThemAround_eq a b c d e f ▸ turnsThemAround.arm.compiled a b c d e f

/-- Eight numbers fit in Arm's registers, and that goes for a call too. On x86-64 it's six. -/
@[noinline] def minusEach (a b c d e f g h : UInt64) : UInt64 := a.wrappingSub b |>.wrappingSub c |>.wrappingSub d |>.wrappingSub e |>.wrappingSub f |>.wrappingSub g |>.wrappingSub h
def callsWithEight (x : UInt64) : UInt64 :=
  (minusEach (x.wrappingAdd 7) (x.wrappingAdd 6) (x.wrappingAdd 5) (x.wrappingAdd 4) (x.wrappingAdd 3) (x.wrappingAdd 2) (x.wrappingAdd 1) x).wrappingAdd x
compile_def minusEach for arm
compile_def callsWithEight for arm
example (x : UInt64) : Returns bare callsWithEight.arm.code x (callsWithEight x) 80 := callsWithEight.arm.compiled x

/-! ## Choices -/

compile_def larger for arm

/-- Compare, and jump over the first answer if it isn't that one. Each side has its own `ret`. -/
example : larger.arm.code = assemble [.cmp 0 1, .bhs 3, .add 0 1 31, .ret 30, .ret 30] := by decide +kernel

/-- **Math:** for all x and y, calling the code with (x, y) always comes back, with max(x, y)

**English:** there's one claim for both ways through the code. Whoever reads it doesn't have to know that there are two. -/
theorem larger_compiled (x y : UInt64) : Returns bare larger.arm.code (x, y) (larger x y) := larger.arm.compiled x y

compile_def inOrder for arm
example (x y : UInt64) : Returns bare inOrder.arm.code (x, y) (min x y, max x y) := inOrder.arm.compiled x y
compile_def describe for arm
example (x : UInt64) : Returns bare describe.arm.code x (describe x) := describe.arm.compiled x
compile_def isLetter for arm
example (c : UInt8) : Returns bare isLetter.arm.code c (isLetter c) := isLetter.arm.compiled c
compile_def byteOr for arm
theorem byteOr_compiled (b : Buf) (i : Nat) (other : UInt8) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns bare byteOr.arm.code (Lent.mk b, i, other) (if h : i < b.size then b[i] else other) :=
  byteOr_eq b i other ▸ byteOr.arm.compiled b i other i_fits b_size_fits
compile_def maybe for arm
example (b : Buf) (h : 0 < b.size) (b_size_fits : b.size < 2 ^ 64) : Returns bare maybe.arm.code b (maybe b h) := maybe.arm.compiled b h b_size_fits
compile_def chooseThenWrite for arm
example (b : Buf) (x : UInt64) (h : 1 < b.size) : Returns bare chooseThenWrite.arm.code (b, x) (chooseThenWrite b x h) := chooseThenWrite.arm.compiled b x h

/-! ## Around in circles -/

compile_def gcd for arm

/-- **Math:** for all a, b < 2⁶⁴, calling the code with (a, b) always comes back, with gcd(a, b)

**English:** it's Lean's own `Nat.gcd` here, the one from the math library. The code finds it by taking the smaller number away from the bigger one, again and
again. It uses no stack at all, however long that takes.

**Goal:** this is what we want to be able to say about each function of Lean: these bytes do what the word means, and not only what we wrote down for it.

**If:**
- `a_fits`: `a` fits in a register. A `Nat` can be as large as you like, and a register can't.
- `b_fits`: `b` fits in a register too.

**Proof:** put two claims together. `gcd.arm.compiled` says that the code answers what our `gcd` says, and `gcd_eq` says that this is `Nat.gcd`.
-/
theorem gcd_compiled (a b : Nat) (a_fits : a < 2 ^ 64) (b_fits : b < 2 ^ 64) : Returns bare gcd.arm.code (a, b) (Nat.gcd a b) := gcd_eq a b ▸ gcd.arm.compiled a b a_fits b_fits

compile_def total for arm
theorem total_compiled (b : Buf) (sum : UInt64) (i : Nat) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns bare total.arm.code (Lent.mk b, sum, i) (total b sum i) := total.arm.compiled b sum i i_fits b_size_fits
compile_def equalFrom for arm
compile_def equal for arm
example (a b : Buf) (small : a.size < 2 ^ 64) (small' : b.size < 2 ^ 64) : Returns bare equal.arm.code (Lent.mk a, Lent.mk b) (equal a b small small') 80 :=
  equal.arm.compiled a b small small'
compile_def fill for arm
theorem fill_compiled (b : Buf) (i : Nat) (v : UInt8) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
    Returns bare fill.arm.code (b, i, v) (fill b i v) := fill.arm.compiled b i v i_fits b_size_fits
compile_def countDown for arm
example (x steps : UInt64) : Returns bare countDown.arm.code (x, steps) (countDown x steps) := countDown.arm.compiled x steps

/-! ### When it needs the stack -/

compile_def sumTo for arm

/-- **Math:** for every n < 2⁶⁴ with 16n < 2³¹, calling the code with n and 16n free boxes of stack always comes back, with sumTo(n)

**English:** 16 boxes for each call: `n`, and where to go back to. On x86-64 it's 32. And there have to be that many: `room` says that it's less than 2 GB. -/
theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 16 * n < 2 ^ 31) : Returns bare sumTo.arm.code n (sumTo n) (16 * n) := sumTo.arm.compiled n n_fits room

compile_def fib for arm
theorem fib_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns bare fib.arm.code n (fib n) (32 * n) := fib.arm.compiled n n_fits room
compile_def sumBoth for arm
theorem sumBoth_compiled (m n : Nat) (m_fits : m < 2 ^ 64) (n_fits : n < 2 ^ 64) (room : max (32 + 16 * m) (max (32 + 16 * n) 48) < 2 ^ 31) :
    Returns bare sumBoth.arm.code (m, n) (sumBoth m n) (max (32 + 16 * m) (max (32 + 16 * n) 48)) := sumBoth.arm.compiled m n m_fits n_fits room

c_code product for arm stack 0 := "uint64_t product(uint64_t x, uint64_t y) { return x * y; }"
compile_def factorial for arm trusting product
theorem factorial_compiled (real : RealChip) (trust : ∀ x y : UInt64, Returns (bareOn real) product.arm.code (x, y) (x * y)) (n : Nat) (n_fits : n < 2 ^ 64)
    (room : 16 * n + 32 < 2 ^ 31) : Returns (bareOn real) factorial.arm.code n (factorial n) (16 * n + 32) := factorial.arm.compiled real trust n n_fits room

c_code dots for arm stack 0 := "
  uint64_t dots(uint64_t a_size, const uint8_t* a, uint64_t b_size, const uint8_t* b, uint64_t n) {
    uint64_t sum = 0;
    for (uint64_t i = 0; i < n; i++) sum += (uint64_t)a[i] * b[i];
    return sum;
  }"
compile_def dotted for arm trusting dots
/-- info: 'Tests.dotted' trusts this code to do what it should, without a proof: Tests.dots -/
#guard_msgs in
#trusts dotted for arm

/-! ## `for` -/

compile_def totalFor for arm
theorem totalFor_compiled (b : Buf) (b_size_fits : b.size < 2 ^ 64) : Returns bare totalFor.arm.code (Lent.mk b) (totalFor b) 64 := totalFor.arm.compiled b b_size_fits
compile_def firstFew for arm
example (n : Nat) (x : UInt64) (n_fits : n < 2 ^ 64) : Returns bare firstFew.arm.code (n, x) (firstFew n x) 64 := firstFew.arm.compiled n x n_fits
compile_def countFirst for arm
example (b : Buf) (h : 0 < b.size) (b_size_fits : b.size < 2 ^ 64) : Returns bare countFirst.arm.code (Lent.mk b) (countFirst b h) 80 := countFirst.arm.compiled b h b_size_fits
compile_def fillFor for arm
example (b : Buf) (v : UInt8) (b_size_fits : b.size < 2 ^ 64) : Returns bare fillFor.arm.code (b, v) (fillFor b v) 80 := fillFor.arm.compiled b v b_size_fits

/-- A loop becomes a function of its own, with its own name for each kind of computer. So the same function can have code for both. -/
def sumsUp (n : Nat) (x : UInt64) : UInt64 := Id.run do
  let mut sum := x
  for _ in [0:n] do sum := sum.wrappingAdd x
  return sum
compile_def sumsUp
compile_def sumsUp for arm
example (n : Nat) (x : UInt64) (n_fits : n < 2 ^ 64) : Returns bare sumsUp.arm.code (n, x) (sumsUp n x) 64 := sumsUp.arm.compiled n x n_fits
example : sumsUp._for_1.code ≠ [] ∧ sumsUp.arm._for_1.arm.code ≠ [] := by decide

compile_def sumFrom for arm
compile_def checksumToo for arm
theorem checksumToo_compiled (b : Buf) (small : b.size < 2 ^ 64) : Returns bare checksumToo.arm.code (Lent.mk b) (checksum b small) 64 := checksumToo.arm.compiled b small

/-- info: 'Tests.checksumToo' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts checksumToo for arm

end Tests.Arm
