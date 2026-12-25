import Leanlean

/-! The page's functions, as normal Lean functions with normal proofs. -/

namespace Tests
open Leanlean

def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

/-! `bad` wants the changed block and the original, but there's only one block. Lean says so at the second `b`. -/

/--
@ +1:62...63
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs (positions := true) in
def bad (b : Buf) (h : 0 < b.size) : Buf × Buf := (b.set 0 7, b)

/-- Math: good(b) = b[0 ↦ 7] -/
theorem good_items (b : Buf) (h : 0 < b.size) : (good b h).items.out = b.items.out.set 0 7 := Buf.items_set b 0 7 h

/-- The first item is 7, and the others are what they were. -/
theorem good_first (b : Buf) (h : 0 < b.size) : (good b h).items.out[0] = 7 := by
  simp only [good, Buf.getElem_items_set]; rfl
theorem good_others (b : Buf) (h : 0 < b.size) (i : Nat) (hi : i < b.size) (ne : i ≠ 0) :
    (good b h).items.out[i] = b.items.out[i] := by
  simp only [good, Buf.getElem_items_set, Ne.symm ne]; rfl

@[grind] def double (x : UInt64) : UInt64 := x + x
theorem double_eq (x : UInt64) : double x = 2 * x := by grind

/-! `xs[i]`, `xs[i]?` and `xs[i]!` are Lean's own, and they mean what the page says. -/
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]? = some xs[i] ∧ xs[i]! = xs[i] := by simp [h]
example (xs : Array Nat) (i : Nat) (h : ¬ i < xs.size) : xs[i]? = none ∧ xs[i]! = default := by simp [h]

/-- `CompiledRight` accepts a program that always says "out of memory". So a function that needs no memory, like `double`, gets
the stronger promise, `Returns`. -/
theorem always_giving_up_passes (f : UInt64 → UInt64) : CompiledRight (fun _ => .outOfMemory) f := fun _ => .inr rfl

/-- A wrong answer never passes. -/
theorem wrong_answer_fails (f : UInt64 → UInt64) (x y : UInt64) (ne : y ≠ f x) : ¬ CompiledRight (fun _ => .ok y) f := by
  intro h; rcases h x with h | h <;> simp_all

/-! ## More functions to compile -/

/-- It uses `double`, and a name for something on the way. -/
def quadruple (x : UInt64) : UInt64 :=
  let y := double x
  y + y

def plusTen (x : UInt64) : UInt64 := x + 10

/-- It uses `good`, and then changes three more bytes. The last one is too far for a single instruction. -/
def four (b : Buf) (h : 5000 < b.size) : Buf :=
  let c := good b (by omega)
  have hc : c.size = b.size := rfl
  ((c.set 1 8 (by omega)).set 4095 9 (by simp; omega)).set 5000 10 (by simp; omega)

/-- Nothing to do. -/
def same (b : Buf) : Buf := b

/-! ### A piece of your own

The compiler never heard of this one. It's a byte with a permission, and that's enough. -/

structure Flag where
  place : Ptr UInt8
  value : Erased UInt8
  own   : Owns place value

noncomputable instance : Passed Flag where
  words f := [f.place.addr]
  memory f := f.place.holds f.value.out

def Flag.raise (f : Flag) : Flag := { f with value := .mk 1, own := f.place.write f.own 1 }

/-! ## Functions that only look, and functions that look at their own memory and then write -/

/-- **Math:** first(b) = b₀

**English:** the first byte of a block that belongs to somebody else. -/
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

theorem first_eq (b : Buf) (h : 0 < b.size) : first b h = b.items.out[0] := Buf.getElem_eq b 0 h

/-- Any number of looks, one after the other. -/
def sumOfThree (b : @& Buf) (h : 2 < b.size) : UInt64 := b[0].toUInt64 + b[1].toUInt64 + b[2].toUInt64

/-- How long is it? That needs no look at memory at all. -/
def lengthOf (b : @& Buf) : UInt64 := .ofNat b.size

/-- `first` looks at the block, and then we look at it ourselves. After that it's still ours, so we can write. -/
def lendsThenWrites (b : Buf) (h : 2 < b.size) : Buf :=
  let x := first b (by omega)
  let y := b[2]
  b.set 0 (x + y)

/-- It has to load both bytes before it stores the first one. -/
def swapTwo (b : Buf) (h : 1 < b.size) : Buf :=
  let x := b[0]
  let y := b[1]
  (b.set 0 y).set 1 x

theorem swapTwo_swaps (b : Buf) (h : 1 < b.size) :
    (swapTwo b h)[0]'(Nat.lt_of_succ_lt h) = b[1] ∧ (swapTwo b h)[1]'h = b[0] := by
  have h0 : 0 < b.size := by omega
  constructor
  · exact (Buf.getElem_set (b.set 0 b[1]) 1 0 b[0] h h0).trans (Buf.getElem_set b 0 0 b[1] h0 h0)
  · exact Buf.getElem_set (b.set 0 b[1]) 1 1 b[0] h h

/-- Look and write in one line, the way you'd write it. -/
def countUp (b : Buf) (h : 0 < b.size) : Buf := b.set 0 (b[0] + 1)

/-- The compiler never heard of this one. A single byte, lent. -/
def Flag.isRaised (f : @& Flag) : UInt8 := f.place.read f.own

/-! ## Functions that call others

The compiler puts what a function does right where it's used. `@[noinline]` is Lean's own way to ask for a call instead. -/

@[noinline] def tripled (x : UInt64) : UInt64 := x + x + x

/-- One call after the other. -/
@[noinline] def nineTimes (x : UInt64) : UInt64 := tripled (tripled x)
theorem nineTimes_eq (x : UInt64) : nineTimes x = 9 * x := by grind [nineTimes, tripled]

/-- Here `x` has to survive both calls. -/
def thirteenTimes (x : UInt64) : UInt64 := tripled (tripled x + x) + x
theorem thirteenTimes_eq (x : UInt64) : thirteenTimes x = 13 * x := by grind [thirteenTimes, tripled]

/-- It calls a function that calls a function. -/
def eightyOneTimes (x : UInt64) : UInt64 := nineTimes (nineTimes x)
theorem eightyOneTimes_eq (x : UInt64) : eightyOneTimes x = 81 * x := by grind [eightyOneTimes, nineTimes, tripled]

@[noinline] def peek (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]
@[noinline] def mark (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

/-- It owns the block. It lends it to `peek`, hands it over to `mark` and gets it back, lends it once more, and writes to it itself. So there are two
loans, and each of them starts and ends in the middle. -/
def lendsInBetween (b : Buf) (h : 1 < b.size) : Buf :=
  let old := peek b (by omega)
  let c := mark b (by omega)
  c.set 1 (old + peek c (Nat.lt_of_succ_lt h)) h

theorem lendsInBetween_first (b : Buf) (h : 1 < b.size) : (lendsInBetween b h)[0]'(Nat.lt_of_succ_lt h) = 7 :=
  (Buf.getElem_set (mark b _) 1 0 _ h (Nat.lt_of_succ_lt h)).trans (Buf.getElem_set b 0 0 7 _ _)
theorem lendsInBetween_second (b : Buf) (h : 1 < b.size) : (lendsInBetween b h)[1]'h = b[0] + 7 :=
  (Buf.getElem_set (mark b _) 1 1 _ h h).trans (congrArg (b[0] + ·) (Buf.getElem_set b 0 0 7 (Nat.lt_of_succ_lt h) (Nat.lt_of_succ_lt h)))

/-- It was only lent the block, and lends it on. It also hands a byte that it loaded to a function on numbers. -/
def lendsItOn (b : @& Buf) (h : 1 < b.size) : UInt64 := (peek b (by omega)).toUInt64 + tripled b[1].toUInt64

/-! ### Two functions that are also there in C -/

@[noinline] def square (x : UInt64) : UInt64 := x * x

/-- The sum of all the bytes, from byte `i` on. -/
def sumFrom (b : @& Buf) (i : Nat) (sum : UInt8) : UInt8 := if h : i < b.size then sumFrom b (i + 1) (sum + b[i]) else sum
termination_by b.size - i

/-- **Math:** Σ bᵢ mod 2⁸

**English:** the sum of all the bytes. A block as big as all of memory shows up as length 0, so C couldn't tell it from an empty one. That's why there's a
condition here: without it, no C code could do what this says. -/
@[noinline] def checksum (b : @& Buf) (_small : b.size < 2 ^ 64) : UInt8 := sumFrom b 0 0

/-- One function in C, and one that's proved. -/
def polynomial (x : UInt64) : UInt64 := square (x + 1) + tripled x
theorem polynomial_eq (x : UInt64) : polynomial x = x * x + 5 * x + 1 := by grind [polynomial, square, tripled]

/-- Lend the block to C, and write down what it says. -/
def stamp (b : Buf) (h : 0 < b.size) (small : b.size < 2 ^ 64) : Buf := let sum := checksum b small; b.set 0 sum

end Tests
