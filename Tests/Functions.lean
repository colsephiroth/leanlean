import LeanLean

/-! The design's functions, as normal Lean functions with normal proofs. -/

namespace Tests
open LeanLean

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

@[grind] def double (x : UInt64) : UInt64 := x.wrappingAdd x
theorem double_eq (x : UInt64) : double x = 2 * x := by grind

/-! `xs[i]`, `xs[i]?` and `xs[i]!` are Lean's own, and they mean what the design says. -/
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]? = some xs[i] ∧ xs[i]! = xs[i] := by simp [h]
example (xs : Array Nat) (i : Nat) (h : ¬ i < xs.size) : xs[i]? = none ∧ xs[i]! = default := by simp [h]

/-! ## More functions to compile -/

/-- It uses `double`, and a name for something on the way. -/
def quadruple (x : UInt64) : UInt64 :=
  let y := double x
  y.wrappingAdd y

def plusTen (x : UInt64) : UInt64 := x.wrappingAdd 10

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
  one {x y _} _ _ h _ mx my _ _ := by
    obtain ⟨⟨p⟩, v, own⟩ := x; obtain ⟨⟨q⟩, w, own'⟩ := y
    obtain rfl : p = q := (List.cons.inj h).1
    obtain rfl := Erased.out_inj (Ptr.holds_once (by decide) mx my)
    rfl

def Flag.raise (f : Flag) : Flag := { f with value := .mk 1, own := f.place.write f.own 1 }

/-! ## Functions that only look, and functions that look at their own memory and then write -/

/-- **Math:** first(b) = b₀

**English:** the first byte of a block that belongs to somebody else. -/
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

theorem first_eq (b : Buf) (h : 0 < b.size) : first b h = b.items.out[0] := Buf.getElem_eq b 0 h

/-- Any number of looks, one after the other. -/
def sumOfThree (b : @& Buf) (h : 2 < b.size) : UInt64 := b[0].toUInt64 + b[1].toUInt64 + b[2].toUInt64

/-- How long is it? That needs no look at memory at all. -/
def lengthOf (b : @& Buf) : UInt64 := .ofNatWrapping b.size

/-- `first` looks at the block, and then we look at it ourselves. After that it's still ours, so we can write. -/
def lendsThenWrites (b : Buf) (h : 2 < b.size) : Buf :=
  let x := first b (by omega)
  let y := b[2]
  b.set 0 (x.wrappingAdd y)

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
def countUp (b : Buf) (h : 0 < b.size) : Buf := b.set 0 (b[0].wrappingAdd 1)

/-- The compiler never heard of this one. A single byte, lent. -/
def Flag.isRaised (f : @& Flag) : UInt8 := f.place.read f.own

/-! ## Functions that call others

The compiler puts what a function does right where it's used. `@[noinline]` is Lean's own way to ask for a call instead. -/

@[noinline] def tripled (x : UInt64) : UInt64 := (x.wrappingAdd x).wrappingAdd x

/-- One call after the other. -/
@[noinline] def nineTimes (x : UInt64) : UInt64 := tripled (tripled x)
theorem nineTimes_eq (x : UInt64) : nineTimes x = 9 * x := by grind [nineTimes, tripled]

/-- Here `x` has to survive both calls. -/
def thirteenTimes (x : UInt64) : UInt64 := (tripled ((tripled x).wrappingAdd x)).wrappingAdd x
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
  c.set 1 (old.wrappingAdd (peek c (Nat.lt_of_succ_lt h))) h

theorem lendsInBetween_first (b : Buf) (h : 1 < b.size) : (lendsInBetween b h)[0]'(Nat.lt_of_succ_lt h) = 7 :=
  (Buf.getElem_set (mark b _) 1 0 _ h (Nat.lt_of_succ_lt h)).trans (Buf.getElem_set b 0 0 7 _ _)
theorem lendsInBetween_second (b : Buf) (h : 1 < b.size) : (lendsInBetween b h)[1]'h = b[0] + 7 :=
  (Buf.getElem_set (mark b _) 1 1 _ h h).trans (congrArg (b[0] + ·) (Buf.getElem_set b 0 0 7 (Nat.lt_of_succ_lt h) (Nat.lt_of_succ_lt h)))

/-- It was only lent the block, and lends it on. It also hands a byte that it loaded to a function on numbers. -/
def lendsItOn (b : @& Buf) (h : 1 < b.size) : UInt64 := (peek b (by omega)).toUInt64.wrappingAdd (tripled b[1].toUInt64)

/-! ### Two functions that are also there in C -/

@[noinline] def square (x : UInt64) : UInt64 := x.wrappingMul x

/-- The sum of all the bytes, from byte `i` on. -/
def sumFrom (b : @& Buf) (i : Nat) (sum : UInt8) : UInt8 := if h : i < b.size then sumFrom b (i + 1) (sum.wrappingAdd b[i]) else sum
termination_by b.size - i

/-- **Math:** Σ bᵢ mod 2⁸

**English:** the sum of all the bytes. A block as big as all of memory shows up as length 0, so C couldn't tell it from an empty one. That's why there's a
condition here: without it, no C code could do what this says. -/
@[noinline] def checksum (b : @& Buf) (_small : b.size < 2 ^ 64) : UInt8 := sumFrom b 0 0

/-- One function in C, and one that's proved. -/
def polynomial (x : UInt64) : UInt64 := (square (x.wrappingAdd 1)).wrappingAdd (tripled x)
theorem polynomial_eq (x : UInt64) : polynomial x = x * x + 5 * x + 1 := by grind [polynomial, square, tripled]

/-- Lend the block to C, and write down what it says. -/
def stamp (b : Buf) (h : 0 < b.size) (small : b.size < 2 ^ 64) : Buf := let sum := checksum b small; b.set 0 sum

/-! ## Several arguments -/

def addThree (x y z : UInt64) : UInt64 := (x.wrappingAdd y).wrappingAdd z

/-- Two blocks and two places: that's six numbers, as many as go in registers. One block is only lent, and the other one changes. -/
def copyByte (from_ : @& Buf) (to : Buf) (i j : Nat) (hi : i < from_.size) (hj : j < to.size) : Buf := to.set j from_[i]

/-- On Arm there's room for eight. -/
def addEight (a b c d e f g h : UInt64) : UInt64 := a.wrappingAdd b |>.wrappingAdd c |>.wrappingAdd d |>.wrappingAdd e |>.wrappingAdd f |>.wrappingAdd g |>.wrappingAdd h
/-- The byte at a place that nobody knows beforehand. -/
def byteAt (b : @& Buf) (i : Nat) (h : i < b.size) : UInt8 := b[i]

@[noinline] def sixNumbers (a b c d e f : UInt64) : UInt64 := ((a.wrappingSub b).wrappingAdd (c.wrappingSub d)).wrappingAdd (e.wrappingSub f)
/-- Every number has to go in another register than the one it's in. -/
def turnsThemAround (a b c d e f : UInt64) : UInt64 := (sixNumbers f e d c b a).wrappingAdd a
theorem turnsThemAround_eq (a b c d e f : UInt64) : turnsThemAround a b c d e f = f - e + d - c + b := by grind [turnsThemAround, sixNumbers]

/-! ## Choices -/

/-- **Math:** larger(x, y) = max(x, y) -/
@[noinline] def larger (x y : UInt64) : UInt64 := if x < y then y else x
theorem larger_eq (x y : UInt64) : (larger x y).toNat = max x.toNat y.toNat := by unfold larger; split <;> grind

/-- Two answers at once. -/
def inOrder (x y : UInt64) : UInt64 × UInt64 := (min x y, max x y)

def describe (x : UInt64) : UInt64 :=
  match x with
  | 0 => 10
  | 1 => 20
  | _ => x - 1

/-- A question with several parts. The second one only gets asked if it still matters. -/
def isLetter (c : UInt8) : Bool := 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122

/-- It asks if there is such a byte, and looks only then. -/
def byteOr (b : @& Buf) (i : Nat) (other : UInt8) : UInt8 := b[i]?.getD other
theorem byteOr_eq (b : Buf) (i : Nat) (other : UInt8) : byteOr b i other = if h : i < b.size then b[i] else other := by
  show Option.getD (if h : i < b.size then some b[i] else none) other = _; split <;> rfl

/-- On one side it changes the block, and on the other side it doesn't. -/
def maybe (b : Buf) (h : 0 < b.size) : Buf := if b.size = 3 then b else b.set 0 7

/-- The choice is made in the middle, and what comes after that is there for both sides. -/
def chooseThenWrite (b : Buf) (x : UInt64) (h : 1 < b.size) : Buf :=
  let v : UInt8 := if x < 10 then 1 else 2
  let c := if x = 3 then b.set 0 v else b
  c.set 1 v (by simp only [c]; split <;> exact h)

/-! ## Functions that call themselves -/

/-- The greatest number that divides both, the way Euclid did it. It calls itself in two places, and each time that's the last thing it does.

**Math:** gcd(0, b) = b, gcd(a, 0) = a, gcd(a, b) = gcd(a, b − a) if 0 < a < b, and gcd(a − b, b) if 0 < b ≤ a

**English:** take the smaller number away from the larger one, again and again, until one of them is 0. The other one is the answer.

**Goal:** Lean's source is full of functions that call themselves, and we need every kind of them to compile. This is the smallest one that calls itself in two places.

**Ways:**
- `a = 0`: the answer is `b`.
  Why: every number divides 0. So what divides both is what divides `b`, and the greatest of that is `b`.
- `b = 0`: the answer is `a`.
  Why: the same the other way around.
- `a < b`: it goes on with `a` and `b - a`.
  Why: a number that divides `a` and `b` also divides `b - a`, and the other way around. So the answer stays the same, and `a + b` gets smaller.
- `else`: it goes on with `a - b` and `b`.
  Why: the same with the two swapped. Here `b` is at most `a`, so `a - b` doesn't stop at 0 too early.

```lean
example : gcd 12 18 = 6 := by decide +kernel
example : gcd 0 5 = 5 := by decide +kernel
```
-/
def gcd (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b
/-- Our `gcd` is the one that everybody means.

**Math:** gcd(a, b) = Nat.gcd(a, b) for all a and b

**English:** our function gives the same as `Nat.gcd`, for any two numbers. That one comes with Lean, and people have proved there that it's the greatest number that divides both.

**Goal:** a claim about machine code only says that the code does what our function says. This one says that our function is right. Without it, a mistake in the function would become a proved mistake in the code.

**Proof:** go through the four ways that the function can go. Where it calls itself, the numbers are smaller, so we may count on the answer being right for those already.
- `case1`: if `a` is 0, both sides are `b`.
  Why: Lean's library knows that `Nat.gcd` gives `b` here too.
- `case2`: if `b` is 0, both sides are `a`.
  Why: the same the other way around.
- `case3`: if `a` is smaller, both sides are the answer for `a` and `b - a`.
  Why: `ih` says that ours is right for these two. And Lean's library knows that taking `a` away from `b` doesn't change the greatest number that divides both.
- `case4`: if `b` is at most `a`, both sides are the answer for `a - b` and `b`.
  Why: the same with the two swapped.
-/
theorem gcd_eq (a b : Nat) : gcd a b = Nat.gcd a b := by
  fun_induction gcd a b with
  | case1 => simp
  | case2 => simp
  | case3 a b _ _ h ih => rw [ih, Nat.gcd_sub_self_right (by omega)]
  | case4 a b _ _ h ih => rw [ih, Nat.gcd_sub_self_left (by omega)]

/-- All the bytes, one after the other. -/
def total (b : @& Buf) (sum : UInt64 := 0) (i : Nat := 0) : UInt64 :=
  if h : i < b.size then total b (sum.wrappingAdd b[i].toUInt64) (i + 1) else sum
termination_by b.size - i

def equalFrom (a b : @& Buf) (i : Nat) (same : a.size = b.size) : Bool := if h : i < a.size then a[i] == b[i] && equalFrom a b (i + 1) same else true
termination_by a.size - i
/-- Do two blocks have the same bytes in them? They could even be the same block. -/
def equal (a b : @& Buf) (_small : a.size < 2 ^ 64) (_small' : b.size < 2 ^ 64) : Bool := if h : a.size = b.size then equalFrom a b 0 h else false

/-- It changes the whole block, one byte each time around. -/
def fill (b : Buf) (i : Nat) (v : UInt8) : Buf := if h : i < b.size then fill (b.set i v) (i + 1) v else b
termination_by b.size - i

/-- It counts down with a machine number. That `x - 1` is smaller takes a word of proof here, because after 0 comes the biggest number. -/
def countDown (x steps : UInt64) : UInt64 := if x = 0 then steps else countDown (x - 1) (steps.wrappingAdd 1)
termination_by x.toNat
decreasing_by grind

/-- Something is left to do after it calls itself, so every call has to stay on the stack until the last one is done. -/
@[noinline] def sumTo (n : Nat) : UInt64 := match n with | 0 => 0 | n + 1 => (sumTo n).wrappingAdd (.ofNatWrapping (n + 1))
theorem sumTo_eq (n : Nat) : 2 * sumTo n = .ofNat n * (.ofNat n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, UInt64.wrappingAdd_eq, UInt64.ofNatWrapping_eq, UInt64.mul_add, ih, UInt64.ofNat_add]; grind

/-- It calls itself twice. -/
def fib (n : Nat) : UInt64 := match n with | 0 => 0 | 1 => 1 | n + 2 => (fib n).wrappingAdd (fib (n + 1))

/-- It calls a function whose stack depends on what it gets. -/
def sumBoth (m n : Nat) : UInt64 := larger (sumTo m) (sumTo n)

/-! ## C with several arguments

There's C for `product` and for `dots`. -/

@[noinline] def product (x y : UInt64) : UInt64 := x.wrappingMul y
def factorial (n : Nat) : UInt64 := match n with | 0 => 1 | n + 1 => product (.ofNatWrapping (n + 1)) (factorial n)

/-- a[0] · b[0] + … + a[n - 1] · b[n - 1] -/
@[noinline] def dots (a b : @& Buf) (n : Nat) (ha : n ≤ a.size) (hb : n ≤ b.size) : UInt64 := n.fold (fun i _ sum => sum.wrappingAdd (a[i].toUInt64.wrappingMul b[i].toUInt64)) 0
/-- As far as both of them go. -/
def dotted (a b : @& Buf) (_small : a.size < 2 ^ 64) (_small' : b.size < 2 ^ 64) : UInt64 :=
  if h : a.size ≤ b.size then dots a b a.size (Nat.le_refl _) h else dots a b b.size (by omega) (Nat.le_refl _)

/-! ## Small numbers in C

A number that's smaller than a register leaves a part of it over, and C may leave anything in there. Each of these is there in C, with the smallest type that fits. `lowOnes` and `smallOnes` use all
of the register of every answer, so they'd give something else than Lean if anything was left. -/

@[noinline] def lowByte (x : UInt64) : UInt8 := x.toUInt8Wrapping
@[noinline] def lowTwo (x : UInt64) : UInt16 := x.toUInt16Wrapping
@[noinline] def lowFour (x : UInt64) : UInt32 := x.toUInt32Wrapping
@[noinline] def atMost64 (x y : UInt64) : Bool := x ≤ y
/-- The byte after this one, and after 255 comes 0. -/
@[noinline] def nextByte (x : UInt8) : UInt8 := x.wrappingAdd 1
/-- A byte as a number with a sign, in 64 bits: 255 stands for -1, and that's 2⁶⁴ - 1 here. -/
@[noinline] def withSign (x : UInt8) : UInt64 := if x < 128 then x.toUInt64 else x.toUInt64 ||| 0xffffffffffffff00
/-- The C for this one has 200,000 boxes of its own, far more than it needs. -/
@[noinline] def roomy (x : UInt64) : UInt64 := x.wrappingAdd 77
/-- The C for this one hands a structure of 100,000 boxes to another function. -/
@[noinline] def handsLots (x : UInt64) : UInt64 := (x.wrappingAdd x).wrappingAdd 120
/-- For these, C gets the numbers in structures. -/
@[noinline] def addTwo (p : UInt32 × UInt32) : UInt64 := p.1.toUInt64.wrappingAdd p.2.toUInt64
@[noinline] def lineOf (a b c : UInt64) : UInt64 := (a.wrappingMul b).wrappingAdd c
@[noinline] def mixed (a : UInt8) (b : UInt64) (c : UInt16) (d : UInt64) (e : Bool) : UInt64 := (a.toUInt64.wrappingAdd (b.wrappingMul 3)).wrappingAdd ((c.toUInt64.wrappingMul 5).wrappingAdd ((d.wrappingMul 7).wrappingAdd e.toUInt64))

def lowOnes (x : UInt64) : UInt64 :=
  ((lowByte x).toUInt64.wrappingMul 3).wrappingAdd (((lowTwo x).toUInt64.wrappingMul 5).wrappingAdd ((lowFour x).toUInt64.wrappingMul 7))
def plusFive (x : UInt64) : UInt64 := addTwo (x.toUInt32Wrapping, 5)
def structures (x y : UInt64) : UInt64 := (lineOf x 3 y).wrappingAdd (mixed 200 x 60000 y true)
def smallOnes (x y : UInt64) : UInt64 :=
  ((atMost64 x y).toUInt64.wrappingMul 11).wrappingAdd (((nextByte (lowByte y)).toUInt64.wrappingMul 13).wrappingAdd (withSign (lowByte y)))

/-! ## `for`

Lean's own loops. -/

def totalFor (b : @& Buf) : UInt64 := Id.run do
  let mut sum := 0
  for h : i in [0:b.size] do
    sum := sum.wrappingAdd b[i].toUInt64
  return sum

/-- `break`, `continue`, and two things that change on the way. -/
def firstFew (n : Nat) (x : UInt64) : UInt64 := Id.run do
  let mut sum := 0
  let mut last := x
  for i in 0...n do
    if i = 7 then break
    sum := sum.wrappingAdd last
    if i = 3 then continue
    last := last.wrappingAdd 1
  return sum

/-- How often is the first byte in there? -/
def countFirst (b : @& Buf) (h : 0 < b.size) : UInt64 := Id.run do
  let first := b[0]
  let mut count := 0
  for h : i in [0:b.size] do
    if b[i] = first then count := count.wrappingAdd 1
  return count

def fillFor (b : Buf) (v : UInt8) : Buf := Id.run do
  let mut b := b
  for i in [0:b.size] do
    if h : i < b.size then b := b.set i v
  return b

/-! ## The checksum again, without C -/

/-- The same as `checksum`. That one is there in C, and this one gets compiled from here. -/
def checksumToo (b : @& Buf) (_small : b.size < 2 ^ 64) : UInt8 := sumFrom b 0 0
theorem checksumToo_eq (b : Buf) (small : b.size < 2 ^ 64) : checksumToo b small = checksum b small := rfl

end Tests
