import Tests.X86.Points
import LeanLean

/-! What a claim looks like for a function on numbers with a decimal point, and what it asks of the chip. -/

namespace Tests.Points
open LeanLean Compile LeanLean.X86

/-- **Math:** Returns(code, (x, y), √(x² + y²)), rounded in each step the way Lean says, for all x and y, on every chip that has the usual setting -/
theorem far_compiled (real : RealChip) (points : real.Points) (x y : Float) : Returns (linuxOn real) far.code (x, y) (far x y) 48 := far.compiled real points x y

/-- **Math:** words(x) = [bits(x)]

**English:** such a number goes in and out as its 64 bits, in an ordinary register. -/
theorem in_registers (x : Float) : Passed.words 64 x = [x.toBits.toBitVec] := rfl

/-- **Math:** usual(r) for every state r that a program can be in

**English:** that's all the condition says. The chip rounds to the nearest number, it calculates with very small numbers too, and it doesn't stop at a result that isn't exact. -/
theorem what_it_asks (real : RealChip) : real.Points = ∀ r, real.ready r → real.usual r = true := rfl

/-! `#trusts` says so too. There's no code in there that nobody has proved. -/

/--
info: 'Tests.Points.far' trusts no other code.
The proof is about calls where this holds:
- `real.Points`: whenever somebody calls this, the chip has its usual setting for numbers with a decimal point: round to the nearest one, and keep the tiny ones. Linux starts every program with it, and by the rules for calls, every function leaves it that way
-/
#guard_msgs in
#trusts far

/-! A function that only looks at the bits asks for nothing. Its claim is for every chip, whatever its setting. -/

/-- **Math:** Returns(code, x, -x) for every x -/
theorem opposite_compiled (x : Float) : Returns linux opposite.code x (opposite x) := opposite.compiled x
theorem isNone_compiled (x : Float) : Returns linux isNone.code x (isNone x) := isNone.compiled x
/-- info: 'Tests.Points.opposite' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts opposite

/-! Neither does a step with two numbers that are written out. Lean works that one out while it compiles, so the code only has the answer in it. -/

theorem noneOr_compiled (x : Float) : Returns linux noneOr.code x (noneOr x) := noneOr.compiled x

/-! ## Whole numbers

From a whole number to one with a decimal point, the chip rounds, so that depends on its setting. The other way it doesn't: the whole number stands in the bits. -/

/-- **Math:** Returns(code, n, n rounded to a `Float`) for all n < 2⁶⁴, on every chip that has the usual setting -/
theorem ofWhole_compiled (real : RealChip) (points : real.Points) (n : UInt64) : Returns (linuxOn real) ofWhole.code n n.toFloat 64 := ofWhole.compiled real points n
/-- **Math:** Returns(code, x, min(max(⌊x⌋, 0), 2⁶⁴ - 1)) for every number x, and 0 if x isn't one -/
theorem whole_compiled (x : Float) : Returns linux whole.code x x.toUInt64 32 := whole.compiled x

/-! A `Float` has room for 53 bits. So 2⁵³ + 1 goes to the even one next to it, and 2⁶⁴ - 1 goes up to 2⁶⁴. On the way back, that's too large, and it gives the largest one. -/

example : (9007199254740993 : UInt64).toFloat.toUInt64 = 9007199254740992 := by decide +kernel
example : (0xffffffffffffffff : UInt64).toFloat.toBits = 0x43f0000000000000 ∧ (0xffffffffffffffff : UInt64).toFloat.toUInt64 = 0xffffffffffffffff := by decide +kernel

/-! The instruction for that takes 64 bits as a number that can be below 0. So on its own it's wrong for a number of 2⁶³ or more. -/

example : (Point.fromSigned 0xffffffffffffffff).toBits = (-1 : Float).toBits := by decide +kernel

/-! ## Down to the last bit

The answer is exact. So these two are about different functions, and neither claim says anything about the other: 0.1 + 0.2 isn't 0.3. -/

example : ((0.1 : Float) + 0.2).toBits = 0x3fd3333333333334 := by decide +kernel
example : (0.3 : Float).toBits = 0x3fd3333333333333 := by decide +kernel

/-! ## Why the code looks at the answer once more

∞ - ∞ isn't a number. The chip has other bits for that than Lean, so an addition alone isn't what Lean says. With `leansOwn` behind it, it is. -/

def endlessly : Word := 0x7ff0000000000000
example : calculated .sub endlessly endlessly = 0xfff8000000000000 := by decide +kernel
example : Point.bits (Point.Calc.sub.lean (Point.model endlessly) (Point.model endlessly)) = 0x7ff8000000000000 := by decide +kernel

/-! A zero has a sign, and `==` doesn't see it. So `-0 == 0` is true, and they still have other bits. What isn't a number isn't even the same as itself. -/

example : ((-0.0 : Float) == 0.0) = true ∧ (-0.0 : Float).toBits ≠ (0.0 : Float).toBits := by decide +kernel
example : (Float.nan == Float.nan) = false := by decide +kernel

/-! And no claim rests on anything but Lean's own three axioms. -/

/-- info: 'Tests.Points.steps.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms steps.compiled

/-! ## What doesn't work yet

Each of these says what's missing. -/

def sine (x : Float) : Float := x.sin * 2
/--
error: I can't turn this into x86-64 code yet:
  x.sin
So far I can't do 'Float.sin'. With numbers with a decimal point, I know + - * /, the square root, -x, |x|, < ≤ ==, isNaN, isFinite, isInf, minimum, maximum, toBits, ofBits, and whole numbers of up to 64 bits to decimal ones and back.
-/
#guard_msgs in
compile_def sine

def below (x : Float) : Float := x.floor
/--
error: I can't turn this into x86-64 code yet:
  x.floor
So far I can't do 'Float.floor'. With numbers with a decimal point, I know + - * /, the square root, -x, |x|, < ≤ ==, isNaN, isFinite, isInf, minimum, maximum, toBits, ofBits, and whole numbers of up to 64 bits to decimal ones and back.
-/
#guard_msgs in
compile_def below

/-! On the heap it's the same as in registers: in a list, each of them is a cell with its 64 bits. What the chip calculates goes by the same condition. -/

example (real : RealChip) (points : real.Points) (k : Float) (xs : List Float) (desk xs_word : Word) (others : List Holder) (P : LeanLean.Pool)
    (pool : LeanLean.Fine leanCounts desk P.bytes.out (.value xs_word (made xs) :: others)) :
    Makes (linuxOn real) Making.scaled.code leanCounts desk (desk, k, xs_word, P) (Making.scaled k xs) others P (Making.scaled.room k xs) 320 :=
  Making.scaled.compiled real points k xs desk xs_word others P pool

/-! One that also goes by a `USize` having 64 bits has that condition next to it. -/

/--
info: 'Tests.Making.weighed' trusts no other code.
The proof is about calls where this holds:
- `real.Points`: whenever somebody calls this, the chip has its usual setting for numbers with a decimal point: round to the nearest one, and keep the tiny ones. Linux starts every program with it, and by the rules for calls, every function leaves it that way
- `System.Platform.numBits = 64`: a `USize` has 64 bits, as in every Lean program on a computer like this one. Lean's logic leaves open if it's 32 or 64, so nobody can prove it, and with 32 bits the claim would say nothing
- the pool at `desk` is in order, the way `leanCounts` says: everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Making.weighed

/-! A function that's handed around is called from anywhere, and so far nobody there would say what setting the chip has. -/

def adders (xs : List Float) : List (Float → Float) := xs.map (· + ·)
/-- error: So far a function that gets another function, or makes one, can't calculate with numbers with a decimal point. What only looks at their bits works, like -x, x.abs and x.isNaN. -/
#guard_msgs in
compile_def adders

/-! And so far a whole program can't calculate with these either. Linux starts it with the usual setting, but our description of Linux doesn't say so. -/

def rootOfTwo : IO Unit := IO.println ((2 : Float).sqrt * 1000).toUInt64
/-- error: So far a whole program can't calculate with numbers with a decimal point. What only looks at their bits works, like -x, x.abs and x.isNaN. -/
#guard_msgs in
compile_program rootOfTwo

/-! ## The condition can't get lost

Without it the claim would be about chips that round down too, for example, and there it's false. So there's no proof without it, and whoever calls such a function gets the same condition. -/

example (real : RealChip) (points : real.Points) (x : Float) : Returns (linuxOn real) twice.code x (twice x) 80 := twice.compiled real points x

end Tests.Points
