import Tests.Arm.Compiled
import Tests.Arm.Cheats
import Tests.Arm.Calls
import Tests.Numbers

/-! The functions from `Tests/Numbers.lean` that multiply, divide and work with bits, all the way to the bytes of an Arm core. `NumberCheats.lean` tries to get wrong code past the same
promise. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-! ## Multiply and divide -/

compile_def triple for arm
/-- Twelve bytes: `mov x9, #3`, `mul x0, x9, x0` and `ret`. -/
example : triple.arm.code = assemble [.mov 9 3, .mul 0 9 0, .ret 30] := by decide +kernel
example (x : UInt64) : Returns bare triple.arm.code x (triple x) := triple.arm.compiled x

compile_def area for arm
example (width height : UInt64) : Returns bare area.arm.code (width, height) (width * height) := area.arm.compiled width height

compile_def divide for arm
/-- **Math:** for all x and y, calling the code with x and y always comes back, with ⌊x / y⌋ and x mod y, and with 0 and x if y = 0

**English:** here the chip says the same about dividing by zero as Lean, so there's nothing to check. -/
theorem divide_compiled (x y : UInt64) : Returns bare divide.arm.code (x, y) (x / y, x % y) := divide.arm.compiled x y
/-- What's left over takes two instructions: divide, and then take ⌊x / y⌋ · y away from x. -/
example : divide.arm.code = assemble [.udiv 9 0 1, .add 9 9 31, .udiv 11 0 1, .msub 1 11 1 0, .add 0 9 31, .ret 30] := by decide +kernel

compile_def average for arm
example (a b : Nat) (small : a + b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Returns bare average.arm.code (a, b) ((a + b) / 2) := average.arm.compiled a b small ha hb

compile_def roundUp for arm
compile_def euclid for arm
/-- **Math:** for all a, b < 2⁶⁴, calling the code with a and b always comes back, with gcd(a, b)

**English:** Euclid's way to find the greatest number that divides both. What's proved about the Lean function holds for these bytes too. -/
theorem euclid_compiled (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Returns bare euclid.arm.code (a, b) (Nat.gcd a b) := euclid_eq a b ▸ euclid.arm.compiled a b ha hb
compile_def digits for arm
compile_def power for arm

/-! ## Bits -/

compile_def blend for arm
compile_def rotate for arm
example (x n : UInt64) : Returns bare rotate.arm.code (x, n) (x <<< n ||| x >>> (64 - n)) := rotate.arm.compiled x n
compile_def ones for arm
compile_def twoBytes for arm
compile_def fnv for arm

/-! ## Numbers that are written in the code -/

compile_def tenth for arm
compile_def eighths for arm
compile_def bigNumber for arm
compile_def nearEdges for arm
compile_def nearEdgesDown for arm
compile_def masks for arm
compile_def orThem for arm
compile_def moves for arm
compile_def between for arm
/-- Dividing by 64 is moving bits, and so is multiplying by 8. On Arm that's the same instruction as keeping only the lowest ten bits. -/
example : eighths.arm.code = assemble [.ubfm 9 0 61 60, .ubfm 9 9 6 63, .ubfm 10 0 0 9, .add 0 9 10, .ret 30] := by decide +kernel
example (x : UInt64) : Returns bare eighths.arm.code x (x * 8 / 64 + x % 1024) := eighths.arm.compiled x

/-! ## The other kinds of numbers -/

compile_def bytes for arm
example (a b : UInt8) : Returns bare bytes.arm.code (a, b) (bytes a b) := bytes.arm.compiled a b
compile_def hexDigit for arm
compile_def shiftRight for arm
/-- This chip too looks only at the last six bits of how far to go. That's why the code compares with 64 first. -/
example : shiftRight.arm.code = assemble [.cmpNum 1 64, .bhs 3, .lsr 0 0 1, .ret 30, .mov 0 0, .ret 30] := by decide +kernel
example (a n : Nat) (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) : Returns bare shiftRight.arm.code (a, n) (a >>> n) := shiftRight.arm.compiled a n ha hn
compile_def shiftBoth for arm
compile_def natBits for arm
compile_def natMix for arm

/-! ## The C for `square` again

Our compiler makes the very same bytes for it as the C compiler. So the proof that comes with ours is about the C too, and nothing is left to trust. -/

def timesItself (x : UInt64) : UInt64 := x.wrappingMul x
compile_def timesItself for arm
example : timesItself.arm.code = square.arm.code := rfl
theorem polynomial_with_everything_proved (real : RealChip) (x : UInt64) : Returns (bareOn real) polynomial.arm.code x (polynomial x) 32 :=
  polynomial.arm.compiled real (fun x => Arm.on_real real (timesItself.arm.compiled x)) x

end Tests.Arm
