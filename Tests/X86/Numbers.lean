import Tests.X86.Compiled
import Tests.Numbers

/-! The functions from `Tests/Numbers.lean` that multiply, divide and work with bits, all the way to the bytes. `NumberCheats.lean` tries to get wrong code past the same promise. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-! ## Multiply and divide -/

compile_def triple
/-- Eleven bytes: `mov eax, 3`, `imul rax, rdi` and `ret`. -/
example : triple.code = assemble [.num rax 3, .mul rax rdi, .ret] := by decide +kernel
example (x : UInt64) : Returns linux triple.code x (triple x) := triple.compiled x

compile_def area
example (width height : UInt64) : Returns linux area.code (width, height) (width * height) := area.compiled width height

compile_def divide
/-- **Math:** for all x and y, calling the code with x and y always comes back, with ⌊x / y⌋ and x mod y, and with 0 and x if y = 0

**English:** the chip stops a program that divides by zero, and Lean gives an answer. So the code never divides by zero, and the answer is the one that Lean gives. -/
theorem divide_compiled (x y : UInt64) : Returns linux divide.code (x, y) (x / y, x % y) := divide.compiled x y
theorem divide_by_zero (x : UInt64) : Returns linux divide.code (x, (0 : UInt64)) ((0 : UInt64), x) := by
  have e : divide x 0 = (0, x) := by simp [divide]
  exact e ▸ divide.compiled x 0

compile_def average
/-- Half of a number is the number with all its bits one place further to the right: `mov rax, rdi`, `add rax, rsi`, `shr rax, 1` and `ret`. -/
example : average.code = assemble [.mov rax rdi, .add rax rsi, .shrNum rax 1, .ret] := by decide +kernel
example (a b : Nat) (small : a + b < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Returns linux average.code (a, b) ((a + b) / 2) := average.compiled a b small ha hb

compile_def roundUp
compile_def euclid
/-- **Math:** for all a, b < 2⁶⁴, calling the code with a and b always comes back, with gcd(a, b)

**English:** Euclid's way to find the greatest number that divides both, with the remainder. What's proved about the Lean function holds for the bytes. -/
theorem euclid_compiled (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Returns linux euclid.code (a, b) (Nat.gcd a b) := euclid_eq a b ▸ euclid.compiled a b ha hb
compile_def digits
compile_def power
theorem power_compiled (x : UInt64) (n : Nat) (small : n < 2 ^ 64) : Returns linux power.code (x, n, (1 : UInt64)) (x ^ n) := by
  have e : power x n 1 = x ^ n := by rw [power_eq, UInt64.mul_one]
  exact e ▸ power.compiled x n 1 small

/-! ## Bits -/

compile_def blend
compile_def rotate
/-- A shift takes how far it goes from `rcx`, so that's where it has to be. -/
example : rotate.code = assemble [.mov rax rdi, .mov rcx rsi, .shl rax, .num rdx 64, .sub rdx rsi, .mov r8 rdi, .mov rcx rdx, .shr r8, .mov rcx r8, .or rax rcx, .ret] := by decide +kernel
example (x n : UInt64) : Returns linux rotate.code (x, n) (x <<< n ||| x >>> (64 - n)) := rotate.compiled x n
compile_def ones
compile_def twoBytes
compile_def fnv
example (b : Buf) (small : b.size < 2 ^ 64) : Returns linux fnv.code (Lent.mk b) (fnv b) 56 := fnv.compiled b small

/-! ## Numbers that are written in the code -/

compile_def tenth
compile_def eighths
compile_def bigNumber
compile_def nearEdges
compile_def nearEdgesDown
compile_def masks
compile_def orThem
compile_def moves
compile_def between
/-- The 10 isn't 0, and the compiler sees that. So there's nothing to ask: `mov ecx, 10`, `mov rax, rdi`, `mov edx, 0`, `div rcx` and `ret`. -/
example : tenth.code = assemble [.num rcx 10, .mov rax rdi, .num rdx 0, .div rcx, .ret] := by decide +kernel
/-- Moving bits is much faster than dividing, and with a power of two it's the same. -/
example : eighths.code = assemble [.mov rax rdi, .shlNum rax 3, .shrNum rax 6, .mov rcx rdi, .andNum rcx 1023, .add rax rcx, .ret] := by decide +kernel
example (x : UInt64) : Returns linux eighths.code x (x * 8 / 64 + x % 1024) := eighths.compiled x

/-! ## The other kinds of numbers -/

compile_def bytes
example (a b : UInt8) : Returns linux bytes.code (a, b) (bytes a b) := bytes.compiled a b
compile_def hexDigit
compile_def shiftRight
/-- The chip looks only at the last six bits of how far to go, so it would move 64 places by not moving at all. That's why the code compares with 64 first. -/
example : shiftRight.code = assemble [.cmpNum rsi 64, .jae 10, .mov rax rdi, .mov rcx rsi, .shr rax, .ret, .num rax 0, .ret] := by decide +kernel
example (a n : Nat) (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) : Returns linux shiftRight.code (a, n) (a >>> n) := shiftRight.compiled a n ha hn
compile_def shiftBoth
compile_def natBits
compile_def natMix

end Tests.X86
