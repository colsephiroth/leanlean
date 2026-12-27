import LeanLean.Named

/-! Functions that work with numbers of any size. `Tests/X86/AnySize.lean` and `Tests/Arm/AnySize.lean` compile them. -/

namespace Tests.Making
open LeanLean

/-- What comes out of two numbers. -/
def workOut (a b : Nat) : List Nat := [a + b, a.saturatingSub b, a * b]
/-- Every way to compare two numbers. `which` says which one it is. -/
def ask (which : UInt8) (a b : Nat) : List Bool :=
  [if which = 0 then a < b else if which = 1 then a ≤ b else if which = 2 then a > b else if which = 3 then a = b else if which = 4 then a != b else a < b + 1 ∧ ¬ a = b]
/-- The same with a number that's written in the program. -/
def askSmall (which : UInt8) (a : Nat) : List Bool :=
  [if which = 0 then a < 1000 else if which = 1 then a ≤ 1000 else if which = 2 then a > 1000 else if which = 3 then 1000 = a else if which = 4 then a != 1000 else a < 1000 ∨ a = 2000]
/-- The smaller one and the larger one. -/
def inOrder (a b : Nat) : List Nat := [min a b, max a b]

/-- **Math:** a, b, a + b, a + 2b, … with n numbers -/
def fibs (n a b : Nat) : List Nat := match n with | 0 => [] | n + 1 => a :: fibs n b (a + b)
/-- **Math:** k! · m, …, with n numbers -/
def factorials (n k m : Nat) : List Nat := match n with | 0 => [] | n + 1 => m :: factorials n (k + 1) (m * k)

/-- Numbers from a register: any of them will do, also one that's too big for a word of a value. -/
def fromWord (x : UInt64) : List Nat := [x.toNat, x.toNat + 1, x.toNat * x.toNat]
/-- A large number that's written in the program. -/
def plusLarge (n : Nat) : List Nat := [n + 123456789012345678901234567890, 18446744073709551616]
/-- Something that so far only works in a register. If `n` is too big for that, it's the same error as for no memory. -/
def lastDigit (n : Nat) : Option Nat := some (n % 10)

end Tests.Making
