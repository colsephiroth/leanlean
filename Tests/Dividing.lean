import LeanLean.Lint.Panic
import LeanLean.Lint.Named

/-! Functions that divide numbers of any size, make powers of them, and work with their bits. `Tests/X86/Dividing.lean` and `Tests/Arm/Dividing.lean` compile them. -/

namespace Tests.Making

-- Dividing by 0 should give just what Lean says here too.
set_option linter.panic false in
/-- How often `b` fits into `a`, and what's left over. -/
def shared (a b : Nat) : List Nat := [a / b, a % b]
/-- **Math:** gcd(a, b)

**English:** the largest number that divides both. It's Euclid's way. -/
def commonest (a b : Nat) : List Nat := if _ : b = 0 then [a] else commonest b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
/-- The digits of `n`, and then `ds`. -/
def digitsOf (n : Nat) (ds : List Nat) : List Nat := if n < 10 then n :: ds else digitsOf (n / 10) (n % 10 :: ds)

/-- **Math:** nᵏ -/
def power (n k : Nat) : List Nat := [n ^ k]
/-- **Math:** n · 2ᵏ and ⌊n / 2ᵏ⌋ -/
def shifted (n k : Nat) : List Nat := [n <<< k, n >>> k]
/-- **Math:** ⌊n / 2ᵏ⌋, if it's odd

**English:** `k` can be far larger than `n` has bits. Then nothing's left of `n`, and that doesn't take any more memory than before. -/
def farDown (n k : Nat) : List Nat := if n.testBit k then [n >>> k] else []
/-- Powers that are written in the program. -/
def nearPowers (n : Nat) : List Nat := [2 ^ 64 + n, n % 2 ^ 32, n >>> 70]

/-- The bits of two numbers. -/
def bitsOfBoth (n m : Nat) : List Nat := [n &&& m, n ||| m, n ^^^ m]
/-- **Math:** n mod 2⁶⁴ -/
def lowest (n : Nat) : Option UInt64 := some (.ofNatWrapping n)

end Tests.Making
