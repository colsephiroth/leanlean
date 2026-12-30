import LeanLean.Lint.Panic

/-! Functions that answer with a number of any size. They keep the values that they get, so they clean them up. `Tests/X86/Answers.lean` and `Tests/Arm/Answers.lean` compile them. -/

namespace Tests.Making

/-- **Math:** x₁ + … + xₙ -/
def sumOf (xs : List Nat) : Nat := match xs with | [] => 0 | x :: xs => x + sumOf xs
/-- **Math:** x₁ · … · xₙ · p -/
def productOf (xs : List Nat) (p : Nat) : Nat := match xs with | [] => p | x :: xs => productOf xs (p * x)
/-- **Math:** max(0, x₁, …, xₙ) -/
def largestOf (xs : Array Nat) : Nat := xs.foldl max 0
/-- **Math:** n · 10ᵏ + d₁ · 10ᵏ⁻¹ + … + dₖ

**English:** the number that has these digits. -/
def fromDigits (ds : List Nat) (n : Nat) : Nat := match ds with | [] => n | d :: ds => fromDigits ds (n * 10 + d)
/-- How long two lists are together. This one is always small. -/
def lengths (xs ys : List Nat) : Nat := xs.length + ys.length
/-- **Math:** n! -/
def factorialOf (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => (n + 1) * factorialOf n
/-- A function that only has numbers is compiled for registers when it stands alone. Inside another one, its answer can be of any size. -/
def factorialIn (n : Nat) : List Nat := [factorialOf n]

end Tests.Making
