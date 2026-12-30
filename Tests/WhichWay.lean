import LeanLean.Lint.Named

/-! Functions that answer with a number, and which way `compile_def` takes for them. If everything fits in registers for sure, or the claim can ask for it, the code is small and only uses registers. If a number may not fit, or if there's
a value to clean up, the code uses a pool, and numbers can be of any size. And everybody can ask for the second one. `Tests/X86/WhichWay.lean` and `Tests/Arm/WhichWay.lean` compile them. -/

namespace Tests.Making

/-! ## A number may not fit -/

/-- **Math:** is n · m > 1000? -/
def isBig (n m : Nat) : Bool := n * m > 1000
/-- **Math:** n! · p -/
def factorialBy (n p : Nat) : Nat := match n with | 0 => p | n + 1 => factorialBy n (p * (n + 1))
/-- It calls one that goes through a pool, so it does that too. -/
def manyWays (n : Nat) : Bool := factorialBy n 1 > 10 ^ 20

/-! ## There's a value to clean up -/

/-- **Math:** is x ∈ xs? -/
def isThere (x : Nat) (xs : List Nat) : Bool := match xs with | [] => false | y :: ys => if x = y then true else isThere x ys
/-- **Math:** |{i : xsᵢ = x}| mod 2⁶⁴ -/
def howOften (xs : List UInt64) (x : UInt64) : UInt64 := match xs with | [] => 0 | y :: ys => (if x = y then 1 else 0 : UInt64).wrappingAdd (howOften ys x)

/-! ## Both ways -/

/-- **Math:** 2n -/
def twice (n : Nat) : Nat := n + n
/-- **Math:** gcd(a, b) -/
def commonOf (a b : Nat) : Nat := if _ : b = 0 then a else commonOf b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

end Tests.Making
