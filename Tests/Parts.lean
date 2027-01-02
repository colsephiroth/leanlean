import LeanLean

/-! Long functions. The compiler cuts them into parts, each a function of its own, or it asks fewer questions. `Tests/X86/Parts.lean` and `Tests/Arm/Parts.lean` compile them. -/

namespace Tests.Making

/-- One question after the other, and the rest needs every answer. **Math:** [f(a), f(b), f(c), f(d), f(e)], where f(n) is n without its last digit if it's even, and n + 1 otherwise -/
def eachAlone (a b c d e : Nat) : List Nat :=
  let a := if a % 2 = 0 then a / 10 else a + 1
  let b := if b % 2 = 0 then b / 10 else b + 1
  let c := if c % 2 = 0 then c / 10 else c + 1
  let d := if d % 2 = 0 then d / 10 else d + 1
  let e := if e % 2 = 0 then e / 10 else e + 1
  [a, b, c, d, e]
/-- A long value that's all written out. **Math:** [("January", 31), ("February", february), …, ("December", 31)] -/
def months (february : Nat) : List (String × Nat) :=
  [("January", 31), ("February", february), ("March", 31), ("April", 30), ("May", 31), ("June", 30), ("July", 31), ("August", 31), ("September", 30), ("October", 31), ("November", 30), ("December", 31)]
/-- Seventeen questions about one number, in the middle of a loop. **Math:** the digits of n with base 16 -/
def inSixteens (n : Nat) : List Char := Nat.toDigits 16 n
/-- Both numbers have to be in the list, and only a question says so. **Math:** |{i | i + 1 < |xs|, xsᵢ > xsᵢ₊₁}| -/
def stepsDown (xs : List Nat) : Nat := ((List.range xs.length).map fun i =>
  if h : i < xs.length then if h' : i + 1 < xs.length then if xs[i] > xs[i + 1] then 1 else 0 else 0 else 0).sum
/-- Lean's own way to sort a list. Parts don't make it much shorter, so it stays in one piece and asks for a new cell each time. **Math:** the items of xs, from the smallest to the largest -/
def sorted (xs : List UInt64) : List UInt64 := xs.mergeSort

end Tests.Making
