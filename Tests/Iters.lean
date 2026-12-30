import LeanLean

/-! Loops over strings, ranges and iterators, written the way that Lean's own library has them. `Tests/X86/Iters.lean` and `Tests/Arm/Iters.lean` compile them. -/

namespace Tests.Making

/-! ## Ranges -/

/-- **Math:** [1, 2, …, n] -/
def firstTo (n : Nat) : List Nat := (1...=n).toList
/-- **Math:** [x | x ← 1, …, n; 3 ∣ x] -/
def threes (n : Nat) : List Nat := (1...=n).iter.filter (· % 3 = 0) |>.toList
/-- The divisors of n from 2 up to its square root. **Math:** [x | x ← 2, 3, …; x² ≤ n; x ∣ n] -/
def smallDivisors (n : Nat) : List Nat := (2...=n).iter.takeWhile (fun x => x * x ≤ n) |>.filter (· ∣ n) |>.toList
/-- Is n a prime number? **Math:** n ≥ 2, and no d from 2 up to the square root of n divides n -/
def noDivisors (n : Nat) : Bool :=
  let divisors := (2...n).iter.takeWhile (fun i => i * i ≤ n) |>.filter (· ∣ n)
  2 ≤ n ∧ divisors.fold (init := 0) (fun count _ => count + 1) = 0

/-! ## Lists and arrays, one after the other -/

/-- **Math:** Σ xs -/
def addAll (xs : Array Nat) : Nat := xs.iter.fold (init := 0) (· + ·)
def fewOf (xs : List Nat) (n : Nat) : List Nat := xs.iter.take n |>.toList
def restOf (xs : List Nat) (n : Nat) : List Nat := xs.iter.drop n |>.toList
def fromLarge (xs : List Nat) (n : Nat) : List Nat := xs.iter.dropWhile (· < n) |>.toList
/-- **Math:** [(x, y) | the k-th of xs and the k-th of ys] -/
def paired (xs ys : List Nat) : List (Nat × Nat) := xs.iter.zip ys.iter |>.toList
/-- **Math:** 3 ∈ xs -/
def anyThree (xs : List Nat) : Bool := xs.iter.any (· = 3)
/-- **Math:** Σ xsᵢ over i from 1 on -/
def partSum (xs : Array Nat) : Nat := Id.run do
  let mut sum := 0
  for x in xs[1...*] do sum := sum + x
  return sum
/-- That `i` is in the range is the proof that there's something at that place. **Math:** Σ i · xsᵢ -/
def weighted (xs : Array Nat) : Nat := Id.run do
  let mut sum := 0
  for h : i in *...xs.size do sum := sum + i * xs[i]
  return sum

/-! ## The letters of a string -/

/-- **Math:** the number of c in s that are 'a' -/
def countA (s : String) : Nat := s.foldl (fun n c => if c = 'a' then n + 1 else n) 0
/-- The letters before the first space, the last one first. -/
def untilSpace (s : String) : List Char := Id.run do
  let mut before := []
  for c in s do
    if c = ' ' then break
    before := c :: before
  return before
def anyDigit (s : String) : Bool := s.any Char.isDigit
def onlyA (s : String) : Bool := s.all (· = 'a')
def hasSpace (s : String) : Bool := s.contains ' '
/-- The pieces between spaces, each one as a string of its own. -/
def pieces (s : String) : List String := (s.split ' ').toList.map (·.copy)
/-- **Math:** the number that s says, if it says one -/
def number? (s : String) : Option Nat := s.toNat?

end Tests.Making
