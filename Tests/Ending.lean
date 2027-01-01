import LeanLean

/-! Functions that nobody proved to end: with `while`, `repeat` and `partial_fixpoint`. The claim about each of them is about the calls that do end. -/

namespace Tests.Ending

/-! ## Only registers -/

/-- How often does somebody have to halve it, or take it three times and one more, until it's 1? Nobody knows if that always ends. -/
def steps (n : UInt64) : UInt64 := Id.run do
  let mut n := n
  let mut count := 0
  while n > 1 do
    n := if n % 2 == 0 then n / 2 else (UInt64.wrappingMul 3 n).wrappingAdd 1
    count := count.wrappingAdd 1
  return count

/-- Euclid, with a loop. -/
def gcd (a b : UInt64) : UInt64 := Id.run do
  let mut a := a
  let mut b := b
  while b != 0 do
    (a, b) := (b, a % b)
  return a

/-- One loop inside of another one. -/
def triangle (n : UInt64) : UInt64 := Id.run do
  let mut i := n
  let mut sum := 0
  while i > 0 do
    let mut j := i
    while j > 0 do
      sum := sum.wrappingAdd j
      j := j - 1
    i := i - 1
  return sum

/-- Three ways out: the condition, a `break` and a `return`. -/
def waysOut (n m : UInt64) : UInt64 := Id.run do
  let mut i := n
  while i > 1 do
    if m != 0 && i % m == 5 then return i.wrappingMul 1000
    i := i / 2
    if i == 7 then break
    if i % 2 == 0 then continue
    i := i - 1
  return i

/-- The same question as `steps`, as a function that calls itself. -/
def stepsFrom (n count : UInt64) : UInt64 := if n ≤ 1 then count else stepsFrom (if n % 2 = 0 then n / 2 else (UInt64.wrappingMul 3 n).wrappingAdd 1) (count.wrappingAdd 1)
partial_fixpoint

/-! ## With numbers of any size, lists and arrays -/

def stepsBig (n : Nat) : Nat := Id.run do
  let mut n := n
  let mut count := 0
  while n > 1 do
    n := if n % 2 == 0 then n / 2 else 3 * n + 1
    count := count + 1
  return count

/-- A `return` in a loop inside of another one. The inner loop hands back where it stands, and if that was the end of everything. That's a value in memory, so this one needs a pool, even if it only gets and gives numbers. -/
def outOfBoth (n : UInt64) : UInt64 := Id.run do
  let mut i := n
  let mut s := 0
  while i > 0 do
    let mut j := i
    while j > 0 do
      if j == 9 then return s
      j := j - 1
      s := s.wrappingAdd 1
    i := i - 1
  return s

/-- The same with three loops, and a `break` on the way. -/
def outOfThree (n : UInt64) : UInt64 := Id.run do
  let mut i := n
  let mut s := 0
  while i > 0 do
    let mut j := i
    while j > 0 do
      if j == 7 then break
      let mut l := j
      while l > 1 do
        if l == 9 then return s
        l := l / 2
        s := s.wrappingAdd 1
      j := j - 1
    i := i - 1
  return s

/-- The only way out of the outer loop is in the inner one. -/
def untilInside (n : UInt64) : UInt64 := Id.run do
  let mut i := n ||| 1
  while true do
    let mut j := i
    while j > 3 do
      if j == 7 then return i
      j := j / 2
    i := i.wrappingAdd j
  return i

/-- The digits, last one first. -/
def digits (n : Nat) : Array Nat := Id.run do
  let mut left := n
  let mut out := #[]
  while left > 0 do
    out := out.push (left % 10)
    left := left / 10
  return out

/-- The first number from here on that has no smaller one that divides it. -/
def nextPrime (n : Nat) : Nat := Id.run do
  let mut p := n + 1
  repeat
    let mut d := 2
    let mut found := false
    while d * d ≤ p do
      if d > 0 && p % d == 0 then
        found := true
        break
      d := d + 1
    if !found then break
    p := p + 1
  return p

/-- The other way around, in the same array. -/
def turned (xs : Array Nat) : Array Nat := Id.run do
  let mut xs := xs
  let mut i := 0
  let mut j := xs.size
  while i + 1 < j do
    j := j.saturatingSub 1
    xs := xs.swapIfInBounds i j
    i := i + 1
  return xs

/-- A loop inside of a `for`. -/
def allBelow (limit : Nat) (xs : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  for x in xs do
    let mut i := x
    while i > limit do
      i := i / 2
    out := out.push i
  return out

/-- A `for` inside of a loop. -/
def shrink (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut i := n
  while i > 10 do
    for x in xs do
      i := i / (x + 1)
    i := i.saturatingSub 1
  return i

/-- Two lists that are in order become one. -/
def merge (xs ys : List Nat) : List Nat := Id.run do
  let mut xs := xs
  let mut ys := ys
  let mut out := []
  repeat
    match xs, ys with
    | [], [] => break
    | x :: xs', [] => out := x :: out; xs := xs'
    | [], y :: ys' => out := y :: out; ys := ys'
    | x :: xs', y :: ys' =>
      if x ≤ y then
        out := x :: out
        xs := xs'
      else
        out := y :: out
        ys := ys'
  return out.reverse

/-- Where's the first space? There may be none. -/
def firstSpace (text : Array Char) : Option Nat := Id.run do
  let mut i := 0
  while h : i < text.size do
    if text[i] == ' ' then return some i
    i := i + 1
  return none

/-- A list that grows with each call, and a function that isn't a loop. -/
def path (n : Nat) (seen : List Nat) : List Nat := if n ≤ 1 then seen else path (if n % 2 = 0 then n / 2 else 3 * n + 1) (n :: seen)
partial_fixpoint

/-- This one ends only for even numbers. -/
def halfOfEven (n : Nat) : Option Nat := if n = 0 then some 0 else if n = 1 then halfOfEven 1 else do return 1 + (← halfOfEven (n - 2))
partial_fixpoint

/-! ## In a monad -/

/-- An error ends the loop too. -/
def countDown (n : Nat) : Except String Nat := do
  let mut i := n
  let mut count := 0
  while i > 10 do
    if i == 13 then throw s!"thirteen after {count}"
    i := i - 3
    count := count + 1
  return count

def halve (n : Nat) : StateM Nat Unit := do
  while (← get) > n do
    modify (· / 2)

def countIO (n : Nat) : IO Nat := do
  let mut i := n
  while i > 10 do
    if i == 13 then throw (.userError "13")
    i := i - 3
  return i

/-- One such function that calls another one. -/
def both (n : Nat) : Nat := stepsBig n + (digits n).size

set_option linter.panic false in
/-- The first number that isn't too big. A `while` that asks what an array holds. -/
def firstUpTo (most : Nat) (xs : Array Nat) : Option Nat := Id.run do
  let mut i := 0
  while i < xs.size && most < xs[i]! do i := i + 1
  return xs[i]?

end Tests.Ending
