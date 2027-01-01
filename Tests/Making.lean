import Tests.Values
import LeanLean.Runtime.Alloc.New
import LeanLean.Lint.Named

/-! Functions that make new values, the way anybody would write them in Lean. `Tests/X86/Making.lean` and `Tests/Arm/Making.lean` compile them. -/

namespace Tests.Making
open Tests.Values

/-! ## Lists -/

def halve (xs : List UInt64) : List UInt64 := match xs with | [] => [] | x :: xs => x / 2 :: halve xs
/-- The same with a `map` from Lean's library. -/
def half (xs : List UInt64) : List UInt64 := xs.map (· / 2)
def add (xs : List Nat) (k : Nat) : List Nat := xs.map (· + k)
def join (xs ys : List UInt64) : List UInt64 := xs ++ ys
def backwards (xs : List UInt64) : List UInt64 := xs.reverse
def above (xs : List UInt64) (k : UInt64) : List UInt64 := xs.filter (· > k)
def zip (xs ys : List Nat) : List (Nat × Nat) := match xs, ys with | x :: xs, y :: ys => (x, y) :: zip xs ys | _, _ => []
def merge (xs ys : List UInt64) : List UInt64 := match xs, ys with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs.length + ys.length
def copies (n : Nat) (x : Nat) : List Nat := match n with | 0 => [] | n + 1 => x :: copies n x
def pair (x : UInt8) (b : Bool) : List UInt8 := if b then [x, x.wrappingAdd 1] else []
def head (xs : List Nat) : Option Nat := xs.head?
structure Two where
  one   : List Nat
  other : List Nat
/-- The same two lists, the other way around. With nobody else around, it's the same cell too. -/
def swap (t : Two) : Two := ⟨t.other, t.one⟩

/-- With only one thing in it, a structure is that thing. -/
def far (xs : List UInt64) : List Meters := xs.map fun x => ⟨x.wrappingAdd 1⟩

/-! ### Small numbers, and questions inside a map -/

def low (xs : List UInt8) (k : UInt8) : List UInt8 := xs.map fun x => if x > k then 1 else x.wrappingAdd 2
def flips (xs : List Bool) : List Bool := xs.map (!·)
def cap (xs : List UInt64) (k : UInt64) : List UInt64 := xs.map (min k)
/-- This stops at 0, and says so. -/
def less (xs : List Nat) (k : Nat) : List Nat := xs.map (·.saturatingSub k)

/-! ### Answers that say it if something doesn't fit -/

def tryAdd (x y : UInt64) : Option UInt64 := x.checkedAdd y
def firstOnes (xs : List Nat) (n : Nat) : List Nat := xs.takeAtMost n

/-! ### Calls on the way -/

/-- A function of its own, and more to do after each call. -/
@[noinline] def twoOf (x : UInt64) : List UInt64 := [x, x]
def between (x : UInt64) (xs : List UInt64) : List (List UInt64) := [twoOf x, xs, twoOf (x.wrappingAdd 1)]
/-- `copies` calls itself three times each time, and never more. So this always needs the same amount of the stack for it. -/
def threeOf (xs : List Nat) : List (List Nat) := match xs with
  | [] => []
  | x :: xs => copies 3 x :: threeOf xs
/-- The same with a function in between. That one doesn't call itself, so it always needs the same amount too. -/
@[noinline] def fourMore (x : Nat) : List Nat := x :: copies 3 x
def fourOf (xs : List Nat) : List (List Nat) := match xs with
  | [] => []
  | x :: xs => fourMore x :: fourOf xs

/-! ## Trees -/

def insert (t : Tree UInt64) (x : UInt64) : Tree UInt64 := match t with
  | .leaf => .node .leaf x .leaf
  | .node l y r => if x < y then .node (insert l x) y r else if y < x then .node l y (insert r x) else .node l y r
def mirror (t : Tree UInt64) : Tree UInt64 := match t with | .leaf => .leaf | .node l x r => .node (mirror r) x (mirror l)
def toList (t : Tree UInt64) (more : List UInt64) : List UInt64 := match t with | .leaf => more | .node l x r => toList l (x :: toList r more)

/-! ## With an error that you can catch -/

open LeanLean

/-- Halve all of them, and if there's no room for that, there's nothing. -/
def orNothing (xs : List UInt64) : New (List UInt64) := do
  try make (half xs) catch _ => return []
/-- The same, and if there's no room, the list stays what it is. -/
def orSame (xs : List UInt64) : New (List UInt64) := do
  try make (half xs) catch _ => return xs
/-- An error of its own. -/
def firstTwice (xs : List UInt64) : New (List UInt64) := do
  match xs with
  | [] => throw .outOfMemory
  | x :: xs => make (x :: x :: xs)
/-- Three times the same, and an error on the way skips the rest. -/
def fourTimes (xs : List UInt64) : New (List UInt64) := do
  let ys ← firstTwice xs
  let zs ← firstTwice ys
  firstTwice zs
/-- Some of it can be caught, and some of it can't. -/
def both (xs ys : List UInt64) (b : UInt8) : New (List UInt64 × List UInt64) := do
  let zs ← make (xs ++ ys)
  if b = 0 then throw .outOfMemory
  let us ← try make (half zs) catch _ => pure zs
  make (us, zs)

end Tests.Making
