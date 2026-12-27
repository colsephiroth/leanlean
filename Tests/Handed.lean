import LeanLean
import Tests.Values

/-! Functions that get another function, and only find out which one when the program runs. -/

namespace Tests.Handed
open LeanLean Tests.Values

/-! ## Call it -/

/-- Once, and then once more with what came out. -/
def twice (f : List UInt64 → List UInt64) (xs : List UInt64) : List UInt64 := f (f xs)

/-- One after the other. -/
def andThen (f : Nat → Option Nat) (g : Option Nat → List Nat) (x : Nat) : List Nat := g (f x)

/-- One of the two. -/
def either (b : Bool) (f g : Nat → Option Nat) (x : Nat) : Option Nat := if b then f x else g x

/-- The same, but it chooses first, and then calls whichever it was. -/
def chosen (b : Bool) (f g : Nat → Option Nat) (x : Nat) : Option Nat := (if b then f else g) x

/-- With two arguments, one after the other. -/
def both (f : Nat → List Nat → List Nat) (x : Nat) (xs : List Nat) : List Nat := f x (f x xs)

/-- As often as somebody says. -/
def times (f : List UInt64 → List UInt64) (n : Nat) (xs : List UInt64) : List UInt64 := match n with
  | 0 => xs
  | n + 1 => times f n (f xs)

/-- What it gives for each number below `n`. -/
def table (f : Nat → Option Nat) (n : Nat) : List (Option Nat) := match n with
  | 0 => []
  | n + 1 => f n :: table f n

/-- The answer can be a number of any size too. -/
def firstFrom (f : Option Nat → List Nat) : Nat := match f none with
  | [] => 0
  | x :: _ => x

/-- And a yes or no. -/
def leavesNone (f : List UInt64 → List UInt64) (xs : List UInt64) : Bool := (f xs).isEmpty

/-! ## Lean's own loops -/

def maps (f : UInt64 → UInt64) (xs : List UInt64) : List UInt64 := xs.map f
def keepIf (f : Nat → Bool) (xs : List Nat) : List Nat := xs.filter f
def fromLeft (f : List Nat → Nat → List Nat) (xs : List Nat) : List Nat := xs.foldl f []
def fromRight (f : Nat → List Nat → List Nat) (xs : List Nat) : List Nat := xs.foldr f []
def keepIfArray (f : Nat → Bool) (xs : Array Nat) : Array Nat := xs.filter f

/-- One that comes out of a list. -/
def callEach (fs : List (Nat → Option Nat)) (x : Nat) : List (Option Nat) := fs.map (· x)

/-! ## Trees -/

def everywhere (f : UInt64 → UInt64) (t : Tree UInt64) : Tree UInt64 := match t with
  | .leaf => .leaf
  | .node l x r => .node (everywhere f l) (f x) (everywhere f r)

/-! ## Keep it

A function is a value like any other, so it can lie in a list, and nobody has to call it. -/

def keepTwo (f : Nat → Nat) : List (Nat → Nat) := [f, f]
def oneEach (xs : List Nat) (f : Nat → Nat) : List (Nat → Nat) := match xs with | [] => [] | _ :: xs => f :: oneEach xs f
def orThisOne (o : Option (Nat → Nat)) (f : Nat → Nat) : Option (Nat → Nat) := match o with | none => some f | some g => some g

/-! ## Something to hand over

The compiler can make new functions itself, and `Fresh.lean` has those. But a claim says exactly what one has to be: a cell with the address of some code in front, and then whatever that code wants to remember.
So here are four such pieces of code, put together by hand. What they get first is that whole cell. The `Option` at the end is `none`, and is a place where a function could be. It's there so that the claim is the one for code that others can call. -/

/-- What's in the cell of `(x :: ·)`: the address of the code, and `x`. -/
abbrev Remembers := Nat × UInt64 × Option (Nat → Nat)

/-- The code for `(x :: ·)`. -/
def inFront (c : Remembers) (xs : List UInt64) : List UInt64 := c.2.1 :: xs

/-- The code for a function that remembers a list, and puts it behind whatever it gets. -/
def behind (c : Nat × List UInt64 × Option (Nat → Nat)) (xs : List UInt64) : List UInt64 := xs ++ c.2.1

/-- The code for one that remembers a number, and lets through what's below it. -/
def capped (c : Nat × Nat × Option (Nat → Nat)) (x : Nat) : Option Nat := if x < c.2.1 then some x else none

/-- The code for one that remembers a list, and puts something in front of it if it gets something. -/
def fallback (c : Nat × List Nat × Option (Nat → Nat)) (o : Option Nat) : List Nat := match o with | none => c.2.1 | some x => x :: c.2.1

end Tests.Handed
