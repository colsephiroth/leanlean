import Tests.Making

/-! Functions that make and change arrays, the way anybody would write them in Lean. `Tests/X86/Arrays.lean` and `Tests/Arm/Arrays.lean` compile them. -/

namespace Tests.Making

/-! ## One step -/

def oneMore (xs : Array Nat) (x : Nat) : Array Nat := xs.push x
def oneLess (xs : Array UInt64) : Array UInt64 := xs.popIfAny
def three (x y : UInt64) : Array UInt64 := #[x, y, x]
def setAt (xs : Array Nat) (i x : Nat) : Array Nat := if _ : i < xs.size then xs.set i x else xs
def exchange (xs : Array UInt64) (i j : Nat) : Array UInt64 := if _ : i < xs.size ∧ j < xs.size then xs.swap i j else xs
def lookUp (xs : Array Nat) (i : Nat) : Option Nat := xs[i]?
def lastOne (xs : Array Nat) : Option Nat := xs.back?

/-! ## Loops -/

def halves (xs : Array UInt64) : Array UInt64 := xs.map (· / 2)
/-- Each one with its number, from `k` on. -/
def numbered (xs : Array Nat) (k : Nat) : Array (Nat × Nat) := xs.zipIdx k
/-- What comes out can go by the place too. -/
def byPlace (xs : Array Nat) : Array Nat := xs.mapIdx fun i x => i + x
/-- One more in the middle. What's behind it goes up by one place, and if there's no place `i`, nothing changes. -/
def squeezeIn (xs : Array Nat) (i x : Nat) : Array Nat := xs.insertIdxIfInBounds i x
def behind (xs ys : Array Nat) : Array Nat := xs ++ ys
def turned (xs : Array Nat) : Array Nat := xs.reverse
def big (xs : Array Nat) (k : Nat) : Array Nat := xs.filter (· > k)
def countTo (n : Nat) : Array Nat := Array.range n
def toArray (xs : List UInt64) : Array UInt64 := xs.toArray
def fromArray (xs : Array Nat) : List Nat := xs.toList
def withSum (xs : Array Nat) : Array Nat := xs.push (xs.foldl (· + ·) 0)
/-- A `for`, with a way out in the middle: everything that comes before the first `x`. -/
def before (xs : Array Nat) (x : Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for y in xs do
    if y = x then break
    ys := ys.push y
  return ys

/-- The number of the first `x`. Here `return` is in the middle of the loop. -/
def whereIs (xs : Array Nat) (x : Nat) : Option Nat := Id.run do
  let mut i := 0
  for y in xs do
    if y = x then return some i
    i := i + 1
  return none

/-- A loop that counts. -/
def doubles (n : Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for i in [0:n] do ys := ys.push (i + i)
  return ys

/-- Everything from place `i` on. Here `h` says that `j` is in range, so `xs[j]` needs no question. -/
def after (xs : Array Nat) (i : Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for h : j in [i:xs.size] do ys := ys.push xs[j]
  return ys

/-- One more on each of them, right where they are. -/
def bump (xs : Array Nat) (i : Nat) : Array Nat := if _ : i < xs.size then bump (xs.set i (xs[i] + 1)) (i + 1) else xs
termination_by xs.size - i

/-! ## Sorting in place -/

/-- Let what's at place `i` go down to where it belongs. Everything below it is in order. -/
def sink (xs : Array Nat) (i : Nat) : Array Nat :=
  if _ : 0 < i ∧ i < xs.size then if xs[i] < xs[i - 1] then sink (xs.swap i (i - 1)) (i - 1) else xs else xs
def sortFrom (xs : Array Nat) (n i : Nat) : Array Nat := if i < n then sortFrom (sink xs i) n (i + 1) else xs
def sort (xs : Array Nat) : Array Nat := sortFrom xs xs.size 1

/-- Lean's own `qsort`. -/
def ranked (xs : Array Nat) : Array Nat := xs.qsort (· < ·)
/-- Only from place `i` up to `j`, and the largest one first. -/
def rankedPart (xs : Array UInt64) (i j : Nat) : Array UInt64 := xs.qsort (· > ·) i j

/-! ## Arrays in other values, and the other way around -/

/-- Put `x` in row `i`. -/
def inRow (rows : Array (Array Nat)) (i x : Nat) : Array (Array Nat) := if _ : i < rows.size then rows.set i (rows[i].push x) else rows
structure Pile where
  things : Array Nat
  /-- How often somebody put something on it. -/
  often  : Nat
def Pile.put (p : Pile) (x : Nat) : Pile := ⟨p.things.push x, p.often + 1⟩

end Tests.Making
