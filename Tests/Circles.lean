import LeanLean

/-! Functions that the compiler once couldn't get through. It put a number into a box and took it out again, or it made an array out of an array, over and over.
`Tests/X86/Circles.lean` and `Tests/Arm/Circles.lean` compile them. -/

namespace Tests.Making

/-- `n` steps from `x` on. `Nat.repeat` is a function of Lean's own that calls itself, so it gets its numbers in a box. **Math:** fⁿ(x), with f(x) = 3x mod (m + 1) -/
def stepsFrom (n m x : Nat) : Nat := n.repeat (fun x => (3 * x) % (m + 1)) x
/-- There's a part in here that nobody gets to: for a number below 0, Lean asks whether 3 is even. **Math:** a³ -/
def cubed (a : Int) : Int := a ^ 3

/-! ## Is anything in there? -/

def orZero (xs : Array Nat) : Array Nat := if xs = #[] then #[0] else xs
/-- The answer to the question is the proof that there is a first one. -/
def firstItem (xs : Array Nat) : Option Nat := if h : xs ≠ #[] then some (xs[0]'(Array.size_pos_iff.2 h)) else none
def sizeIfOther (xs ys : Array Nat) : Option Nat := if xs = ys then none else some xs.size

end Tests.Making
