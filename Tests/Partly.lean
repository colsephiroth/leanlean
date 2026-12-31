import Tests.Values
import LeanLean.Compiler.Within

/-! `partial` functions. Lean knows nothing about what those do, so the claim about one is about what comes of its text, for the calls that end. -/

namespace Tests.Partly

/-! ## Only registers -/

/-- Euclid, as a function that calls itself. -/
partial def gcd (a b : UInt64) : UInt64 := if b == 0 then a else gcd b (a % b)

/-- Two calls of a `partial` function. -/
def gcds (a b : UInt64) : UInt64 := gcd a b ^^^ gcd (a / 2) b

/-- A call inside of the argument of another one. -/
partial def ackermann (m n : UInt64) : UInt64 := if m == 0 then n.wrappingAdd 1 else if n == 0 then ackermann (m - 1) 1 else ackermann (m - 1) (ackermann m (n - 1))

/-- A loop with one of those in it. -/
def nextWithout (n m : UInt64) : UInt64 := Id.run do
  let mut n := n
  while gcd n m != 1 do n := n.wrappingAdd 1
  return n

/-- One more number than fits in the registers on x86-64, and each time around they all move on by one place. -/
partial def turnedOn (a b c d e f g : UInt64) : UInt64 :=
  if a == 0 then .wrappingAdd b (.wrappingMul 3 c) ^^^ .wrappingAdd (.wrappingMul 5 d) (.wrappingMul 7 e) ^^^ .wrappingAdd (.wrappingMul 11 f) (.wrappingMul 13 g)
  else turnedOn (a / 2) c d e f g b

/-! ## With numbers of any size, lists and trees -/

/-- Something is left to do after the inner call. -/
partial def steps (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + steps (if n % 2 = 0 then n / 2 else 3 * n + 1)

partial def digits (n : Nat) (out : List Nat) : List Nat := if n < 10 then n :: out else digits (n / 10) (n % 10 :: out)

open Values (Tree)

instance {α : Type} : Inhabited (Tree α) := ⟨.leaf⟩

/-- Numbers for all places, from the top to the bottom. -/
partial def grow (deep : Nat) (n : UInt64) : Tree UInt64 :=
  if deep = 0 then .leaf else .node (grow (deep.saturatingSub 1) (n.wrappingMul 2)) n (grow (deep.saturatingSub 1) ((n.wrappingMul 2).wrappingAdd 1))

partial def inOrder (t : Tree UInt64) (rest : List UInt64) : List UInt64 := match t with
  | .leaf => rest
  | .node a n b => inOrder a (n :: inOrder b rest)

def treeOf (deep : Nat) : List UInt64 := inOrder (grow deep 1) []

/-- Smaller ones, the first one, larger ones. Nothing in here says that the lists get shorter. -/
partial def sort (xs : List Nat) : List Nat := match xs with
  | [] => []
  | x :: xs => sort (xs.filter (· < x)) ++ x :: sort (xs.filter (x ≤ ·))

/-- Everything hangs to the right in the end. A `match` with a way of its own for only some of the values. -/
partial def toRight (t : Tree UInt64) : Tree UInt64 := match t with
  | .node (.node a x b) y c => toRight (.node a x (.node b y c))
  | .node a x (.node b y c) => .node a x (toRight (.node b y c))
  | t => t

/-- For any type and any function, and `halves` says which ones. -/
partial def again {α : Type} (f : α → α) (n : Nat) (x : α) : List α := if n = 0 then [] else x :: again f (n.saturatingSub 1) (f x)
def halves (n : Nat) (x : UInt64) : List UInt64 := again (· / 2) n x

/-- An error ends it too. -/
partial def sumBelow (xs : List Nat) (sum : Nat) : Except String Nat := match xs with
  | [] => .ok sum
  | x :: xs => if x == 13 then .error s!"thirteen after {sum}" else sumBelow xs (sum + x)

set_option linter.panic false in
/-- What an array holds decides if it goes on, and nobody has to prove that it's there. -/
partial def firstAbove (most : Nat) (xs : Array Nat) (i : Nat) : Option Nat :=
  if i < xs.size then if most < xs[i]! then some i else firstAbove most xs (i + 1) else none

set_option linter.panic false in
/-- Two at once. -/
partial def isUp (xs : Array Nat) (i : Nat) : Bool :=
  if i + 1 < xs.size then if xs[i]! ≤ xs[i + 1]! then isUp xs (i + 1) else false else true

/-- Deal the numbers from `n` down to 1, like cards. Seven arguments and the memory for the new lists are too many for the registers. -/
partial def dealt (n : Nat) (a b c d e f : List Nat) : List (List Nat) := if n = 0 then [a, b, c, d, e, f] else dealt (n.saturatingSub 1) b c d e f (n :: a)

end Tests.Partly
