import LeanLean
import Tests.Values

/-! Functions that make new functions while they run. A new one remembers what it needs, and somebody calls it later. -/

namespace Tests.Fresh
open LeanLean Tests.Values

/-! ## Make some -/

/-- One for each number, and each remembers its own. -/
def adders (ks : List Nat) : List (Nat → Nat) := match ks with
  | [] => []
  | k :: ks => (fun x => x + k) :: adders ks

/-- One that remembers two things, and has a box around its number. -/
def scaled (k : UInt64) (ys : List UInt64) : Option (UInt64 → UInt64) := match ys with
  | [] => none
  | y :: _ => some fun x => (x.wrappingMul k).wrappingAdd y

/-- One that remembers a whole list. -/
def before (xs : List UInt64) : Option (List UInt64 → List UInt64) := some fun ys => xs ++ ys

/-- One of two, and which one it is comes out while the program runs. -/
def oneOf (b : Bool) (k : Nat) : Option (Nat → Nat) := some (if b then fun x => x + k else fun x => x * k)

/-- Two that remember nothing. -/
def plain (xs : List Nat) : List (Nat → Nat) := match xs with
  | [] => []
  | _ :: _ => [fun x => x, fun x => x + 1]

/-- With two arguments: the first one makes another new function. -/
def plus (k : Nat) : Option (Nat → Nat → Nat) := some fun x y => x + y + k

/-- Each remembers the one that comes after it, and calls it. -/
def chained (ks : List Nat) : List (Nat → Nat) := match ks with
  | [] => [fun x => x]
  | k :: ks => match chained ks with
    | [] => []
    | f :: fs => (fun x => f (x + k)) :: f :: fs

/-- One after the other, with two that somebody else hands over. -/
def after (f g : Nat → Nat) : Option (Nat → Nat) := some (f ∘ g)

/-- Add `k` for `n` times, with one function behind the other. -/
def again (k n : Nat) : Option (Nat → Nat) := match n with
  | 0 => some id
  | n + 1 => match again k n with
    | none => none
    | some f => some (f ∘ (· + k))

def doubled (xs : List UInt64) : List UInt64 := match xs with
  | [] => []
  | x :: xs => x.wrappingAdd x :: doubled xs

/-- Two that go through a list, however long it is. The first one has a name already. -/
def deeper (k : UInt64) : List (List UInt64 → List UInt64) := [doubled, fun xs => k :: doubled xs]

/-! These three make what the functions in `Tests/Handed.lean` want to get. The tests on a chip make one with these, and hand it over. -/

/-- One that says yes or no. -/
def below (k : Nat) : Option (Nat → Bool) := some fun x => x < k
/-- One that gets a list and then a number. -/
def listFirst (k : Nat) : Option (List Nat → Nat → List Nat) := some fun xs x => (x + k) :: xs
/-- The same, the other way around. -/
def listLast (k : Nat) : Option (Nat → List Nat → List Nat) := some fun x xs => (x + k) :: xs

/-! ## Make some and use them -/

/-- Call each of these. -/
def callEach (x : Nat) (fs : List (Nat → Nat)) : List Nat := match fs with
  | [] => []
  | f :: fs => f x :: callEach x fs

/-- `x + k` for each `k`, the long way around: with a new function for each of them. -/
def addEach (x : Nat) (ks : List Nat) : List Nat := callEach x (adders ks)

/-! The same with 64-bit numbers. Here nobody needs more than 16 boxes for an answer, so there's a claim with nothing left open. -/

def shifts (ks : List UInt64) : List (UInt64 → UInt64) := match ks with
  | [] => []
  | k :: ks => (fun x => x.wrappingAdd k) :: shifts ks
def callAll (x : UInt64) (fs : List (UInt64 → UInt64)) : List UInt64 := match fs with
  | [] => []
  | f :: fs => f x :: callAll x fs
def shiftEach (x : UInt64) (ks : List UInt64) : List UInt64 := callAll x (shifts ks)

/-- Here it's clear from the start which function it is, so `compile_def` puts it right in, and no new one gets made. -/
def addToAll (k : Nat) (xs : List Nat) : List Nat := xs.map fun x => x + k

end Tests.Fresh
