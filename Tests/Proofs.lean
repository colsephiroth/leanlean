import LeanLean.Letters

/-! Functions that ask for a proof, and ones that call those. A proof isn't there when the program runs, so none of this costs anything. `Tests/X86/Proofs.lean` and `Tests/Arm/Proofs.lean` compile them. -/

namespace Tests.Making

/-- **Math:** [xᵢ₋₁, …, x₀], and i ≤ |xs| is asked for

**English:** everything before place `i`, from the back. Because of the proof, there's no question about the range in the machine code. -/
def backFrom (xs : Array Nat) (i : Nat) (h : i ≤ xs.size) : List Nat := match i with
  | 0 => []
  | n + 1 => xs[n] :: backFrom xs n (by omega)
/-- The same for any `i`. If it's too large, there's nothing. -/
def backFromAny (xs : Array Nat) (i : Nat) : List Nat := if h : i ≤ xs.size then backFrom xs i h else []

/-- **Math:** [x₁ + y₁, …, xₙ + yₙ], for two lists that are as long as each other

**English:** one list can't be over before the other one, and the compiler finds that out from the proof. So there's no code for that case. -/
def addUp (xs ys : List Nat) (h : xs.length = ys.length) : List Nat := match xs, ys, h with
  | [], [], _ => []
  | x :: xs, y :: ys, h => (x + y) :: addUp xs ys (by simpa using h)
def sums (xs ys : List Nat) : List Nat := if h : xs.length = ys.length then addUp xs ys h else []

/-- The first item once more in front, and there has to be one. -/
def headAgain (xs : List Nat) (h : xs ≠ []) : List Nat := xs.head h :: xs
def headTwice (xs : List Nat) : List Nat := match xs with
  | [] => []
  | x :: xs => headAgain (x :: xs) (by simp)

/-- What's in there, and there has to be something. -/
def alone (o : Option String) (h : o.isSome) : List String := [o.get h]
def asList (o : Option String) : List String := if h : o.isSome then alone o h else []

/-- There's a name for each number below 3, and nothing to say about the others. -/
def smallName (n : Nat) (h : n < 3) : String := match n, h with
  | 0, _ => "zero"
  | 1, _ => "one"
  | 2, _ => "two"
def nameOf (n : Nat) : String := if h : n < 3 then smallName n h else "many"

/-- Put `x` at place `i`, and the item from there at place `j`. Both proofs come from the question before. -/
def trade (xs : Array Nat) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) (x : Nat) : Array Nat := (xs.swap i j).set i x (by simpa using hi)
def tradeAny (xs : Array Nat) (i j x : Nat) : Array Nat := if h : i < xs.size ∧ j < xs.size then trade xs i j h.1 h.2 x else xs

<<<<<<< HEAD
=======
/-! A type can speak of another argument. A `Fin xs.length` is a place in that very list, so there's no other proof to ask for. -/

def itemAt (xs : List String) (i : Fin xs.length) : List String := [xs.get i]
def itemAtAny (xs : List String) (i : Nat) : List String := if h : i < xs.length then itemAt xs ⟨i, h⟩ else []
/-- A part of an array, and it says itself that it's in range. -/
structure Part where
  first : Nat
  last  : Nat
  right : first < last
/-- The items at both ends of the part. -/
def Part.both (p : Part) (xs : Array Nat) (h : p.last < xs.size) : List Nat := [xs[p.first]'(Nat.lt_trans p.right h), xs[p.last]]
def ends (xs : Array Nat) (i j : Nat) : List Nat := if h : i < j then if h' : j < xs.size then Part.both ⟨i, j, h⟩ xs h' else [] else []

>>>>>>> origin/main
/-! A type can have a name of its own, and a place in a string is a structure around a number. Comparing two of those is comparing two numbers. -/

/-- The number of a variable. -/
abbrev Var := Nat
/-- **Math:** vs ∪ {v}, if vs goes up -/
def insertVar (v : Var) (vs : List Var) : List Var := match vs with
  | [] => [v]
  | w :: vs => bif v == w then w :: vs else bif Nat.blt v w then v :: w :: vs else w :: insertVar v vs
/-- **Math:** max(p, q) -/
def laterOf (p q : String.Pos.Raw) : List Nat := if p ≤ q then [q.byteIdx] else [p.byteIdx]

end Tests.Making
