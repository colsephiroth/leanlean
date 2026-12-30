import LeanLean.Lint.Panic

/-! Kinds of `match` that take more than one look at a constructor. Lean turns each of them into a function of its own, and puts proofs around what comes next, like that a number is a 5. `X86/Matches.lean` and `Arm/Matches.lean` compile these. -/

namespace Tests.Making

/-! ## Something that's written in the pattern -/

/-- Numbers that can be below 0. -/
def kindOf : List Int → Nat
  | 0 :: _       => 1
  | -1 :: _      => 2
  | 5 :: -7 :: _ => 3
  | _            => 0
/-- A letter that comes out of an array. -/
def placeOf (xs : Array Char) (i : Nat) : Option Nat :=
  if h : i < xs.size then
    match xs[i] with
    | 'z' => some 0
    | _   => some i
  else none
/-- The same in a loop. -/
def openCount (xs : Array Char) (k : Nat) : Nat := Id.run do
  let mut n := k
  for c in xs do
    match c with
    | '(' => n := n + 1
    | ')' => n := 0
    | _   => n := n + 2
  return n
/-- An array of one or two. -/
def upToTwo (xs : Array Nat) : Nat := match xs with
  | #[]     => 0
  | #[a]    => a
  | #[a, b] => a + b
  | _       => 9

/-! ## Counting down inside of another pattern -/

def threeLess : Option Nat → Nat
  | some (n + 3) => n
  | some n       => n + 10
  | none         => 7
/-- The two ways to make an `Int`. -/
def takenApart : List Int → Nat
  | .ofNat (n + 1) :: _ => n
  | .negSucc n :: _     => n
  | _                   => 0

/-! ## With a proof in it -/

/-- The proof goes into the answer, so what was asked has to come with it. -/
def unlessZero (i : Int) : Option { k : Int // k ≠ 0 } := if h : i = 0 then none else some ⟨i, h⟩
/-- Here a proof comes in with the number, and it's about each number on the way down. -/
def aboveThree : { n : Nat // n > 3 } → Nat
  | ⟨n + 4, _⟩ => n
  | ⟨n, _⟩     => n
/-- Each way knows how long the list is, and only because of that there's a first or a second one. -/
def firstTwo (xs : List Nat) : Nat := match h : xs.length with
  | 0     => 7
  | 1     => xs[0]
  | _ + 2 => xs[1]
/-- The empty list never comes in. -/
def frontOf : (xs : List Nat) → xs ≠ [] → Nat
  | [], h     => absurd rfl h
  | x :: _, _ => x

/-! ## On the way to a `match` -/

/-- With an argument that nobody has to write. To Lean, `Nat := 4` is a type of its own. -/
def fullOf (n : Nat := 4) (xs : Array Char := #[]) : Array Char := match n with
  | 0     => xs
  | n + 1 => fullOf n (xs.push 'a')
/-- Everything that `fullOf` gets is written here. It still has to run in the program, and not while this gets compiled. -/
def threeAnd (k : Nat) : List Nat := [(fullOf 3).size, k]
/-- A loop that hands a second number on. -/
def besidesZ (xs : Array Char) : StateT Nat Id Nat := do
  let mut n := 0
  for c in xs do
    match c with
    | 'z' => modify (· + 1)
    | _   => n := n + 1
  return n
/-- Only one of the two numbers is wanted here. -/
def noZ (xs : Array Char) : List Nat := [(besidesZ xs 0).1]

end Tests.Making
