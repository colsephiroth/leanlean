import LeanLean.Runtime.Alloc.New
import LeanLean.Lint.Named
import LeanLean.Lint.PanicMath

/-! Functions that look at lists, at an `Option` and at types of their own, in ordinary Lean. What their machine code does is in `X86/Values.lean` and `Arm/Values.lean`, and `Layouts.lean` has it
for a made-up layout too. -/

namespace Tests.Values
open LeanLean

/-! ## Lists -/

/-- All of them together, the way everyone writes it. It calls itself and then still has something to do, so it needs stack for every one. -/
def total (xs : @& List UInt64) : UInt64 :=
  match xs with
  | [] => 0
  | x :: xs => x.wrappingAdd (total xs)

/-- The same, but it calls itself as the very last thing, and that takes no stack. -/
def addUp (xs : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs with
  | [] => sum
  | x :: xs => addUp xs (sum.wrappingAdd x)

/-- How many there are. It never looks at one, so it doesn't matter what they are. -/
def count (xs : @& List String) (n : UInt64) : UInt64 :=
  match xs with
  | [] => n
  | _ :: xs => count xs (n.wrappingAdd 1)

def member (x : UInt64) (xs : @& List UInt64) : Bool :=
  match xs with
  | [] => false
  | y :: ys => x == y || member x ys

/-- Two things get smaller at once. -/
def nth (xs : @& List UInt64) (n : Nat) (other : UInt64) : UInt64 :=
  match xs, n with
  | [], _ => other
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n other

/-- Looking two steps ahead. -/
def everyOther (xs : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs with
  | [] => sum
  | [x] => sum.wrappingAdd x
  | x :: _ :: xs => everyOther xs (sum.wrappingAdd x)

/-- Something else than the structure gets smaller. The list that stays goes on whole. -/
def longer (xs ys : @& List UInt64) : Bool :=
  match xs, ys with
  | [], _ => false
  | _ :: _, [] => true
  | _ :: xs, _ :: ys => longer ys xs == false && !sameLength xs ys
termination_by xs.length + ys.length
where
  sameLength (xs ys : @& List UInt64) : Bool :=
    match xs, ys with
    | [], [] => true
    | _ :: xs, _ :: ys => sameLength xs ys
    | _, _ => false

def bytes (xs : @& List UInt8) (sum : UInt64) : UInt64 :=
  match xs with
  | [] => sum
  | x :: xs => bytes xs (sum.wrappingAdd x.toUInt64)

def allTrue (xs : @& List Bool) : Bool :=
  match xs with
  | [] => true
  | x :: xs => x && allTrue xs

/-- The numbers in here can be any size to Lean. The claim is for a list where each one fits. -/
def biggest (xs : @& List Nat) (n : Nat) : Nat :=
  match xs with
  | [] => n
  | x :: xs => if n < x then biggest xs x else biggest xs n

/-- Lean's own functions work too, as long as they don't call themselves. -/
def second (xs : @& List UInt64) (other : UInt64) : UInt64 := xs.tailIfAny.headD other

/-- The proof says that there's a first one. It's gone when the program runs, and the code still never looks where nothing is. -/
def first (xs : @& List UInt64) (h : xs ≠ []) : UInt64 := xs.head h

/-- What two lists come to. It lends the same memory twice, one after the other. -/
def both (xs ys : @& List UInt64) : UInt64 := (total xs).wrappingMul (total ys)
/-- Three lists at once, and a number. Each turn looks at six words in memory, and that's more than there are registers for. -/
def triple (xs ys zs : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs, ys, zs with
  | x :: xs, y :: ys, z :: zs => triple xs ys zs (sum.wrappingAdd ((x.wrappingMul y).wrappingAdd z))
  | _, _, _ => sum
/-- Eight lists are more numbers than there are registers for on any of the two chips. The one that counts is the first one that isn't empty. -/
def firstOfEight (a b c d e f g h : @& List UInt64) (other : UInt64) : UInt64 :=
  match a with
  | x :: _ => x
  | [] => match h with
    | x :: _ => x ^^^ 1
    | [] => match b, g with
      | x :: _, y :: _ => x.wrappingSub y
      | _, _ => match c, d, e, f with
        | [], [], [], x :: _ => x ^^^ 2
        | [], [], x :: _, _ => x ^^^ 3
        | _ :: x :: _, _, _, _ => x ^^^ 4
        | _, _, _, _ => other

/-- **Math:** sum + x₁y₁ + x₂y₂ + …

**English:** two lists at once, and that takes every register that there is. -/
def dot (xs ys : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs, ys with
  | x :: xs, y :: ys => dot xs ys (sum.wrappingAdd (x.wrappingMul y))
  | _, _ => sum

/-- An empty list takes no memory, so it can be written down. -/
def withEmpty (xs : @& List UInt64) (more : Bool) : UInt64 := addUp (if more then xs else []) 1

/-- A loop that goes through the list each time. -/
def often (xs : @& List UInt64) (n : Nat) : UInt64 := Id.run do
  let mut sum := 0
  for i in [0:n] do
    sum := addUp xs (sum.wrappingMul (.ofNatWrapping i))
  return sum

@[noinline] def times (p : @& (UInt64 × UInt64)) : UInt64 := p.1.wrappingMul p.2

/-- **Math:** Σ aᵢ · bᵢ -/
def pairs (xs : @& List (UInt64 × UInt64)) (sum : UInt64) : UInt64 :=
  match xs with
  | [] => sum
  | p :: xs => pairs xs (sum.wrappingAdd (times p))

/-- Put the bytes of a list into a block, from box `i` on. This one has memory of its own and changes that, while it looks at something on loan. -/
def fill (xs : @& List UInt8) (b : Buf) (i : Nat) : Buf :=
  match xs with
  | [] => b
  | x :: xs => if h : i < b.size then fill xs (b.set i x) (i + 1) else b

/-- A new block with the bytes of a list in it. -/
def block (xs : @& List UInt8) (n : Nat) : New Buf := do
  let ⟨b, _⟩ ← Buf.new n
  return fill xs b 0

/-! ## Option -/

def orElse (x : @& Option UInt64) (other : UInt64) : UInt64 :=
  match x with
  | none => other
  | some x => x

def isThere (x : @& Option (Option UInt64)) : UInt64 :=
  match x with
  | none => 0
  | some none => 1
  | some (some x) => x

/-! ## Types of our own -/

inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr

/-- It gives one of the names back. -/
def Color.next : Color → Color
  | red => green
  | green => blue
  | blue => red

def Color.isLast (c : Color) : Bool := c = .blue

/-- Numbers of several sizes, a name, a proof and something that nobody can look at yet. -/
structure Point where
  small : Bool
  x : UInt64
  n : Nat
  color : Color
  y : UInt64
  below : x ≤ y
  name : String
  byte : UInt8

def Point.sum (p : @& Point) : UInt64 := p.x.wrappingAdd p.y
def Point.pick (p : @& Point) : UInt64 :=
  if p.small then p.byte.toUInt64 else
  match p.color with
  | .red => p.x
  | .green => .ofNatWrapping p.n
  | .blue => p.y

/-- One without a `Nat`, for `use_compiled`. Its parts have every size that there is, so each one sits in a place of its own. -/
structure Pixel where
  bright : Bool
  x : UInt64
  name : String
  half : UInt32
  color : Color
  next : Option UInt64
  y : UInt64
  quarter : UInt16
  byte : UInt8

def Pixel.sum (p : @& Pixel) : UInt64 := p.x.wrappingAdd (.wrappingMul 3 p.y) |>.wrappingAdd p.byte.toUInt64
def Pixel.pick (p : @& Pixel) : UInt64 :=
  if p.bright then orElse p.next 5 else
  match p.color with
  | .red => p.x
  | .green => p.byte.toUInt64
  | .blue => p.y

/-- Several constructors, some with nothing in them. -/
inductive Shape where
  | dot
  | circle (r : UInt64)
  | box (w h : UInt64)
  | painted (color : Color) (shape : Shape)
  | nothing
  | two (a b : Shape)

def Shape.area (s : @& Shape) : UInt64 :=
  match s with
  | dot => 1
  | circle r => (UInt64.wrappingMul 3 r).wrappingMul r
  | box w h => w.wrappingMul h
  | painted _ s => s.area
  | nothing => 0
  | two a b => a.area.wrappingAdd b.area

def Shape.isRed (s : @& Shape) : Bool :=
  match s with
  | painted .red _ => true
  | _ => false

inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (x : α) (right : Tree α)

def Tree.sum (t : @& Tree UInt64) : UInt64 :=
  match t with
  | leaf => 0
  | node l x r => (l.sum.wrappingAdd x).wrappingAdd r.sum

/-- It goes down only one way, so it takes no stack. -/
def Tree.has (t : @& Tree UInt64) (y : UInt64) : Bool :=
  match t with
  | leaf => false
  | node l x r => if y < x then l.has y else if x < y then r.has y else true

/-- A small language. -/
inductive Term where
  | num (n : UInt64)
  | var (i : UInt8)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)

def Term.eval (x y : UInt64) (t : @& Term) : UInt64 :=
  match t with
  | num n => n
  | var 0 => x
  | var _ => y
  | add a b => (a.eval x y).wrappingAdd (b.eval x y)
  | mul a b => (a.eval x y).wrappingMul (b.eval x y)
  | neg a => (a.eval x y).wrappingNeg

/-- With only one thing in it, a structure is that thing. -/
structure Meters where
  meters : UInt64

def Meters.add (a b : Meters) : Meters := ⟨a.meters.wrappingAdd b.meters⟩

def far (xs : @& List Meters) (sum : Meters) : Meters :=
  match xs with
  | [] => sum
  | x :: xs => far xs (sum.add x)

structure Path where
  steps : List Meters

def Path.length (p : @& Path) : Meters := far p.steps ⟨0⟩

/-! Two types with each other in them, and one that has a list of itself. -/

mutual
inductive Even where
  | zero
  | next (x : UInt64) (n : Odd)
inductive Odd where
  | next (x : UInt64) (n : Even)
end

def Even.sum (n : @& Even) : UInt64 :=
  match n with
  | zero => 0
  | next x (.next y n) => (x.wrappingAdd y).wrappingAdd n.sum

inductive Rose where
  | node (x : UInt64) (more : List Rose)

def Rose.child (t : @& Rose) : UInt64 :=
  match t with
  | node x [] => x
  | node _ (node y _ :: _) => y

/-! ## Something more in the cell

`nodes` is worked out once, when a `Hashed` gets made, and then it's kept in the cell. So Lean's compiler runs other constructors than the ones here, and those put `nodes` in front of everything else. Lean's own `Expr`,
`Level` and `Name` are made the same way, and `Exprs.lean` has functions on those. -/

inductive Hashed where
  | leaf
  | one (deep : Bool) (sub : Hashed)
with
  @[computed_field] nodes : Hashed → UInt64
    | .leaf => 1
    | .one _ sub => sub.nodes.wrappingAdd 1

def Hashed.isDeep (h : @& Hashed) : Bool := match h with | leaf => false | one deep _ => deep
/-- This loads one number. A `leaf` has no cell, so for that one it's 1, just as it says above. -/
def Hashed.size (h : @& Hashed) : UInt64 := h.nodes

/-- A choice between names can have a computed field too. There's no cell to keep it in, so Lean works it out each time. -/
inductive Coin where
  | heads
  | tails
with
  @[computed_field] worth : Coin → UInt64
    | .heads => 5
    | .tails => 6
def Coin.isHeads (c : Coin) : Bool := match c with | heads => true | tails => false
def Coin.twice (c : Coin) : UInt64 := c.worth.wrappingAdd c.worth

/-- The same as `Hashed`, but without `nodes`. So here the constructors are the real ones. -/
inductive Unhashed where
  | leaf
  | one (deep : Bool) (sub : Unhashed)

def Unhashed.isDeep (h : @& Unhashed) : Bool := match h with | leaf => false | one deep _ => deep

/-! These have a `Hashed` in them somewhere, and don't look into it. That's fine. -/

def howManyHashed (hs : @& List Hashed) (n : UInt64) : UInt64 := match hs with | [] => n | _ :: hs => howManyHashed hs (n.wrappingAdd 1)

structure Labeled where
  label : UInt64
  what  : Hashed

def Labeled.get (l : @& Labeled) : UInt64 := l.label

end Tests.Values
