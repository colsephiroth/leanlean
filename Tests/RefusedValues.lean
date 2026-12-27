import Tests.X86.Values
import LeanLean.Rows

/-! Functions on lists and values that the compiler says no to, and what it tells you then. -/

namespace Tests.Values
open LeanLean Compile

/-! ## A function that answers with a number

It can only look at values. The ones that make new ones are in `RefusedMaking.lean`. -/

def noMark (xs : List UInt64) : Bool := xs.isEmpty
/--
error: 'xs' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look:
  (xs : @& List UInt64)
-/
#guard_msgs in
compile_def noMark

/-- To Lean, the mark is only about the first `UInt64` here. -/
def markInTheWrongPlace (p : @& UInt64 × UInt64) : UInt64 := p.1
/--
error: The @& in front of 'p' is only about the first part of its type. Put brackets around the whole type:
  @& (UInt64 × UInt64)
-/
#guard_msgs in
compile_def markInTheWrongPlace

def oneMore (x : UInt64) (xs : @& List UInt64) : UInt64 := total (x :: xs)
/--
error: I can't turn this into x86-64 code yet:
  x :: xs
This makes a new value, and that takes new memory. So far a function that answers with a number can only look at values.
-/
#guard_msgs in
compile_def oneMore

/-! ## What's in it -/

/-- It can go through a list of these, but it can't look at one. -/
def zeroFirst (xs : @& List Int) : Bool :=
  match xs with
  | [] => false
  | x :: _ => x.natAbs == 0
/--
error: I can't turn this into x86-64 code yet:
  xs.head
I don't know yet what something of this type looks like in memory:
  Int
-/
#guard_msgs in
compile_def zeroFirst

set_option linter.panic false in
/-- Lean has an answer for this when there's nothing at `i`: 0. Nobody asked for that one. -/
def orZero (xs : @& Array UInt64) (i : Nat) : UInt64 := xs[i]!
/--
error: This makes up an answer if there's nothing at that place:
  xs[i]!
Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
-/
#guard_msgs in
compile_def orZero

/-- A text in the code is a value too, and so far nobody makes it. -/
def isYes (s : @& String) : Bool := s = "yes"
/--
error: I can't turn this into x86-64 code yet:
  "yes"
This makes a new value, and that takes new memory. So far a function that answers with a number can only look at values.
-/
#guard_msgs in
compile_def isYes

def withOneMore (xs : @& Array UInt64) (x : UInt64) : UInt64 := (xs.push x).foldl (·.wrappingAdd ·) 0
/--
error: I can't turn this into x86-64 code yet:
  xs
This does something with an array that I don't know yet. So far I know xs[i], xs[i]?, xs.getD, xs.size, `for x in xs`, foldl, any, all and contains.
-/
#guard_msgs in
compile_def withOneMore

/-- `return` inside a loop makes an `Option`, and that's a new value. -/
def place (xs : @& Array UInt64) (x : UInt64) : UInt64 := Id.run do
  let mut i := 0
  for y in xs do
    if x = y then return i
    i := i.wrappingAdd 1
  return i
/--
error: 'now' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look:
  (now : @& Option UInt64 × UInt64)
-/
#guard_msgs in
compile_def place

def apply (fs : @& List (UInt64 → UInt64)) (x : UInt64) : UInt64 :=
  match fs with
  | [] => x
  | f :: _ => f x
/--
error: I can't turn this into x86-64 code yet:
  fs.head x
I can't tell which function this is.
-/
#guard_msgs in
compile_def apply

def small (xs : @& List UInt32) : UInt64 :=
  match xs with
  | [] => 0
  | x :: _ => x.toUInt64
/--
error: I can't turn this into x86-64 code yet:
  xs.head
So far I can't work with a UInt32.
-/
#guard_msgs in
compile_def small

structure Weighted where
  weight : Float
  x : UInt64
def Weighted.get (w : @& Weighted) : UInt64 := w.x
/--
error: So far I can't describe a cell with something of this type in it:
  Float
-/
#guard_msgs in
compile_def Weighted.get

/-- A type that depends on a number. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} (x : α) (xs : Vec α n) : Vec α (n + 1)
def Vec.head {n : Nat} (v : @& Vec UInt64 (n + 1)) : UInt64 := match v with | .cons x _ => x
/--
error: I can't describe yet what a value of this type is made of:
  Vec UInt64 (n + 1)
-/
#guard_msgs in
compile_def Vec.head

/-! ## What it does with it -/

def anyLength {α : Type} (xs : @& List α) : Bool := xs.isEmpty
/--
error: So far I can only compile functions for one fixed type, and 'α' can be any type.
-/
#guard_msgs in
compile_def anyLength

def howMany (xs : @& List UInt64) : Nat := xs.length
/--
error: I can't turn this into x86-64 code yet:
  xs.length
'List.length' calls itself, and it works for any type or with any function. So far I can only call a function that's for one fixed type, like UInt64. Write one that's only for what you need here, and compile it first.
-/
#guard_msgs in
compile_def howMany

def eachOne (xs : @& List UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for x in xs do sum := sum.wrappingAdd x
  return sum
/--
error: I can't turn this into x86-64 code yet:
  xs
So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself.
-/
#guard_msgs in
compile_def eachOne

def sameLists (xs ys : @& List UInt64) : Bool := xs == ys
/--
error: I can't turn this into x86-64 code yet:
  xs = ys
So far I can only compare numbers.
-/
#guard_msgs in
compile_def sameLists

/-- Going back up through both lists takes stack for each one inside, and so far that sum is too hard. -/
def allOfThem (xs : @& List (List UInt64)) : UInt64 :=
  match xs with
  | [] => 0
  | x :: xs => (total x).wrappingAdd (allOfThem xs)
/--
error: It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that.
-/
#guard_msgs in
compile_def allOfThem

/-- Everything that it looks at here takes a register, and there are only so many. -/
def dot (xs ys : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs, ys with
  | x :: xs, y :: ys => dot xs ys (sum.wrappingAdd (x.wrappingMul y))
  | _, _ => sum
/--
error: 'Tests.Values.dot' has too much to remember on the way: there are only 6 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too.
Put a part of it in a function of its own, and write @[noinline] in front of that.
-/
#guard_msgs in
compile_def dot

end Tests.Values
