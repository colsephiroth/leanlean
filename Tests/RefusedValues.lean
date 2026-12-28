import Tests.X86.Values
import LeanLean.Rows

/-! Functions on lists and values that the compiler says no to, and what it tells you then. -/

namespace Tests.Values
open LeanLean Compile

/-! ## A function that answers with a number

With `@&` in front of the type it can only look at values. The ones that make new ones are in `RefusedMaking.lean`. -/

/-- Without the mark, a function keeps the list and has to clean it up. So this one goes through a pool, and nothing is wrong with it. -/
def noMark (xs : List UInt64) : Bool := xs.isEmpty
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

/-! ## Constructors that never run

Lean's compiler can put something else in the place of a constructor. Then the type doesn't say what's in memory, and code that goes by the type would read the wrong boxes. The one for `Hashed.isDeep` would give back a piece
of `nodes`, and `X86/NativeValues.lean` shows it doing that. -/

/--
error: I can't turn this into x86-64 code yet:
  h
So far I can't look into a value of type 'Tests.Values.Hashed', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def Hashed.isDeep

/-- It's the same without the `@&`. -/
def keepsHashed (h : Hashed) : Bool := match h with | .leaf => false | .one deep _ => deep
/--
error: So far I can't look into a value of type 'Tests.Values.Hashed', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def keepsHashed

def firstHashed (hs : @& List Hashed) : Bool := match hs with | .one deep _ :: _ => deep | _ => false
/--
error: I can't turn this into x86-64 code yet:
  hs.head
So far I can't look into a value of type 'Tests.Values.Hashed', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def firstHashed

/-- One of Lean's own types. Whether it's a `have` is in the cell, behind a number with the hash in it. -/
def isHave (e : @& Lean.Expr) : Bool := match e with | .letE _ _ _ _ nondep => nondep | _ => false
/--
error: I can't turn this into x86-64 code yet:
  e
So far I can't look into a value of type 'Lean.Expr', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def isHave

/-- A choice between names can have a computed field too. -/
inductive Coin where
  | heads
  | tails
with
  @[computed_field] worth : Coin → UInt64
    | .heads => 5
    | .tails => 6
def Coin.isHeads (c : Coin) : Bool := match c with | heads => true | tails => false
/--
error: So far I can't look into a value of type 'Tests.Values.Coin', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def Coin.isHeads

/-! Anybody can do that to a type of their own. -/

structure Turned where
  x : UInt64
  y : UInt64
unsafe def Turned.flipped (x y : UInt64) : Turned := unsafeCast (y, x)
attribute [implemented_by Turned.flipped] Turned.mk
def Turned.getX (p : @& Turned) : UInt64 := p.x
/--
error: I can't turn this into x86-64 code yet:
  p
So far I can't look into a value of type 'Tests.Values.Turned', or make one. When a program runs, 'Tests.Values.Turned.flipped' takes the place of 'Tests.Values.Turned.mk', so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def Turned.getX

structure Handle where
  number : UInt64
attribute [extern "make_handle"] Handle.mk
def Handle.get (h : Handle) : UInt64 := h.number
/--
error: So far I can't look into a value of type 'Tests.Values.Handle', or make one. When a program runs, code that isn't Lean takes the place of 'Tests.Values.Handle.mk', so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def Handle.get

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
  xs.beq ys
'List.beq' calls itself, and it works for any type or with any function. So far I can only call a function that's for one fixed type, like UInt64. Write one that's only for what you need here, and compile it first.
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
def triple (xs ys zs : @& List UInt64) (sum : UInt64) : UInt64 :=
  match xs, ys, zs with
  | x :: xs, y :: ys, z :: zs => triple xs ys zs (sum.wrappingAdd ((x.wrappingMul y).wrappingAdd z))
  | _, _, _ => sum
/--
error: 'Tests.Values.triple' has too much to remember on the way: there are only 5 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too.
Put a part of it in a function of its own, and write @[noinline] in front of that.
-/
#guard_msgs in
compile_def triple

end Tests.Values
