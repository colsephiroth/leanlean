import Tests.X86.Making
import Tests.X86.Values
import LeanLean.Programs.X86.Native

/-! Functions that make values and that the compiler says no to so far, and what it tells you then. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86 Tests.Values

/-! ## What comes in -/

def lend (xs : @& List UInt64) (x : UInt64) : List UInt64 := x :: xs
/--
error: So far a function that makes values gets everything to keep, so leave out the @& in front of the type of 'xs'.
-/
#guard_msgs in
compile_def lend

def twoTimes {α : Type} (x : α) : List α := [x, x]
/--
error: So far I can only compile functions for one fixed type, and 'α' can be any type.
-/
#guard_msgs in
compile_def twoTimes

/-! ## Functions -/

/-- Without the `@&`, it keeps the function, and that takes a pool. `Handed.lean` has one of those. -/
def atZero (f : @& (Nat → UInt64)) : UInt64 := f 0
/--
error: So far a function that answers with a number can't get another function, unless it's clear from the start which one:
  Nat → UInt64
-/
#guard_msgs in
compile_def atZero

def tryIt (f : Nat → Option Nat) (x : Nat) : New (Option Nat) := make (f x)
/--
error: So far a function in `New` can't get another function or make one, unless it's clear from the start which one.
-/
#guard_msgs in
compile_def tryIt

def lendIt (f : @& (Nat → Option Nat)) (x : Nat) : Option Nat := f x
/--
error: So far a function that makes values gets everything to keep, so leave out the @& in front of the type of 'f'.
-/
#guard_msgs in
compile_def lendIt

/-! ## What's in it -/

/-- A function that makes values can pass bytes on, and not look at them so far. -/
def only (b : ByteArray) : List Nat := [b.size]
/--
error: So far I can't take this apart, only go through it by number:
  x✝
-/
#guard_msgs in
compile_def only

structure Token where
  letter : Char
  line   : Nat
def token (c : Char) (n : Nat) : Token := ⟨c, n⟩
/-- error: So far I can't make a cell with a number of 4 boxes in it. -/
#guard_msgs in
compile_def token

/-! A new expression has a hash in it, and that comes from Lean's own C. Nobody proved what that does, so the claim has to name it. -/

/--
error: 'Lean.Expr.mkAppData' is C, and nobody has proved what it does.
To use it anyway, say so: compile_def Lean.mkApp trusting Lean.Expr.mkAppData. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def Lean.mkApp
/-- error: 'Lean.mkApp' doesn't call 'mixHash', so there's nothing to trust. -/
#guard_msgs in
compile_def Lean.mkApp trusting mixHash Lean.Expr.mkAppData

/-! ## What it does -/

/-- Two functions that call each other, and the type of what they get has a length in it. That length would have to change along with the list. -/
def sorted (xs : List UInt64) : List UInt64 := xs.mergeSort
/--
error: I can't put something else in the place of this:
  v✝²
in
  List.MergeSort.Internal.mergeTR (List.MergeSort.Internal.mergeSortTR₂.run'✝ (fun a b => decide (a ≤ b)) v✝)
    (List.MergeSort.Internal.mergeSortTR₂.run✝ (fun a b => decide (a ≤ b)) ⟨snd✝, h✝¹⁰⟩) fun a b => decide (a ≤ b)
-/
#guard_msgs in
compile_def sorted

/-! ## In `New` -/

def noMake (xs : List UInt64) : New (List UInt64) := return half xs
/--
error: This may need new memory, and in a function in `New` that has to be inside of a `make`, so that everybody can see where it can go wrong:
  List.mapTR.loop (fun x => x / 2) x✝ v✝
Write `make (…)` around the value, and use what comes of it, like `let ys ← make (…)`.
-/
#guard_msgs in
compile_def noMake

def again (n : Nat) (xs : List UInt64) : New (List UInt64) := match n with
  | 0 => return xs
  | n + 1 => do again n (← make (0 :: xs))
/--
error: So far a function in `New` that works with values can't call itself, or another one that does:
  again (n - 1) v✝
Put the part that calls itself in an ordinary function, and `make` around the call.
-/
#guard_msgs in
compile_def again

def withBlock (xs : List UInt64) : New (List UInt64) := do
  let _ ← Buf.new 16
  return xs
/--
error: So far a function in `New` can work with blocks or with values like lists, and not with both.
-/
#guard_msgs in
compile_def withBlock

def howLong (xs : @& List UInt64) : New UInt64 := do
  let ys ← make (0 :: xs)
  return .ofNatWrapping ys.length
/--
error: So far only a function that answers with a value in memory, like a list, can use `make`. The answer here is something else.
-/
#guard_msgs in
compile_def howLong

/-! ## Using it

Lean's own values come from Lean's own memory, and these functions need a pool. -/

/--
error: So far I can't hand over something of this type:
  List UInt64
-/
#guard_msgs in
use_compiled half

/-! ## Something to do with references

`Acting.lean` has functions that get another one that works with references. These are the ones that don't work yet. -/

def feedTwo (g : (Nat → BaseIO Nat) → BaseIO Nat) (f : Nat → BaseIO Nat) (r : IO.Ref Nat) : BaseIO Nat := do
  r.set 5
  g f
/--
error: So far a function that somebody hands over can't get another one in `IO` itself:
  (Nat → BaseIO Nat) → BaseIO Nat
-/
#guard_msgs in
compile_def feedTwo

def feedAll (fs : List (Nat → BaseIO Unit)) (r : IO.Ref Nat) : BaseIO Unit := do
  for f in fs do f (← r.get)
/--
error: So far something to do in `IO` can't come out of another value, like a list, in a function that works with references:
  x __do_lift✝
-/
#guard_msgs in
compile_def feedAll

def handOut (r : IO.Ref Nat) : BaseIO (Nat → BaseIO Unit) := do
  r.set 5
  return fun x => r.set x
/--
error: So far something to do with references can only be done, or handed to another function. It can't be in an answer, a list or any other value.
-/
#guard_msgs in
compile_def handOut

def keepIt (r : IO.Ref (Option (Nat → BaseIO Unit))) (f : Nat → BaseIO Unit) : BaseIO Unit := r.set (some f)
/--
error: So far a function that works with references can call a function in `IO` that it gets, or hand it to another function, but it can't keep it in a value or a reference. This one keeps 'f'.
-/
#guard_msgs in
compile_def keepIt

end Tests.Making
