import Tests.X86.Making
import Tests.X86.Values
import LeanLean.X86.Native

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

/-- Lean would put the number of nodes in the same cell, and so far nobody here does that. -/
def oneDeeper (h : Hashed) : Hashed := .one true h
/--
error: So far I can't look into a value of type 'Tests.Values.Hashed', or make one. It has a computed field, and Lean makes it with constructors that keep that field too, so the type doesn't say what's in memory.
-/
#guard_msgs in
compile_def oneDeeper

/-! ## What it does -/

mutual
def evens (n : Nat) : List Nat := match n with | 0 => [] | n + 1 => n :: odds n
def odds (n : Nat) : List Nat := match n with | 0 => [] | n + 1 => evens n
end
/--
error: These functions call each other, and so far I can only do that for one that calls itself: 'evens' and 'odds'
-/
#guard_msgs in
compile_def evens

def sorted (xs : List UInt64) : List UInt64 := xs.mergeSort
/--
error: These functions call each other, and so far I can only do that for one that calls itself: 'sorted', '@List.MergeSort.Internal.mergeSortTR₂.run✝', and '@List.MergeSort.Internal.mergeSortTR₂.run'✝'
-/
#guard_msgs in
compile_def sorted

/-- Going through a tree takes stack for every level, and here that happens again and again in a loop. -/
def build (xs : List UInt64) (t : Tree UInt64) : Tree UInt64 := match xs with | [] => t | x :: xs => build xs (insert t x)
/--
error: It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that.
-/
#guard_msgs in
compile_def build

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

end Tests.Making
