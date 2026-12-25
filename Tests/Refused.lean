import Tests.Functions

/-! Functions that the compiler says no to: some of them cheat with their memory, and some are more than it knows today. It's the same for
every kind of computer. -/

namespace Tests
open Leanlean Compile

/-! ## Functions that cheat

The use-it-once check refuses these, but the functions are still there after the error. The compiler keeps its own account of the
permissions, so it says no as well, without asking the check. -/

/-- error: `b` is used twice. -/
#guard_msgs (substring := true) in
def takesItBack (b : Buf) (h : 0 < b.size) : Buf :=
  let _changed := b.set 0 7
  b
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def takesItBack

#guard_msgs (drop error) in
def fromNothing (_b : Buf) : Buf := by
  constructor
  case size => exact 1
  case ptr => exact ⟨100⟩
  case items => exact .mk #v[0]
  case fits => decide
  case own => constructor
/--
error: I can't turn this into x86-64 code yet:
  { }
This makes up a permission out of nothing.
-/
#guard_msgs in
compile_def fromNothing

/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def bad

/-! ## Functions that cheat with a loan

Lean refuses each of these where it's written. The function is still there after the error, and then the compiler says no by itself. -/

/--
error: `b` is only lent to this function, so it can't be used up.
There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def writesToLoan (b : @& Buf) (h : 0 < b.size) : UInt8 := let c := b.set 0 7; c[0]'h
/--
error: This is only lent to the function:
  b
It may look at it, but not change it or keep it.
-/
#guard_msgs in
compile_def writesToLoan

#guard_msgs (drop error) in
def keepsLoan (b : @& Buf) : Buf := b
/--
error: This is only lent to the function:
  b
It may look at it, but not change it or keep it.
-/
#guard_msgs in
compile_def keepsLoan

/-- One argument to look at, and one to change. That's fine, as long as they aren't the same block. -/
def copyFirst (from_ : @& Buf) (to : Buf) (h : 0 < from_.size) (h' : 0 < to.size) : Buf := to.set 0 from_[0]

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def writesWhileLent (b : Buf) (h : 0 < b.size) : Buf := copyFirst b (b.set 0 7) h h
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def writesWhileLent

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def bothAtOnce (b : Buf) (h : 0 < b.size) : Buf := copyFirst b b h h

/--
error: `b` is gone here.
It was already used up on line 112. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def looksTooLate (b : Buf) (h : 0 < b.size) : Buf :=
  let c := b.set 0 7
  c.set 0 (first b h) h
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def looksTooLate

/-! ### A task that keeps looking

A task runs on the side. If it only borrowed the block, nobody could tell when it's done. So it has to take what it looks at. -/

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def looksOnTheSide (b : Buf) (h : 0 < b.size) : Task UInt8 × Buf := let t := Task.spawn fun _ => b[0]; (t, b.set 0 7)

def onTheSide (f : Unit → UInt8) : Task UInt8 := Task.spawn f
/--
error: `b` is only lent to this function, and this task could still look at it when that's over.
Nobody could tell when it's safe to write there again.
-/
#guard_msgs in
def lendsToATask (b : @& Buf) (h : 0 < b.size) : Task UInt8 := onTheSide fun _ => b[0]

/-- Handing the block over for good is fine. -/
def givesToATask (b : Buf) (h : 0 < b.size) : Task Buf := Task.spawn fun _ => b.set 0 b[0]

/-! ### Fine, and it stays fine -/

def lendsTwice (b : Buf) (h : 0 < b.size) : UInt8 × UInt8 × Buf := (first b h, first b h, b)
def lendsInTheSameLine (b : Buf) (h : 0 < b.size) : Buf := b.set 0 (first b h)
def lendsOn (b : @& Buf) (h : 0 < b.size) : UInt8 := first b h + first b h
def maybeFirst (b : @& Buf) : Option UInt8 := b[0]?

/-- A function that calls itself can go through the whole block. The compiler can't do this one yet. -/
def total (b : @& Buf) (sum : UInt64 := 0) (i : Nat := 0) : UInt64 :=
  if h : i < b.size then total b (sum + b[i].toUInt64) (i + 1) else sum
termination_by b.size - i

/-! ### Where it says no, and you'd want a yes

Lending doesn't settle these. `@&` marks an argument, and what a loop does with each round isn't one. -/

/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def totalLoop (b : @& Buf) : Nat := Id.run do
  let mut sum := 0
  for h : i in [0:b.size] do
    sum := sum + b[i].toNat
  return sum

/-! ## What it says no to

These are limits of today's compiler. None of these functions is wrong. -/

def triple (x : UInt64) : UInt64 := 3 * x
/--
error: I can't turn this into x86-64 code yet:
  3 * x
So far I only know the function's own argument, numbers, bytes that it loads, what other functions answer, and +.
-/
#guard_msgs in
compile_def triple

def length (b : Buf) : UInt64 := .ofNat b.size
/--
error: 'Tests.length' forgets memory that it owns, and so far I can't give memory back.
If it only looks at that, mark the argument with @&. Then it's only lent.
-/
#guard_msgs in
compile_def length

def maybe (b : Buf) (h : 0 < b.size) : Buf := if b.size = 3 then b else b.set 0 7
/--
error: I can't turn this into x86-64 code yet:
  if b.size = 3 then b else b.set 0 7 h
So far I can't choose between two ways to go on.
-/
#guard_msgs in
compile_def maybe

/-! There's no single instruction for numbers this big, so far. -/

def bigNumber (x : UInt64) : UInt64 := x + 0x100000000
/--
error: I can't turn this into x86-64 code yet:
  UInt64.toBitVec 4294967296
So far I only know numbers below 4294967296.
-/
#guard_msgs in
compile_def bigNumber

end Tests
