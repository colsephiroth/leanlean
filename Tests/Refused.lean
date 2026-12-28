import Tests.Functions

/-! Functions that the compiler says no to: some of them cheat with their memory, and some are more than it knows today. It's the same for
every kind of computer. -/

namespace Tests
open LeanLean Compile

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
  case fits | narrow => decide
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
def lendsOn (b : @& Buf) (h : 0 < b.size) : UInt8 := (first b h).wrappingAdd (first b h)
def maybeFirst (b : @& Buf) : Option UInt8 := b[0]?

/-! ### Loops

A `for` loop runs its turns here and now, one after the other. So each turn may look at a block that's lent, or that the function owns. It can't use the block up, because
the next turn wants it too. -/

/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def usesUpInALoop (b : Buf) (h : 0 < b.size) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for i in [0:3] do
    let c := b.set 0 (.ofNat i)
    sum := sum.wrappingAdd (c[0]'h).toUInt64
  return sum

/-- error: `b` is gone here. -/
#guard_msgs (substring := true) in
/-- What the loop changes is `c`, and that's all there is of the block by then. -/
def looksAtTheOldOne (b : Buf) : Buf := Id.run do
  let mut c := b
  for i in [0:b.size] do
    if h : i < b.size then if h' : i < c.size then c := c.set i (b[i] + 1)
  return c
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def looksAtTheOldOne

/-! ## What it says no to

These are limits of today's compiler. None of these functions is wrong. -/

def cube (x : UInt64) : UInt64 := x ^ 3
/--
error: I can't turn this into x86-64 code yet:
  x ^ 3
So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>.
-/
#guard_msgs in
compile_def cube

/-- The chip can only move bits by less than 64 places. A `Nat` that goes far to the left gets too big for a register, but only if it isn't 0. So this one has to be small enough by itself. Without the block, it would go through a pool, where a number can be of any size. -/
def farLeft (_ : @& Buf) (a n : Nat) : UInt64 := .ofNatWrapping (a <<< n)
/--
error: I can't turn this into x86-64 code yet:
  a <<< n
This moves bits, and I can't see that it's by less than 64.
-/
#guard_msgs in
compile_def farLeft

set_option linter.panic false in
/-- Every step on the way takes a register, and six arguments don't leave many. -/
def busy (a b c d e f : UInt64) : UInt64 := a / (b + c * d) + e % (f + 1)
/--
error: 'Tests.busy' has too much to remember on the way: there are only 3 registers for that. Each thing that it loads or gets back takes one, and working out a number takes some too.
Put a part of it in a function of its own, and write @[noinline] in front of that.
-/
#guard_msgs in
compile_def busy

def length (b : Buf) : UInt64 := .ofNatWrapping b.size
/--
error: 'Tests.length' forgets memory that it owns, and only a function in `New` has a heap to give that back to.
If it only looks at that, mark the argument with @&. Then it's only lent.
-/
#guard_msgs in
compile_def length

/-! ### Numbers that don't fit

A `Nat` can be as big as you like, and a register can't. So the compiler has to see that every number fits that it puts in one and compares, or hands over. If it can't, the function goes through a pool, where a number can be of any size. `WhichWay.lean` has some of those. A function that has to do with blocks can't do that. -/

def addUp (b : @& Buf) (n sum : Nat) : Nat := if n = 0 then sum else addUp b (n - 1) (sum + n)
/--
error: When 'Tests.addUp' calls itself, I can't see that this still holds:
  sum < 2 ^ 64
-/
#guard_msgs in
compile_def addUp

/-! ### Too many, or not at all -/

def sevenNumbers (a b c d e f g : UInt64) : UInt64 := a.wrappingAdd b |>.wrappingAdd c |>.wrappingAdd d |>.wrappingAdd e |>.wrappingAdd f |>.wrappingAdd g
/-- error: 'Tests.sevenNumbers' gets 7 numbers, and so far I can only hand over 6. A block counts as two: how long it is, and where it is. -/
#guard_msgs in
compile_def sevenNumbers

def ownsTwo (a b : Buf) (h : 0 < a.size) (h' : 0 < b.size) : Buf × Buf := (a.set 0 1, b.set 0 2)
/-- error: So far I can only give back one number or two. 'Tests.ownsTwo' gives back 4. -/
#guard_msgs in
compile_def ownsTwo

def threeAnswers (x : UInt64) : UInt64 × UInt64 × UInt64 := (x, x.wrappingAdd 1, x.wrappingAdd 2)
/-- error: So far I can only give back one number or two. 'Tests.threeAnswers' gives back 3. -/
#guard_msgs in
compile_def threeAnswers

/-! ### Functions that call themselves

Lean accepts these. The compiler wants one number that gets smaller, because it has to say how much stack that takes. If there are two, it tries what they are together. -/

def ackermann (m n : Nat) : Nat := match m, n with | 0, n => n + 1 | m + 1, 0 => ackermann m 1 | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)
termination_by (m, n)
/--
error: I can't turn this into x86-64 code yet:
  ackermann (m - 1) 1
I can't see that this gets smaller here:
  m + n
-/
#guard_msgs in
compile_def ackermann

/-- Nobody has proved that this ends, and nobody ever will. -/
partial def forever (x : UInt64) : UInt64 := forever (x.wrappingAdd 1)
/-- error: I can't look into 'Tests.forever'. If it's marked partial, nobody has proved that it ends, and the claim says that the code always comes back. -/
#guard_msgs in
compile_def forever

def whileLoop (x : UInt64) : UInt64 := Id.run do
  let mut y := x
  while y > 10 do y := y - 10
  return y
/--
error: Nobody has proved that this `while` or `repeat` ends, and the claim says that the code always comes back.
Use a `for` loop, or a function that calls itself. There, `termination_by` says what gets smaller.
-/
#guard_msgs in
compile_def whileLoop

/-- It has to be compiled before somebody can call it. -/
def usesTotal (b : @& Buf) : UInt64 := (total b).wrappingAdd 1
/-- error: 'Tests.total' calls itself, so I can't put it right where it's used. I have to call it, and it has no machine code yet. Compile it first, with compile_def. -/
#guard_msgs in
compile_def usesTotal

def everyOther (n : Nat) : UInt64 := Id.run do
  let mut sum := 0
  for i in [0:n:2] do sum := sum.wrappingAdd (.ofNatWrapping i)
  return sum
/--
error: I can't turn this into x86-64 code yet:
  [:n:2]
So far a loop can only count up by one.
-/
#guard_msgs in
compile_def everyOther

end Tests
