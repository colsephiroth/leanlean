import Tests.Functions

/-! The use-it-once check. `Buf` may be forgotten but not copied, and `Change` may be neither. A message above a function is what
Lean says about it, letter for letter. A function without one is fine. -/

namespace Tests
open LeanLean

/-! ## What does a function need of its items? Nobody writes it down.

These are Lean's own list functions, just as Lean has them. -/

/-- info: List.reverse works for anything. -/
#guard_msgs in #needs List.reverse

/-- info: List.head? works if α may be forgotten. -/
#guard_msgs in #needs List.head?

/-! We expected "may be copied" for the next one. But when you ask for a list of length 0, the value is forgotten. The check is right. -/
/-- info: List.replicate works if α may be copied and forgotten. -/
#guard_msgs in #needs List.replicate

/-- info: List.map works for anything. -/
#guard_msgs in #needs List.map

/-- info: List.filter works if α may be copied. -/
#guard_msgs in #needs List.filter

def fillAtLeastOne {α : Type} (a : α) : Nat → List α
  | 0 => [a]
  | n + 1 => a :: fillAtLeastOne a n
/-- info: fillAtLeastOne works if α may be copied. -/
#guard_msgs in #needs fillAtLeastOne

/-- Something that you must save or throw away. -/
structure Change where
  private text : String
instance : NoCopy Change where
instance : NoDrop Change where
def Change.save : Change → String | ⟨text⟩ => text
def Change.throwAway : Change → Unit | ⟨_⟩ => ()

/-! ## Using things in the normal way -/

def readThenGive (b : Buf) : Nat × Buf := (b.size, b)
def twoWrites (b : Buf) (h : 0 < b.size) : Buf := (b.set 0 7).set 0 8
def swap : Buf × Buf → Buf × Buf | (a, b) => (b, a)
def bothParts (p : Buf × Buf) : Buf × Buf := (p.2, p.1)
def eitherOne (b : Buf) (q : Bool) : List Buf := if q then [b] else [] ++ [b]
def turnAround (bs : List Buf) : List Buf := bs.reverse
def firstOf (bs : List Buf) : Option Buf := bs.head?
def size (b : @& Buf) : Nat := b.size
def lendThenGive (b : Buf) : Nat × Buf := (size b, b)
def turnChanges (cs : List Change) : List Change := cs.reverse
/--
error: `c` is forgotten in some cases.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def saveSome (c : Change) (q : Bool) : String := if q then c.save else let () := c.throwAway; ""

/-- A function that calls itself. -/
def fillUp (b : Buf) (v : UInt8) (i : Nat := 0) : Buf :=
  if h : i < b.size then fillUp (b.set i v) v (i + 1) else b
termination_by b.size - i
decreasing_by simp; omega

/-- A loop, with `b` changing on the way. -/
def fillLoop (b : Buf) (v : UInt8) (n : Nat) : IO Buf := do
  let mut b := b
  for i in [0:n] do
    if h : i < b.size then
      b := b.set i v
  IO.println s!"The block has {b.size} bytes."
  return b

/-! ## Copying -/

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def twice (b : Buf) : Buf × Buf := (b, b)

/--
error: `b` is used twice.
It was already used up on line 92. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def twoLines (b : Buf) (h : 0 < b.size) : Buf × Buf :=
  let changed := b.set 0 7
  let old := b
  (changed, old)

/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def lookTooLate (b : Buf) : Buf × Nat := (b, b.size)

/--
error: `List.replicate` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def fillWith (b : Buf) : List Buf := List.replicate 3 b

/--
error: `b` is only lent to this function, so it can't be used up.
There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def giveLent (b : @& Buf) : Buf := b

def dup {α : Type} (a : α) : α × α := (a, a)

/--
error: `dup` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def throughHelper (b : Buf) : Buf × Buf := dup b

/--
error: `dup` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def throughMap (bs : List Buf) : List (Buf × Buf) := bs.map dup

/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def throughClosure (b : Buf) : List Buf := [1, 2].map fun _ => b

def pair (b : Buf) (n : Nat) : Buf × Nat := (b, n)

/--
error: `b` is used twice.
There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def throughHalfCall (b : Buf) : (Buf × Nat) × (Buf × Nat) :=
  let withB := pair b
  (withB 1, withB 2)

/--
error: `p` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def throughTuple (b : Buf) : Buf × Buf := let (p, _) := (b, 3); (p, p)

/--
error: `x` is used twice.
It was already used up on this line. There's only one: a `Option Buf` may not be copied, because there's a `Buf` in it.
-/
#guard_msgs in
def throughWhole : Option Buf → Option Buf × Option Buf
  | x@(some _) => (x, x)
  | none => (none, none)

/--
error: `p` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def throughField (p : Buf × Buf) : (Buf × Buf) × Buf := ({ p with fst := p.1 }, p.2)

/--
error: `b` is used twice.
It was already used up on line 181. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def throughIO (b : Buf) : IO (Buf × Buf) := do
  let first ← pure b
  let second ← pure b
  return (first, second)

/-- A type that doesn't say what's in it. -/
structure Box where
  α : Type
  x : α

/--
error: This hides what type it is.
Nobody could see any more that a `Buf` may not be copied.
-/
#guard_msgs in
def throughBox (b : Buf) : Box × Box := let box : Box := ⟨Buf, b⟩; (box, box)

class Dup (α : Type) where
  dup : α → α × α

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
instance : Dup Buf := ⟨fun b => (b, b)⟩

class DupAny where
  dup : {α : Type} → α → α × α

/--
error: `DupAny.dup` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def throughAnyClass [DupAny] (b : Buf) : Buf × Buf := DupAny.dup b

/--
error: Nobody can see what `f` does with this.
But a `Buf` may not be copied.
-/
#guard_msgs in
def throughAnyFunction (f : {α : Type} → α → α × α) (b : Buf) : Buf × Buf := f b

@[irreducible] def Hidden := Buf

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Hidden` may not be copied, because there's a `Buf` in it.
-/
#guard_msgs in
def throughName (b : Hidden) : Hidden × Hidden := (b, b)

/--
error: `IO.mkRef` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
---
error: `ST.Ref.get` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def throughRef (b : Buf) : IO (Buf × Buf) := do
  let r ← IO.mkRef b
  return (← r.get, ← r.get)

/--
error: `Erased.out` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
noncomputable def throughErased (b : Buf) : Buf × Buf := let e := Erased.mk b; (b, e.out)

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
unsafe def throughUnsafe (b : Buf) : Buf × Buf := (b, b)

/-! ## Forgetting -/

/--
error: `_c` is forgotten.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def forgets (_c : Change) : Nat := 5

/--
error: `c` is forgotten in some cases.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def forgetsSometimes (c : Change) (q : Bool) : String := if q then c.save else ""

/--
error: `List.head?` may forget some of what you give it.
That isn't possible here: a `Change` may not be forgotten.
-/
#guard_msgs in
def firstChange (cs : List Change) : Option Change := cs.head?

/-! ## Stopping early

One line can end a whole `do` block: `none`, or an error. In `New` that's every line that asks for memory. What comes after it doesn't run then, so something that you
must use would be gone. -/

/--
error: `c` gets lost if `Buf.new 16` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing (Buf.new 16) with`.
-/
#guard_msgs in
def slow (c : Change) : New String := do
  let ⟨_b, _⟩ ← Buf.new 16
  return c.save

/-! Use it first, or look at the error first. Then it's fine. -/

def saveFirst (c : Change) : New String := do
  let text := c.save
  let ⟨_b, _⟩ ← Buf.new 16
  return text

/-- Throw it away, in `New`. This can't fail. -/
def Change.undo : Change → New Unit | ⟨_⟩ => return

def saveOrUndo (c : Change) : New String := do
  match ← observing (Buf.new 16) with
  | .ok ⟨_b, _⟩ => return c.save
  | .error e => c.undo; throw e

def catchFirst (c : Change) : New String := do
  let b ← try some <$> Buf.new 16 catch _ => pure none
  match b with
  | some ⟨_b, _⟩ => return c.save
  | none => return c.save

/-! The same with `make`, and with a function of your own that asks for memory. -/

/--
error: `c` gets lost if `make xs.reverse` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing (make xs.reverse) with`.
-/
#guard_msgs in
def afterMake (c : Change) (xs : List UInt64) : New (List UInt64 × String) := do
  let ys ← make xs.reverse
  return (ys, c.save)

def makeOrNothing (c : Change) (xs : List UInt64) : New (List UInt64 × String) := do
  let ys ← try make xs.reverse catch _ => pure []
  return (ys, c.save)

def sizeOf16 : New Nat := do
  let ⟨b, _⟩ ← Buf.new 16
  return b.size
/--
error: `c` gets lost if `sizeOf16` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing sizeOf16 with`.
-/
#guard_msgs in
def afterHelper (c : Change) : New (Nat × String) := do
  let n ← sizeOf16
  return (n, c.save)

def sizeOr0 : New Nat := do
  match ← observing (Buf.new 16) with
  | .ok ⟨b, _⟩ => return b.size
  | .error _ => return 0
def afterSafeHelper (c : Change) : New (Nat × String) := do
  let n ← sizeOr0
  return (n, c.save)

/-! What can't fail doesn't lose anything. -/

def afterFree (c : Change) (b : Buf) : New String := do
  b.free
  return c.save

def afterLoop (c : Change) (xs : List Nat) : New (Nat × String) := do
  let mut found := 0
  for x in xs do
    if x == 3 then found := x
  return (found, c.save)

/-! A loop with a line in it that can fail, a `throw`, and a `catch` that fails too. -/

/--
error: `c` gets lost if the loop before it stops early.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or catch the error and use it in both cases.
-/
#guard_msgs in
def afterBadLoop (c : Change) (xs : List Nat) : New String := do
  for x in xs do
    let ⟨b, _⟩ ← Buf.new x
    b.free
  return c.save

/--
error: `c` gets lost at the `throw`.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that.
-/
#guard_msgs in
def afterThrow (c : Change) (q : Bool) : New String := do
  if q then
    throw .outOfMemory
  return c.save

/--
error: `c` gets lost if the `try` before it stops early.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or catch the error and use it in both cases.
-/
#guard_msgs in
def afterBadCatch (c : Change) : New String := do
  try
    let ⟨b, _⟩ ← Buf.new 16
    b.free
  catch _ => throw .outOfMemory
  return c.save

/-! It's no different with a value that you got on the way, or that a loop hands from one turn to the next. -/

/--
error: `c` gets lost if `Buf.new 16` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing (Buf.new 16) with`.
-/
#guard_msgs in
def gotIt (mk : New Change) : New String := do
  let c ← mk
  let ⟨_b, _⟩ ← Buf.new 16
  return c.save

/--
error: `c` gets lost if the loop before it stops early.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or catch the error and use it in both cases.
-/
#guard_msgs in
def throughLoop (c : Change) (xs : List Nat) : New Change := do
  let mut c := c
  for x in xs do
    if x == 3 then throw .outOfMemory
  return c

/-! Lean's own `mapM` goes over a list, and an error ends it. The rest of the list is lost then. So it's fine as long as no turn can fail. -/

def saveAll (cs : List Change) : New (List String) := cs.mapM fun c => return c.save

/--
error: `List.mapM` may forget some of what you give it.
That isn't possible here: a `Change` may not be forgotten.
-/
#guard_msgs in
def saveAllBut (cs : List Change) : New (List String) := cs.mapM fun c => do
  let text := c.save
  let ⟨_b, _⟩ ← Buf.new 16
  return text

/-! `Option`, `Except` and `IO` stop early in the same way. -/

/--
error: `c` gets lost if `x` is `none`.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match x with`.
-/
#guard_msgs in
def inOption (c : Change) (x : Option Nat) : Option String := do
  let _ ← x
  return c.save

/--
error: `c` gets lost if `x` is an error.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match x with`.
-/
#guard_msgs in
def inExcept (c : Change) (x : Except String Nat) : Except String String := do
  let _ ← x
  return c.save

/--
error: `c` gets lost if `IO.println "Saving"` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing (IO.println "Saving") with`.
-/
#guard_msgs in
def inIO (c : Change) : IO String := do
  IO.println "Saving"
  return c.save

def inIOCaught (c : Change) : IO String := do
  try IO.println "Saving" catch _ => pure ()
  return c.save

def inIOWithRef (c : Change) (r : IO.Ref Nat) : IO String := do
  r.set 5
  return c.save

/-! So do `&&`, `||` and `getD`: they don't work out what they don't need. -/

/--
error: `c` is forgotten in some cases.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def saveIf (c : Change) (q : Bool) : Bool := q && c.save == ""

def andBefore (c : Change) (q : Bool) : Bool := c.save == "" && q

/--
error: `c` is forgotten in some cases.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def saveUnless (c : Change) (x : Option String) : String := x.getD c.save

/-! ## Functions and actions as values

Something in `New` is a list of things to do. As long as nobody runs it, nothing in it has happened. And if it runs twice, everything happens twice. -/

def doesIt (a : New String) : New String := do
  let text ← a
  return text ++ "!"
def runsIt (c : Change) : New String := doesIt do return c.save

def neverDoes (_a : New String) : Nat := 5
/--
error: `c` is kept inside a function that might never run.
That isn't possible: a `Change` may not be forgotten.
-/
#guard_msgs in
def neverRuns (c : Change) : Nat := neverDoes do return c.save

/--
error: `c` is forgotten.
It has to go somewhere: a `Change` may not be forgotten.
-/
#guard_msgs in
def notUsed (c : Change) : Nat :=
  let _a : New String := do return c.save
  5

/--
error: `b` is used twice.
There's only one: a `Buf` may not be copied.
-/
#guard_msgs in
def runsTwice (b : Buf) : New (Buf × Buf) := do
  let a : New Buf := do return b
  return (← a, ← a)

/--
error: `c` is kept inside a function that could run many times.
That isn't possible: a `Change` may not be copied.
-/
#guard_msgs in
def manyActions (c : Change) : List (New String) := [do return c.save]

/-- This looks at its function only in some cases. -/
def sometimes : Bool → (Nat → String) → String
  | true, f => f 1
  | false, _ => ""
/--
error: `c` is kept inside a function that might never run.
That isn't possible: a `Change` may not be forgotten.
-/
#guard_msgs in
def runsSometimes (c : Change) (q : Bool) : String := sometimes q fun _ => c.save

def callsTwice : Nat → (Nat → Buf) → Buf × Buf
  | 0, f => (f 0, f 1)
  | _, f => (f 1, f 0)
/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def copiesInside (b : Buf) : Buf × Buf := callsTwice 1 fun _ => b

/-! A function that only gets called may look at things as often as it likes. But what it looks at has to be there for as long. -/

def looksEachTime (b : Buf) (xs : List Nat) : Nat × Buf := (xs.foldl (fun sum x => sum + x + size b) 0, b)

/--
error: `b` is kept inside a function that could run many times.
That isn't possible: a `Buf` may not be copied.
-/
#guard_msgs in
def usesEachTime (b : Buf) (xs : List Nat) : List Buf := xs.foldl (fun bs _ => b :: bs) []

def callAndSet (f : Unit → Nat) (b : Buf) (h : 0 < b.size) : Buf × Nat := (b.set 0 7, f ())
/--
error: `b` is gone here.
It was already used up on this line. There's only one: a `Buf` may not be copied.
To look at it, do that before you use it up.
-/
#guard_msgs in
def looksAfter (b : Buf) (h : 0 < b.size) : Buf × Nat := callAndSet (fun _ => size b) b h

structure Later where
  run : Nat → String
def keep (f : Nat → String) : Later := ⟨f⟩
/--
error: `c` is kept inside a function that could run many times.
That isn't possible: a `Change` may not be copied.
-/
#guard_msgs in
def keptForLater (c : Change) : Later := keep fun _ => c.save

/-! ## Handing it to somebody else

What a function gets is used up, also if the function then ends with an error. So it's up to that function not to lose it, and it can't be written if it does: that's `slow`
from above. Only for a function that isn't written in Lean, nobody checks it. -/

def Change.saveNew (c : Change) : New String := do
  match ← observing (Buf.new 16) with
  | .ok ⟨_b, _⟩ => return c.save
  | .error e => c.undo; throw e
def handsOver (c : Change) : New String := do
  let text ← c.saveNew
  let ⟨_b, _⟩ ← Buf.new 16
  return text

@[extern "save_with_c"] opaque Change.saveWithC (c : Change) : IO Unit
def handsToC (c : Change) : IO Unit := c.saveWithC

/-! ## Making one up

Lean lets proof mode use a private constructor. The check doesn't. The plain way, `by constructor`, is in `Permissions.lean`. -/

/--
error: Nobody can see where `Classical.choice` gets a `Permission c` from.
It isn't written in Lean.
---
error: `Classical.choice` makes copies of what you give it.
That isn't possible here: a `Permission c` may not be copied.
-/
#guard_msgs in
noncomputable def chosen (c : Erased Piece) : Permission c := Classical.choice ⟨by constructor⟩

/--
error: Nobody can see where `unsafeCast` gets a `Permission c` from.
It isn't written in Lean.
-/
#guard_msgs in
unsafe def casted (c : Erased Piece) : Permission c := unsafeCast 5

/-! ## Where it says no, and you'd want a yes

These don't do any harm, but Lean's own building blocks are too loose for the check to see that. -/

-- Lean's `for` only borrows the list, and still hands each item to the loop as if the loop could keep it.
/--
error: `List.forIn'` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def looksAtEach (bs : List Buf) : IO Unit := do
  for b in bs do
    IO.println s!"{b.size}"

-- It doesn't know which monad this is, and some run the rest many times.
/--
error: `pure` makes copies of what you give it.
That isn't possible here: a `Buf` may not be copied.
-/
#guard_msgs in
def anyMonad {m : Type → Type} [Monad m] (b : Buf) : m Buf := pure b

-- Here only one of the two runs `c.save`. But the check doesn't see that nothing has happened to `c` yet when there's an error. Use `observing`, as above.
/--
error: `c` gets lost if `Buf.new 16` fails.
What comes after that doesn't run then, and a `Change` may not be forgotten.
Use it before that, or in both cases of a `match ← observing (Buf.new 16) with`.
---
error: `c` is kept inside a function that might never run.
That isn't possible: a `Change` may not be forgotten.
-/
#guard_msgs in
def inBoth (c : Change) : New String := do
  try
    let ⟨_b, _⟩ ← Buf.new 16
    return c.save
  catch _ => return c.save

-- Two kinds of early ways out, one inside the other. It only looks at the outer one, and doesn't know about the inner one.
/--
error: `c` is kept inside a function that might never run.
That isn't possible: a `Change` may not be forgotten.
-/
#guard_msgs in
def twoLayers (c : Change) : OptionT (Asks 64) String := do
  let _ ← pure 3
  return c.save


end Tests
