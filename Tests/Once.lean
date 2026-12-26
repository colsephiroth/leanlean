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


end Tests
