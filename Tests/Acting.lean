import LeanLean
import Lean.Meta.Basic

/-! Functions that get handed another one that reads and changes the same state, or make one. `Tests/X86/Acting.lean` and `Tests/Arm/Acting.lean` compile them. -/

namespace Tests.Acting
open LeanLean Lean

/-! ## Call it -/

/-- Read, and hand what's there to somebody else. -/
def feed (f : Nat → BaseIO Nat) (r : IO.Ref Nat) : BaseIO Nat := do
  let n ← r.get
  f n

/-- The other one may have changed the reference by the time that this one reads it. -/
def between (f : Nat → BaseIO Nat) (r : IO.Ref Nat) : BaseIO Nat := do
  let n ← f 1
  r.modify (· + n)
  f (← r.get)

/-- **The state of Lean's own code.** There's a reference to it, and whoever does something gets that too. -/
def again (a : StateRefT Nat BaseIO Unit) : StateRefT Nat BaseIO Unit := do a; a

/-- A loop with a body that does something with a state that nobody here knows. -/
def forEach (f : Nat → BaseIO Unit) (r : IO.Ref Nat) (xs : List Nat) : BaseIO Unit := do
  for x in xs do
    f x
    r.modify (· + x)

/-- It gets two things at once, and it can stop with an error. What it wrote before that stays. -/
def tryBoth (f : Nat → List Nat → IO Nat) (r : IO.Ref (List Nat)) (x : Nat) : IO Nat := do
  try f x (← r.get)
  catch _ => do
    r.modify (x :: ·)
    f (x + 1) (← r.get)

/-- Two of them. -/
def oneThenOther (f g : List Nat → BaseIO Unit) (r : IO.Ref (List Nat)) : BaseIO (List Nat) := do
  g (← r.get)
  f (← r.get)
  r.get

/-- **Lean's own loops.** `foldlM` hands over what came out so far, and then the next thing. -/
def foldList (f : Nat → Nat → BaseIO Nat) (r : IO.Ref Nat) (xs : List Nat) : BaseIO Nat := do xs.foldlM f (← r.get)
def foldArray (f : Nat → Nat → BaseIO Nat) (r : IO.Ref Nat) (xs : Array Nat) : BaseIO Nat := do xs.foldlM f (← r.get)

/-! ## Make one

If it's clear from the start which function goes in, nobody has to make one: there's a version of `forEach` with that one in it. Otherwise it's a cell with the address of its code and with what it remembers. -/

/-- `forEach`, with something in it that changes the same reference. -/
def total (r : IO.Ref Nat) (xs : List Nat) : BaseIO Unit := forEach (fun x => r.modify (· + x)) r xs

/-- With each round there's a new function around the one before, and only the last round calls it. All of them change `r`. -/
def nested (f : Nat → BaseIO Unit) (r : IO.Ref Nat) : Nat → BaseIO Unit
  | 0 => do f (← r.get)
  | n + 1 => nested (fun x => do f x; r.modify (· + n)) r n

/-- It starts that off. So here the first one is new too. -/
def nest (r : IO.Ref Nat) (n : Nat) : BaseIO Unit := nested (fun x => r.set (x + n)) r n

/-! ## Something to hand over

Pieces of code, put together by hand, as in `Tests/Handed.lean`. What they get first is the whole cell: the address of the code, and what it remembers. Here that's a reference. The `Option` at the end is `none`. -/

abbrev Remembers (α : Type) := Nat × IO.Ref α × Option (Nat → Nat)

/-- Add to the number, and give back the old one. -/
def bump (c : Remembers Nat) (x : Nat) : BaseIO Nat := do
  let old ← c.2.1.get
  c.2.1.set (old + x)
  return old

/-- The same, and nobody hears what was there before. -/
def addTo (c : Remembers Nat) (x : Nat) : BaseIO Unit := c.2.1.modify (· + x)

/-- With two arguments, it gets them as a pair. This one adds the first one, and gives back the second one. -/
def tally (c : Remembers Nat) (x : Nat × Nat) : BaseIO Nat := do
  c.2.1.modify (· + x.1)
  return x.2

/-- Something to do that gets the reference from whoever does it. -/
def double (_c : Nat × Option (Nat → Nat)) (r : IO.Ref Nat) : BaseIO Unit := r.modify (· * 2)

/-- Put a number in front of the list, unless it's there already. That's an error, and then the list is empty. Whoever calls one that can stop with an error gets that as a part of the answer, so it's an `Except` here. -/
def once (c : Remembers (List Nat)) (x : Nat × List Nat) : BaseIO (Except IO.Error Nat) := do
  let xs ← c.2.1.get
  if xs.head? == some x.1 then
    c.2.1.set []
    return .error (.userError "again")
  c.2.1.set (x.1 :: xs)
  return .ok x.2.length

/-- Keep what somebody else saw. -/
def keep (c : Remembers (List Nat)) (xs : List Nat) : BaseIO Unit := c.2.1.modify (5 :: xs ++ ·)

/-- Something to do in `CoreM`: it gets the settings and the state too. This one says no to 0. -/
def inCore (c : Remembers (List Nat)) (x : Nat × Core.Context × IO.Ref Core.State) : BaseIO (Except Exception Unit) := do
  if x.1 == 0 then return .error (.error .missing (.ofFormat (.text "not 0")))
  c.2.1.modify (x.1 :: ·)
  return .ok ()

/-- And in `MetaM`, with twice as many. It answers with what was there before. -/
def inMeta (c : Remembers (List Nat)) (x : Nat × Meta.Context × IO.Ref Meta.State × Core.Context × IO.Ref Core.State) : BaseIO (Except Exception (List Nat)) := do
  let xs ← c.2.1.get
  c.2.1.set (x.1 :: xs)
  return .ok xs

/-- The same, but it only writes something down if the settings say that Lean is looking for an instance. -/
def ifInClasses (c : Remembers (List Nat)) (x : Nat × Meta.Context × IO.Ref Meta.State × Core.Context × IO.Ref Core.State) : BaseIO (Except Exception (List Nat)) := do
  let xs ← c.2.1.get
  c.2.1.set (if x.2.1.inTypeClassResolution then x.1 :: xs else xs)
  return .ok xs

/-! ## Lean's own monads -/

/-- `for` in `CoreM`, with something to do in `CoreM`. -/
def onEach (k : Nat → CoreM Unit) (xs : List Nat) : CoreM Unit := do
  for x in xs do k x

/-- `MetaM` has two states, and settings for each. All of them go along. -/
def oneAfterTheOther (a b : Nat → MetaM (List Nat)) (x : Nat) : MetaM (List Nat) := do
  let xs ← a x
  return xs ++ (← b (x + 1))

/-- With one of the settings changed. All the others go along into a new cell. -/
def inClasses (k : Nat → MetaM (List Nat)) (x : Nat) : MetaM (List Nat) := withReader (fun c : Meta.Context => { c with inTypeClassResolution := true }) (k x)

end Tests.Acting
