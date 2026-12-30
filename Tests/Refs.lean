import LeanLean.Lint.Named

/-! Functions that work with references: they read them, write them, make new ones, and hand them on. `Tests/X86/Refs.lean` and `Tests/Arm/Refs.lean` compile them. -/

namespace Tests.Refs

/-- Read and write. It's in a function of its own, so the others call it. -/
@[noinline] def push (r : IO.Ref (List Nat)) (x : Nat) : BaseIO Unit := do
  let xs ← r.get
  r.set (x :: xs)

/-- A new reference comes back. -/
def fresh (xs : List Nat) : BaseIO (IO.Ref (List Nat)) := IO.mkRef xs

/-- Somebody else may have the same reference. Then the second call sees what the first one wrote. -/
def pushBoth (r s : IO.Ref (List Nat)) (x : Nat) : BaseIO (List Nat) := do
  push r x
  push s (x + 1)
  r.get

/-- If `r` and `s` are the same one, nothing changes. -/
def exchange (r s : IO.Ref (List Nat)) : BaseIO Unit := do
  let xs ← r.get
  let ys ← s.swap xs
  r.set ys

/-- It calls itself, and it changes the same reference each time. -/
def addAll (r : IO.Ref Nat) (xs : List Nat) : BaseIO Unit := match xs with
  | [] => return
  | x :: xs => do
    r.modify (· + x)
    addAll r xs

/-- A loop that writes. After an error, what was written before stays. -/
def keepLast (r : IO.Ref Nat) (xs : List Nat) : IO Nat := do
  let mut last := 0
  for x in xs do
    if x == 0 then throw (.userError "zero")
    r.set x
    last := x
  return last

/-- It catches an error, and what was written before that is still there. -/
def orNothing (r : IO.Ref (List Nat)) (x : Nat) : IO (List Nat) := do
  try
    push r x
    if x == 0 then throw (.userError "zero")
  catch _ => push r 1
  r.get

/-- A reference that nobody else ever sees. It's gone at the end. -/
def own (xs : List Nat) : BaseIO (List Nat) := do
  let r ← IO.mkRef xs
  push r 7
  let ys ← r.get
  return 8 :: ys

/-- A reference to a reference. -/
def behind (r : IO.Ref (List Nat)) : BaseIO (IO.Ref (IO.Ref (List Nat))) := do
  let s ← IO.mkRef r
  push (← s.get) 5
  return s

/-- **A state to change.** Lean's own code mostly gets its state this way: there's a reference to it, and that comes along as one more argument. -/
def counted (xs : List Nat) : StateRefT Nat BaseIO (List Nat) := do
  modify (· + 1)
  let n ← get
  return n :: xs

end Tests.Refs
