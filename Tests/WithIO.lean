import LeanLean.Lint.Named

/-! Functions in `IO` that don't use anything outside of the program: they work something out, and they can stop with an error, catch one, or pass on what another function did.
`Tests/X86/WithIO.lean` and `Tests/Arm/WithIO.lean` compile them. -/

namespace Tests.Making

/-- Either one number in a list, or an error. -/
@[noinline] def notZero (x : UInt64) : IO (List UInt64) := if x != 0 then return [x] else throw (.userError "zero")

/-- If the first call stops with an error, there's no second one, and the error is the answer. -/
def bothOf (x y : UInt64) : IO (List (List UInt64)) := do
  let a ← notZero x
  let b ← notZero y
  return [a, b]

/-- It catches its own error, so it always has a list. -/
def orJustZero (xs : List UInt64) : IO (List UInt64) := do
  try
    if xs.isEmpty then throw (.userError "empty")
    return xs
  catch _ => return [0]

/-- It calls itself, and an error further on throws away what's there already. -/
def halvesOf (xs : List UInt64) : IO (List UInt64) := match xs with
  | [] => return []
  | x :: xs => do
    if x == 0 then throw (.userError "zero")
    let ys ← halvesOf xs
    return (x / 2) :: ys

/-- The answer is one number, or an error. -/
def firstOf (xs : List Nat) : IO Nat := match xs with | [] => throw (.userError "none") | x :: _ => return x

/-- Only whether it worked. -/
def needSome (xs : List Nat) : IO Unit := do if xs.isEmpty then throw (.userError "none")

/-- **Settings to read.** This is how most of Lean's own code gets its settings: they come along as one more argument. -/
def withMore (xs : List Nat) : ReaderT (List Nat) IO (List Nat) := do
  let more ← read
  if more.isEmpty then throw (.userError "none")
  return xs ++ more

/-- Something to change: the list from before comes along, and the new one goes back with the answer. -/
def keepAll (xs : List Nat) : StateT (List Nat) IO Nat := do
  let before ← get
  set (xs ++ before)
  return 5

/-- `ST` is `IO` with nothing outside at all. Nobody can see from the answer that it was used. -/
def inside (σ : Type) (xs : List Nat) : ST σ (List Nat) := return 1 :: xs
def outside (xs : List Nat) : List Nat := runST fun σ => inside σ xs

/-! ## Loops -/

/-- One turn for each number. An error stops the loop. -/
def allNotZero (xs : List UInt64) : IO (Array UInt64) := do
  let mut out := #[]
  for x in xs do
    if x == 0 then throw (.userError "zero")
    out := out.push x
  return out

/-- A loop that nothing can go wrong in, with a `return` in the middle. -/
def beforeZero (xs : List UInt64) : BaseIO (List UInt64) := do
  let mut out := []
  for x in xs do
    if x == 0 then return out
    out := x :: out
  return out

/-- The same over an array. -/
def arrayNotZero (xs : Array Nat) : IO Nat := do
  let mut n := 0
  for x in xs do
    if x == 0 then throw (.userError "zero")
    n := x
  return n

end Tests.Making
