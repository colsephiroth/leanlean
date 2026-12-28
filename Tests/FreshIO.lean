import LeanLean

/-! Functions in `IO` as values: make one while the program runs, keep it in a list, and call it later. -/

namespace Tests.Fresh

/-- Three things to do, and nobody has done any of them yet. The last one stops with an error. -/
def actions (n : Nat) : List (IO Nat) := [return n, return n + 1, throw (.userError "no")]

/-- One that wants a number first. -/
def later (k : Nat) : Option (Nat → IO Nat) := some fun x => if x < k then throw (.userError "no") else return x - k

/-- One for each number, and with a 0 it stops with an error when somebody does it. -/
def halfOf (k : Nat) : IO Nat := if k = 0 then throw (.userError "no") else return k / 2
def halfEach (ks : List Nat) : List (IO Nat) := match ks with
  | [] => []
  | k :: ks => halfOf k :: halfEach ks

/-- Do all of these, one after the other. The first error ends it. -/
def doAll (as : List (IO Nat)) : IO (List Nat) := match as with
  | [] => return []
  | a :: as => do
    let x ← a
    return x :: (← doAll as)
/-- Do these until one of them works. -/
def firstGood (as : List (IO Nat)) : IO Nat := match as with
  | [] => throw (.userError "no")
  | a :: as => try a catch _ => firstGood as

def halfAll (ks : List Nat) : IO (List Nat) := doAll (halfEach ks)
def halfFirst (ks : List Nat) : IO Nat := firstGood (halfEach ks)

end Tests.Fresh
