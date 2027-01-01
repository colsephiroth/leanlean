import LeanLean.Machine.Memory

/-! Random numbers for the files in `scripts/chips/` that write test cases. -/

namespace Tests
open LeanLean

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- Start the random numbers somewhere else each time, so that every run tries other cases. The first line says where, and the script says it again. With `SEED=7` in front of both commands, it's the same numbers as in the run that said 7. -/
def newNumbers : IO Unit := do
  let seed ← match ← IO.getEnv "SEED" with
    | some s => match s.toNat? with
      | some n => pure n
      | none => throw (.userError s!"SEED has to be a number, and it's '{s}'.")
    | none => pure <| (← IO.getRandomBytes 4).foldl (fun n b => 256 * n + b.toNat) 0
  IO.setRandSeed seed
  IO.println s!"seed;{seed}"

def below (n : Nat) : IO Nat := IO.rand 0 (n - 1)

/-- Yes, once in `n` times. -/
def oneIn (n : Nat) : IO Bool := return (← below n) = 0

/-- A random number, and often one where something special happens. -/
def number : IO Word := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 64 (← below (2 ^ 64))
  | 1 => return [0, 1, -1, 15, 16, 127, 128, 255, 256, BitVec.intMin 64, BitVec.intMax 64][← below 11]!
  | 2 => return BitVec.ofNat 64 (← below 300)
  | _ => return - BitVec.ofNat 64 (← below 300)

def numbers (l : List Nat) : String := " ".intercalate (l.map toString)

end Tests
