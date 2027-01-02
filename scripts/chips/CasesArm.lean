import Tests.Arm.Called
import Tests.Claims
import Tests.Algebra
import Tests.Bang
import Tests.Exprs
import Tests.Inside
import Tests.NewExprs

/-! Writes down for `compare_arm.py` what it runs: the bytes of the compiled functions, each with how much of the stack it says that it needs, and of the C that some of them trust. It also says which file each one is from, so
that the script can run the ones from some files alone. Then come some values to try them on, with the answers from Lean's own compiler. One function or value per line.

`StepsArm.lean` has the single instructions. -/

open LeanLean Tests

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def main : IO Unit := do
  newNumbers
  for c in Tests.Arm.called do IO.println s!"file;{c.short};{c.file}"
  for c in Tests.Arm.called do IO.println c.line
  -- For the functions that make new ones: the code that calls a function by its word.
  IO.println s!"new;Fresh.call;0;{numbers (Arm.handed.map (·.toNat))};"
  -- For the whole part of Lean itself, formulas to try it on. The answers come from the same function when Lean compiles it.
  for e in ← Algebra.formulas do IO.println s!"formula;{Algebra.sayFormula e};{Algebra.sayPoly e.toPoly}"
  -- Lean's own names, levels and expressions for the functions that look into those, with Lean's own answers.
  for line in ← Exprs.lines do IO.println line
  for line in ← Exprs.newLines do IO.println line
  -- What Lean's own code does for the functions with a step of one kind inside of another.
  for line in ← Refs.lines do IO.println line
  -- What Lean's own code answers where something may be missing.
  let (answers, messages) ← Bang.quietly
  if messages < 30 then throw (.userError "Lean's own code should have a message each time that something is missing.")
  answers.forM fun line => IO.println line
  -- If something goes wrong above, this is missing, and the script stops.
  IO.println "end"
