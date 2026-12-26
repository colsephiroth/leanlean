import Tests.Functions
import Tests.Refused
import Tests.Tools
import Tests.Before
import Tests.X86.Native
import Tests.X86.LoopCheats
import Tests.X86.NewCheats
import Tests.Arm.Lending
import Tests.Once
import Tests.Permissions
import Tests.Gaps
import Tests.Sizes
import Lean

/-! The build fails here if anything in the project rests on more than Lean's own three axioms. An unfinished proof (`sorry`)
counts as one more axiom, so it's caught too. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.map₁ do
    if info.isUnsafe then continue   -- Lean doesn't let a proof use these
    let some i := env.getModuleIdxFor? name | continue
    unless [`Leanlean, `Tests].contains env.header.moduleNames[i.toNat]!.getRoot do continue
    checked := checked + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} rests on {ax}"
  if checked < 100 then throwError "only {checked} definitions and proofs were found, so this check isn't looking in the right place"
