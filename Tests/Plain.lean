import LeanLean
import LeanLean.X86.Linux
import LeanLean.X86.MakeProgram
import LeanLean.Arm.Target

/-! LeanLean never changes how Lean itself works. This looks at everything that a file gets when it imports LeanLean, and nothing in there may touch what plain Lean has:

- **Reading:** nothing of ours says what a piece of Lean's own syntax means, like an `if` or a call.
- **Filling in:** what Lean looks up by itself, like how to print or compare something, only gets new answers for types that are ours. The same goes for what `simp` uses by itself.
- **Names:** every name of ours starts with `LeanLean`. -/

open Lean Meta Elab

run_cmd Command.liftTermElabM do
  let env ← getEnv
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]?.any (·.getRoot == `LeanLean)
  let mut count : Nat := 0
  for kind in Parser.getSyntaxNodeKinds env do
    let readers := (macroAttribute.getEntries env kind).map (·.declName) ++ (Term.termElabAttribute.getEntries env kind).map (·.declName) ++
      (Do.doElemElabAttribute.getEntries env kind).map (·.declName) ++ (Tactic.tacticElabAttribute.getEntries env kind).map (·.declName) ++
      (Command.commandElabAttribute.getEntries env kind).map (·.declName)
    for reader in readers.filter ours do
      count := count + 1
      unless ours kind do throwError "{reader} changes what {kind} means"
  -- It's easy to look in the wrong place and find nothing.
  unless count > 10 do throwError "there should be more commands than {count}"
  let simp ← getSimpTheorems
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless module.getRoot == `LeanLean do continue
    for name in data.constNames do
      unless isPrivateName name || name.isInternalDetail || name.getRoot == `LeanLean do throwError "{name} doesn't start with LeanLean"
      if (← isInstance name) || simp.isLemma (.decl name) then
        unless (← getConstInfo name).type.getUsedConstants.any ours do throwError "{name} is about nothing of ours, and Lean uses it by itself"
