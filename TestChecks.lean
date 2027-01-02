import Checks

/-! The last part of `check.py test`, and of `lake build`. It does for the tests, the program in `App` and the files for the scripts what `Checks.lean` does for the library: every file is there, nothing rests on more than Lean's own three axioms, and con-leche
accepts every proof. It imports `Checks.lean`, so the library comes first, and con-leche doesn't go over it a second time.

It has a list of its own with what con-leche has accepted before. `ConLeche.lean` says why there are two. -/

open Lean System

run_cmd Elab.Command.liftCoreM do
  searchPathRef.set (← ownFirst)
  let checked := (← leanFiles ".").filter fun file => !checks (nameOf file) && !ofDemo (nameOf file)
  let all ← checked.mapM (builtFrom ·)
  withoutDemo all
  unless all.toList.Nodup do throwError "two files have the same name for Lean, so only one of them is checked: {all.filter (all.count · > 1)}"
  sweep all fun file => !checks file && !ofDemo file
  let (library, files) := all.partition ofLibrary
  let (below, imports) ← everythingBelow (← getEnv) files
  -- `Checks.lean` has passed, or this file couldn't import it. Its list says so once more: what's on there, with all that it rests on, doesn't have to go again.
  let (under, same) ← everythingBelow (← getEnv) library
  let again ← toCheck under same ((← ConLeche.now (← here) under).map (·.lines)) (← here).accepted
  let skip := under.foldl (fun skip file => if again.contains file then skip else skip.insert file) ({} : NameSet)
  -- The programs go one at a time, because each has its own `main`.
  let (tests, programs) := files.partition (·.getRoot == `Tests)
  everyProof files (#[tests] ++ programs.map (#[·])) below imports ((← ConLeche.now (← here) below (by_ := #["Checks.lean", "TestChecks.lean", "ConLeche.lean"])).map (·.lines)) (← here).acceptedTests skip
