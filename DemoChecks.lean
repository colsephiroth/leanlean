import Checks

/-! `lake build DemoChecks` builds the demo in the folder `Demo`, Game of Life, and does the same for it as `Checks.lean` does for everything else: every file is there and imports no file of the demo that isn't, nothing rests on more than Lean's own three
axioms, and con-leche accepts every proof. It imports `Checks.lean`, so everything that the demo is made with gets checked first.

The normal build leaves the demo out, because it's only an example and takes a while. `scripts/site/data.py put` looks each time if this has passed before it puts anything online, and it also belongs to the checks before a merge that changes the demo or the
compiler. So nothing on the site says that a proof of the demo was checked when it wasn't. -/

open Lean System

run_cmd do
  let files ← (← leanFiles "Demo").mapM (builtFrom ·)
  if files.isEmpty then throwError "there's nothing in the folder Demo, so this check isn't looking in the right place"
  -- `sweep` leaves everything of the demo where it is. So a file that isn't there any more, or that was only there while something got built, could still be under a proof.
  for file in files do
    for i in ← importsOf file do
      if ofDemo i.toName && !files.contains i.toName then throwError "{file} imports {i}, and there's no such file. Nobody checks what the build has under that name."
  for file in files do discard <| onlyLeansAxioms #[file]
  -- What the demo is made with is on the list by now, so that's only its own files, and what else of Lean's library they use.
  let (below, imports) ← everythingBelow (← getEnv) files
  let changed ← toCheck below imports ((← ConLeche.now (← here) below).map (·.lines))
  checkedAgain files below (below.filter fun file => files.contains file || changed.contains file) imports
  logInfo m!"Every proof of the demo holds. con-leche went through all of its {files.size} files."
