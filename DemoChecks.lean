import Checks

/-! `lake build DemoChecks` builds the demo in the folder `Demo`, Game of Life, and does the same for it as `Checks.lean` does for everything else: every file is there, nothing rests on more than Lean's own three
axioms, and Lean's separate checker accepts every proof. It imports `Checks.lean`, so everything that the demo is made with gets checked first.

The normal build leaves the demo out, because it's only an example and takes a while. On GitHub, this runs when a file of the demo changes, and once a day if anything else has. -/

open Lean System

run_cmd do
  searchPathRef.set (← ownFirst)
  let files ← (← leanFiles "Demo").mapM (builtFrom ·)
  if files.isEmpty then throwError "there's nothing in the folder Demo, so this check isn't looking in the right place"
  for file in files do discard <| onlyLeansAxioms #[file]
  checkedAgain files
  logInfo m!"Every proof of the demo holds. Lean's separate checker went through all of its {files.size} files."
