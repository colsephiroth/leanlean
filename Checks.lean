import CheckProofs

/-! `lake build` ends here, once everything else is built, and it fails if a proof anywhere in the project isn't a real one. `scripts/CheckProofs.lean` says how it knows. -/

open CheckProofs

run_cmd do
  let files ← ourFiles
  let known ← withImports files files
  for (share, list) in lists do isListed known share list
  let (said, now) ← checkAll known
  if let some now := now then IO.FS.writeFile accepted ("\n".intercalate now.toList)
  Lean.logInfo said
