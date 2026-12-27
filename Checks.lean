import Lean

/-! `lake build` ends here, once everything else is built, and it fails if a proof anywhere in the project isn't a real one:

- `builtFrom`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: Lean's separate checker accepts every proof. Lean checks each proof while it builds, but a file can switch that off
  (`debug.skipKernelTC`). The checker takes what the build wrote down and doesn't care about any option.

This file imports nothing from the project, so nothing there can change what it does. -/

open Lean System

/-- Every Lean file in a folder and the folders in it, but not in the ones where Lake and Git keep their own things. -/
partial def leanFiles (folder : FilePath) : IO (Array FilePath) := do
  let mut found := #[]
  for file in ← folder.readDir do
    if ← file.path.isDir then
      unless [".lake", ".git"].contains file.fileName do found := found ++ (← leanFiles file.path)
    else if file.path.extension == some "lean" then
      found := found.push file.path
  return found

/-- The name that Lean knows a file by: `./LeanLean/Buf.lean` is `LeanLean.Buf`, and `./scripts/CasesArm.lean` is `CasesArm`. -/
def nameOf (file : FilePath) : Name :=
  let parts := (file.withExtension "").components.filter (· != ".")
  (if parts.head? == some "scripts" then parts.tail else parts).foldl .str .anonymous

/-- What the build made from a file. There's an error if the build doesn't know the file. -/
def builtFrom (file : FilePath) : IO Name := do
  let name := nameOf file
  unless ← (modToFilePath ".lake/build/lib/lean" name "olean").pathExists do
    throw <| .userError s!"{file} isn't part of the build, so nobody checks what's in it. Move it to `LeanLean` or `Tests`, or add it to `lakefile.toml`."
  return name

/-- A file that's been deleted leaves behind what the build made from it, and Lean's checker would go through that too. So that goes away first. -/
def sweep (files : Array Name) : IO Unit := do
  for old in ← FilePath.walkDir ".lake/build/lib/lean" do
    if old.extension == some "olean" then
      let name := ((old.withExtension "").components.drop 4).foldl .str .anonymous
      unless files.contains name || name == `Checks do IO.FS.removeFile old

/-- Follow every definition and proof in these files, down through Lean's own library, to the axioms that it rests on. This gives back how many there are.

It reads the proofs themselves. What a file notes down about its own axioms doesn't count. The word `unsafe` is only there to give the memory back
at the end: one round takes 2 GB. -/
def onlyLeansAxioms (files : Array Name) : IO Nat := unsafe withImportModules (files.map ({ module := · })) {} fun env => do
  let mut count := 0
  let mut seen : NameHashSet := {}
  for file in files do
    let some i := env.getModuleIdx? file | throw <| .userError s!"{file} isn't there"
    for mine in env.header.moduleData[i.toNat]!.constants do
      if mine.isUnsafe then continue   -- Lean doesn't let a proof use these
      count := count + 1
      let mut todo := #[mine]
      while h : todo.size > 0 do
        let info := todo.back
        todo := todo.pop
        if info.isUnsafe then throw <| .userError s!"{mine.name} rests on {info.name}, which is unsafe"
        if info.isAxiom && ![``propext, ``Classical.choice, ``Quot.sound].contains info.name then
          throw <| .userError s!"{mine.name} rests on {info.name}"
        for name in info.getUsedConstantsAsSet do
          if seen.contains name then continue
          seen := seen.insert name
          let some next := env.constants.find? name | throw <| .userError s!"{mine.name} rests on {name}, which isn't there"
          todo := todo.push next
  return count

/-- Give every proof in these files to Lean's separate checker. It says which files it goes through, and that has to be all of them.

It runs once for each program, and four times for everything else, all at the same time. Each of the four gets about as much to do, going by how much the build wrote down for a file. Each run goes through one file after
the other, because each file needs a lot of memory for a moment. -/
def checkedAgain (files : Array Name) : IO Unit := do
  let (library, programs) := files.partition ([`LeanLean, `Tests].contains ·.getRoot)
  let sized ← library.mapM fun file => return (file, (← (modToFilePath ".lake/build/lib/lean" file "olean").metadata).byteSize)
  let mut parts : Array (Array Name × UInt64) := .replicate 4 (#[], 0)
  for (file, size) in sized.qsort (·.2 > ·.2) do
    let least := (Array.range parts.size).foldl (fun i j => if parts[j]!.2 < parts[i]!.2 then j else i) 0
    parts := parts.modify least fun (files, sum) => (files.push file, sum + size)
  let runs ← (parts.map (·.1) ++ programs.map (#[·])).mapM fun part => IO.asTask (prio := .dedicated) (do IO.Process.output {
    cmd := ((← IO.appDir) / "leanchecker").toString, args := #["-v"] ++ part.map (·.toString), env := #[("LEAN_NUM_THREADS", "1")] })
  let mut gone := #[]
  for run in runs do
    let out ← IO.ofExcept run.get
    unless out.exitCode = 0 do throw <| .userError s!"Lean's separate checker didn't accept a proof (it ended with {out.exitCode}).\n{out.stdout}\n{out.stderr}"
    gone := gone ++ out.stdout.splitOn "\n"
  for file in files do
    unless gone.contains s!"replaying {file}" do throw <| .userError s!"Lean's separate checker didn't go through {file}"

run_cmd do
  let files ← (← leanFiles ".").filter (· != ("." / "Checks.lean" : FilePath)) |>.mapM (builtFrom ·)
  unless files.toList.Nodup do throwError "two files have the same name for Lean, so only one of them is checked: {files.filter (files.count · > 1)}"
  sweep files
  let (library, programs) := files.partition ([`LeanLean, `Tests].contains ·.getRoot)
  let again ← IO.asTask (checkedAgain files)
  -- the programs one at a time, because each has its own `main`
  let axioms ← IO.asTask do return (← onlyLeansAxioms library) + (← programs.mapM (onlyLeansAxioms #[·])).sum
  if let .error e := again.get then logError m!"{e}"
  match axioms.get with
  | .error e => logError m!"{e}"
  | .ok count =>
    if count < 100 then throwError "only {count} definitions and proofs were found, so this check isn't looking in the right place"
    unless ← MonadLog.hasErrors do logInfo m!"Every proof holds: {count} definitions and proofs in {files.size} files."
