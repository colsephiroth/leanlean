import Lean

/-! `lake build` ends here, once everything else is built, and it fails if a proof anywhere in the project isn't a real one:

- `builtFrom`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: Lean's separate checker accepts every proof. Lean checks each proof while it builds, but a file can switch that off
  (`debug.skipKernelTC`). The checker takes what the build wrote down and doesn't care about any option.

This file imports nothing from the project. But while Lean builds a file, that file can write anywhere on the computer, also into the list of files that the checker has accepted before. So what `lake build` says
at the end holds as long as no file tries to trick it. That's enough for your own work and for a pull request, and it's quick, because it goes on from what was accepted before. But a build could fool it. So when somebody has GitHub
check `main`, `.github/again` runs this file once more, on a computer where nothing of ours has ever run, and without that list.

The demo in the folder `Demo` isn't part of the normal build, and nothing in the build may use it. That's checked here too. `lake build DemoChecks` does all of this for the demo. -/

open Lean System

/-- Where Lean finds a file that something imports: with its own files first, and then with what we built. The other way around, a file that we built could take the place of one of Lean's own. -/
def ownFirst : IO System.SearchPath := return [(← IO.appDir) / ".." / "lib" / "lean", ".lake/build/lib/lean"]

/-- Every Lean file in a folder and the folders in it, but not in the ones where Lake and Git keep their own things. The folder `explorer` right at the top stays out too. It's a package of its own that uses LeanLean from the
outside, so nothing in here can use it, and no proof is in there. -/
partial def leanFiles (folder : FilePath) : IO (Array FilePath) := do
  let mut found := #[]
  for file in ← folder.readDir do
    if ← file.path.isDir then
      unless [".lake", ".git"].contains file.fileName || file.path == ("." / "explorer" : FilePath) do found := found ++ (← leanFiles file.path)
    else if file.path.extension == some "lean" then
      found := found.push file.path
  return found

/-- The name that Lean knows a file by: `./LeanLean/Machine/Buf.lean` is `LeanLean.Machine.Buf`, and `./scripts/chips/CasesArm.lean` is `chips.CasesArm`. -/
def nameOf (file : FilePath) : Name :=
  let parts := (file.withExtension "").components.filter (· != ".")
  (if parts.head? == some "scripts" then parts.tail else parts).foldl .str .anonymous

/-- What the build made from a file. There's an error if the build doesn't know the file. -/
def builtFrom (file : FilePath) : IO Name := do
  let name := nameOf file
  unless ← (modToFilePath ".lake/build/lib/lean" name "olean").pathExists do
    throw <| .userError s!"{file} isn't part of the build, so nobody checks what's in it. Move it to `LeanLean` or `Tests`, or add it to `lakefile.toml`."
  return name

/-- Is this a file of the demo? -/
def ofDemo (file : Name) : Bool := [`Demo, `DemoChecks].contains file.getRoot

/-- What the normal build makes can't rest on the demo, because that hasn't been checked then. -/
def withoutDemo (files : Array Name) : IO Unit := do
  for file in files do
    for i in (← readModuleData (modToFilePath ".lake/build/lib/lean" file "olean")).1.imports do
      if ofDemo i.module || i.module == `Checks then
        throw <| .userError s!"{file} imports {i.module}, but only the demo may do that. The normal build doesn't check the demo."

/-- The libraries in the folder `LeanLean`, from the bottom up. -/
def libraries : List Name := [`LeanLean.Lint, `LeanLean.Machine, `LeanLean.Runtime, `LeanLean.Compiler, `LeanLean.Programs]

/-- A library may only use itself and the ones below it. Lake doesn't stop a file from importing one further up, so this does. -/
def fromBelow (files : Array Name) : IO Unit := do
  for file in files do
    let some own := libraries.findIdx? (·.isPrefixOf file) | continue
    for i in (← readModuleData (modToFilePath ".lake/build/lib/lean" file "olean")).1.imports do
      let other := (libraries.findIdx? (·.isPrefixOf i.module)).getD (if i.module.getRoot == `LeanLean then libraries.length else 0)
      if own < other then throw <| .userError s!"{file} imports {i.module}, but that's further up. The order of the libraries, from the bottom up, is {libraries}."

/-- A file that's been deleted leaves behind what the build made from it, and Lean's checker would go through that too. So that goes away first. -/
def sweep (files : Array Name) : IO Unit := do
  for old in ← FilePath.walkDir ".lake/build/lib/lean" do
    if old.extension == some "olean" then
      let name := ((old.withExtension "").components.drop 4).foldl .str .anonymous
      unless files.contains name || name == `Checks || ofDemo name do IO.FS.removeFile old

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

/-- Where a build that passed writes down which files Lean's separate checker accepted, and what was in them. -/
def accepted : FilePath := ".lake" / "build" / "accepted.txt"

/-- The SHA-256 of each of these files. There's none if this computer has no program for that. -/
def sha256 (paths : Array FilePath) : IO (Option (Array String)) := do
  for (cmd, args) in [("sha256sum", #[]), ("shasum", #["-a", "256"])] do
    let some out ← (some <$> IO.Process.output { cmd, args := args ++ paths.map (·.toString) }) <|> pure none | continue
    let sums := ((out.stdout.splitOn "\n").filter (· != "")).toArray.map fun line => (line.splitOn " ").head!
    if out.exitCode = 0 && sums.size = paths.size then return some sums
  return none

/-- What `accepted` should say now: a line for this Lean and this file, and one for what the build made from each file. -/
def lines (files : Array Name) : IO (Option (Array String)) := do
  let mut paths := #[("Checks.lean" : FilePath)]
  let mut parts := #[]   -- where each file's paths are
  for file in files do
    let mine ← (#["olean", "olean.server", "olean.private"].map (modToFilePath ".lake/build/lib/lean" file ·)).filterM (·.pathExists)
    parts := parts.push (file, paths.size, paths.size + mine.size)
    paths := paths ++ mine
  let some sums ← sha256 paths | return none
  return some (#[s!"Lean {versionString} {githash} {sums[0]!}"] ++ parts.map fun (file, i, j) => " ".intercalate (s!"{file}" :: (sums.extract i j).toList))

/-- Look into what the build made from a file, and give the memory back. A file comes in as a whole, and if somebody else has it already, Lean makes a copy. All files together are several GB, so nobody may keep one.

The word `unsafe` is there because `look` could give back a piece of the file, which is gone afterwards. So it only gives back texts and yes or no. The answer goes through a `Ref`, so that it's there before the file goes. -/
unsafe def lookInto {α : Type} (file : Name) (look : ModuleData → α) : IO α := do
  let (data, region) ← readModuleData (modToFilePath ".lake/build/lib/lean" file "olean")
  let answer ← IO.mkRef (look data)
  region.free
  answer.get

/-- The files that a file imports. Each letter gets copied, so nothing of the file is left in the answer. -/
def importsOf (file : Name) : IO (Array String) :=
  unsafe lookInto file fun data => data.imports.map fun i => String.ofList i.module.toString.toList

/-- The files that Lean's separate checker has to go through. If it accepted a file before, it would do that again, as long as nothing has changed that it looks at: Lean itself, what the build
made from the file, and the same for everything that the file imports. A file is left out only then. If anything is unclear, it's every file. -/
def toCheck (files : Array Name) (now : Option (Array String)) : IO (Array Name) := do
  let some now := now | return files
  unless ← accepted.pathExists do return files
  let before := Std.HashSet.ofList ((← IO.FS.readFile accepted).splitOn "\n")
  unless (now.take 1).all before.contains do return files
  let changed := (now.filter (!before.contains ·)).map fun line => (line.splitOn " ").head!
  let mut imports : NameMap (Array Name) := {}
  for file in files do imports := imports.insert file ((← importsOf file).map (·.toName))
  let mut out : NameSet := {}
  -- Again and again, until it finds nothing new: a file that changed, and every file that imports one of those.
  repeat
    let more := files.filter fun file => !out.contains file && (changed.contains s!"{file}" ||
      (imports.getD file #[]).any fun i => out.contains i || !files.contains i && ![`Init, `Std, `Lean, `Lake].contains i.getRoot)
    if more.isEmpty then break
    out := more.foldl .insert out
  return files.filter (out.contains ·)

/-- Is there nothing in this file but the names of other files, like in `LeanLean.lean`? With `module` at the top, Lean writes down a file in more than one part, and then this doesn't try to find out. -/
def onlyImports (file : Name) : IO Bool := do
  if ← (modToFilePath ".lake/build/lib/lean" file "olean.server").pathExists then return false
  unsafe lookInto file (·.constants.isEmpty)

/-- Give every proof in these files to Lean's separate checker. It says which files it goes through, and that has to be all of them, except the ones that have nothing in them.

When it gets `LeanLean.Machine.X86`, it also goes through everything in the folder `LeanLean/Machine/X86`, so those files don't get a run of their own. Every other file does, and four runs go at the same time. When one is done, the next
one starts, the biggest first, so there's something to do for all four until almost the end. More than four would need a lot of memory: a run takes up to 2.5 GB. -/
def checkedAgain (files : Array Name) : IO Unit := do
  let files ← files.filterM fun file => return !(← onlyImports file)
  let size (file : Name) : IO UInt64 := return (← (modToFilePath ".lake/build/lib/lean" file "olean").metadata).byteSize
  let runs ← (files.filter fun file => !files.any fun other => other != file && other.isPrefixOf file).mapM fun run => do
    return (run, ← (files.filter run.isPrefixOf).foldlM (fun sum file => return sum + (← size file)) 0)
  let queue := (runs.qsort (·.2 > ·.2)).map (·.1)
  let checker := ((← IO.appDir) / "leanchecker").toString
  let path := (← ownFirst).toString
  let next ← IO.mkRef 0
  let workers ← (Array.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut gone := #[]
    repeat
      let some file := queue[← next.modifyGet fun i => (i, i + 1)]? | break
      let out ← IO.Process.output { cmd := checker, args := #["-v", file.toString], env := #[("LEAN_NUM_THREADS", "1"), ("LEAN_PATH", path)] }
      unless out.exitCode = 0 do
        next.set queue.size   -- so the others stop too
        throw <| .userError s!"Lean's separate checker didn't accept a proof in {file} (it ended with {out.exitCode}).\n{out.stdout}\n{out.stderr}"
      gone := gone ++ out.stdout.splitOn "\n"
    return gone
  let mut gone := #[]
  for worker in workers do gone := gone ++ (← IO.ofExcept worker.get)
  for file in files do
    unless gone.contains s!"replaying {file}" do throw <| .userError s!"Lean's separate checker didn't go through {file}"

run_cmd do
  searchPathRef.set (← ownFirst)
  let checked := (← leanFiles ".").filter fun file => file != ("." / "Checks.lean" : FilePath) && !ofDemo (nameOf file)
  let files ← checked.mapM (builtFrom ·)
  withoutDemo files
  fromBelow files
  unless files.toList.Nodup do throwError "two files have the same name for Lean, so only one of them is checked: {files.filter (files.count · > 1)}"
  sweep files
  let (library, programs) := files.partition ([`LeanLean, `Tests].contains ·.getRoot)
  let now ← lines files
  let changed ← toCheck files now
  let again ← IO.asTask (checkedAgain changed)
  -- the programs one at a time, because each has its own `main`
  let axioms ← IO.asTask do return (← onlyLeansAxioms library) + (← programs.mapM (onlyLeansAxioms #[·])).sum
  if let .error e := again.get then logError m!"{e}"
  match axioms.get with
  | .error e => logError m!"{e}"
  | .ok count =>
    if count < 100 then throwError "only {count} definitions and proofs were found, so this check isn't looking in the right place"
    unless ← MonadLog.hasErrors do
      if let some now := now then IO.FS.writeFile accepted ("\n".intercalate now.toList)
      let through := if changed.size = files.size then "all of them" else s!"{changed.size} of them. It has accepted the others before, and nothing has changed for them since"
      logInfo m!"Every proof holds: {count} definitions and proofs in {files.size} files. Lean's separate checker went through {through}."
