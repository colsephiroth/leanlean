import Lean

/-! How the proofs get checked once they're built. `Checks.lean` does it for the whole project at the end of a build. `CheckShare.lean` does it for one share of the files, so that two computers can split up the work.

- `isBuilt`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: Lean's separate checker accepts every proof. Lean checks each proof while it builds, but a file can switch that off
  (`debug.skipKernelTC`). The checker takes what the build wrote down and doesn't care about any option.

None of these three files imports anything else from the project, so nothing there can change what they do. -/

namespace CheckProofs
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

/-- Every Lean file of the project, by its name, except `Checks.lean`: when that one runs, the build isn't done with it yet. -/
def ourFiles : IO (Array Name) := do
  let files := ((← leanFiles ".").filter (· != ("." / "Checks.lean" : FilePath))).map nameOf
  unless files.toList.Nodup do throw <| .userError s!"two files have the same name for Lean, so only one of them is checked: {files.filter (files.count · > 1)}"
  return files

/-- Where the build put what it made from a file. -/
def builtTo (file : Name) (ext : String := "olean") : FilePath := modToFilePath ".lake/build/lib/lean" file ext

/-- There's an error if the build doesn't know this file. -/
def isBuilt (file : Name) : IO Unit := do
  unless ← (builtTo file).pathExists do
    throw <| .userError s!"{file} isn't part of the build, so nobody checks what's in it. Move it to `LeanLean` or `Tests`, or add it to `lakefile.toml`."

/-- What these checks want to know about a file that's built. -/
structure Built where
  /-- The files that it imports itself. -/
  imports : Array Name
  /-- Is there nothing in it but the names of other files, like in `LeanLean.lean`? With `module` at the top, Lean writes down a file in more than one part, and then this is false without trying to find out. -/
  empty   : Bool

/-- Read what the build made from a file. That can be 400 MB, so this gives the memory back right away. The word `unsafe` is only there for that, and that's why the names go through a text: nothing may be left that points into
that memory. -/
def built (file : Name) : IO Built := unsafe do
  isBuilt file
  let parts ← (builtTo file "olean.server").pathExists
  let (data, memory) ← readModuleData (builtTo file)
  -- `lazyPure` makes sure that these are done before the memory is gone.
  let names ← IO.lazyPure fun _ => data.imports.foldl (init := "") fun all i => all ++ i.module.toString ++ "\n"
  let empty ← IO.lazyPure fun _ => !parts && data.constants.isEmpty
  memory.free
  return { imports := ((names.splitOn "\n").filter (· != "")).toArray.map (·.toName), empty }

/-- These files and everything of ours that they import, each with what's known about it. `files` is every file that we have. -/
def withImports (files these : Array Name) : IO (NameMap Built) := do
  let mut seen : NameMap Built := {}
  let mut todo := these
  while h : todo.size > 0 do
    let file := todo.back
    todo := todo.pop
    if seen.contains file then continue
    let b ← built file
    seen := seen.insert file b
    todo := todo ++ b.imports.filter (files.contains ·)
  return seen

/-- Everything that a file gets to see, with itself. -/
def sees (known : NameMap Built) (file : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[file]
  while h : todo.size > 0 do
    let file := todo.back
    todo := todo.pop
    if seen.contains file then continue
    seen := seen.insert file
    if let some b := known.find? file then todo := todo ++ b.imports
  return seen

/-! ## Several computers

Almost all the work is in the tests that compile functions, and about half of that is for x86-64. So the files come in two shares. Every name belongs to exactly one, so if both shares pass, no file was left out. -/

/-- Files in the share for x86-64 whose name doesn't say so. -/
def alsoX86 : List Name := [`CasesX86, `CasesLinux, `WriteProgram, `Readme, `Tests.RefusedMaking, `Tests.RefusedValues]

/-- Which share a file belongs to. -/
def shareOf (file : Name) : String :=
  if alsoX86.contains file then "x86-64"
  else match file.components with
    | `Tests :: `X86 :: _ | [`Costs, `X86] => "x86-64"
    | _ => "rest"

/-- For each share, the files that import all of its tests. What looks at everything, like `Costs/X86.lean`, starts from there. -/
def lists : List (String × List Name) := [("x86-64", [`Tests.X86.All]), ("rest", [`Tests.All, `Tests.Arm.All])]

/-- There's an error if a test isn't on any list of its share. A test that imports such a list itself can't be on it. -/
def isListed (known : NameMap Built) (share : String) (lists : List Name) : IO Unit := do
  let seen := lists.map (sees known ·)
  for (file, _) in known do
    if file.getRoot == `Tests && shareOf file == share && !seen.any (·.contains file) && !lists.any (sees known file).contains then
      let names := " or ".intercalate (lists.map fun list => "/".intercalate (list.components.map toString) ++ ".lean")
      throw <| .userError s!"{file} isn't in {names}. Add `import {file}` there. Otherwise nobody looks at what its functions cost, for example."

/-! ## The checks -/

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

/-- What `accepted` should say now: a line for this Lean and for how the proofs are checked, and one for what the build made from each file. -/
def lines (files : Array Name) : IO (Option (Array String)) := do
  let own : Array FilePath := #["Checks.lean", "scripts/CheckProofs.lean", "scripts/CheckShare.lean"]
  let mut paths := own
  let mut parts := #[]   -- where each file's paths are
  for file in files do
    let mine ← (#["olean", "olean.server", "olean.private"].map (builtTo file ·)).filterM (·.pathExists)
    parts := parts.push (file, paths.size, paths.size + mine.size)
    paths := paths ++ mine
  let some sums ← sha256 paths | return none
  return some (#[" ".intercalate (["Lean", versionString, githash] ++ (sums.extract 0 own.size).toList)] ++ parts.map fun (file, i, j) => " ".intercalate (s!"{file}" :: (sums.extract i j).toList))

/-- The files that Lean's separate checker has to go through. If it accepted a file before, it would do that again, as long as nothing has changed that it looks at: Lean itself, what the build
made from the file, and the same for everything that the file imports. A file is left out only then. If anything is unclear, it's every file. -/
def toCheck (known : NameMap Built) (files : Array Name) (now : Option (Array String)) : IO (Array Name) := do
  let some now := now | return files
  unless ← accepted.pathExists do return files
  let before := Std.HashSet.ofList ((← IO.FS.readFile accepted).splitOn "\n")
  unless (now.take 1).all before.contains do return files
  let changed := (now.filter (!before.contains ·)).map fun line => (line.splitOn " ").head!
  let mut out : NameSet := {}
  -- Again and again, until it finds nothing new: a file that changed, and every file that imports one of those.
  repeat
    let more := files.filter fun file => !out.contains file && (changed.contains s!"{file}" ||
      ((known.find? file).elim #[] (·.imports)).any fun i => out.contains i || !files.contains i && ![`Init, `Std, `Lean, `Lake].contains i.getRoot)
    if more.isEmpty then break
    out := more.foldl .insert out
  return files.filter (out.contains ·)

/-- A folder with what the build made from these files and nothing else, for Lean's separate checker. The files are the same ones on the disk, only with a second name. -/
def onlyThese (files : Array Name) : IO FilePath := do
  let folder : FilePath := ".lake" / "build" / "checking"
  if ← folder.pathExists then IO.FS.removeDirAll folder
  for file in files do
    for ext in ["olean", "olean.server", "olean.private"] do
      if ← (builtTo file ext).pathExists then
        let to := modToFilePath folder file ext
        IO.FS.createDirAll (to.parent.getD ".")
        IO.FS.hardLink (builtTo file ext) to
  IO.FS.realPath folder

/-- Give every proof in the files `todo` to Lean's separate checker. `all` is those and everything of ours that they import. The checker says which files it goes through, and that has to be all of `todo`,
except the ones that have nothing in them.

When it gets `LeanLean.X86`, it also goes through everything in the folder `LeanLean/X86`, so those files don't get a run of their own. Every other file does, and four runs go at the same time. When one is done, the next
one starts, the biggest first, so there's something to do for all four until almost the end. More than four would need a lot of memory: a run takes up to 2.5 GB. -/
def checkedAgain (known : NameMap Built) (all todo : Array Name) : IO Unit := do
  let files := todo.filter fun file => !(known.find? file).any (·.empty)
  let folder ← onlyThese all
  let size (file : Name) : IO UInt64 := return (← (builtTo file).metadata).byteSize
  let runs ← (files.filter fun file => !files.any fun other => other != file && other.isPrefixOf file).mapM fun run => do
    return (run, ← (files.filter run.isPrefixOf).foldlM (fun sum file => return sum + (← size file)) 0)
  let queue := (runs.qsort (·.2 > ·.2)).map (·.1)
  let checker := ((← IO.appDir) / "leanchecker").toString
  let next ← IO.mkRef 0
  let workers ← (Array.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut gone := #[]
    repeat
      let some file := queue[← next.modifyGet fun i => (i, i + 1)]? | break
      let out ← IO.Process.output { cmd := checker, args := #["-v", file.toString], env := #[("LEAN_NUM_THREADS", "1"), ("LEAN_PATH", folder.toString)] }
      unless out.exitCode = 0 do
        next.set queue.size   -- so the others stop too
        throw <| .userError s!"Lean's separate checker didn't accept a proof in {file} (it ended with {out.exitCode}).\n{out.stdout}\n{out.stderr}"
      gone := gone ++ out.stdout.splitOn "\n"
    return gone
  let mut gone := #[]
  for worker in workers do gone := gone ++ (← IO.ofExcept worker.get)
  for file in files do
    unless gone.contains s!"replaying {file}" do throw <| .userError s!"Lean's separate checker didn't go through {file}"

/-- Do both: the search for made-up axioms, and Lean's separate checker, which leaves out what it accepted before. `known` has everything of ours that they import. This gives back what to say about it,
and what `accepted` should say now. -/
def checkAll (known : NameMap Built) : IO (String × Option (Array String)) := do
  let files := known.toArray.map (·.1)
  let (library, programs) := files.partition ([`LeanLean, `Tests].contains ·.getRoot)
  let now ← lines files
  let changed ← toCheck known files now
  let again ← IO.asTask (checkedAgain known files changed)
  -- the programs one at a time, because each has its own `main`
  let axioms ← IO.asTask do return (← onlyLeansAxioms library) + (← programs.mapM (onlyLeansAxioms #[·])).sum
  let wrong := [again.get.map fun _ => (), axioms.get.map fun _ => ()].filterMap fun | .error e => some s!"{e}" | .ok _ => none
  unless wrong.isEmpty do throw <| .userError ("\n".intercalate wrong)
  let count ← IO.ofExcept axioms.get
  if count < 100 then throw <| .userError s!"only {count} definitions and proofs were found, so this check isn't looking in the right place"
  let through := if changed.size = files.size then "all of them" else s!"{changed.size} of them. It has accepted the others before, and nothing has changed for them since"
  return (s!"Every proof holds: {count} definitions and proofs in {files.size} files. Lean's separate checker went through {through}.", now)

end CheckProofs
