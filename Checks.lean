import Lean
import ConLeche
-- Lean's own too, and `LeanLean/Programs/App.lean` uses these two. `everythingBelow` says why they're open here.
import LeanExport.Basic
import LeanExport.Parse

/-! The last part of `check.py build`, and of `lake build Checks`. It goes over the library, once that's built, and it fails if a proof in there isn't a real one:

- `builtFrom`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: con-leche accepts every proof, down to the first one in Lean's own library. It's the one checker whose yes counts. Lean's own looks at each proof too while it builds, so that a wrong one shows at its line, but a file can switch that off
  (`debug.skipKernelTC`). con-leche takes what the build wrote down and doesn't care about any option.

`TestChecks.lean` does the same for the tests and everything else that isn't the library, and `DemoChecks.lean` for the demo in the folder `Demo`. Both import this file, so the library always comes first. Nothing in the library may use the tests, and nothing
in the normal build may use the demo. That's checked here too.

The only file of the project that this one imports is `ConLeche.lean`, which says which con-leche it is and how to get it, and that one imports none. But while Lean builds a file, that file can write anywhere on the computer,
also into the list of files that the checker has accepted before, or into what the build made of `ConLeche.lean`. So what `lake build` says at the end holds as long as no file tries to trick it. That's enough for your own work and for a pull request. To
check `main`, `.github/again` runs these files once more, on a computer where nothing of ours has ever run, and without that list. -/

open Lean System

/-- Where things are here. -/
def here : IO ConLeche.Place := return { lean := (← IO.appDir) / ".." / "lib" / "lean", built := ".lake/build/lib/lean", lake := ".lake" }

/-- Where Lean finds a file that something imports, and con-leche too: with Lean's own files first, and then with what we built. -/
def ownFirst : IO System.SearchPath := return (← here).folders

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

/-- Where a file's `.olean` is. -/
def oleanOf (file : Name) : IO FilePath := do (← here).oleanOf file

/-- Look into what the build made from a file, and give the memory back. A file comes in as a whole, and if somebody else has it already, Lean makes a copy. All files together are several GB, so nobody may keep one.

The word `unsafe` is there because `look` could give back a piece of the file, which is gone afterwards. So it only gives back texts and yes or no. The answer goes through a `Ref`, so that it's there before the file goes. -/
unsafe def lookInto {α : Type} (file : Name) (look : ModuleData → α) : IO α := do
  let (data, region) ← readModuleData (← oleanOf file)
  let answer ← IO.mkRef (look data)
  region.free
  answer.get

/-- The files that a file imports. Each letter gets copied, so nothing of the file is left in the answer. -/
def importsOf (file : Name) : IO (Array String) :=
  unsafe lookInto file fun data => data.imports.map fun i => String.ofList i.module.toString.toList

/-- Is this a file of the library? `ConLeche.lean` belongs to it, because the library uses it to ask con-leche about a program. -/
def ofLibrary (file : Name) : Bool := [`LeanLean, `ConLeche].contains file.getRoot

/-- Is this one of the files that do the checking? None of them can go over itself. -/
def checks (file : Name) : Bool := [`Checks, `TestChecks, `DemoChecks].contains file

/-- What the normal build makes can't rest on the demo, because that hasn't been checked then. -/
def withoutDemo (files : Array Name) : IO Unit := do
  for file in files do
    for i in ← importsOf file do
      if ofDemo i.toName || checks i.toName then
        throw <| .userError s!"{file} imports {i}, but only the demo may do that. The normal build doesn't check the demo."

/-- The libraries in the folder `LeanLean`, from the bottom up. -/
def libraries : List Name := [`LeanLean.Lint, `LeanLean.Machine, `LeanLean.Runtime.Core, `LeanLean.Runtime.Alloc, `LeanLean.Compiler, `LeanLean.Programs]

/-- The library rests on Lean and on itself. A test may use it, and it may not use a test, because those get checked later. -/
def alone (files : Array Name) : IO Unit := do
  for file in files do
    for i in ← importsOf file do
      let other := i.toName
      unless ofLibrary other || (← (modToFilePath (← here).lean other "olean").pathExists) do
        throw <| .userError s!"{file} imports {other}, but that's neither in the library nor in Lean."

/-- A library may only use itself and the ones below it. Lake doesn't stop a file from importing one further up, so this does. -/
def fromBelow (files : Array Name) : IO Unit := do
  for file in files do
    let some own := libraries.findIdx? (·.isPrefixOf file) | continue
    for i in ← importsOf file do
      let other := (libraries.findIdx? (·.isPrefixOf i.toName)).getD (if i.toName.getRoot == `LeanLean then libraries.length else 0)
      if own < other then throw <| .userError s!"{file} imports {i}, but that's further up. The order of the libraries, from the bottom up, is {libraries}."

/-- A file that's been deleted leaves behind what the build made from it, and Lean's checker would go through that too. So that goes away first. `mine` says which files are on `files` if they're still there. -/
def sweep (files : Array Name) (mine : Name → Bool) : IO Unit := do
  for old in ← FilePath.walkDir ".lake/build/lib/lean" do
    if old.extension == some "olean" then
      let name := ((old.withExtension "").components.drop 4).foldl .str .anonymous
      if mine name && !files.contains name then IO.FS.removeFile old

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

/-- These files and everything under them, down to the first file of Lean's own library, and what each one imports. This file has all of Lean's library open already, as far as anything of ours uses it. So what's in `env` doesn't have to be read again. Reading one of those a second time, and giving the memory back,
can crash Lean. -/
def everythingBelow (env : Environment) (files : Array Name) : IO (Array Name × NameMap (Array Name)) := do
  let mut leans : NameMap (Array Name) := {}
  for file in env.header.moduleNames, data in env.header.moduleData do leans := leans.insert file (data.imports.map (·.module))
  let mut all := files
  let mut imports : NameMap (Array Name) := {}
  let mut seen := files.foldl NameSet.insert {}
  let mut i := 0
  while h : i < all.size do
    let file := all[i]
    let below ← if let some below := leans.find? file then pure below else pure ((← importsOf file).map (·.toName))
    imports := imports.insert file below
    for other in below do
      unless seen.contains other do
        seen := seen.insert other
        all := all.push other
    i := i + 1
  return (all, imports)

/-- The files that con-leche has to go through. If it accepted a file before, it would do that again, as long as nothing has changed that it looks at: con-leche itself, what the build
made from the file, and the same for everything that the file imports. A file is left out only then. If anything is unclear, it's every file. `files` has to have everything in it that they import, and `list` is the list to go by. -/
def toCheck (files : Array Name) (imports : NameMap (Array Name)) (now : Option (Array String)) (list : FilePath) : IO (Array Name) := do
  let some now := now | return files
  let some before ← ConLeche.beforeIn list now | return files
  let mut out : NameSet := {}
  for file in files, line in now.drop 1 do
    unless before.contains line do out := out.insert file
  -- Again and again, until it finds nothing new: a file that changed, and every file that imports one of those.
  repeat
    let more := files.filter fun file => !out.contains file && (imports.getD file #[]).any fun i => out.contains i || !imports.contains i
    if more.isEmpty then break
    out := more.foldl .insert out
  return files.filter (out.contains ·)

/-- How much memory all con-leches together may have, in kB. Next to them, this file itself needs about 2.5 GB. -/
def most : Nat := 8000000

/-- How much memory a program has right now, in kB. On a computer without `/proc`, like a Mac, it's always 0, and then there's no limit. -/
def memory (pid : UInt32) : IO Nat := do
  try
    let status ← IO.FS.readFile s!"/proc/{pid}/status"
    let some line := (status.splitOn "\n").find? (·.startsWith "VmRSS:") | return 0
    return ((line.splitOn " ").filterMap (·.toNat?)).headD 0
  catch _ => return 0

/-- A con-leche that's going through a file. -/
structure Run where
  file : Name
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  said : List (Task (Except IO.Error String))

/-- Give every proof in `changed` to con-leche. `below` is `files` and everything under them.

con-leche looks at one file at a time and believes what the files under it say. That's enough, because each of those has its own turn, and no file is under itself. con-leche has a proof about just that, `main_modular`: if it says yes
to a file and to every file under it, then nothing in there proves something false. For that, the commands have to be exactly these two, with nothing added. In particular, `--trusted` would be quicker and has no such proof.

Only 0 means yes. 1 means that a proof is wrong. Anything else means that con-leche didn't get to the end, because there's something in the file that it can't do, or because it needed too much time or memory. That says nothing about the proofs,
so it stops the build too, but with other words.

Four go at the same time. When one is done, the next one starts. Our own files come first, the biggest one at the front, so there's something to do for all four until almost the end. The few that import nearly everything need 3.5 GB each,
because con-leche reads all that's under a file, so only one of those goes at a time. What the others need, nobody knows before. Most need 1 GB, and a few with long proofs need 6, and more with more threads. So whenever all of them together have
more than `most`, the biggest one is stopped. It hasn't said yes then, so it goes again from the start, at the end, when nothing else is running. -/
def checkedAgain (files below changed : Array Name) (imports : NameMap (Array Name)) : IO Unit := do
  let checker ← ConLeche.get (← here)
  -- con-leche finds out by itself what's under our files. If it doesn't come to the same as we do, a file could be left out.
  let all ← ConLeche.graph checker (← ownFirst) files "the list of files"
  unless all.contains s!": {below.size} modules," do throw <| .userError s!"con-leche doesn't find the same files as this check, which has {below.size}: {all}"
  let mut own : NameMap Nat := {}   -- our own files, and how big they are
  for file in files do own := own.insert file (← (← oleanOf file).metadata).byteSize.toNat
  let sizes := own
  -- How much of ours is under a file.
  let under (file : Name) : Nat := Id.run do
    let mut seen : NameSet := {}
    let mut todo := #[file]
    let mut sum := 0
    while h : todo.size > 0 do
      let here := todo.back
      todo := todo.pop
      for other in imports.getD here #[] do
        if let some size := sizes.find? other then
          unless seen.contains other do
            seen := seen.insert other
            todo := todo.push other
            sum := sum + size
    return sum
  let (mine, leans) := changed.partition sizes.contains
  let (wide, narrow) := mine.partition (under · > 1000000000)
  let mut others := (narrow.qsort (fun a b => sizes.getD a 0 > sizes.getD b 0) ++ leans).toList
  let mut wides := wide.toList
  let mut later : List Name := []
  let mut running : Array Run := #[]
  let mut done : NameSet := {}
  let mut round := 0
  try
    repeat
      -- Start new ones.
      while running.size < 4 do
        let mut next := none
        if let file :: rest := wides then
          unless running.any (wide.contains ·.file) do
            next := some file
            wides := rest
        if next.isNone then
          if let file :: rest := others then
            next := some file
            others := rest
        if next.isNone && running.isEmpty then
          if let file :: rest := later then
            next := some file
            later := rest
        let some file := next | break
        if sizes.contains file then discard <| ConLeche.graph checker (← ownFirst) #[file] s!"{file}"
        let child ← IO.Process.spawn { cmd := checker.toString, args := ConLeche.oneFile (← ownFirst) file, stdin := .null, stdout := .piped, stderr := .piped }
        running := running.push { file, child, said := [← IO.asTask (prio := .dedicated) child.stdout.readToEnd, ← IO.asTask (prio := .dedicated) child.stderr.readToEnd] }
      if running.isEmpty then break
      -- See which ones are done.
      let mut still := #[]
      for run in running do
        match ← run.child.tryWait with
        | none => still := still.push run
        | some code =>
          ConLeche.yes s!"{run.file}" code ("\n".intercalate (run.said.map fun text => text.get.toOption.getD ""))
          done := done.insert run.file
      running := still
      -- Too much memory?
      round := round + 1
      if round % 10 = 0 && running.size > 1 then
        let need ← running.mapM (memory ·.child.pid)
        if need.sum > most then
          let biggest := (Array.range running.size).foldl (fun a b => if need[b]! > need[a]! then b else a) 0
          if h : biggest < running.size then
            let run := running[biggest]
            run.child.kill
            discard <| run.child.wait
            later := later ++ [run.file]
            running := running.eraseIdx biggest
      IO.sleep 20
  catch e =>
    for run in running do run.child.kill
    throw e
  for file in changed do unless done.contains file do throw <| .userError s!"con-leche didn't go through {file}"

/-- What both checks do. `files` is what this one goes over, `groups` are the same files in the groups that Lean can open at the same time, `skip` are files that con-leche has accepted just before this, and `list` is where to write down what it has accepted now. -/
def everyProof (files : Array Name) (groups : Array (Array Name)) (below : Array Name) (imports : NameMap (Array Name)) (now : Option (Array String)) (list : FilePath) (skip : NameSet := {}) : CoreM Unit := do
  let changed := (← toCheck below imports now list).filter (!skip.contains ·)
  let again ← IO.asTask (checkedAgain files below changed imports)
  let axioms ← IO.asTask do return (← groups.mapM onlyLeansAxioms).sum
  if let .error e := again.get then logError m!"{e}"
  match axioms.get with
  | .error e => logError m!"{e}"
  | .ok count =>
    if count < 100 then throwError "only {count} definitions and proofs were found, so this check isn't looking in the right place"
    unless ← MonadLog.hasErrors do
      if let some now := now then IO.FS.writeFile list ("\n".intercalate now.toList)
      let mine := (changed.filter files.contains).size
      let under := changed.size - mine
      let through := if changed.size = (below.filter (!skip.contains ·)).size then s!"all of them, and through the {under} files of Lean's own library under them{if skip.isEmpty then "" else " that the library doesn't use"}"
        else s!"{mine} of them, and through {under} other files under them. It has accepted the others before, and nothing has changed for them since"
      logInfo m!"Every proof holds: {count} definitions and proofs in {files.size} files. con-leche went through {through}."

/-- The files of the library. -/
def library : IO (Array Name) := do ((← leanFiles ".").filter (ofLibrary <| nameOf ·)).mapM (builtFrom ·)

run_cmd Elab.Command.liftCoreM do
  searchPathRef.set (← ownFirst)
  let files ← library
  alone files
  fromBelow files
  sweep files ofLibrary
  let (below, imports) ← everythingBelow (← getEnv) files
  everyProof files #[files] below imports ((← ConLeche.now (← here) below).map (·.lines)) (← here).accepted
