import Lean

/-! `lake build` ends here, once everything else is built, and it fails if a proof anywhere in the project isn't a real one:

- `builtFrom`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: con-leche accepts every proof, down to the first one in Lean's own library. It's the one checker whose yes counts. Lean's own looks at each proof too while it builds, so that a wrong one shows at its line, but a file can switch that off
  (`debug.skipKernelTC`). con-leche takes what the build wrote down and doesn't care about any option.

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

/-- Where to look for what was built, for the programs that aren't Lean. -/
def searchPath : IO String := return ":".intercalate ((← ownFirst).map (·.toString))

/-- Where a file's `.olean` is, with Lean's own files first. -/
def oleanOf (file : Name) (ending := "olean") : IO FilePath := do
  for folder in ← ownFirst do
    let path := modToFilePath folder file ending
    if ← path.pathExists then return path
  return modToFilePath ".lake/build/lib/lean" file ending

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

/-- What the normal build makes can't rest on the demo, because that hasn't been checked then. -/
def withoutDemo (files : Array Name) : IO Unit := do
  for file in files do
    for i in ← importsOf file do
      if ofDemo i.toName || i.toName == `Checks then
        throw <| .userError s!"{file} imports {i}, but only the demo may do that. The normal build doesn't check the demo."

/-- The libraries in the folder `LeanLean`, from the bottom up. -/
def libraries : List Name := [`LeanLean.Lint, `LeanLean.Machine, `LeanLean.Runtime, `LeanLean.Compiler, `LeanLean.Programs]

/-- A library may only use itself and the ones below it. Lake doesn't stop a file from importing one further up, so this does. -/
def fromBelow (files : Array Name) : IO Unit := do
  for file in files do
    let some own := libraries.findIdx? (·.isPrefixOf file) | continue
    for i in ← importsOf file do
      let other := (libraries.findIdx? (·.isPrefixOf i.toName)).getD (if i.toName.getRoot == `LeanLean then libraries.length else 0)
      if own < other then throw <| .userError s!"{file} imports {i}, but that's further up. The order of the libraries, from the bottom up, is {libraries}."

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

/-- Where a build that passed writes down which files con-leche accepted, and what was in them. -/
def accepted : FilePath := ".lake" / "build" / "accepted.txt"

/-- The SHA-256 of each of these files. There's none if this computer has no program for that. -/
def sha256 (paths : Array FilePath) : IO (Option (Array String)) := do
  for (cmd, args) in [("sha256sum", #[]), ("shasum", #["-a", "256"])] do
    let some out ← (some <$> IO.Process.output { cmd, args := args ++ paths.map (·.toString) }) <|> pure none | continue
    let sums := ((out.stdout.splitOn "\n").filter (· != "")).toArray.map fun line => (line.splitOn " ").head!
    if out.exitCode = 0 && sums.size = paths.size then return some sums
  return none

/-- The Lean release that con-leche comes from. Lean 4.37 has one too, but that one can't read what Lean 4.37 itself writes. Once `lean-toolchain` is at a Lean whose con-leche can, it doesn't need a release of its own any more. -/
def release : String := "4.38.0-rc2"

/-- Where con-leche is in that release, for each kind of computer: the zip file, its first and last byte in there, and the SHA-256 that it has to have when it's unpacked. -/
def releases : List (String × String × String × String) := [
  ("x86_64-unknown-linux", "linux", "16309411-25323648", "ffc7a69740a5c2c53a9a580221adf0b5cb3ce405679e312a356e42f16492a621"),
  ("aarch64-unknown-linux", "linux_aarch64", "1045987029-1055531751", "ad9f93219f2d9edc0b8df31e83d33cac0f35d9bf20d007b29233e8f81f7745ed"),
  ("x86_64-apple", "darwin", "3437362-10737987", "bbabcf713e448efb7a6e7c49417bdc1cd29143e95193d02f482b5fb1b99db116"),
  ("arm64-apple", "darwin_aarch64", "3279368-9777310", "bbfc62c755d28c751e5259f67b1217243f6d37c9a75d1f4adf8bc993055550c9")]

/-- Get con-leche, unless it's here already. It has to be the one from `releases`, to the last bit. So a file that puts another program in its place while it's built gets nowhere.

The whole release is more than 600 MB, and con-leche is 9 MB of that. So this downloads only those. A piece of a zip file is what `gzip` reads too, once it has ten bytes in front. It misses the end that it's used to and says so,
and that's fine, because what counts is the SHA-256. -/
def conLeche : IO FilePath := do
  let some (_, computer, bytes, sum) := releases.find? fun (target, _) => target.isPrefixOf System.Platform.target
    | throw <| .userError s!"`Checks.lean` doesn't know a con-leche for {System.Platform.target}, so nobody can check the proofs here."
  let own : FilePath := ".lake" / "con-leche"
  let right : IO Bool := return (← own.pathExists) && (← sha256 #[own]) == some #[sum]
  if ← right then return own
  let new := own.addExtension "new"
  let zip := s!"https://github.com/leanprover/lean4/releases/download/v{release}/lean-{release}-{computer}.zip"
  let out ← IO.Process.output { cmd := "sh", args := #["-c",
    s!"mkdir -p .lake; rm -rf {own} {new}; \{ printf '\\037\\213\\010\\0\\0\\0\\0\\0\\0\\003'; curl -fsSL -r {bytes} {zip}; } | gzip -dc > {new}; chmod +x {new}; mv {new} {own}"] }
  unless ← right do throw <| .userError s!"con-leche, which checks all the proofs, isn't here, and it couldn't be downloaded from {zip} the way it should be. That takes `curl`, `gzip`, and `sha256sum` or `shasum`.\n{out.stderr}"
  return own

/-- What `accepted` should say now: a line for this Lean and this file, and one for what the build made from each file. -/
def lines (files : Array Name) : IO (Option (Array String)) := do
  let mut paths := #[("Checks.lean" : FilePath)]
  let mut parts := #[]   -- where each file's paths are
  for file in files do
    let mine ← (← #["olean", "olean.server", "olean.private"].mapM (oleanOf file ·)).filterM (·.pathExists)
    parts := parts.push (file, paths.size, paths.size + mine.size)
    paths := paths ++ mine
  let some sums ← sha256 paths | return none
  return some (#[s!"Lean {versionString} {githash} {sums[0]!}"] ++ parts.map fun (file, i, j) => " ".intercalate (s!"{file}" :: (sums.extract i j).toList))

/-- These files and everything under them, down to the first file of Lean's own library, and what each one imports. This file has all of Lean's library open already, so what's in `env` doesn't have to be read again. -/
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
made from the file, and the same for everything that the file imports. A file is left out only then. If anything is unclear, it's every file. `files` has to have everything in it that they import. -/
def toCheck (files : Array Name) (imports : NameMap (Array Name)) (now : Option (Array String)) : IO (Array Name) := do
  let some now := now | return files
  unless ← accepted.pathExists do return files
  let before := Std.HashSet.ofList ((← IO.FS.readFile accepted).splitOn "\n")
  unless (now.take 1).all before.contains do return files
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

/-- What con-leche needs to know where the files are. -/
def path : IO String := return s!"--search-path={← searchPath}"

/-- What to say when con-leche didn't say yes. -/
def no (what : String) (code : UInt32) (said : String) : IO.Error :=
  .userError <| (if code = 1 then s!"con-leche didn't accept a proof in {what}" else s!"con-leche couldn't get to the end of {what}, so nobody knows if the proofs in there hold") ++ s!" (it ended with {code}).\n{said}"

/-- One look at how files are connected. con-leche says no if one is under itself, or if one is missing. -/
def graph (checker : FilePath) (files : Array Name) (what : String) : IO String := do
  let out ← IO.Process.output { cmd := checker.toString, args := #["--check-graph", ← path, "--"] ++ files.map toString }
  unless out.exitCode = 0 do throw (no what out.exitCode s!"{out.stdout}\n{out.stderr}")
  return out.stdout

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
  let checker ← conLeche
  -- con-leche finds out by itself what's under our files. If it doesn't come to the same as we do, a file could be left out.
  let all ← graph checker files "the list of files"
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
        if sizes.contains file then discard <| graph checker #[file] s!"{file}"
        let child ← IO.Process.spawn { cmd := checker.toString, args := #["--olean", "--module", ← path, "--", toString file], stdin := .null, stdout := .piped, stderr := .piped }
        running := running.push { file, child, said := [← IO.asTask (prio := .dedicated) child.stdout.readToEnd, ← IO.asTask (prio := .dedicated) child.stderr.readToEnd] }
      if running.isEmpty then break
      -- See which ones are done.
      let mut still := #[]
      for run in running do
        match ← run.child.tryWait with
        | none => still := still.push run
        | some 0 => done := done.insert run.file
        | some code => throw (no s!"{run.file}" code ("\n".intercalate (run.said.map fun text => text.get.toOption.getD "")))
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

run_cmd do
  searchPathRef.set (← ownFirst)
  let checked := (← leanFiles ".").filter fun file => file != ("." / "Checks.lean" : FilePath) && !ofDemo (nameOf file)
  let files ← checked.mapM (builtFrom ·)
  withoutDemo files
  fromBelow files
  unless files.toList.Nodup do throwError "two files have the same name for Lean, so only one of them is checked: {files.filter (files.count · > 1)}"
  sweep files
  let (library, programs) := files.partition ([`LeanLean, `Tests].contains ·.getRoot)
  let (below, imports) ← everythingBelow (← getEnv) files
  let now ← lines below
  let changed ← toCheck below imports now
  let again ← IO.asTask (checkedAgain files below changed imports)
  -- the programs one at a time, because each has its own `main`
  let axioms ← IO.asTask do return (← onlyLeansAxioms library) + (← programs.mapM (onlyLeansAxioms #[·])).sum
  if let .error e := again.get then logError m!"{e}"
  match axioms.get with
  | .error e => logError m!"{e}"
  | .ok count =>
    if count < 100 then throwError "only {count} definitions and proofs were found, so this check isn't looking in the right place"
    unless ← MonadLog.hasErrors do
      if let some now := now then IO.FS.writeFile accepted ("\n".intercalate now.toList)
      let mine := (changed.filter files.contains).size
      let through := if changed.size = below.size then s!"all of them, and through the {below.size - files.size} files of Lean's own library under them"
        else s!"{mine} of them, and through {changed.size - mine} files of Lean's own library. It has accepted the others before, and nothing has changed for them since"
      logInfo m!"Every proof holds: {count} definitions and proofs in {files.size} files. con-leche went through {through}."
