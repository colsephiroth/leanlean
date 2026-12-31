import Lean

/-! `lake build` ends here, once everything else is built, and it fails if a proof anywhere in the project isn't a real one:

- `builtFrom`: every Lean file is part of the build, also one that no other file imports.
- `onlyLeansAxioms`: nothing rests on more than Lean's own three axioms. An unfinished proof (`sorry`) counts as one more axiom, so it's caught too.
- `checkedAgain`: con-leche accepts every proof, down to the first one in Lean's own library. It's a second checker, written separately from the one that Lean uses while it builds. A file can switch that first one off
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

/-- The name that Lean knows a file by: `./LeanLean/Machine/Buf.lean` is `LeanLean.Machine.Buf`, and `./scripts/CasesArm.lean` is `CasesArm`. -/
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

/-- Where to look for what was built, for the programs that aren't Lean. -/
def searchPath : IO String := return ":".intercalate ((← ownFirst).map (·.toString))

/-- Where a file's `.olean` is, with Lean's own files first. -/
def oleanOf (file : Name) (ending := "olean") : IO FilePath := do
  for folder in ← ownFirst do
    let path := modToFilePath folder file ending
    if ← path.pathExists then return path
  return modToFilePath ".lake/build/lib/lean" file ending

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
    | throw <| .userError s!"`Checks.lean` doesn't know a con-leche for {System.Platform.target}, so nobody can check the proofs a second time here."
  let own : FilePath := ".lake" / "con-leche"
  let right : IO Bool := return (← own.pathExists) && (← sha256 #[own]) == some #[sum]
  if ← right then return own
  let new := own.addExtension "new"
  let zip := s!"https://github.com/leanprover/lean4/releases/download/v{release}/lean-{release}-{computer}.zip"
  let out ← IO.Process.output { cmd := "sh", args := #["-c",
    s!"mkdir -p .lake; rm -rf {own} {new}; \{ printf '\\037\\213\\010\\0\\0\\0\\0\\0\\0\\003'; curl -fsSL -r {bytes} {zip}; } | gzip -dc > {new}; chmod +x {new}; mv {new} {own}"] }
  unless ← right do throw <| .userError s!"con-leche, the second checker, isn't here, and it couldn't be downloaded from {zip} the way it should be. That takes `curl`, `gzip`, and `sha256sum` or `shasum`.\n{out.stderr}"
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

/-- Give every proof in `changed` to con-leche. `below` is `files` and everything under them.

con-leche looks at one file at a time and believes what the files under it say. That's enough, because each of those has its own turn, and no file is under itself. con-leche has a proof about just that, `main_modular`: if it says yes
to a file and to every file under it, then nothing in there proves something false. For that, the commands have to be exactly these two, with nothing added. In particular, `--trusted` would be quicker and has no such proof.

Only 0 means yes. 1 means that a proof is wrong. Anything else means that con-leche didn't get to the end, because there's something in the file that it can't do, or because it needed too much time or memory. That says nothing about the proofs,
so it stops the build too, but with other words.

Four go at the same time. When one is done, the next one starts. Our own files come first, the biggest one at the front, so there's something to do for all four until almost the end. Most need up to 1.5 GB of memory.
The few that import nearly everything need 3.5 GB, because con-leche reads all that's under a file. So only one of those goes at a time. -/
def checkedAgain (files below changed : Array Name) (imports : NameMap (Array Name)) : IO Unit := do
  let checker := (← conLeche).toString
  let path := s!"--search-path={← searchPath}"
  let run (args : Array String) (what : String) : IO String := do
    let out ← IO.Process.output { cmd := checker, args }
    if out.exitCode = 0 then return out.stdout
    let said := s!"(it ended with {out.exitCode}).\n{out.stdout}\n{out.stderr}"
    throw <| .userError <| if out.exitCode = 1 then s!"con-leche didn't accept a proof in {what} {said}"
      else s!"con-leche couldn't get to the end of {what}, so nobody knows if the proofs in there hold {said}"
  -- con-leche finds out by itself what's under our files. If it doesn't come to the same as we do, a file could be left out.
  let graph ← run (#["--check-graph", path, "--"] ++ files.map toString) "the list of files"
  unless graph.contains s!": {below.size} modules," do throw <| .userError s!"con-leche doesn't find the same files as this check, which has {below.size}: {graph}"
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
  let (wide, others) := mine.partition (under · > 1000000000)
  let queue := others.qsort (fun a b => sizes.getD a 0 > sizes.getD b 0) ++ leans
  let (nextWide, nextOther) := (← IO.mkRef 0, ← IO.mkRef 0)
  let take (files : Array Name) (next : IO.Ref Nat) : IO (Option Name) := return files[← next.modifyGet fun i => (i, i + 1)]?
  let workers ← (Array.range 4).mapM fun i => IO.asTask (prio := .dedicated) do
    let mut done : Array Name := #[]
    repeat
      -- The first of the four takes the wide ones, one after the other, and then helps with the rest.
      let mut one ← if i = 0 then take wide nextWide else pure none
      if one.isNone then one ← take queue nextOther
      let some file := one | break
      try
        if sizes.contains file then discard <| run #["--check-graph", path, "--", toString file] s!"{file}"
        discard <| run #["--olean", "--module", path, "--", toString file] s!"{file}"
      catch e =>
        nextWide.set wide.size   -- so the others stop too
        nextOther.set queue.size
        throw e
      done := done.push file
    return done
  let mut done : NameSet := {}
  for worker in workers do done := (← IO.ofExcept worker.get).foldl .insert done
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
