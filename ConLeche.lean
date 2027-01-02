import Lean

/-! con-leche is the checker whose yes counts for every proof here. This file says which one it is, how to get it, and what it has accepted before. Two others use it:

- `Checks.lean` gives it every file of the library, and `TestChecks.lean`, at the end of `lake build`, all the others.
- `LeanLean/Programs/App.lean`, the compiler as a program, gives it what the claim about a program rests on.

It imports nothing from the project, and those two import nothing else from it. So what they do rests on no other file of ours. -/

open Lean System

namespace ConLeche

/-- Where things are. -/
structure Place where
  /-- Lean's own files. -/
  lean  : FilePath
  /-- What we built. -/
  built : FilePath
  /-- Our folder `.lake`. con-leche is in there, and the list of what it accepted. -/
  lake  : FilePath

/-- Where Lean finds a file that something imports: with its own files first, and then with what we built. The other way around, a file that we built could take the place of one of Lean's own. -/
def Place.folders (p : Place) : System.SearchPath := [p.lean, p.built]

/-- Where a file's `.olean` is, with Lean's own files first. -/
def Place.oleanOf (p : Place) (file : Name) (ending := "olean") : IO FilePath := do
  for folder in p.folders do
    let path := modToFilePath folder file ending
    if ← path.pathExists then return path
  return modToFilePath p.built file ending

/-- What con-leche needs to know where the files are. -/
def searchPath (folders : List FilePath) : String := s!"--search-path={":".intercalate (folders.map (·.toString))}"

/-! ## SHA-256 -/

/-- A program that works out the SHA-256 of files, and what's in that program itself. -/
structure Summer where
  cmd    : FilePath
  args   : Array String
  itself : ByteArray

/-- The one that this computer has. -/
def summer? : IO (Option Summer) := do
  let folders := ((← IO.getEnv "PATH").map System.SearchPath.parse).getD []
  for (name, args) in [("sha256sum", #[]), ("shasum", #["-a", "256"])] do
    for folder in folders do
      let cmd := folder / name
      if (← cmd.pathExists) && !(← cmd.isDir) then return some { cmd, args, itself := ← IO.FS.readBinFile cmd }
  return none

/-- The SHA-256 of each of these files, four at a time. There's none if this computer has no program for that.

Whoever found that program before some code from somebody else ran can hand it over here. If it isn't the same any more, there's an error. -/
def sha256 (paths : Array FilePath) (before : Option Summer := none) : IO (Option (Array String)) := do
  let some summer ← (match before with | some s => return some s | none => summer?) | return none
  unless (← IO.FS.readBinFile summer.cmd) == summer.itself do throw <| .userError s!"{summer.cmd} has changed, so nobody can go by what it says."
  let parts ← (Array.range 4).mapM fun k => IO.asTask (prio := .dedicated) do
    let mine := (Array.range paths.size).filterMap fun i => if i % 4 = k then paths[i]? else none
    if mine.isEmpty then return some #[]
    let out ← IO.Process.output { cmd := summer.cmd.toString, args := summer.args ++ mine.map (·.toString) }
    let sums := ((out.stdout.splitOn "\n").filter (· != "")).toArray.map fun line => (line.splitOn " ").headD ""
    return if out.exitCode = 0 && sums.size = mine.size then some sums else none
  let parts ← parts.mapM fun part => IO.ofExcept part.get
  return (Array.range paths.size).mapM fun i => do (← (← parts[i % 4]?))[i / 4]?

/-! ## con-leche itself -/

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
def get (p : Place) : IO FilePath := do
  let some (_, computer, bytes, sum) := releases.find? fun (target, _) => target.isPrefixOf System.Platform.target
    | throw <| .userError s!"`ConLeche.lean` doesn't know a con-leche for {System.Platform.target}, so nobody can check the proofs here."
  let own := p.lake / "con-leche"
  let right : IO Bool := return (← own.pathExists) && (← sha256 #[own]) == some #[sum]
  if ← right then return own
  let new := own.addExtension "new"
  let zip := s!"https://github.com/leanprover/lean4/releases/download/v{release}/lean-{release}-{computer}.zip"
  IO.FS.createDirAll p.lake
  let out ← IO.Process.output { cmd := "sh", args := #["-c",
    "rm -rf \"$1\" \"$2\"; { printf '\\037\\213\\010\\0\\0\\0\\0\\0\\0\\003'; curl -fsSL -r \"$3\" \"$4\"; } | gzip -dc > \"$2\"; chmod +x \"$2\"; mv \"$2\" \"$1\"", "sh", own.toString, new.toString, bytes, zip] }
  unless ← right do throw <| .userError s!"con-leche, which checks all the proofs, isn't here, and it couldn't be downloaded from {zip} the way it should be. That takes `curl`, `gzip`, and `sha256sum` or `shasum`.\n{out.stderr}"
  return own

/-- Is this a yes? Only 0 is one. 1 means that a proof is wrong. Anything else means that con-leche didn't get to the end, because there's something in the file that it can't do, or because it needed too much time or memory. That says nothing about the
proofs, so it stops everything too, but with other words. -/
def yes (what : String) (code : UInt32) (said : String) : IO Unit := do
  unless code = 0 do throw <| .userError <|
    (if code = 1 then s!"con-leche didn't accept a proof in {what}" else s!"con-leche couldn't get to the end of {what}, so nobody knows if the proofs in there hold") ++ s!" (it ended with {code}).\n{said}"

/-- How to give con-leche one file, when each file under it has its own turn. It has a proof about just this and `graph`, so nothing may be added. `Checks.lean` says more. -/
def oneFile (folders : List FilePath) (file : Name) : Array String := #["--olean", "--module", searchPath folders, "--", toString file]

/-- One look at how files are connected. con-leche says no if one is under itself, or if one is missing. -/
def graph (checker : FilePath) (folders : List FilePath) (files : Array Name) (what : String) : IO String := do
  let out ← IO.Process.output { cmd := checker.toString, args := #["--check-graph", searchPath folders, "--"] ++ files.map toString }
  yes what out.exitCode s!"{out.stdout}\n{out.stderr}"
  return out.stdout

/-! ## What it accepted before -/

/-- Where a build that passed writes down which files of the library con-leche accepted, with everything under them, and what was in them. -/
def Place.accepted (p : Place) : FilePath := p.lake / "build" / "accepted.txt"

/-- The same for the tests, and the library is on that one too. The two lists never get joined. Each one says that all of its files fit together, and with lines from two builds that wouldn't be true any more: a test could count as
accepted although that was with another version of the library under it. -/
def Place.acceptedTests (p : Place) : FilePath := p.lake / "build" / "accepted-tests.txt"

/-- Files, as they are now. -/
structure Now where
  /-- Everything that the build made from them and that con-leche could look at. -/
  paths : Array FilePath
  /-- The SHA-256 of each of those. -/
  sums  : Array String
  /-- What the list should say: a line for this Lean and the files that go by the list, and one for what the build made from each file. -/
  lines : Array String

/-- Look at them. There's nothing if this computer can't work out a SHA-256. `by_` has the files that go by the list. -/
def now (p : Place) (files : Array Name) (before : Option Summer := none) (by_ := #["Checks.lean", "ConLeche.lean"]) : IO (Option Now) := do
  let mut paths ← by_.filterMapM fun (file : String) => do
    let path := p.lake / ".." / file
    return if ← path.pathExists then some path else none
  let mut parts := #[(s!"Lean {versionString} {githash}", 0, paths.size)]   -- what each line begins with, and where its files are
  for file in files do
    let mine ← (← #["olean", "olean.server", "olean.private"].mapM (p.oleanOf file ·)).filterM (·.pathExists)
    parts := parts.push (s!"{file}", paths.size, paths.size + mine.size)
    paths := paths ++ mine
  let some sums ← sha256 paths before | return none
  return some { paths, sums, lines := parts.map fun (first, i, j) => " ".intercalate (first :: (sums.extract i j).toList) }

/-- What a list says, if it's by the same Lean and the same files. -/
def beforeIn (list : FilePath) (lines : Array String) : IO (Option (Std.HashSet String)) := do
  unless ← list.pathExists do return none
  let list := Std.HashSet.ofList ((← IO.FS.readFile list).splitOn "\n")
  return if (lines.take 1).all list.contains then some list else none

/-- The same for the library. -/
def before (p : Place) (lines : Array String) : IO (Option (Std.HashSet String)) := beforeIn p.accepted lines

end ConLeche
