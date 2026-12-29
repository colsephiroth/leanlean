import Explorer.Page
import Explorer.Kept

/-! # Make the explorer

Read a project that has been built, look for problems, and write the pages. `Main.lean` is the command for it. -/

namespace Explorer
open Lean Elab Command
open LeanLean.Listing (unmangle written)

set_option linter.panic false

/-- What somebody asked for on the command line. -/
structure Asked where
  /-- The folder with the lakefile and the `explorer.json`. -/
  project : System.FilePath := "."
  /-- Where the pages go. Nothing gets written if there's no such place. -/
  out     : Option System.FilePath := none
  /-- Only these, and what people wrote about them. -/
  only    : Array Name := #[]
  /-- Only look for problems, and say them all. -/
  check   : Bool := false
  /-- Put what holds now in place of what was kept. -/
  keep    : Bool := false
  /-- A folder with new words: `Tests.gcd.txt` has the comment for `Tests.gcd`, as it'd stand between `/--` and `-/`. To try them before they go into the code, because then everything that uses it has to build again. -/
  words   : Option System.FilePath := none
  /-- Say each name before reading it, with the time in milliseconds, to find what takes long. -/
  loud    : Bool := false
  /-- The folder of the explorer itself. -/
  home    : System.FilePath := "."


/-- Every file of the project that's built, by the name that Lean has for it. -/
partial def filesIn (project : System.FilePath) (roots : Array Name) : IO (Array Name) := do
  let mut out := #[]
  for r in roots do
    let path := r.components.foldl (init := project) fun p c => p / c.toString
    if ← (path.addExtension "lean").pathExists then out := out.push r
    if ← path.isDir then out := out ++ (← go path r)
  return out
where
  go (folder : System.FilePath) (name : Name) : IO (Array Name) := do
    let mut out := #[]
    for f in (← folder.readDir).qsort (·.fileName < ·.fileName) do
      if ← f.path.isDir then out := out ++ (← go f.path (name.str f.fileName))
      else if f.path.extension == some "lean" then out := out.push (name.str (f.path.fileStem.getD ""))
    return out

def git (project : System.FilePath) (args : Array String) : IO String := do
  try
    let r ← IO.Process.output { cmd := "git", args := #["-C", project.toString] ++ args }
    return if r.exitCode == 0 then r.stdout.trimAscii.copy else ""
  catch _ => return ""

def assets : List (String × String) := [
  ("index.html", include_str "../page/index.html"), ("explorer.js", include_str "../page/explorer.js"), ("colors.js", include_str "../page/colors.js"), ("explorer.css", include_str "../page/explorer.css")]

/-- Write what every page needs. -/
def writeFrame (asked : Asked) (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (folder / "items")
  for (name, text) in assets do IO.FS.writeFile (folder / name) text
  -- The fonts stand in this package, next to the page.
  let fonts : System.FilePath := asked.home / "page" / "fonts"
  if ← fonts.isDir then
    IO.FS.createDirAll (folder / "fonts")
    for f in ← fonts.readDir do IO.FS.writeBinFile (folder / "fonts" / f.fileName) (← IO.FS.readBinFile f.path)

/-- Read everything that somebody asked for, and write a page for each. -/
unsafe def readAll (asked : Asked) (config : Config) : CommandElabM (Array Read × Graph × NameMap String) := do
  let env ← getEnv
  let roots := config.modules
  let isOurs : NameSet := env.header.moduleNames.foldl (fun s m => if rootOf roots m then s.insert m else s) {}
  let ours (n : Name) : Bool := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)).any isOurs.contains
  let all := writtenIn env roots
  let files ← IO.mkRef {}
  -- With `only`, take what people wrote about those as well.
  let mut wanted := all
  unless asked.only.isEmpty do
    let near := all.filter fun n => (asked.only.contains (unmangle n)) || (env.find? n matches some (.thmInfo _)) && (let (a, _) := mentions env ours n false; a.any fun m => asked.only.contains (madeFor env m))
    wanted := near
  let picked : NameSet := wanted.foldl (·.insert ·) {}
  -- The code of a function can be in another file than the function.
  let modules := env.header.moduleNames.filter isOurs.contains
  let say (s : String) : IO Unit := do if asked.loud then IO.eprintln s!"{← IO.monoMsNow} {s}"
  say "the machine code"
  let programs ← LeanLean.Listing.programsOf env modules asked.project (← getOptions) picked.contains
  say "what mentions what"
  let g := graphOf env wanted ours
  -- For each thing, the claims that people wrote about it.
  let mut about : NameMap (Array Name) := {}
  for n in wanted do
    if env.find? n matches some (.thmInfo _) then
      for m in (((g.says.find? n).getD #[]).map (madeFor env)).toList.eraseDups do about := about.insert m (((about.find? m).getD #[]).push n)
  let keys := keysOf wanted
  if let some folder := asked.out then writeFrame asked folder
  let one (n : Name) : CommandElabM Read := do
    say n.toString
    let new? ← match asked.words with
      | some folder =>
        let file := folder / s!"{(unmangle n).toString (escape := false)}.txt"
        if ← file.pathExists then some <$> IO.FS.readFile file else pure none
      | none => pure none
    let i ← liftTermElabM <| itemOf files asked.project ours programs n new?
    let lines ← linesOf files asked.project i.module
    let opened := (around lines i.line).splitOn "\n" |>.filter (·.startsWith "open ") |>.flatMap fun l => ((l.splitOn " ").drop 1).map String.toName
    let mut spaces : List Name := opened
    let mut p := (unmangle n).getPrefix
    while !p.isAnonymous do
      spaces := spaces ++ [p]
      p := p.getPrefix
    let near := spaces ++ spaces.flatMap fun a => spaces.map (a ++ ·)
    let problems ← liftTermElabM <| problemsOf near i
    let (tried, bad) ← tryAll files asked.project i
    -- A private one is a helper that only its own file can use. Its words have to fit, and it can do without any.
    let e : Entry := { item := i, problems := (problems ++ bad).filter fun p => !i.isPrivate || p.weight == .wrong, tried }
    if let some folder := asked.out then
      IO.FS.writeFile (folder / "items" / s!"{(keys.find? n).getD (str n)}.js") s!"explorer.put({(toJson (str n)).compress},{(itemJson env g config lines e ((about.find? n).getD #[])).compress});\n"
    return .of e
  -- A page needs none of the others, so a few get made at the same time.
  let ctx ← read
  let start ← get
  let tasks ← (Array.range (wanted.size / 50 + 1)).mapM fun k => IO.asTask do
    (wanted.extract (50 * k) (50 * k + 50)).mapM fun n => do
      match ← ((one n).run ctx |>.run' start).toBaseIO with
      | .ok r => return r
      | .error e => throw <| .userError s!"I can't read {n}: {← e.toMessageData.toString}"
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept t.get)
  return (out, g, keys)

/-- Write the list of everything. -/
def writeList (asked : Asked) (config : Config) (folder : System.FilePath) (entries : Array Read) (g : Graph) (keys : NameMap String) : CommandElabM Unit := do
  let env ← getEnv
  let mut number : NameMap Nat := {}
  for e in entries, k in [0:entries.size] do number := number.insert e.name k
  let link (l : Option (Array Name)) : Json := toJson ((((l.getD #[]).map (madeFor env)).toList.eraseDups.filterMap number.find?).toArray)
  let list := entries.map fun e =>
    obj [("name", str e.name), ("key", match keys.find? e.name with | some k => if k == str e.name then "" else k | none => ""), ("kind", e.kind), ("module", e.module.toString), ("line", e.line), ("docs", e.docs), ("private", e.isPrivate),
      ("wrong", e.wrong.size), ("missing", e.missing.size), ("steps", e.steps), ("chips", toJson e.chips), ("says", link (g.says.find? e.name)), ("uses", link (g.uses.find? e.name))]
  let commit ← git asked.project #["rev-parse", "HEAD"]
  let head := obj [("name", config.name), ("goal", config.goal), ("repo", config.repo), ("commit", commit), ("date", ← git asked.project #["log", "-1", "--format=%cI"]), ("changed", (← git asked.project #["status", "--porcelain"]) != ""),
    ("lean", Lean.versionString), ("trusted", toJson config.trusted), ("first", toJson (config.first.map str))]
  IO.FS.writeFile (folder / "list.js") s!"explorer.start({head.compress},[\n{",\n".intercalate (list.map (·.compress)).toList}\n]);\n"

unsafe def run (asked : Asked) (config : Config) : CommandElabM UInt32 := do
  let (entries, g, keys) ← readAll asked config
  if let some folder := asked.out then writeList asked config folder entries g keys
  let wrong := entries.flatMap (·.wrong)
  let missing := entries.flatMap (·.missing)
  let kept ← if asked.only.isEmpty then keepUp asked.project entries asked.keep else pure #[]
  for l in wrong ++ kept do IO.println l
  if asked.check then for l in missing do IO.println l
  let whole := (entries.filter fun e => !e.isPrivate && e.wrong.isEmpty && e.missing.isEmpty).size
  IO.println s!"{entries.size} things that somebody wrote, {whole} of them with all their words. {wrong.size + kept.size} don't fit, and {missing.size} words are missing."
  return if wrong.isEmpty && kept.isEmpty then 0 else 1

end Explorer
