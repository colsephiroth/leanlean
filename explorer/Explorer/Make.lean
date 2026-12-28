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

/-- Read everything that somebody asked for. -/
unsafe def readAll (asked : Asked) (config : Config) : CommandElabM (Array Entry × Graph × Files) := do
  let env ← getEnv
  let roots := config.modules
  let isOurs : NameSet := env.header.moduleNames.foldl (fun s m => if rootOf roots m then s.insert m else s) {}
  let ours (n : Name) : Bool := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)).any isOurs.contains
  let all := writtenIn env roots
  let files ← IO.mkRef {}
  -- With `only`, take what people wrote about those as well.
  let mut wanted := all
  unless asked.only.isEmpty do
    let near := all.filter fun n => (asked.only.contains n) || (env.find? n matches some (.thmInfo _)) && (let (a, _) := mentions env ours n false; a.any fun m => asked.only.contains (madeFor env m))
    wanted := near
  let picked : NameSet := wanted.foldl (·.insert ·) {}
  -- The code of a function can be in another file than the function.
  let modules := env.header.moduleNames.filter isOurs.contains
  let programs ← LeanLean.Listing.programsOf env modules asked.project (← getOptions) picked.contains
  let mut out := #[]
  for n in wanted do
    try
      let i ← liftTermElabM <| itemOf files asked.project ours programs n
      let opened := (around (← linesOf files asked.project i.module) i.line).splitOn "\n" |>.filter (·.startsWith "open ") |>.flatMap fun l => ((l.splitOn " ").drop 1).map String.toName
      let mut spaces : List Name := opened
      let mut p := (unmangle n).getPrefix
      while !p.isAnonymous do
        spaces := spaces ++ [p]
        p := p.getPrefix
      let near := spaces ++ spaces.flatMap fun a => spaces.map (a ++ ·)
      let problems ← liftTermElabM <| problemsOf near i
      let (tried, bad) ← tryAll files asked.project i
      out := out.push { item := i, problems := problems ++ bad, tried }
    catch e => IO.eprintln s!"I can't read {n}: {← e.toMessageData.toString}"
  return (out, graphOf env wanted ours, files)

/-- Write the pages. -/
def write (asked : Asked) (config : Config) (folder : System.FilePath) (entries : Array Entry) (g : Graph) (files : Files) : CommandElabM Unit := do
  let env ← getEnv
  IO.FS.createDirAll (folder / "items")
  for (name, text) in assets do IO.FS.writeFile (folder / name) text
  let fonts : System.FilePath := asked.project / "site" / "fonts"
  if ← fonts.isDir then
    IO.FS.createDirAll (folder / "fonts")
    for f in ← fonts.readDir do IO.FS.writeBinFile (folder / "fonts" / f.fileName) (← IO.FS.readBinFile f.path)
  -- For each thing, the claims that people wrote about it.
  let mut about : NameMap (Array Name) := {}
  for e in entries do
    if e.item.kind == "theorem" then
      for m in (((g.says.find? e.item.name).getD #[]).map (madeFor env)).toList.eraseDups do
        about := about.insert m (((about.find? m).getD #[]).push e.item.name)
  let mut number : NameMap Nat := {}
  for e in entries, k in [0:entries.size] do number := number.insert e.item.name k
  let link (l : Array Name) : Json := toJson (((l.map (madeFor env)).toList.eraseDups.filterMap number.find?).toArray)
  let list := entries.map fun e =>
    let i := e.item
    obj [("name", str i.name), ("key", if key i.name == str i.name then "" else key i.name), ("kind", i.kind), ("module", i.module.toString), ("line", i.line), ("docs", i.docs), ("private", i.isPrivate),
      ("wrong", toJson (e.problems.filter (·.weight == .wrong)).size), ("missing", toJson (e.problems.filter (·.weight == .missing)).size),
      ("steps", toJson (if i.kind == "function" then i.ways.size else i.steps.size)), ("chips", toJson (i.machine.map (·.chip))),
      ("says", link ((g.says.find? i.name).getD #[])), ("uses", link ((g.uses.find? i.name).getD #[]))]
  let commit ← git asked.project #["rev-parse", "HEAD"]
  let head := obj [("name", config.name), ("goal", config.goal), ("repo", config.repo), ("commit", commit), ("date", ← git asked.project #["log", "-1", "--format=%cI"]), ("changed", (← git asked.project #["status", "--porcelain"]) != ""),
    ("lean", Lean.versionString), ("trusted", toJson config.trusted), ("first", toJson (config.first.map str))]
  IO.FS.writeFile (folder / "list.js") s!"explorer.start({head.compress},[\n{",\n".intercalate (list.map (·.compress)).toList}\n]);\n"
  for e in entries do
    let j := itemJson env g config (← linesOf files asked.project e.item.module) e ((about.find? e.item.name).getD #[])
    IO.FS.writeFile (folder / "items" / s!"{key e.item.name}.js") s!"explorer.put({(toJson (str e.item.name)).compress},{j.compress});\n"

/-- One line for each problem, with the place in the file, the way that a compiler says it. -/
def lineOf (e : Entry) (p : Problem) : String :=
  s!"{modToFilePath "" e.item.module "lean"}:{e.item.line}: {str e.item.name}: {if p.part == "" then "" else p.part ++ ": "}{Words.one p.text}"

unsafe def run (asked : Asked) (config : Config) : CommandElabM UInt32 := do
  let (entries, g, files) ← readAll asked config
  if let some folder := asked.out then
    write asked config folder entries g files
  let wrong := entries.flatMap fun e => (e.problems.filter (·.weight == .wrong)).map (lineOf e)
  let missing := entries.flatMap fun e => (e.problems.filter (·.weight == .missing)).map (lineOf e)
  let kept ← if asked.only.isEmpty then keepUp asked.project entries asked.keep else pure #[]
  for l in wrong ++ kept do IO.println l
  if asked.check then for l in missing do IO.println l
  let whole := (entries.filter fun e => e.problems.isEmpty).size
  IO.println s!"{entries.size} things that somebody wrote, {whole} of them with all their words. {wrong.size + kept.size} don't fit, and {missing.size} words are missing."
  return if wrong.isEmpty && kept.isEmpty then 0 else 1

end Explorer
