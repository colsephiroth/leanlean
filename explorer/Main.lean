import Explorer.Make

open Lean Explorer

def help : String := "Make the proof explorer of a project that has been built.

    lake exe explorer [--project FOLDER] [--out FOLDER] [--only NAME]... [--check] [--keep]

  --project  the folder with the lakefile and explorer.json. Without it, it's this one
  --out      write the pages into this folder. index.html opens without a server
  --only     only this function or claim, with what people wrote about it
  --check    say everything that has no words yet, and not only what's wrong
  --keep     bring explained.txt up to date
  --loud     say each name before reading it, to find what takes long"

def asked : List String → Asked → Except String Asked
  | [], a => .ok a
  | "--project" :: d :: l, a => asked l { a with project := d }
  | "--out" :: d :: l, a => asked l { a with out := some d }
  | "--only" :: n :: l, a => asked l { a with only := a.only.push n.toName }
  | "--check" :: l, a => asked l { a with check := true }
  | "--keep" :: l, a => asked l { a with keep := true }
  | "--loud" :: l, a => asked l { a with loud := true }
  | s :: _, _ => .error s!"I don't know what \"{s}\" means here.\n\n{help}"

unsafe def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then
    IO.println help
    return 0
  -- `lake` puts this program into `.lake/build/bin` of its package. When Lean runs the file as it is, the folder of the package is the one with the file.
  let bin ← IO.appDir
  let home := if bin.fileName == some "bin" && (bin.parent.bind (·.fileName)) == some "build" then bin / ".." / ".." / ".." else "explorer"
  let a ← match asked args { home } with
    | .ok a => pure a
    | .error e => IO.eprintln e; return 2
  let config : Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile (a.project / "explorer.json"))).bind fromJson?)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modules ← filesIn a.project config.modules
  let env ← importModules (modules.map fun n => { module := n, importAll := true }) {} (trustLevel := 0) (loadExts := true)
  let ctx : Elab.Command.Context := { fileName := "explorer", fileMap := default, snap? := none, cancelTk? := none }
  let options := ({} : Options).set `maxRecDepth 4000 |>.set `maxHeartbeats 0 |>.set `pp.maxSteps 20000
  match ← ((Explorer.run a config).run ctx |>.run { Elab.Command.mkState env {} options with infoState.enabled := false }).toBaseIO with
  | .ok (code, _) => return code
  | .error e => IO.eprintln (← e.toMessageData.toString); return 2
