import LeanLean.Programs.App

/-! The compiler as a program of its own: a Lean file goes in, and a program comes out, with what's proved about it. `LeanLean/Programs/App.lean` does the work and says how. This only reads the command. -/

/-! LeanLean has two functions that read and write memory, and only its own compiler can make code for them. For Lean's compiler they come from somewhere else, so a program that has LeanLean in it doesn't link without them. This one
never calls them. -/

set_option linter.panic false in
@[export leanlean_read] def noRead (_ : Nat) : Nat := panic! "only code that LeanLean compiled can read memory"
set_option linter.panic false in
@[export leanlean_write] def noWrite (_ : Nat) : Nat := panic! "only code that LeanLean compiled can write memory"

def help : String := "Make a program out of a Lean file, with a proof of what it does.

    lake exe leanlean FILE.lean [--out PROGRAM] [--program NAME]

The file needs a line like `compile_program main`. The program runs on Linux on an Intel or AMD chip, with nothing in it from Lean's runtime or from C.

  --out      where the program goes. Without it, it's the name of the file in small letters, without .lean
  --program  which one, if the file has more than one: Life.main, for example

Lean reads the file, and a Lean file can run code while that happens. So only use files that you would run."

structure Asked where
  file    : Option String := none
  out     : Option String := none
  program : Option Lean.Name := none

def asked : List String → Asked → Except String Asked
  | [], a => .ok a
  | "--out" :: o :: l, a => asked l { a with out := o }
  | "--program" :: n :: l, a => asked l { a with program := n.toName }
  | s :: l, a => if s.startsWith "-" || a.file.isSome then .error s!"I don't know what \"{s}\" means here." else asked l { a with file := s }

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" then
    IO.println help
    return 0
  match asked args {} with
  | .error e => IO.eprintln s!"{e}\n\n{help}"; return 2
  | .ok { file := none, .. } => IO.eprintln s!"Which file?\n\n{help}"; return 2
  | .ok { file := some file, out, program } =>
    let some stem := (file : System.FilePath).fileStem | IO.eprintln s!"{file} isn't a Lean file."; return 2
    unless file.endsWith ".lean" do IO.eprintln s!"{file} isn't a Lean file."; return 2
    let out := out.getD stem.toLower
    try
      -- Lean's own files first, then LeanLean's, and only then whatever else there is. The other way around, somebody's own file could take the place of one of those.
      let others := ((← IO.getEnv "LEAN_PATH").map System.SearchPath.parse).getD []
      Lean.searchPathRef.set ([(← Lean.findSysroot) / "lib" / "lean", (← IO.appDir) / ".." / "lib" / "lean"] ++ others)
      let proved ← LeanLean.App.make LeanLean.App.withLake file out program
      IO.println s!"{out}: {proved.bytes.length} bytes, from '{proved.program}', for Linux on an Intel or AMD chip (x86-64).\n{proved.says}"
      return 0
    catch e =>
      IO.eprintln s!"{e}\nNothing was written."
      return 1
