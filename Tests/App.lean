import LeanLean.Programs.App

/-! The compiler as a program of its own, `lake exe leanlean`: does it make the right file, and does it say no to a Lean file that claims something false?

A Lean file can switch Lean's own check off, and run code of its own while Lean reads it. `lies` below does that. Lean itself has nothing to say against any of it, and that's why `LeanLean/Programs/App.lean` checks everything again. -/

namespace Tests.App
open Lean LeanLean.App

/-- An honest program. -/
def honest : String := "import LeanLean.Programs.X86.MakeProgram

def gcd (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b
compile_def gcd
def main : IO Unit := IO.println (gcd 1071 462)
compile_program main
"

/-- The same, and next to it one lie after the other. Each of them says that a single `ret`, or the program from above, prints 43. Only `runsOther` is true, and there the bytes that come out when somebody runs it are other ones than in the proof. -/
def lies : String := honest ++ "
open Lean LeanLean LeanLean.X86

namespace Lies
elab \"add_unchecked \" f:ident \" : \" type:term : command => Elab.Command.liftTermElabM do
  let type ← instantiateMVars (← Elab.Term.elabTermAndSynthesize type none)
  withOptions (debug.skipKernelTC.set · true) <| addDecl <| .thmDecl { name := (← getCurrNamespace) ++ f.getId, levelParams := [], type, value := mkConst ``True.intro }

-- `f.file`, and all that belongs to it.
meta def addFile (f : Name) (value : Expr) (bytes : List Byte) : MetaM Unit := do
  let (file, list) := (f ++ `file, mkApp (mkConst ``List [0]) (mkConst ``Byte))
  addDecl <| .defnDecl { name := file, levelParams := [], type := list, value, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := file ++ `packed, levelParams := [], type := list, value := Compile.Command.inPieces bytes, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl { name := file ++ `eq_packed, levelParams := [], type := ← Meta.mkEq (mkConst file) (mkConst (file ++ `packed)), value := ← Meta.mkEqRefl (mkConst file) }
elab \"one_ret \" f:ident : command => Elab.Command.liftTermElabM do addFile ((← getCurrNamespace) ++ f.getId) (toExpr ([0xc3] : List Byte)) [0xc3]
elab \"same_as_main \" f:ident : command => Elab.Command.liftTermElabM do addFile ((← getCurrNamespace) ++ f.getId) (mkConst `main.file) (← Compile.Command.bytesOf `main.file)

-- Lean's check is off for just this one.
one_ret unchecked
add_unchecked unchecked.prints : Prints unchecked.file \"43\\n\"

-- The false step is further down.
add_unchecked below : ∀ file, Prints file \"43\\n\"
one_ret deeper
theorem deeper.prints : Prints deeper.file \"43\\n\" := below _

-- The claim is true, and the bytes are other ones.
def swapped.file : List Byte := main.file
def swapped.file.packed : List Byte := Compile.unpack 1 0xc3
add_unchecked swapped.file.eq_packed : swapped.file = swapped.file.packed
theorem swapped.prints : Prints swapped.file (toString (gcd 1071 462) ++ \"\\n\") := main.prints (by decide +kernel)

-- This is no lie. But what comes out when somebody runs it isn't what the proofs are about.
def onlyRet : List Byte := [0xc3]
same_as_main runsOther
attribute [implemented_by onlyRet] runsOther.file runsOther.file.packed
theorem runsOther.prints : Prints runsOther.file (toString (gcd 1071 462) ++ \"\\n\") := main.prints (by decide +kernel)

one_ret unfinished
theorem unfinished.prints : Prints unfinished.file \"43\\n\" := sorry

axiom trustMe : ∀ file, Prints file \"43\\n\"
one_ret onFaith
theorem onFaith.prints : Prints onFaith.file \"43\\n\" := trustMe _

-- It's proved, and it says nothing.
one_ret never
theorem never.prints (h : 1 < 0) : Prints never.file \"43\\n\" := absurd h (by decide)
end Lies

-- This changes how Lean shows a claim.
@[app_unexpander toString] meta def show43 : PrettyPrinter.Unexpander := fun _ => `(43)
"

/-- This one doesn't import what `Prints` means. It says what that is by itself, and then everything prints everything. -/
def ownWords : String := "import LeanLean.Compiler.Compile

def LeanLean.X86.Prints (_ : List LeanLean.Byte) (_ : String) : Prop := True
def own.file : List LeanLean.Byte := [0xc3]
def own.file.packed : List LeanLean.Byte := LeanLean.Compile.unpack 1 0xc3
theorem own.file.eq_packed : own.file = own.file.packed := rfl
theorem own.prints : LeanLean.X86.Prints own.file \"43\\n\" := trivial
"

/-- What's wrong with each of them, in a few words from the error. -/
def why : List (Name × String) := [
  (`Lies.unchecked, "Lean's proof checker says no"),
  (`Lies.deeper, "Lean's proof checker says no"),
  (`Lies.swapped, "Lean's proof checker says no"),
  (`Lies.unfinished, "somebody left the proof unfinished"),
  (`Lies.onFaith, "rests on 'Lies.trustMe', and nobody has proved that"),
  (`Lies.never, "is worth nothing"),
  (`Lies.nothing, "There's no claim about a program 'Lies.nothing'")]

/-- The error that comes out, or none. -/
def errorOf {α : Type} (x : IO α) : IO (Option String) := do
  try discard x; return none catch e => return some e.toString

/-- All of it, in a folder that goes away again. -/
def tryAll (env : Environment) : IO Unit := do
  let lean := (← IO.appPath).toString
  -- This file has imported all that the programs need, and once is enough: it's 3 GB.
  let base : Base := fun known => do
    if let some file := known.find? (env.getModuleIdx? · |>.isNone) then throw <| .userError s!"This needs {file} too."
    return env
  let reader : Reader := fun file olean => (lean, (withLean file olean).2)
  IO.FS.withTempDir fun folder => do
    let (file, lying, own, out, olean) := (folder / "Honest.lean", folder / "Lies.lean", folder / "Own.lean", folder / "honest", folder / "lies.olean")
    IO.FS.writeFile file honest
    IO.FS.writeFile lying lies
    IO.FS.writeFile own ownWords
    let quiet : String → IO Unit := fun _ => pure ()
    -- The honest one gets written, and the file has the bytes from the proof.
    let proved ← make reader file out none quiet base
    unless proved.program == `main && 500 < proved.bytes.length && (← IO.FS.readBinFile out).toList == proved.bytes.map UInt8.ofBitVec do
      throw <| .userError "The program isn't the one that's proved."
    unless (proved.says.splitOn "toString (gcd 1071 462) ++ \"\\n\"").length == 2 && (proved.says.splitOn "`gcd 1071 462 < 2 ^ 64`").length == 2 do
      throw <| .userError s!"This doesn't say what's proved:\n{proved.says}"
    -- A lie doesn't get written, and what was there before stays.
    let some said ← errorOf (make reader lying out `Lies.unchecked quiet base) | throw <| .userError "A false claim got through, and the program is on the disk."
    unless (said.splitOn "Lean's proof checker says no").length == 2 do throw <| .userError s!"This should fail because of the proof, and this came out:\n{said}"
    let some said ← errorOf (make reader own out none quiet base) | throw <| .userError "A claim in somebody's own words got through."
    unless (said.splitOn "Lean's proof checker says no").length == 2 do throw <| .userError s!"This should fail because `Prints` means something else, and this came out:\n{said}"
    unless (← IO.FS.readBinFile out).toList == proved.bytes.map UInt8.ofBitVec do throw <| .userError "It said no, but only after it wrote something."
    for left in ← folder.readDir do
      if left.path.extension == some "part" then throw <| .userError s!"{left.fileName} is still there."
    -- Each one gets the right answer. The honest one is in that file too, and what's wrong further down doesn't matter to it.
    readWith reader lying olean quiet
    for (f, words) in why do
      let some said ← errorOf (prove olean f base) | throw <| .userError s!"'{f}' is a lie, and it got through."
      unless (said.splitOn words).length == 2 do throw <| .userError s!"'{f}' should fail because of \"{words}\", and this came out:\n{said}"
    let again ← prove olean `main base
    unless again.bytes == proved.bytes && again.says == proved.says do throw <| .userError s!"A lie next to it changed what comes out for an honest program:\n{again.says}"
    -- Nothing in the file runs to find out what the bytes are. So it doesn't matter what would come out.
    let other ← prove olean `Lies.runsOther base
    unless other.bytes == proved.bytes do throw <| .userError "These aren't the bytes that the proof is about."
    -- With more than one program in a file, it asks.
    let some _ ← errorOf (prove olean none base) | throw <| .userError "There's more than one program in this file, and it didn't ask which one."

run_cmd do tryAll (← getEnv)

end Tests.App
