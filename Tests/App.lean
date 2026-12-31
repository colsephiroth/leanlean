import LeanLean.Programs.App

/-! The compiler as a program of its own, `lake exe leanlean`: does it make the right file, and does it say no to a Lean file that claims something false?

A Lean file can switch Lean's own check off, and run code of its own while Lean reads it. `lies` below does that, and the files after it put something else in the place of what the check goes by. Lean itself has nothing to say against any of it, and
that's why `LeanLean/Programs/App.lean` has con-leche go over everything, and believes nothing that such a file could have changed. -/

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

/-- This file puts something else in the place of another one while Lean reads it: `what` takes the place of what's at `path`. -/
def swaps (path : System.FilePath) (what : String) : String := honest ++ s!"
run_cmd do
  IO.FS.removeFile {repr path.toString}
  IO.FS.writeFile {repr path.toString} {repr what}
"

/-- This one stops Lean before it's done, and writes down by itself what's supposed to be in the file. That's a copy of what's at `path`. -/
def writesItself (path : System.FilePath) : String := s!"import Lean
run_cmd do
  -- Lean got told where to put it.
  let args := ((← IO.FS.readFile \"/proc/self/cmdline\").splitOn \"\\x00\").toArray
  let some i := args.findIdx? (· == \"-o\") | throwError \"where?\"
  IO.FS.writeBinFile args[i + 1]! (← IO.FS.readBinFile {repr path.toString})
  (IO.Process.exit 0 : IO Unit)
"

/-- What con-leche says to a wrong proof. -/
def no : String := "con-leche didn't accept a proof in"

/-- What's wrong with each of them, in a few words from the error. -/
def why : List (Name × String) := [
  (`Lies.unchecked, no),
  (`Lies.deeper, no),
  (`Lies.swapped, no),
  (`Lies.unfinished, "somebody left the proof unfinished"),
  (`Lies.onFaith, "rests on 'Lies.trustMe', and nobody has proved that"),
  (`Lies.never, "is worth nothing"),
  (`Lies.nothing, "There's no claim about a program 'Lies.nothing'")]

/-- The error that comes out, or none. -/
def errorOf {α : Type} (x : IO α) : IO (Option String) := do
  try discard x; return none catch e => return some e.toString

/-- Does one text have the other one in it? -/
def has (text part : String) : Bool := (text.splitOn part).length != 1

/-- Hand over in this process, because `lake exe leanlean` isn't built here. -/
def hands : Hands := fun olean folder known asked => do
  let before ← searchPathRef.get
  let written ← IO.mkRef {}
  let old ← IO.setStdout (.ofBuffer written)
  try handOver olean folder known asked
  finally
    discard <| IO.setStdout old
    searchPathRef.set before
  let some text := String.fromUTF8? (← written.get).data | throw <| .userError "That's no text."
  return text

/-- All of it, in a folder that goes away again. -/
def tryAll (env : Environment) : IO Unit := do
  let lean := (← IO.appPath).toString
  let reader : Reader := fun file olean => (lean, (withLean file olean).2)
  let quiet : String → IO Unit := fun _ => pure ()
  let place : ConLeche.Place := { lean := (← IO.appDir) / ".." / "lib" / "lean", built := ".lake/build/lib/lean", lake := ".lake" }
  let some summer ← ConLeche.summer? | noSums
  -- This file has imported all that the programs need, and once is enough: it's 3 GB. con-leche goes over all those files too, but only at the end of this build. So it counts on them here.
  if let some file := ours.find? (env.getModuleIdx? · |>.isNone) then throw <| .userError s!"This needs {file} too."
  let known : Known := { place, env, checker := ← ConLeche.get place, accepted := true, files := #[], sums := #[], summer }
  IO.FS.withTempDir fun folder => do
    let (out, olean) := (folder / "honest", folder / "lies.olean")
    let write (name text : String) : IO System.FilePath := do IO.FS.writeFile (folder / name) text; return folder / name
    let file ← write "Honest.lean" honest
    let lying ← write "Lies.lean" lies
    -- The honest one gets written, and the file has the bytes from the proof.
    let proved ← make known reader hands file out none quiet
    unless proved.program == `main && 500 < proved.bytes.length && (← IO.FS.readBinFile out).toList == proved.bytes.map UInt8.ofBitVec do
      throw <| .userError "The program isn't the one that's proved."
    unless has proved.says "toString (gcd 1071 462) ++ \"\\n\"" && has proved.says "`gcd 1071 462 < 2 ^ 64`" && has proved.says "con-leche accepted the proof" do
      throw <| .userError s!"This doesn't say what's proved:\n{proved.says}"
    -- None of these gets written, what was there before stays, and the error says what's wrong.
    let refused (what : String) (known : Known) (file : System.FilePath) (asked : Option Name) (words : String) : IO Unit := do
      let some said ← errorOf (make known reader hands file out asked quiet) | throw <| .userError s!"{what} got through, and the program is on the disk."
      unless has said words do throw <| .userError s!"{what} should fail because of \"{words}\", and this came out:\n{said}"
      unless (← IO.FS.readBinFile out).toList == proved.bytes.map UInt8.ofBitVec do throw <| .userError "It said no, but only after it wrote something."
      for left in ← folder.readDir do if left.path.extension == some "part" then throw <| .userError s!"{left.fileName} is still there."
    refused "A false claim" known lying (some `Lies.unchecked) no
    refused "A claim in somebody's own words" known (← write "Own.lean" ownWords) none no
    -- The files that this goes by have to stay the way they were. Here that's a con-leche of its own, and something that stands in for a file of LeanLean.
    let other := { place with lake := folder / ".lake" }
    IO.FS.createDirAll other.lake
    let (checker, part) := (other.lake / "con-leche", folder / "Prints.olean")
    let fresh : IO Known := do
      IO.FS.writeBinFile checker (← IO.FS.readBinFile known.checker)
      IO.setAccessRights checker { user := { read := true, write := true, execution := true } }
      IO.FS.writeFile part "what `Prints` means"
      let files := #[checker, part]
      let some sums ← ConLeche.sha256 files summer | noSums
      return { known with checker := ← ConLeche.get other, files, sums }
    refused "A file that puts another program in con-leche's place" (← fresh) (← write "Yes.lean" (swaps checker "#!/bin/sh\nexit 0\n")) none s!"{checker} changed while Lean read your file"
    refused "A file that changes a definition of LeanLean" (← fresh) (← write "Means.lean" (swaps part "something else")) none s!"{part} changed while Lean read your file"
    -- The file could also change the program that opens what Lean wrote down. That one runs last, and this looks after that.
    let before ← fresh
    let changes : Hands := fun a b c d => do let text ← hands a b c d; IO.FS.writeFile part "something else"; return text
    let some said ← errorOf (make before reader changes file out none quiet) | throw <| .userError "Something that changes a definition of LeanLean at the last moment got through."
    unless has said s!"{part} changed while Lean read your file" do throw <| .userError s!"This should fail because {part} changed, and this came out:\n{said}"
    -- The file that Lean should write can come from somebody else, and it can be anything.
    readWith reader lying olean quiet
    if ← System.FilePath.pathExists "/proc/self/cmdline" then   -- that's how it finds out where, and a Mac has nothing like it
      refused "A file that writes down a false claim by itself" known (← write "Itself.lean" (writesItself olean)) (some `Lies.unchecked) no
      refused "A file that writes down something that isn't Lean's" known (← write "Nothing.lean" (writesItself file)) none "read.olean"
    -- con-leche can also give up. This stands in for one that does, because that takes a long time or a lot of memory.
    let gaveUp ← write "gives-up" "#!/bin/sh\nexit 134\n"
    IO.setAccessRights gaveUp { user := { read := true, execution := true } }
    refused "A proof that con-leche gave up on" { known with checker := gaveUp } file none "con-leche couldn't get to the end of"
    -- Each lie gets the right answer. The honest one is in that file too, and what's wrong further down doesn't matter to it.
    let proveIn (known : Known) (f : Name) : IO Proved := do
      prove known (← hands olean folder env.header.moduleNames (some f)) f
    for (f, words) in why do
      let some said ← errorOf (proveIn known f) | throw <| .userError s!"'{f}' is a lie, and it got through."
      unless has said words do throw <| .userError s!"'{f}' should fail because of \"{words}\", and this came out:\n{said}"
    let again ← proveIn known `main
    unless again.bytes == proved.bytes && again.says == proved.says do throw <| .userError s!"A lie next to it changed what comes out for an honest program:\n{again.says}"
    -- Nothing in the file runs to find out what the bytes are. So it doesn't matter what would come out.
    let runs ← proveIn known `Lies.runsOther
    unless runs.bytes == proved.bytes do throw <| .userError "These aren't the bytes that the proof is about."
    -- With more than one program in a file, it asks.
    let some _ ← errorOf (hands olean folder env.header.moduleNames none) | throw <| .userError "There's more than one program in this file, and it didn't ask which one."
    -- The text can say anything too.
    for (text, words) in [("", "got lost"), ("no text of Lean's\nat all\n", "makes no sense"), (← hands olean folder env.header.moduleNames (some `main), "This should be the program 'Lies.unchecked'")] do
      let some said ← errorOf (prove known text `Lies.unchecked) | throw <| .userError "A text that has nothing to do with it got through."
      unless has said words do throw <| .userError s!"This text should fail because of \"{words}\", and this came out:\n{said}"
    -- Without a yes for LeanLean from before, con-leche goes over everything below. The first of these is a lie, and it has to find that. The second one is no lie, so con-leche says yes to all of it, and what's wrong is that it says nothing.
    for (f, words) in [(`Lies.unchecked, no), (`Lies.never, "is worth nothing")] do
      let some said ← errorOf (proveIn { known with accepted := false } f) | throw <| .userError s!"'{f}' got through, with nothing accepted before."
      unless has said words do throw <| .userError s!"'{f}' should fail because of \"{words}\", and this came out:\n{said}"

run_cmd do tryAll (← getEnv)

end Tests.App
