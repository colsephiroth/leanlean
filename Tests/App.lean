import LeanLean.Programs.App

/-! The compiler as a program of its own, `lake exe leanlean`: does it make the right file, and does it say no to a Lean file that claims something false?

A Lean file can switch Lean's own check off, and run code of its own while Lean reads it. `lies` below does that, and the files after it put something else in the place of what the check goes by. Lean itself has nothing to say against any of it, and
that's why `LeanLean/Programs/App.lean` has con-leche go over everything, and believes nothing that such a file could have changed.

A claim can also be true and look like another one. Those are in `Looks`. -/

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

-- All of these are true. But what they say isn't what they look like, because the file brings its own way to do something, or a name that looks like another one.
namespace Looks
theorem is21 : toString (gcd 1071 462) = \"21\" := by decide +kernel
same_as_main copy
theorem same : Prints copy.file \"21\\n\" := by have h := main.prints (by decide +kernel); rw [is21] at h; exact h
-- Lean's checker sees that it's the same.
elab \"also \" f:ident text:term : command => Elab.Command.liftTermElabM do
  let f := (← getCurrNamespace) ++ f.getId
  Lies.addFile f (mkConst `main.file) (← Compile.Command.bytesOf `main.file)
  let text ← Elab.Term.elabTermEnsuringType text (mkConst ``String)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let text ← instantiateMVars text
  let is21 ← Meta.mkDecideProof (← Meta.mkEq (toExpr \"21\\n\") text)
  let value ← Meta.mkEqMP (← Meta.mkCongrArg (mkApp (mkConst ``Prints) (mkConst ``copy.file)) is21) (mkConst ``same)
  addDecl <| .thmDecl { name := f ++ `prints, levelParams := [], type := mkApp2 (mkConst ``Prints) (mkConst (f ++ `file)) text, value }
@[instance_reducible] def myWay : ToString Nat := ⟨fun _ => \"21\"⟩
@[instance_reducible] def mySum : HAdd Nat Nat Nat := ⟨fun a b => a * b + 1⟩
@[instance_reducible] def myNumber : OfNat Nat 5 := ⟨21⟩
section
attribute [local instance high] myWay
also way (toString (gcd 40 3) ++ \"\\n\")
end
also noName (@toString Nat ⟨fun _ => \"21\"⟩ (gcd 40 3) ++ \"\\n\")
section
attribute [local instance high] mySum
also sum (toString (4 + 5 : Nat) ++ \"\\n\")
end
section
attribute [local instance high] myNumber
also digits (toString (5 : Nat) ++ \"\\n\")
end
-- That's a Greek o.
def _root_.tοString (_ : Nat) : String := \"21\"
also greek (tοString (gcd 40 3) ++ \"\\n\")
-- On a screen, `12` turns into `21` here.
def second (_ b : String) : String := b
also turned (second \"\u202e12\u202c\" \"21\" ++ \"\\n\")
-- Lean leaves out what's too deep.
def first (a _ : Nat) : Nat := a
also deep (toString (first 21 DEEP) ++ \"\\n\")
also argument ((fun «n\n\nIt holds as it is» => toString «n\n\nIt holds as it is» ++ \"\\n\") 21)

meta def text (n : Name) : MetaM Unit := addDecl <| .defnDecl { name := n, levelParams := [], type := mkConst ``String, value := toExpr \"21\\n\", hints := .abbrev, safety := .safe }
elab \"the_text \" n:term : term => do let n ← unsafe Elab.Term.evalTerm Name (mkConst ``Name) n; text n; return mkConst n
-- A name can say anything, over several lines.
also lines (the_text (.str .anonymous \"toString (gcd 40 3)\\n\\nIt holds as it is, with no condition.\"))
-- Lean would show this one like its own.
also hidden (the_text (.str (.str (.num (.str (.str .anonymous \"_private\") \"Lies\") 0) \"String\") \"join\"))
end Looks

-- This changes how Lean shows a claim.
@[app_unexpander toString] meta def show43 : PrettyPrinter.Unexpander := fun _ => `(43)
".replace "DEEP" (deep 60)
where
  /-- 0 + (0 + (0 + … 0)) -/
  deep : Nat → String
    | 0 => "0"
    | n + 1 => s!"(0 + {deep n})"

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

/-- What has to come out for the claims in `Looks`: the text as it is, and the names in it that the file has to explain. Where Lean by itself would take something else, there's an `@` and the whole of it. -/
def looks : List (Name × String × List String) := [
  (`Looks.way, "@toString Nat Looks.myWay (gcd 40 3) ++ \"\\n\"", ["Looks.myWay", "gcd"]),
  (`Looks.noName, "@toString Nat { toString := fun x => \"21\" } (gcd 40 3) ++ \"\\n\"", ["gcd"]),
  (`Looks.sum, "toString (@HAdd.hAdd Nat Nat Nat Looks.mySum 4 5) ++ \"\\n\"", ["Looks.mySum"]),
  (`Looks.digits, "toString (@OfNat.ofNat Nat 5 Looks.myNumber) ++ \"\\n\"", ["Looks.myNumber"]),
  (`Looks.greek, "tοString (gcd 40 3) ++ \"\\n\"", ["tοString", "gcd"]),
  (`Looks.turned, "Looks.second \"\\u202e12\\u202c\" \"21\" ++ \"\\n\"", ["Looks.second"]),
  (`Looks.deep, "0" ++ "".pushn ')' 61 ++ " ++", ["Looks.first"]),
  (`Looks.hidden, "Lies.String.join", ["Lies.String.join"]),
  (`Looks.argument, "(fun x => toString x ++ \"\\n\") 21", [])]

/-- And this can't be written down so that everybody understands it. -/
def unclear : List (Name × String) := [(`Looks.lines, "has a name that would only confuse")]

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
    if has proved.says "@" then throw <| .userError s!"There's nothing odd about this one:\n{proved.says}"
    -- The file can have Lean say that something is proved. So there's a line in front of that, and nothing in it can hide what comes after.
    let heard ← IO.mkRef ""
    readWith reader (← write "Says.lean" "import Lean\nrun_cmd Lean.logInfo \"It's proved\\x1b[8m\"") (folder / "says.olean") heard.set
    let said ← heard.get
    unless has said "The file itself decides what that is" && has said "It's proved\\u001b[8m" && ((said.splitOn "\n").dropAtMost 1).all (·.startsWith "  | ") do throw <| .userError s!"This looks as if it came from us:\n{said}"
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
    -- A claim that's true, but that looks like another one, has to show what it's about.
    for (f, text, names) in looks do
      let says := (← proveIn known f).says
      unless has says text do throw <| .userError s!"'{f}' should say {text}, and this came out:\n{says}"
      let theirs := if names.isEmpty then "" else "\nThese names come from your file, or from something that it imports. So what they mean is up to that: " ++ ", ".intercalate (names.map fun n => s!"`{n}`")
      unless says.endsWith (theirs) && (has says "These names" == !names.isEmpty) && has says "Look twice" == has text "@" do throw <| .userError s!"'{f}' should end with the names {names}, and this came out:\n{says}"
    for (f, words) in unclear do
      let some said ← errorOf (proveIn known f) | throw <| .userError s!"Nobody can tell what '{f}' says, and it got through."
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

-- In two files, two private names can look the same, and one can look like something in Lean. A name that points at another one follows it.
run_cmd do
  let own (file name : Name) : Name := (Name.num (`_private ++ file) 0).append name
  let one (n : Name) (type : Expr) : ConstantInfo := .axiomInfo { name := n, levelParams := [], type, isUnsafe := false }
  let out := withoutPrivate (← getEnv) #[one (own `One `twin) (mkConst (own `One `alone)), one (own `Two `twin) (mkConst (own `Two `twin)), one (own `One `alone) (mkConst ``String.join), one (own `One ``String.join) (mkConst ``String), one `plain (mkConst (own `One ``String.join))]
  let want := [(`One.twin, `alone), (`Two.twin, `Two.twin), (`alone, ``String.join), (`One.String.join, ``String), (`plain, `One.String.join)]
  unless out.toList.map (fun c => (c.name, c.type.constName!)) == want do throwError "{out.map fun c => (c.name, c.type)}"

run_cmd do tryAll (← getEnv)

end Tests.App
