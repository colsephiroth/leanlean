import LeanLean.Compiler.Trusts
import LeanLean.Programs.X86.MakeProgram
import Lean.Replay

/-! # Layer 6: from a Lean file to a program on the disk

This is what `lake exe leanlean` does. It gets a Lean file with a `compile_program` in it, and writes the program that's proved in there. Nobody has to trust the Lean file for that:

1. **Somebody else reads it.** `lean` goes through the file, in a process of its own, and writes down every definition and every proof (`readWith`). A Lean file can run code of its own while Lean reads it, and it can switch off
   Lean's check. So nothing that Lean says there counts.
2. **Every proof gets checked again.** What the claim rests on goes through Lean's proof checker once more, one piece after the other, and nothing from the file runs while that happens (`prove`). That's how `leanchecker` works too.
3. **The bytes come out of the proof.** The claim is about `main.file`, and there's a proof that this is a list of bytes that's written out. Those are the ones that go to the disk (`provedFile`). Nothing gets run to find out what they are.
4. **It says what's proved,** and what's left to you, as `#trusts` does.

If anything doesn't fit, there's an error and no file.

**What's not checked again:** Lean's own library and LeanLean itself. `lake build` does that for LeanLean. What's left to trust is on the list in the README: this file and the Lean that it runs on are a part of number 4 there. -/

namespace LeanLean.App
open Lean Meta System Compile

-- No claim is built from anything in here. A default that nobody asked for can only end in an error, or in a worse message.
set_option linter.panic false

/-! ## Reading what Lean wrote down -/

/-- A Lean file, once Lean has read it: what it imports, and every definition and proof in it. -/
structure Read where
  imports   : Array Name
  constants : Array ConstantInfo

/-- Look into what Lean made from a file. -/
def readFile (olean : FilePath) : IO Read := do
  let (data, _) ← readModuleData olean
  if data.isModule then throw <| .userError s!"{olean} comes from a file with `module` at the top. So far I can't read those. Without that word, it works."
  return { imports := data.imports.map (·.module), constants := data.constants }

/-- Does this file belong to Lean itself or to LeanLean? Those don't get checked again here. -/
def isKnown (file : Name) : Bool := [`Init, `Std, `Lean, `LeanLean].contains file.getRoot

/-- Everything that a program could rest on, apart from Lean and LeanLean: what's in its own file, and in the files that this one imports. The other part of the answer is which files of Lean and LeanLean those import. -/
partial def gather (file : Read) : IO (Std.HashMap Name ConstantInfo × Array Name) := do
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut known := #[`LeanLean.Compiler.Trusts, `LeanLean.Programs.X86.MakeProgram]
  let mut seen : NameSet := {}
  let mut todo := #[file]
  while h : todo.size > 0 do
    let now := todo.back
    todo := todo.pop
    for c in now.constants do
      if all.contains c.name then throw <| .userError s!"Two files have something called '{c.name}', so I can't tell which one the claim is about."
      all := all.insert c.name c
    for i in now.imports do
      if seen.contains i then continue
      seen := seen.insert i
      if isKnown i then known := known.push i else todo := todo.push (← readFile (← findOLean i))
  return (all, known)

/-- What a constant needs to be there before Lean's proof checker can look at it. An inductive type comes with its constructors, and with the types that are declared together with it. -/
def needs (c : ConstantInfo) : List Name := c.getUsedConstantsAsSet.toList ++ match c with
  | .inductInfo i => i.all ++ i.ctors
  | .ctorInfo i => [i.induct]
  | .recInfo i => i.all
  | .defnInfo i => i.all
  | .opaqueInfo i => i.all
  | _ => []

/-- What `names` rest on, down to the axioms: everything from the files that nobody has checked, and every axiom, also those that something in Lean or LeanLean rests on. -/
def restsOn (env : Environment) (all : Std.HashMap Name ConstantInfo) (names : List Name) : IO (Std.HashMap Name ConstantInfo × Array Name) := do
  let mut mine : Std.HashMap Name ConstantInfo := {}
  let mut axioms := #[]
  let mut seen : NameHashSet := {}
  let mut todo := names.toArray
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    -- What Lean and LeanLean have comes first. If a file says something else under one of those names, that doesn't count, and what goes by it has to hold for the real one.
    let known := env.find? n
    let some c := known <|> all[n]? | throw <| .userError s!"The claim rests on '{n}', and that isn't there."
    if c.isUnsafe || c.isPartial then throw <| .userError s!"The claim rests on '{n}', and nothing can be proved about that."
    if known.isNone then mine := mine.insert n c
    if c.isAxiom then axioms := axioms.push n
    todo := todo ++ (needs c).toArray
  return (mine, axioms)

/-! ## The claim -/

/-- The program that a claim is about. A claim says `Prints` or `Plays`, with whatever conditions in front, about a file that has a name: `f.file`. -/
def programOf? (c : ConstantInfo) : Option Name := match c with
  | .thmInfo t =>
    let said := t.type.getForallBody
    if [``X86.Prints, ``X86.Plays].any (said.isAppOfArity · 2) then match said.getAppArgs[0]! with
      | .const (.str f "file") [] => some f
      | _ => none
    else none
  | _ => none

/-- How many conditions stand in front of it? -/
def conditions (c : ConstantInfo) : Nat := c.type.getForallArity

/-- The claim to go by, for one program: `compile_program` makes one, and sometimes that has a condition. If somebody proved the same without any, that's the better one. -/
def bestClaim (f : Name) (claims : Array ConstantInfo) : Option ConstantInfo :=
  let own := claims.find? fun c => [f ++ `prints, f ++ `plays].contains c.name
  if own.any (conditions · == 0) then own else claims.find? (conditions · == 0) <|> own

/-- Everything that this found out about a program. -/
structure Proved where
  /-- The Lean function that it comes from. -/
  program : Name
  bytes   : List Byte
  /-- What to tell whoever asked for the program: the claim, and what it leaves to them. -/
  says    : String

/-- The number that's written there. -/
private def number? (e : Expr) : Option Nat := e.rawNatLit?

/-- The bytes that are written out in a term: `addPacked` makes these, out of large numbers. -/
partial def writtenOut? (e : Expr) : Option (List Byte) := match e.getAppFnArgs with
  | (``unpack, #[count, n]) => return unpack (← number? count) (← number? n)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← writtenOut? a) ++ (← writtenOut? b)
  | _ => none

/-- The bytes of a program file, as they are in the proofs. This doesn't run anything from the Lean file, because what runs could be something else than what the proofs are about. -/
def provedFile (env : Environment) (file : Name) : Except String (List Byte) := do
  let packed := file ++ `packed
  let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  let some same := env.find? (file ++ `eq_packed) | throw s!"I can't find the bytes of '{file}'. Is it from `compile_program`?"
  unless same.type == mkApp3 (mkConst ``Eq [1]) list (mkConst file) (mkConst packed) do throw s!"'{same.name}' doesn't say what the bytes of '{file}' are."
  let some bytes := ((env.find? packed).bind (·.value?)).bind writtenOut? | throw s!"The bytes of '{packed}' aren't written out."
  -- Going from the number to the bytes and back again has to end at the same term. So a mistake on the way shows.
  unless (env.find? packed).any fun c => c.value? == some (Command.inPieces bytes) do throw s!"The bytes of '{packed}' aren't written the way that I know."
  return bytes

/-- Where the files of Lean and LeanLean come from that a program needs. Somebody who looks at many programs can keep what comes out, because it takes a lot of memory. -/
abbrev Base := Array Name → IO Environment

/-- Get them from the disk. Only Lean's and LeanLean's own files come in here as they are. So nothing from the Lean file runs, and nothing in it can change how a claim gets shown. -/
def fromDisk : Base := fun known => do
  unsafe enableInitializersExecution
  importModules (known.map ({ module := · })) {} (trustLevel := 0) (loadExts := true)

/-- Read a file that Lean went through, check everything again that the claim rests on, and take the program out of it. `asked` is the program that somebody wants, if there's more than one. -/
def prove (olean : FilePath) (asked : Option Name := none) (base : Base := fromDisk) : IO Proved := do
  let file ← readFile olean
  let (all, known) ← gather file
  let claims := file.constants.filterMap fun c => (programOf? c).map (·, c)
  let programs := (claims.map (·.1)).foldl (fun fs f => if fs.contains f then fs else fs.push f) #[]
  let list := ", ".intercalate (programs.toList.map toString)
  let program ← match asked, programs with
    | some f, _ => if programs.contains f then pure f else throw <| .userError <| s!"There's no claim about a program '{f}' in this file. " ++ if programs.isEmpty then "There's none about any other one either." else s!"These have one: {list}"
    | none, #[f] => pure f
    | none, #[] => throw <| .userError "There's no program in this file. Put this at the end, below your `main`:\n\n  compile_program main\n\nIf it shows pictures, say how much memory it gets, like `compile_program main with 64 MB`."
    | none, _ => throw <| .userError s!"There's more than one program in this file. Say which one you want, with --program: {list}"
  let some claim := bestClaim program ((claims.filter (·.1 == program)).map (·.2)) | throw <| .userError s!"I can't tell which claim about '{program}' to go by."
  let bytes := program ++ `file
  let base ← base known
  let (mine, axioms) ← restsOn base all [claim.name, bytes ++ `eq_packed]
  if let some a := axioms.find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    throw <| .userError <| if a == ``sorryAx then s!"'{claim.name}' isn't proved: somebody left the proof unfinished." else s!"'{claim.name}' rests on '{a}', and nobody has proved that."
  let checked ← try base.toKernelEnv.replay mine catch e => throw <| .userError s!"Lean's proof checker says no to this file. So nothing is proved about '{program}'.\n{e}"
  let env := Environment.ofKernelEnv checked
  let bytes ← IO.ofExcept ((provedFile env bytes).mapError IO.userError)
  let say : MetaM String := do
    let reading ← Elab.Term.TermElabM.run' <| Trusts.readClaim Command.x64 claim.name program
    if reading.bad || !reading.unknown.isEmpty || !reading.codes.isEmpty then throwError reading.says
    let given := reading.known.toList.map (m!"\n- " ++ ·)
    let given := if given.isEmpty then m!"It holds as it is, with no condition." else m!"It only holds if:{MessageData.joinSep given ""}"
    let type := (← getConstInfo claim.name).type.getForallBody
    -- A name for what's bound in front would only confuse, and none of our claims has one.
    if type.hasLooseBVars then throwError "What '{claim.name}' says depends on something in front of it, and I don't know how to show that."
    let said := type.getAppArgs[1]!
    let what := if type.isAppOf ``X86.Prints then "prints this text and quits" else "does these things, one after the other, and quits"
    addMessageContextFull m!"It's proved, and Lean's proof checker went over all of it again: this program {what}.{indentExpr said}\n{given}" >>= (·.toString)
  let opts : Options := {}
  let (says, _) ← (say.run' {} {}).toIO { fileName := "leanlean", fileMap := default, options := opts, maxHeartbeats := 0 } { env }
  return { program, bytes, says }

/-! ## From the file to the disk -/

/-- How to have Lean read a file: the command, and what comes after it. The first path is the Lean file, and the second one is where Lean writes down what's in it. -/
abbrev Reader := FilePath → FilePath → String × Array String

/-- `lake lean` first builds whatever the file imports. -/
def withLake : Reader := fun file olean => ("lake", #["lean", file.toString, "--", "-o", olean.toString])

/-- Only `lean`, if everything that the file imports is there already. -/
def withLean : Reader := fun file olean => ("lean", #["--root", (file.parent.getD ".").toString, "-o", olean.toString, file.toString])

/-- Have Lean read a file, and write down what's in it. -/
def readWith (reader : Reader) (file olean : FilePath) (tell : String → IO Unit) : IO Unit := do
  let (cmd, args) := reader file olean
  let said ← IO.Process.output { cmd, args }
  unless said.stdout.trimAscii.isEmpty do tell said.stdout.trimAsciiEnd.toString
  unless said.exitCode == 0 && (← olean.pathExists) do throw <| .userError s!"Lean found something wrong in {file}, so there's no program.\n{said.stderr}"

/-- The whole way: have Lean read the file, prove that the program does what it should, and only then write it to the disk. If anything goes wrong on the way, there's an error, and whatever was at `out` before is still there. -/
def make (reader : Reader) (file out : FilePath) (asked : Option Name := none) (tell : String → IO Unit := IO.println) (base : Base := fromDisk) : IO Proved := do
  unless ← file.pathExists do throw <| .userError s!"There's no file {file}."
  if ← out.isDir then throw <| .userError s!"{out} is a folder. Say where the program should go, with --out."
  IO.FS.withTempDir fun folder => do
    let olean := folder / "read.olean"
    readWith reader file olean tell
    let proved ← prove olean asked base
    -- First next to where it should go, and then there in one step. So nobody ever sees half a program.
    let part := out.addExtension "part"
    X86.writeProgram part proved.bytes
    unless (← IO.FS.readBinFile part).toList == proved.bytes.map UInt8.ofBitVec do throw <| .userError s!"What's in {part} isn't what I wrote there."
    IO.FS.rename part out
    return proved

end LeanLean.App
