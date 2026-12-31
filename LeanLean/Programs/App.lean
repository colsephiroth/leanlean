import LeanLean.Compiler.Trusts
import LeanLean.Programs.X86.MakeProgram
import ConLeche
import LeanExport.Basic
import LeanExport.Parse

/-! # Layer 6: from a Lean file to a program on the disk

This is what `lake exe leanlean` does. It gets a Lean file with a `compile_program` in it, and writes the program that's proved in there. Nobody has to trust the Lean file for that. It can run code of its own while Lean reads it, it can switch off
Lean's check, and it can write other things to the disk than Lean would. So nothing that comes from there counts by itself:

1. **What the file can't touch comes first.** Before Lean reads the file, this gets the definitions of Lean and LeanLean, con-leche, and the list of what con-leche accepted in the last build (`Known`).
2. **Somebody else reads it.** `lean` goes through the file, in a process of its own, and writes down every definition and every proof (`readWith`).
3. **What comes from there is only a text.** Another process looks into what Lean wrote down, and hands over the claim and what it rests on as a text (`handOver`). Lean's `.olean` files go into memory as they are, so one that somebody made up could do
   anything to a program that opens it. A text can't, and this puts together new terms from it (`fromText`). Then this looks if all that it got at the beginning is still the same on the disk (`Known.same`).
4. **con-leche goes over every proof.** This writes those terms to a file of its own, and con-leche has to say yes to it (`accept`). So con-leche sees just what the rest here is about. Lean's own checker looked at each
   proof too, while Lean read the file, unless the file switched that off. It doesn't go over them once more here, because con-leche goes over all that it would, and only con-leche's yes counts.
5. **The bytes come out of the proof.** The claim is about `main.file`, and there's a proof that this is a list of bytes that's written out. Those are the ones that go to the disk (`provedFile`). Nothing gets run to find out what they are.
6. **It says what's proved,** and what's left to you, as `#trusts` does (`say`). The file can bring its own way to write a number, or its own `+`, and Lean doesn't show that. So Lean has to read each text again that comes out of the claim, without anything
   from the file that changes how Lean reads, and it has to come back to the same term. What comes from the file is there by name.

If anything doesn't fit, there's an error and no file.

**What about Lean's own library and LeanLean?** The claim rests on those too. If con-leche has accepted all of their files in `lake build`, and they haven't changed since, it only goes through what's new. Otherwise it goes over everything that the claim
rests on, down to the first definition. That takes half a minute more, and 5 GB of memory.

**What's left:** a file that somebody used before, or a program that this one leaves running, could change LeanLean itself or Lean. No check in here can see that. What there is to trust is on the list in the README: this file and the Lean that it runs on
are a part of number 4 there. -/

namespace LeanLean.App
open Lean Meta System Compile

-- No claim is built from anything in here. A default that nobody asked for can only end in an error, or in a worse message.
set_option linter.panic false

/-! ## What's there before Lean reads the file -/

/-- The files of LeanLean that say what a claim means. Lean's own library is under them. -/
def ours : Array Name := #[`LeanLean.Compiler.Trusts, `LeanLean.Programs.X86.MakeProgram]

/-- What this goes by. All of it is from before any code in somebody's file runs. -/
structure Known where
  /-- Where LeanLean and Lean are. -/
  place    : ConLeche.Place
  /-- The definitions of LeanLean and Lean. -/
  env      : Environment
  checker  : FilePath
  /-- Has con-leche accepted all the files that `env` comes from? -/
  accepted : Bool
  /-- Those files and con-leche, and the SHA-256 of each. -/
  files    : Array FilePath
  sums     : Array String
  /-- The program that found out. -/
  summer   : ConLeche.Summer

/-- What to say on a computer that can't work out a SHA-256. -/
def noSums {α : Type} : IO α := throw <| .userError "This needs `sha256sum` or `shasum`, to see if a file has changed."

/-- Get all that. -/
def Known.get (place : ConLeche.Place) : IO Known := do
  let checker ← ConLeche.get place
  let some summer ← ConLeche.summer? | noSums
  searchPathRef.set place.folders
  unsafe enableInitializersExecution
  let env ← importModules (ours.map ({ module := · })) {} (trustLevel := 0) (loadExts := true)
  let some now ← ConLeche.now place env.header.moduleNames summer | noSums
  let accepted := match ← ConLeche.before place now.lines with
    | some before => now.lines.all before.contains
    | none => false
  let some own ← ConLeche.sha256 #[checker] summer | noSums
  return { place, env, checker, accepted, files := now.paths ++ #[checker], sums := now.sums ++ own, summer }

/-- Is it all still there, as it was? If a file changed one of these while Lean read it, a claim could mean something else than it says, or con-leche could be another program. -/
def Known.same (known : Known) : IO Unit := do
  let changed (file : FilePath) : IO.Error := .userError s!"{file} changed while Lean read your file. It belongs to Lean, to LeanLean or to con-leche, so nothing that I could say now would count. If your file did that, don't use it, and get Lean and LeanLean anew."
  for file in known.files do unless ← file.pathExists do throw (changed file)
  let some now ← ConLeche.sha256 known.files known.summer | noSums
  for file in known.files, before in known.sums, now in now do unless before == now do throw (changed file)

/-! ## What Lean wrote down, as a text

This part runs in a process of its own, and nobody has to trust what comes out of it. If it leaves something out or makes something up, con-leche says no, or the program isn't there. -/

/-- Look into what Lean made from a file: what it imports, and every definition and proof in it. A file with `module` at the top has them in more than one part, and the last one has them all. -/
def readFile (olean : FilePath) : IO (Array Name × Array ConstantInfo) := do
  let (data, _) ← readModuleData olean
  let mut constants := data.constants
  if data.isModule then
    let parts ← readModuleDataParts #[olean, olean.addExtension "server", olean.addExtension "private"]
    if let some (all, _) := parts.back? then constants := all.constants
  return (data.imports.map (·.module), constants)

/-- Everything that a program could rest on, apart from the files that are in `known`: what's in its own file, and in the files that this one imports. -/
partial def gather (file : Array Name × Array ConstantInfo) (known : NameSet) : IO (Std.HashMap Name ConstantInfo) := do
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut seen := known
  let mut todo := #[file]
  while h : todo.size > 0 do
    let (imports, constants) := todo.back
    todo := todo.pop
    for c in constants do
      if let some other := all[c.name]? then
        -- Lean makes some small theorems again in each file that needs them, and those are the same.
        if other matches .thmInfo _ && c matches .thmInfo _ && other.type == c.type then continue
        throw <| .userError s!"Two files have something called '{c.name}', so I can't tell which one the claim is about."
      all := all.insert c.name c
    for i in imports do
      if seen.contains i then continue
      seen := seen.insert i
      todo := todo.push (← readFile (← findOLean i))
  return all

/-- What a constant needs to be there before a checker can look at it. An inductive type comes with its constructors, with the types that are declared together with it, and with the rules for going through it. A number and a text that are written out need
the types that they belong to. -/
def needs (c : ConstantInfo) : List Name :=
  let written (e : Expr) : List Name :=
    (if (e.find? fun | .lit (.natVal _) => true | _ => false).isSome then [``Nat] else []) ++
    (if (e.find? fun | .lit (.strVal _) => true | _ => false).isSome then [``String.ofList, ``Char.ofNat] else [])
  c.getUsedConstantsAsSet.toList ++ written c.type ++ ((c.value? (allowOpaque := true)).map written).getD [] ++ match c with
  | .inductInfo i => i.all ++ i.ctors ++ i.all.map mkRecName ++ (List.range i.numNested).map fun k => i.all.head!.str s!"rec_{k + 1}"
  | .ctorInfo i => [i.induct]
  | .recInfo i => i.all
  | .defnInfo i => i.all
  | .opaqueInfo i => i.all
  | .quotInfo _ => [``Eq, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
  | _ => []

/-- Write a Lean file's worth of definitions and proofs to the disk, the way Lean does. -/
def writeConstants (olean : FilePath) (name : Name) (imports : Array Name) (constants : Array ConstantInfo) : IO Unit :=
  saveModuleDataParts name #[(olean, { isModule := false, imports := imports.map ({ module := · }), constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] })]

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

/-- Pick the program out of a file that Lean went through, and write its claim and what that rests on to standard output, as a text. The format is the one that Lean has for other checkers. `known` are the files that the other side has already, and `asked` is
the program that somebody wants, if there's more than one. The claim comes last. -/
def handOver (olean folder : FilePath) (known : Array Name) (asked : Option Name := none) : IO Unit := do
  let file ← readFile olean
  let all ← gather file (known.foldl .insert {})
  let claims := file.2.filterMap fun c => (programOf? c).map (·, c)
  let programs := (claims.map (·.1)).foldl (fun fs f => if fs.contains f then fs else fs.push f) #[]
  let list := ", ".intercalate (programs.toList.map toString)
  let program ← match asked, programs with
    | some f, _ => if programs.contains f then pure f else throw <| .userError <| s!"There's no claim about a program '{f}' in this file. " ++ if programs.isEmpty then "There's none about any other one either." else s!"These have one: {list}"
    | none, #[f] => pure f
    | none, #[] => throw <| .userError "There's no program in this file. Put this at the end, below your `main`:\n\n  compile_program main\n\nIf it shows pictures, say how much memory it gets, like `compile_program main with 64 MB`."
    | none, _ => throw <| .userError s!"There's more than one program in this file. Say which one you want, with --program: {list}"
  let some claim := bestClaim program ((claims.filter (·.1 == program)).map (·.2)) | throw <| .userError s!"I can't tell which claim about '{program}' to go by."
  let last := [program ++ `file ++ `eq_packed, claim.name]
  let mut some := #[]
  let mut seen : NameHashSet := {}
  let mut todo := last.toArray
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let .some c := all[n]? | continue
    some := some.push c
    todo := todo ++ (needs c).toArray
  -- Lean can write out what's in an environment. So this makes one that has only these in it.
  writeConstants (folder / "Some.olean") `Some #[] some
  searchPathRef.set [folder]
  LeanExport.dumpEnv (← importModules #[{ module := `Some }] {}) last ["--ignore-missing"]

/-! ## What con-leche goes over -/

/-- Put the terms together again that a text describes, one after the other. -/
def fromText (text : String) : IO (Array ConstantInfo) := do
  let stream := IO.FS.Stream.ofBuffer (← IO.mkRef { data := text.toUTF8 })
  let read ← try LeanExport.parseStream stream catch e => throw <| .userError s!"What Lean wrote down about this file makes no sense. {e}"
  return read.constOrder.filterMap (read.constMap[·]?)

/-- The same term, where everything has the name that `to` gives it. -/
partial def renamedIn (to : Name → Name) (e : Expr) : Expr := e.replace fun
  | .const n ls => if to n == n then none else some (.const (to n) ls)
  | .proj s i e => if to s == s then none else some (.proj (to s) i (renamedIn to e))
  | _ => none

/-- The same constant, where everything has the name that `to` gives it. -/
def renamed (to : Name → Name) (c : ConstantInfo) : ConstantInfo :=
  let expr := renamedIn to
  let val (v : ConstantVal) : ConstantVal := { v with name := to v.name, type := expr v.type }
  match c with
  | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value, all := v.all.map to }
  | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value, all := v.all.map to }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := val v.toConstantVal, value := expr v.value, all := v.all.map to }
  | .axiomInfo v => .axiomInfo { v with toConstantVal := val v.toConstantVal }
  | .quotInfo v => .quotInfo { v with toConstantVal := val v.toConstantVal }
  | .inductInfo v => .inductInfo { v with toConstantVal := val v.toConstantVal, all := v.all.map to, ctors := v.ctors.map to }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := val v.toConstantVal, induct := to v.induct }
  | .recInfo v => .recInfo { v with toConstantVal := val v.toConstantVal, all := v.all.map to, rules := v.rules.map fun r => { r with ctor := to r.ctor, rhs := expr r.rhs } }

/-- Lean writes a private name as `_private.File.0.name`, and shows only `name`. So two of them could look the same, or like something in Lean. Here each one gets the name that it looks like, or `File.name` if there's another one like that.

This happens before con-leche sees any of it. So what it says yes to is what gets shown. -/
def withoutPrivate (env : Environment) (read : Array ConstantInfo) : Array ConstantInfo := Id.run do
  let mine := read.map (·.name) |>.filter (!env.contains ·)
  let mut looks : Std.HashMap Name Nat := {}
  for n in mine do looks := looks.alter (privateToUserName n) fun k => some (k.getD 0 + 1)
  let mut to : Std.HashMap Name Name := {}
  for n in mine do
    if let some (.num file 0) := privatePrefix? n then
      let short := privateToUserName n
      let long := file.replacePrefix `_private .anonymous ++ short
      if looks[short]? == some 1 && !env.contains short then to := to.insert n short
      else unless looks.contains long || env.contains long do to := to.insert n long
  return if to.isEmpty then read else read.map (renamed fun n => to.getD n n)

/-- Everything that a claim rests on. -/
structure Rests where
  /-- What comes from somebody's file, with each one after those that it needs. -/
  mine   : Array ConstantInfo
  /-- What comes from Lean and LeanLean. -/
  theirs : Array ConstantInfo
  /-- All the axioms, wherever they come from. -/
  axioms : Array Name

/-- What `names` rest on, down to the first definition. -/
def restsOn (env : Environment) (read : Array ConstantInfo) (names : List Name) : IO Rests := do
  let all : Std.HashMap Name ConstantInfo := read.foldl (fun all c => all.insert c.name c) {}
  let mut theirs := #[]
  let mut axioms := #[]
  let mut seen : NameHashSet := {}
  let mut todo := names.toArray
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    -- What Lean and LeanLean have comes first. If a file says something else under one of those names, that doesn't count, and what goes by it has to hold for the real one.
    let known := env.find? n
    let some c := known <|> all[n]? | throw <| .userError s!"The claim rests on '{n}', and that isn't there."
    if c.isUnsafe || c.isPartial then throw <| .userError s!"The claim rests on '{n}', and nothing can be proved about that."
    seen := seen.insert n
    if known.isSome then theirs := theirs.push c
    if c.isAxiom then axioms := axioms.push n
    todo := todo ++ (needs c).toArray
  return { mine := read.filter fun c => seen.contains c.name && !env.contains c.name, theirs, axioms }

/-- Have con-leche go over everything that a claim rests on. This comes back only if it says yes.

If it has accepted all the files of Lean and LeanLean before, it gets one more file that imports those, just like at the end of `lake build`. Otherwise, it gets one file that has everything in it and imports nothing. con-leche has a proof about both ways:
if it says yes, nothing that it went over proves something false. The first one is `main_modular`, and the second one is `main_oleans`. -/
def accept (known : Known) (rests : Rests) (what : String) : IO Unit := IO.FS.withTempDir fun folder => do
  let file := `Claim
  let (imports, constants) := if known.accepted then (ours, rests.mine) else (#[], rests.theirs ++ rests.mine)
  writeConstants (folder / "Claim.olean") file imports constants
  let folders := if known.accepted then known.place.folders ++ [folder] else [folder]
  if known.accepted then discard <| ConLeche.graph known.checker folders #[file] what
  let args := if known.accepted then ConLeche.oneFile folders file else #["--olean", ConLeche.searchPath folders, "--", toString file]
  let out ← IO.Process.output { cmd := known.checker.toString, args }
  ConLeche.yes what out.exitCode s!"{out.stdout}\n{out.stderr}"

/-- How somebody would write down this constant in Lean. An inductive type brings its constructors and its rules with it, so those have nothing of their own. -/
def written? (all : Std.HashMap Name ConstantInfo) : ConstantInfo → Option Declaration
  | .defnInfo d => some (.defnDecl d)
  | .thmInfo t => some (.thmDecl t)
  | .opaqueInfo o => some (.opaqueDecl o)
  | .axiomInfo a => some (.axiomDecl a)
  | .inductInfo i => do
    let types ← i.all.mapM fun (n : Name) => do
      let .inductInfo i ← all[n]? | none
      let ctors ← i.ctors.mapM fun (n : Name) => do some ({ name := n, type := (← all[n]?).type } : Constructor)
      some ({ name := n, type := i.type, ctors } : InductiveType)
    return .inductDecl i.levelParams i.numParams types false
  | _ => none

/-- Lean's own definitions and LeanLean's, and these next to them. Nothing gets checked here, because con-leche has done that. -/
def withThese (env : Environment) (constants : Array ConstantInfo) : IO Environment := do
  let all : Std.HashMap Name ConstantInfo := constants.foldl (fun all c => all.insert c.name c) {}
  let mut env := env
  for c in constants do
    if (env.find? c.name).isSome then continue
    let some new := written? all c | throw <| .userError s!"I can't tell where '{c.name}' comes from."
    match env.addDeclCore (maxHeartbeats := 0) (maxRecDepth := 0) new none (doCheck := false) with
    | .ok more => env := more
    | .error _ => throw <| .userError s!"Lean can't do anything with '{c.name}'."
  return env

/-- What to tell whoever asked for the program. Nothing from the file has a say in how that looks, because `env` has only its definitions and none of its instances and notations. Whatever this shows from the claim, Lean has read again, and it came back to
the same term (`ReadBack`).

What that can't tell is what a name means that comes from the file. So this says which ones do. -/
def say (claim : ConstantInfo) (program : Name) : MetaM String := do
  let env ← getEnv
  let type := claim.type.getForallBody
  -- A name for what's bound in front would only confuse, and none of our claims has one.
  if type.hasLooseBVars then throwError "What '{claim.name}' says depends on something in front of it, and I don't know how to show that."
  let said := type.getAppArgs[1]!
  let all ← forallTelescope claim.type fun xs _ => return #[said] ++ (← xs.mapM inferType)
  let theirs := (all.flatMap (ReadBack.fromFile env)).toList.eraseDups
  for n in program :: theirs do
    unless ReadBack.plain n do throwError "Something in this file has a name that would only confuse whoever reads it: {ReadBack.visible (toString n)}"
  let reading ← Elab.Term.TermElabM.run' <| Trusts.readClaim Command.x64 claim.name program
  if reading.bad || !reading.unknown.isEmpty || !reading.codes.isEmpty then throwError reading.says
  let text ← ReadBack.clearly said fun f => "\n".intercalate ((f.pretty 100).splitOn "\n" |>.map ("  " ++ ·))
  let what := if type.isAppOf ``X86.Prints then "prints this text and quits" else "does these things, one after the other, and quits"
  let given ← reading.known.toList.mapM fun m => return s!"\n- {← m.toString}"
  let mut parts := [s!"It's proved, and con-leche accepted the proof: this program {what}.\n{text}", if given.isEmpty then "It holds as it is, with no condition." else s!"It only holds if:{String.join given}"]
  if ← all.anyM fun e => ReadBack.odd e then parts := parts ++ ["Look twice where there's an `@`. The claim means something there that Lean wouldn't take by itself."]
  unless theirs.isEmpty do parts := parts ++ [s!"These names come from your file, or from something that it imports. So what they mean is up to that: {", ".intercalate (theirs.map fun n => s!"`{n}`")}"]
  return "\n".intercalate parts

/-- Take the program out of a text from `handOver`, once con-leche has accepted everything that its claim rests on. -/
def prove (known : Known) (text : String) (asked : Option Name := none) : IO Proved := do
  let read ← fromText text
  let some (claim, program) := (do let c ← read.back?; return (c, ← programOf? c)) | throw <| .userError "The claim about the program got lost on the way."
  if let some f := asked then unless program == f do throw <| .userError s!"This should be the program '{f}', and it's '{program}'."
  let read := withoutPrivate known.env read
  let some (claim, program) := (do let c ← read.back?; return (c, ← programOf? c)) | throw <| .userError "The claim about the program got lost on the way."
  let bytes := program ++ `file
  let rests ← restsOn known.env read [claim.name, bytes ++ `eq_packed]
  if let some a := rests.axioms.find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    throw <| .userError <| if a == ``sorryAx then s!"'{claim.name}' isn't proved: somebody left the proof unfinished." else s!"'{claim.name}' rests on '{a}', and nobody has proved that."
  accept known rests s!"what '{claim.name}' rests on"
  let env ← withThese known.env rests.mine
  let bytes ← IO.ofExcept ((provedFile env bytes).mapError IO.userError)
  let opts : Options := Trusts.trusts.readBack.set {} true
  let (says, _) ← ((say claim program).run' {} {}).toIO { fileName := "leanlean", fileMap := default, options := opts, maxHeartbeats := 0 } { env }
  return { program, bytes, says }

/-! ## From the file to the disk -/

/-- How to have Lean read a file: the command, and what comes after it. The first path is the Lean file, and the second one is where Lean writes down what's in it. -/
abbrev Reader := FilePath → FilePath → String × Array String

/-- `lake lean` first builds whatever the file imports. -/
def withLake : Reader := fun file olean => ("lake", #["lean", file.toString, "--", "-o", olean.toString])

/-- Only `lean`, if everything that the file imports is there already. -/
def withLean : Reader := fun file olean => ("lean", #["--root", (file.parent.getD ".").toString, "-o", olean.toString, file.toString])

/-- What Lean said about a file, with a line in front that shows where it comes from. The file can have Lean say anything, also that something is proved. -/
def quoted (said : String) : String := "\n".intercalate <| "Lean said this while it read your file. The file itself decides what that is, so it proves nothing:" :: ((ReadBack.visible said.trimAsciiEnd.toString).splitOn "\n").map ("  | " ++ ·)

/-- Have Lean read a file, and write down what's in it. -/
def readWith (reader : Reader) (file olean : FilePath) (tell : String → IO Unit) : IO Unit := do
  let (cmd, args) := reader file olean
  let said ← IO.Process.output { cmd, args }
  unless said.stdout.trimAscii.isEmpty do tell (quoted said.stdout)
  unless said.exitCode == 0 && (← olean.pathExists) do throw <| .userError s!"Lean found something wrong in {file}, so there's no program.{if said.stderr.trimAscii.isEmpty then "" else "\n" ++ quoted said.stderr}"

/-- How to have somebody else open what Lean wrote down, and hand over the text: what Lean wrote, a folder to work in, the files that are known already, and the program that somebody asked for. -/
abbrev Hands := FilePath → FilePath → Array Name → Option Name → IO String

/-- The word that has this program do `handOver`, and nothing else. -/
def handOverWord : String := "--hand-over"

/-- This same program does it, in a process of its own. -/
def withSelf : Hands := fun olean folder known asked => do
  let list := folder / "known.txt"
  IO.FS.writeFile list ("\n".intercalate (known.toList.map toString))
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[handOverWord, olean.toString, folder.toString, list.toString] ++ (asked.map toString).toArray }
  unless out.exitCode == 0 do throw <| .userError <| if out.stderr.trimAscii.isEmpty then s!"Something is wrong with what Lean wrote down about this file. Nothing could open it (it ended with {out.exitCode})." else out.stderr.trimAsciiEnd.toString
  return out.stdout

/-- The whole way: have Lean read the file, prove that the program does what it should, and only then write it to the disk. If anything goes wrong on the way, there's an error, and whatever was at `out` before is still there. -/
def make (known : Known) (reader : Reader) (hands : Hands) (file out : FilePath) (asked : Option Name := none) (tell : String → IO Unit := IO.println) : IO Proved := do
  unless ← file.pathExists do throw <| .userError s!"There's no file {file}."
  if ← out.isDir then throw <| .userError s!"{out} is a folder. Say where the program should go, with --out."
  IO.FS.withTempDir fun folder => do
    let olean := folder / "read.olean"
    readWith reader file olean tell
    let text ← hands olean folder known.env.header.moduleNames asked
    -- That was the last thing that could be somebody else's. From here on, only con-leche still runs.
    known.same
    let proved ← prove known text asked
    -- First next to where it should go, and then there in one step. So nobody ever sees half a program.
    let part := out.addExtension "part"
    X86.writeProgram part proved.bytes
    unless (← IO.FS.readBinFile part).toList == proved.bytes.map UInt8.ofBitVec do throw <| .userError s!"What's in {part} isn't what I wrote there."
    IO.FS.rename part out
    return proved

end LeanLean.App
