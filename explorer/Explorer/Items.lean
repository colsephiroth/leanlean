import Explorer.Steps
import Explorer.Words
import LeanLean.Compiler.Listing
import LeanLean.Compiler.Trusts

/-! # What Lean knows about each thing

Everything in here is read out of the finished build. Nobody writes any of it down, so it can't be out of date. The only words that a person wrote are in `Item.doc`. -/

namespace Explorer
open Lean Meta Elab
open LeanLean.Listing (unmangle written owner isMade)

-- Nothing gets proved in here. A default that nobody asked for could only show up as a hole in a page.
set_option linter.panic false

/-- One of the conditions of a claim. -/
structure Condition where
  name  : String
  says  : String
  /-- What it asks for, if `#trusts` knows this kind. -/
  words : Option String := none
  deriving Inhabited

/-- One way through a function. -/
structure Way where
  label : String
  /-- What has to be true to get there, one after the other. -/
  asks  : Array String
  /-- What comes out. -/
  gives : String
  /-- It calls itself there. -/
  again : Bool := false
  deriving Inhabited

/-- Machine code of a function, and what's proved about it. -/
structure Machine where
  chip     : String
  claim    : Name
  says     : String
  conds    : Array Condition
  /-- The words of `#trusts` about it. -/
  trusts   : String
  cost     : Option LeanLean.Compile.Costs.Said
  axioms   : Array Name
  programs : Array LeanLean.Listing.Program := #[]
  /-- Arguments that all conditions hold for, if Lean could find some. -/
  someCase : Option String := none

/-- A theorem or a definition that the words about a proof name. -/
structure Goes where
  label : String
  name  : Name
  /-- What it says. -/
  says  : String
  /-- Does the proof go by it, directly or through something else of ours? -/
  used  : Bool
  /-- The steps of its own proof, if the words go into them. -/
  steps : Array Step := #[]
  deriving Inhabited

structure Item where
  name   : Name
  kind   : String
  module : Name
  line   : Nat
  last   : Nat
  /-- The Lean, as it stands in the file, without the comment and, for a theorem, without the proof. -/
  code   : String
  /-- The proof, as it stands in the file. -/
  proof  : String := ""
  doc    : Words.Doc
  docs   : Bool
  conds  : Array Condition := #[]
  someCase : Option String := none
  axioms : Array Name := #[]
  steps  : Array Step := #[]
  ways   : Array Way := #[]
  /-- What you have to know to read it. -/
  says   : Array Name := #[]
  /-- What only the proof or the body mentions. -/
  uses   : Array Name := #[]
  machine : Array Machine := #[]
  isPrivate : Bool := false
  goes   : Array Goes := #[]
  /-- If its words say why its machine code is right: the claims about that code, and what they say. -/
  claims : Array (Name × String) := #[]

/-! ## The ways through a function -/

def long (s : String) : Bool := 60 < s.length || s.contains '\n'

partial def waysIn (self : Name) (e : Expr) (asks : Array String) (yes : Array String) (out : Array Way) : MetaM (Array Way) := do
  let done : MetaM (Array Way) := do
    let label := if yes.isEmpty then "else" else ", ".intercalate yes.toList
    return out.push { label, asks, gives := ← shown e 80, again := (e.find? (·.isConstOf self)).isSome }
  match e with
  | .mdata _ e => waysIn self e asks yes out
  | .letE n t v b _ => withLetDecl n t v fun x => waysIn self (b.instantiate1 x) asks yes out
  | .lam n t b bi => withLocalDecl n bi t fun x => waysIn self (b.instantiate1 x) asks yes out
  | _ =>
    let args := e.getAppArgs
    let some c := e.getAppFn.constName? | done
    if (c == ``ite || c == ``dite) && args.size == 5 then
      let p ← shown args[1]!
      let out ← waysIn self args[3]! (asks.push p) (yes.push p) out
      return ← waysIn self args[4]! (asks.push (← shown (mkNot args[1]!))) yes out
    let some info ← getMatcherInfo? c | done
    if args.size < info.arity || info.numAlts == 0 then return ← done
    let us := e.getAppFn.constLevels!
    let ci ← getConstInfo c
    let head := args[:info.numParams + 1 + info.numDiscrs].toArray
    let discrs ← (args[info.numParams + 1:info.numParams + 1 + info.numDiscrs].toArray).mapM shown
    let mut type ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) head
    let mut out := out
    for i in [0:info.numAlts] do
      let .forallE _ d b _ := type | break
      let alt := args[info.getFirstAltPos + i]!
      out ← names alt d fun body pats => do
        let pat := ", ".intercalate (← pats.mapM shown).toList
        waysIn self body (asks.push (", ".intercalate discrs.toList ++ " is " ++ pat)) (if info.numAlts == 1 then yes else yes.push pat) out
      type := b
    return out
where
  /-- Go into one line of a `match`, with the names that it has there. -/
  names (alt type : Expr) (k : Expr → Array Expr → MetaM (Array Way)) (n : Nat := 0) : MetaM (Array Way) := do
    match alt.consumeMData, type with
    | .lam x t b bi, .forallE _ _ d _ => withLocalDecl x bi t fun v => names (b.instantiate1 v) (d.instantiate1 v) k (n + 1)
    | alt, .forallE x t d bi => withLocalDecl x bi t fun v => names (mkApp alt v).headBeta (d.instantiate1 v) k (n + 1)
    | alt, r =>
      -- The patterns are what the motive gets.
      let r := r.getAppArgs
      k alt r

/-- The ways through a function, going by Lean's own equation for it. Without a choice, there's nothing to tell apart, and then there are none. -/
def waysOf (f : Name) : MetaM (Array Way) := do
  -- What's too deep for Lean, like a list of a thousand things, has no equation. Then what's written there does.
  let written : MetaM (Array Way) := do lambdaTelescope (← getConstInfoDefn f).value fun _ e => waysIn f e #[] #[] #[]
  let ways ← tryCatchRuntimeEx (do
      let some eq ← getUnfoldEqnFor? f (nonRec := true) | return #[]
      forallTelescope (← getConstInfo eq).type fun _ e => do
        let some (_, _, rhs) := e.eq? | return #[]
        waysIn f rhs #[] #[] #[])
    fun _ => written
  if ways.size < 2 then return #[]
  let mut out := #[]
  let mut seen : Std.HashMap String Nat := {}
  for w in ways, i in [1:ways.size + 1] do
    let label := if long w.label then s!"way {i}" else w.label
    let n := seen.getD label 0 + 1
    seen := seen.insert label n
    out := out.push { w with label := if n == 1 then label else s!"{label} (again{if n == 2 then "" else s!", {n}"})" }
  return out

/-! ## Claims -/

/-- Is this a type of plain values, like numbers? With anything else, an example that Lean makes up says little, and working it out can take forever. -/
partial def isPlain (t : Expr) : Bool :=
  let t := t.consumeMData
  if t.isAppOf ``List || t.isAppOf ``Array || t.isAppOf ``Option || t.isAppOf ``Prod then t.getAppArgs.all isPlain
  else [``Nat, ``Int, ``Bool, ``Char, ``String, ``ByteArray, ``Unit, ``BitVec, ``Fin, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].any t.isAppOf

/-- Values to try for the arguments of a claim, to see that its conditions can hold. -/
def someCase? (type : Expr) : MetaM (Option String) := do
  try
    withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) do
      let mut type := type
      let mut said := #[]
      let mut any := false
      while true do
        let .forallE n d b bi := type | break
        if d.hasLooseBVars then return none
        if ← isProp d then
          let v ← mkDecideProof d
          unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) (← mkDecide d) (mkConst ``Bool.true) do return none
          type := b.instantiate1 v
          any := true
        else
          unless bi.isInstImplicit || isPlain d do return none
          let v ← if d.isConstOf ``Nat then pure (mkNatLit (if bi.isExplicit then 1 else 0)) else if bi.isInstImplicit then synthInstance d else mkAppOptM ``default #[d, none]
          if bi.isExplicit then said := said.push s!"{plainName n} = {← shown (← whnfR v)}"
          type := b.instantiate1 v
      return if any then some (", ".intercalate said.toList) else none
  catch _ => return none

def conditionsOf (type : Expr) (words : Array (String × String) := #[]) : MetaM (Array Condition) :=
  forallTelescope type fun xs _ => xs.filterMapM fun x => do
    let t ← inferType x
    unless ← isProp t do return none
    let says ← shown t
    return some { name := plainName (← x.fvarId!.getUserName), says, words := (words.find? (·.1 == says)).map (·.2) }

/-- Lean's axioms, remembered from one question to the next. -/
abbrev Memo := IO.Ref (Std.HashMap Name (Array Name))

def signature (n : Name) : MetaM String := do
  return (← withOptions (fun o => o.setBool `pp.fullNames false) (PrettyPrinter.ppSignature n)).fmt.pretty 100 |>.replace "✝" ""

def said (m : MessageData) : MetaM String := return (← (← addMessageContext m).toString)

open LeanLean.Compile in
/-- What's proved about the machine code of `f`, for each chip that it has code for. -/
def machineOf (f : Name) (programs : Array LeanLean.Listing.Program) : TermElabM (Array Machine) := do
  let mut out := #[]
  for (chip, computer) in [("x86-64", Command.x64), ("Arm", Command.arm64)] do
    let claim := f ++ computer.names ++ `compiled
    let some info := (← getEnv).find? claim | continue
    let r? ← try some <$> Trusts.readClaim computer claim (some f) catch _ => pure none
    -- `a < 2 ^ 64`: `a` fits in a register
    let mut words := #[]
    let mut trusts := ""
    if let some r := r? then
      trusts ← said r.says
      for m in r.known do
        match (← said m).splitOn "`: " with
        | p :: w :: ws => words := words.push ((p.drop 1).copy, "`: ".intercalate (w :: ws))
        | _ => pure ()
    out := out.push {
      chip, claim, trusts
      says := ← signature claim
      conds := ← conditionsOf info.type words
      cost := ← Costs.costOf? computer f
      axioms := ← collectAxioms claim
      programs := programs.filter fun p => p.function == f && p.arm == (chip == "Arm")
      someCase := ← someCase? info.type }
  return out

/-! ## The text of a file -/

/-- Cut the Lean of a theorem where the proof begins: at the first `:=`, or the first line with a `|`, that isn't inside of brackets. -/
def cutProof (code : String) : String × String := Id.run do
  let cs := code.toList.toArray
  let mut depth : Int := 0
  for i in [0:cs.size] do
    let c := cs[i]!
    if "([{⟨".contains c then depth := depth + 1
    else if ")]}⟩".contains c then depth := depth - 1
    else if depth == 0 && (c == ':' && cs[i + 1]? == some '=' || c == '\n' && cs[i + 1]? == some ' ' && cs[i + 2]? == some ' ' && cs[i + 3]? == some '|') then
      return ((String.ofList (cs[:i].toArray.toList)).trimAsciiEnd.copy, String.ofList (cs[(if c == ':' then i + 2 else i):].toArray.toList) |>.trimAscii.copy)
  return (code, "")

/-- The Lean without the comment above it, and without attributes on lines of their own. -/
def withoutDoc (text : String) : String := Id.run do
  let mut t := text.trimAsciiStart.copy
  if t.startsWith "/--" then
    let parts := t.splitOn "-/"
    let mut depth := 0
    let mut used := 0
    -- A comment inside of the comment has an end of its own.
    for p in parts do
      used := used + 1
      depth := depth + ((p.splitOn "/-").length - 1) - 1
      if depth ≤ 0 then break
    t := ("-/".intercalate (parts.drop used)).trimAsciiStart.copy
  return t

abbrev Files := IO.Ref (Std.HashMap Name (Array String))

def linesOf (files : Files) (folder : System.FilePath) (module : Name) : IO (Array String) := do
  if let some l := (← files.get)[module]? then return l
  let l := (← IO.FS.readFile (modToFilePath folder module "lean")).splitOn "\n" |>.toArray
  files.modify (·.insert module l)
  return l

/-! ## An item -/

/-- What a statement and a proof mention, as things that a person wrote. -/
def mentions (env : Environment) (ours : Name → Bool) (n : Name) (whole : Bool) : Array Name × Array Name := Id.run do
  let some i := env.find? n | return (#[], #[])
  let up (l : Array Name) : Array Name := Id.run do
    let mut out : NameSet := {}
    let mut todo := l.toList
    let mut seen : NameSet := {}
    while true do
      let c :: rest := todo | break
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if !ours c then out := out.insert c; continue
      let o := owner env ours c
      if o == n then
        -- A piece of this very thing: what it mentions, this mentions.
        if c != n then if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then todo := v.getUsedConstants.toList ++ todo
      else if written env o || isMade o then out := out.insert o
      else if let some v := (env.find? o).bind (·.value? (allowOpaque := true)) then todo := v.getUsedConstants.toList ++ todo
    return out.toArray
  let mut direct := i.type.getUsedConstants
  if let .inductInfo v := i then for c in v.ctors do if let some c := env.find? c then direct := direct ++ c.type.getUsedConstants
  let uses := if whole then ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] else #[]
  let says := up direct
  return (says, (up uses).filter (!says.contains ·))

/-- Everything that these go by, as far as it's ours. What only Lean's library uses inside of itself isn't in there. -/
def allUsed (env : Environment) (ours : Name → Bool) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start.toList
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if ours c then if let some i := env.find? c then
      todo := i.type.getUsedConstants.toList ++ (((i.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []) ++ todo
      if let .inductInfo v := i then todo := v.ctors ++ todo
  return seen

/-- The claims that a command proved about the machine code of this function, also if it's one of the pool's, which has a name like `leanCounts.letGo.compiled`. -/
def codeClaims (env : Environment) (ours : Name → Bool) (f : Name) : Array Name :=
  env.header.moduleData.flatMap fun d => d.constNames.filter fun c =>
    (c matches .str _ "compiled" || c matches .str _ "cost_holds") && ours c && ((env.find? c).map (·.type.getUsedConstants.contains f)).getD false

/-- What the entries under a proof name, apart from its steps. The entries inside of one that names a theorem are about the steps of that theorem. -/
partial def goesOf (env : Environment) (ours : Name → Bool) (self : Name) (start : Array Name) (steps : Array Step) (entries : Array Words.Entry) : TermElabM (Array Goes) := do
  let used := allUsed env ours start
  go used steps entries #[]
where
  /-- A name as somebody would write it here. A `private` theorem of the same file counts too. -/
  find (l : String) : TermElabM (Option Name) := do
    if let some (n, _) := (← resolveGlobalName l.toName).find? (·.2.isEmpty) then return some n
    let some k := env.getModuleIdxFor? self | return none
    let mut p := (unmangle self).getPrefix
    while true do
      let n := mkPrivateNameCore env.header.moduleNames[k.toNat]! (p ++ l.toName)
      if env.contains n then return some n
      if p.isAnonymous then break
      p := p.getPrefix
    return none
  go (used : NameSet) (steps : Array Step) (entries : Array Words.Entry) (out : Array Goes) : TermElabM (Array Goes) := do
    let mut out := out
    for e in entries do
      for l in e.labels do unless steps.any (·.label == l) || out.any (·.label == l) do
        let some n ← find l | continue
        let theorem_ := (env.find? n) matches some (.thmInfo _)
        out := out.push { label := l, name := n, used := used.contains n, says := ← signature n, steps := ← if theorem_ && !e.inner.isEmpty then stepsOf n else pure #[] }
      unless e.inner.isEmpty do
        let inner := match steps.find? (·.label == e.label), out.find? (·.label == e.label) with
          | some s, _ => s.inner
          | _, some g => g.steps
          | _, _ => #[]
        out ← go used inner e.inner out
    return out

def kindOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.axiomInfo _) => "axiom"
  | some (.inductInfo _) => if isClass env n then "class" else if isStructure env n then "structure" else "type"
  | some (.opaqueInfo _) => "opaque"
  | _ => "definition"

/-- Is it something that computes, and not only a name for a type or a statement? -/
def isFunction (n : Name) : MetaM Bool := do
  let some (.defnInfo i) := (← getEnv).find? n | return false
  if (Meta.instanceExtension.getState (← getEnv)).instanceNames.contains n then return false
  forallTelescopeReducing i.type fun _ r => return !(← isProp r) && !r.isSort

/-- Read names the way they're read where this stands: with the same namespaces open. Then `Tests.gcd` is just `gcd`. -/
def inPlace {α : Type} (lines : Array String) (n : Name) (upTo : Nat) (k : TermElabM α) : TermElabM α := do
  let opened := (lines[:upTo].toArray.toList.filter (·.startsWith "open ")).flatMap fun l => (((l.splitOn " ").drop 1).takeWhile (· != "in")).map String.toName
  let env ← getEnv
  let inside := (unmangle n).getPrefix
  let mut spaces := []
  let mut p := inside
  while !p.isAnonymous do
    spaces := p :: spaces
    p := p.getPrefix
  -- `open X86` after `open LeanLean` is `LeanLean.X86`.
  let all := opened.flatMap fun o => (o :: (opened ++ spaces).map (· ++ o)).filter env.isNamespace
  withTheReader Core.Context (fun c => { c with currNamespace := inside, openDecls := (all.eraseDups.map (.simple · [])) }) k

def itemOf (files : Files) (folder : System.FilePath) (ours : Name → Bool) (programs : Array LeanLean.Listing.Program) (n : Name) (words : Option String := none) : TermElabM Item := do
  let env ← getEnv
  let some i := env.find? n | throwError "nothing is called {n}"
  let module := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)).getD .anonymous
  let some r := declRangeExt.find? (level := .server) env n | throwError "{n} has no place in a file"
  let lines ← linesOf files folder module
  let text := withoutDoc ("\n".intercalate (lines[r.range.pos.line - 1:r.range.endPos.line].toArray.toList))
  inPlace lines n r.range.pos.line do
  let mut kind := kindOf env n
  if kind == "definition" then
    if (Meta.instanceExtension.getState env).instanceNames.contains n then kind := "instance" else if ← isFunction n then kind := "function"
  let (code, proof) := if kind == "theorem" then cutProof text else (text, "")
  let doc? ← match words with | some w => pure (some w) | none => findDocString? env n
  let (says, uses) := mentions env ours n true
  let theorem_ := kind == "theorem"
  let doc := Words.read (doc?.getD "")
  let steps ← if theorem_ then stepsOf n else pure #[]
  let told := ((doc.part? "Proof").map (·.entries)).getD #[]
  let claims := if theorem_ || told.isEmpty then #[] else codeClaims env ours n
  return {
    goes := ← if told.isEmpty then pure #[] else goesOf env ours n (#[n] ++ claims) steps told
    claims := ← claims.mapM fun c => return (c, ← signature c)
    name := n, kind, module, line := r.selectionRange.pos.line, last := r.range.endPos.line, code, proof, doc, docs := doc?.isSome, isPrivate := isPrivateName n,
    conds := ← if theorem_ then conditionsOf i.type else pure #[]
    someCase := ← if theorem_ then someCase? i.type else pure none
    axioms := ← collectAxioms n
    steps
    ways := ← if kind == "function" then waysOf n else pure #[]
    says, uses
    machine := ← if kind == "function" then machineOf n programs else pure #[] }

end Explorer
