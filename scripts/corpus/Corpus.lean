import Lean
import LeanLean.Compiler.Making
import LeanLean.Compiler.Within
import LeanLean.Programs.X86.MakeProgram
import corpus.Said
open Lean Meta Elab LeanLean.Compile.Command LeanLean.Compile

/-! Tries one ordinary Lean program with `compile_def`. It reads the program the way Lean does, compiles its functions one after the other, and runs what comes out next to what Lean's own compiler makes.
`Corpus/README.md` says how that works, and `corpus.py` runs this for many programs.

    corpus PROGRAM OUT SECONDS [look | say | only=NAME... | no=NAME... | quiet=NAME... | arg=WORD...]

- `SECONDS`: how long each function may take.
- `look`: compile nothing, and only find out what's in the program.
- `say`: compile nothing, and only find out what it prints.
- `only`, `no`: compile just these functions, or all but these.
- `quiet`: don't make up any calls of this function.
- `arg`: a word that the program gets when it starts.

OUT gets one line of JSON for each thing that it finds out. So if something hangs or crashes, the last line says what. -/

namespace Corpus
-- This only tries programs. So a made-up answer in here can't get into a claim, and at worst a program looks like it doesn't compile.
set_option linter.panic false

/-! ## Reading the program -/

/-- `IO` and printing, and what stands there instead. Anything else in `IO` stays, and then the types don't fit any more. So Lean itself says which programs do more than print. -/
def instead : List (Name × Name) := [(`IO, `Said), (`IO.println, `Said.println), (`IO.print, `Said.print), (`IO.eprintln, `Said.println), (`IO.eprint, `Said.print), (`main, `program)]

partial def rewrite (s : Syntax) : Syntax :=
  if s.isOfKind ``Parser.Command.open then s else match s with
  | .ident i raw n pre => match instead.lookup n with
    | some m => .ident i raw m pre
    | none => .ident i raw n pre
  | .node i k args => .node i k (args.map rewrite)
  | s => s

/-- The kind of a declaration, below its modifiers. -/
partial def declKind (cmd : Syntax) : Name :=
  if cmd.isOfKind ``Parser.Command.declaration then cmd[1].getKind
  else if cmd.isOfKind ``Parser.Command.in then declKind cmd[2]
  else cmd.getKind

/-- An `example` turns into something with a name, and without its proof. -/
partial def named (n : Name) (cmd : Syntax) : MacroM (Option Syntax) := do
  if cmd.isOfKind ``Parser.Command.in then return (← named n cmd[2]).map fun c => cmd.setArg 2 c
  let ex := cmd[1]
  let sig := ex[1]
  let some type := sig[1].getOptional? | return none
  let binders : TSyntaxArray ``Parser.Term.bracketedBinder := sig[0].getArgs.filterMap fun b => if b.isOfKind ``Parser.Term.explicitBinder || b.isOfKind ``Parser.Term.implicitBinder || b.isOfKind ``Parser.Term.instBinder then some ⟨b⟩ else none
  let t : Term := ⟨type[1]⟩
  return some (← `(theorem $(mkIdent n) $binders:bracketedBinder* : $t := sorry))

structure Read where
  env    : Environment
  errors : Array (Name × String) := #[]
  tests  : Array Name := #[]
  /-- Does it have something that runs before `main`? -/
  before : Bool := false

/-- Go through the commands one by one. `said` puts `Said` in the place of `IO`, and `proofs` is for a program whose functions need its theorems. -/
unsafe def readAll (env : Environment) (text : String) (start : String.Pos.Raw) (opts : Options) (said proofs : Bool) : IO Read := do
  let ictx := Parser.mkInputContext text "<program>"
  let mut pstate : Parser.ModuleParserState := { pos := start }
  let mut st := Command.mkState env {} opts
  let mut out : Read := { env }
  repeat
    let scope := st.scopes.head!
    let (cmd, p', msgs) := Parser.parseCommand ictx { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } pstate {}
    pstate := p'
    if msgs.hasErrors then out := { out with errors := out.errors.push (`parse, (← msgs.toList.head!.toString)) }
    if Parser.isTerminalCommand cmd then break
    let kind := declKind cmd
    let mut cmd := if said then rewrite cmd else cmd
    if kind == ``Parser.Command.initialize then out := { out with before := true }
    let isProof := kind == ``Parser.Command.theorem
    let isExample := kind == ``Parser.Command.example
    let looks := (toString kind).splitOn "." |>.getLast! |> fun k => ["eval", "check", "print", "guardCmd", "guardExprCmd", "evalBang", "printAxioms", "reduceCmd", "guardMsgsCmd", "printEqns", "grindPattern", "genInjectiveTheorems", "compile_inductive"].contains k
    if looks && kind != ``guardMsgsCmd then continue
    if kind == ``guardMsgsCmd then
      cmd := cmd[cmd.getNumArgs - 1]
      unless declKind cmd == ``Parser.Command.definition do continue
    if isProof && !proofs then continue
    let ctx : Command.Context := { fileName := "<program>", fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
    let test := (`corpusTest).appendIndexAfter (out.tests.size + 1)
    let act : Command.CommandElabM Unit := do
      if isExample then
        let some c ← liftMacroM (named test cmd) | return
        Command.elabCommandTopLevel c
      else Command.elabCommandTopLevel cmd
    let r ← ((act.run ctx).run { st with messages := {} }).toBaseIO
    match r with
    | .ok (_, st') =>
      if isExample then
        if st'.messages.hasErrors || !st'.env.contains test then continue
        out := { out with tests := out.tests.push test }
      else if st'.messages.hasErrors && !isProof then
        for m in st'.messages.toList do if m.severity matches .error then out := { out with errors := out.errors.push (kind, (← m.toString)) }
      st := st'
    | .error e => out := { out with errors := out.errors.push (kind, (← e.toMessageData.toString)) }
  return { out with env := st.env }

/-! ## Which functions -/

/-- The program's own constants, as the program wrote them down. -/
def isOwn (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isNone

/-- Is this something that runs, so not a type, a proof or a proposition? -/
def runs (n : Name) : MetaM Bool := do
  let info ← getConstInfo n
  match info with
  | .defnInfo _ | .opaqueInfo _ => forallTelescopeReducing info.type fun _ t => return !t.isSort && !(← isProp t)
  | _ => return false

/-- Everything of the program's own that `n` uses in the part that runs. -/
partial def reach (n : Name) : StateRefT (Array Name) MetaM Unit := do
  if (← get).contains n || !isOwn (← getEnv) n then return
  let some info := (← getEnv).find? n | return
  unless ← runs n do return
  modify (·.push n)
  let impl := Compiler.mkUnsafeRecName n
  let value? := match (← getEnv).find? impl with
    | some i => i.value? (allowOpaque := true)
    | none => info.value? (allowOpaque := true)
  if let some v := value? then for c in v.getUsedConstants do
    -- `f._unsafe_rec` stands for `f`.
    let c := match Compiler.isUnsafeRecName? c with | some c => c | none => c
    reach c
  -- What Lean runs in its place.
  if let some i := Compiler.getImplementedBy? (← getEnv) n then reach i

/-- Does it get anything when the program runs? -/
def isFunction (n : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo n).type fun xs _ => xs.anyM fun x => do
    let t ← inferType x
    return !(← isProp t) && !(← isTypeFormerType t) && !(← x.fvarId!.getBinderInfo).isInstImplicit

/-- What the program calls it. Lean puts something in front of the name of a `private` function. -/
def shown (n : Name) : String := toString (privateToUserName n)

/-- Written by the program, and not made up by Lean on the way. -/
def isWritten (n : Name) : MetaM Bool := do
  return !(privateToUserName n).isInternalDetail && !(← isMatcher n) && !(← isMadeWithType n)
where isMadeWithType (n : Name) : MetaM Bool := do
  let env ← getEnv
  let .str p s := n | return false
  return isAuxRecursor env n || isNoConfusion env n || (["ctorIdx", "toCtorIdx", "ofNat", "ctorElim", "ctorElimType"].contains s && env.find? p matches some (.inductInfo _))

/-! ## Compiling -/

def calleeIn? (s : String) : Option Name := Id.run do
  unless s.contains "it has no machine code yet. Compile it first" do return none
  return (s.splitOn "'")[1]?.map (·.toName)

/-- `compile_def`, and first for what it calls, where the compiler asks for that. -/
partial def auto (name : Name) (depth : Nat := 0) : TermElabM Name := do
  let mut left := 25
  repeat
    let before ← saveState
    try
      let _ : Size := ⟨64⟩
      -- The claim about one that nobody proved to end is about the calls that do.
      if (← getEnv).contains (name ++ `code) then return name
      if ← Within.compileMaybe x86 (mkIdent (`_root_ ++ name)) name then return name
      let (f, name) ← decided x86 (mkIdent (`_root_ ++ name)) name
      unless (← getEnv).contains (name ++ `code) do compileEither x86 f name
      return name
    catch e =>
      if e.isInterrupt then throw e
      let msg ← e.toMessageData.toString
      before.restore
      match calleeIn? msg with
      | some g => if left == 0 || depth > 12 || g == name then throw e
                  left := left - 1
                  discard <| auto g (depth + 1)
      | none =>
        -- Without an `@&`, the other way is through a pool, and what stops that is what counts.
        if msg.contains "can only borrow those" then
          try
            unless ← Within.compileMaybe x86 (mkIdent (`_root_ ++ name)) name (values := true) do
              let (f, _) ← decided x86 (mkIdent (`_root_ ++ name)) name; compileMaking x86 f
          catch e' => before.restore; throw e'
        throw e
  return name

/-- What this is that nobody can look into. -/
def whatIs (n : Name) : MetaM String := do
  let env ← getEnv
  let n := if env.contains n then n else (env.constants.fold (init := n) fun r c _ => if toString c == toString n then c else r)
  match env.find? n with
  | none => return "unknown"
  | some (.opaqueInfo _) => if env.contains (Compiler.mkUnsafeRecName n) then return "partial" else if isExtern env n then return "C with no meaning" else return "opaque"
  | some (.axiomInfo _) => return "axiom"
  | some (.thmInfo _) => return "proof"
  | some i => if isExtern env n then return "C" else if i.isPartial then return "partial" else if (Compiler.getImplementedBy? env n).isSome then return "another one runs" else return "function"

/-- At one type: `UInt64` for a type, and `Id` for a monad. -/
def atOneType (name : Name) : MetaM (Option Expr) := do
  let info ← getConstInfo name
  let us ← mkFreshLevelMVars info.levelParams.length
  let rec loop (fuel : Nat) (e t : Expr) (k : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
    let .forallE n d b bi := t | k e
    let next (v : Expr) := loop fuel (mkApp e v) (b.instantiate1 v) k
    let d' ← whnfR d
    if d'.isSort then
      if d'.sortLevel! == .zero then withLocalDecl n bi d fun x => do return ← (← next x).mapM fun r => mkLambdaFVars #[x] r
      else if ← isDefEq d' (.sort 1) then next (mkConst ``UInt64) else return none
    else if ← isTypeFormerType d' then
      if ← isDefEq d' (← mkArrow (.sort 1) (.sort 1)) then next (mkConst ``Id [0]) else
      forallTelescopeReducing d' fun xs s => do
        if s.isProp then withLocalDecl n bi d fun x => do return ← (← next x).mapM fun r => mkLambdaFVars #[x] r
        else if ← isDefEq s (.sort 1) then next (← mkLambdaFVars xs (mkConst ``UInt64)) else return none
    else if bi.isInstImplicit then
      match ← trySynthInstance d with
      | .some i => next i
      | _ => return none
    else withLocalDecl n .default d fun x => do return ← (← next x).mapM fun r => mkLambdaFVars #[x] r
  let r ← loop 60 (mkConst name us) (info.instantiateTypeLevelParams us) fun e => return some e
  let some e := r | return none
  let e ← instantiateMVars e
  let e ← instantiateMVars (e.replaceLevel fun | .mvar _ => some .zero | _ => none)
  if e.hasMVar then return none else return some e

def isGeneral (name : Name) : MetaM Bool := do
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do return true
  forallTelescope info.type fun xs _ => xs.anyM fun x => do
    return (← isTypeFormerType (← inferType x)) || (← x.fvarId!.getBinderInfo).isInstImplicit

/-! ## Running -/

/-- Any value, the way it is in a running program. -/
opaque Any : NonemptyType
def Value : Type := Any.type
instance : Nonempty Value := Any.property

@[extern "corpus_say"] opaque say (x : @& Value) (shape : @& String) : String
@[extern "corpus_run"] opaque run (code others : @& ByteArray) (kinds : @& String) (args : @& Array Value) (answer : @& String) : BaseIO String

partial def flatten (e : Expr) : List Expr := match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => flatten a ++ flatten b
  | _ => [e]

/-- How a value of this type goes in and comes out: `n` in a register, `v` in memory, `u` not at all, and `P` with two more behind it for a pair. A proof isn't there when a program runs. -/
partial def shapeOf (type : Expr) : MetaM String := do
  match (← whnfR type).getAppFnArgs with
  | (``LeanLean.At, _) => return "v"
  | (``Prod, #[a, b]) => return "P" ++ (← shapeOf a) ++ (← shapeOf b)
  | (``Unit, _) | (``PUnit, _) => return "u"
  | (``Subtype, #[a, _]) => shapeOf a
  | _ => return "n"

/-- How to call the code of `f`: a shape for each argument, with `d` and `h` for what only a function gets that makes values, and a shape for the answer. The claim about `f` says it. -/
def howToCall (f : Name) : MetaM (Array String × String) := do
  forallTelescope (← getConstInfo (f ++ `compiled)).type fun _ said => do
    let args := said.getAppArgs
    match said.getAppFn.constName? with
    | some ``LeanLean.Returns =>
      return (← (flatten args[args.size - 3]!).toArray.mapM fun x => do shapeOf (← inferType x), ← shapeOf (← inferType args[args.size - 2]!))
    | some ``LeanLean.Makes | some ``LeanLean.MakesAnywhere =>
      let mut out := #[]
      for x in flatten args[args.size - 6]! do
        let name ← if let .fvar id := x then id.getUserName else pure `no
        let type ← inferType x
        if (← whnfR type).isAppOf ``LeanLean.Pool then break
        out := out.push (← if name == `desk then pure "d" else if name == `home then pure "h" else if (← whnf type).isAppOf ``BitVec then pure "v" else shapeOf type)
      return (out, "v")
    | c => throwError "I don't know how to call this: {c}"

/-- Every call of one of these functions in `e` that has nothing open in it. -/
partial def callsIn (fns : Array Name) (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  if !e.hasLooseBVars && !e.hasFVar then if let some c := e.getAppFn.constName? then
    if fns.contains c then
      let type ← whnf (← inferType e)
      unless type.isForall do out := out.push e
  match e with
  | .app f a => return out ++ (← callsArgs f) ++ (← callsIn fns a)
  | .lam _ t b _ | .forallE _ t b _ => return out ++ (← callsIn fns t) ++ (← callsIn fns b)
  | .mdata _ e | .proj _ _ e => return out ++ (← callsIn fns e)
  | _ => return out
where callsArgs : Expr → MetaM (Array Expr)
  | .app f a => return (← callsArgs f) ++ (← callsIn fns a)
  | _ => return #[]

/-! ## Calls that nobody wrote

Most programs don't have a test for each function. So each one also gets a few small values that fit its types. -/

/-- A proof, if Lean can find out by itself that this holds. -/
def proofOf? (p : Expr) : MetaM (Option Expr) := do
  try
    if (← withTransparency .all (whnf (← mkDecide p))).isConstOf ``Bool.true then return some (← mkDecideProof p) else return none
  catch _ => return none

/-- A few values of this type. `deep` says how far to go into a type that has itself inside. If there's none that this can make, it's empty. -/
partial def valuesOf (type : Expr) (deep : Nat := 3) : MetaM (Array Expr) := do
  let type ← whnfR type
  let numbers (ns : List Nat) : MetaM (Array Expr) := ns.toArray.mapM fun n => mkNumeral type n
  match type.getAppFnArgs with
  | (``Nat, _) => return #[3, 0, 1, 2, 7, 4].map (toExpr (α := Nat))
  | (``Int, _) => return #[2, 0, -1, 5, -7, 1].map (toExpr (α := Int))
  | (``UInt8, _) | (``UInt16, _) | (``UInt32, _) | (``UInt64, _) | (``USize, _) => numbers [3, 0, 1, 200, 7, 64]
  | (``Fin, #[n]) =>
    let some n ← getNatValue? (← instantiateMVars (← whnf n)) | return #[]
    if n == 0 then return #[] else numbers ([0, 1, 2, n - 1].filter (· < n)).eraseDups
  | (``Char, _) => return #['a', 'Z', '0', ' ', '(', 'é'].map (toExpr (α := Char))
  | (``String, _) => return #["abc", "", "Hello, World 12", "(())", "z", "3 é"].map (toExpr (α := String))
  | (``List, #[t]) | (``Array, #[t]) =>
    let vs ← if deep == 0 then pure #[] else valuesOf t (deep - 1)
    let some a := vs[0]? | return #[]
    let at' (i : Nat) := vs.getD (i % vs.size) a
    let lists ← [[1, 2, 3], [], [0], [3, 1, 4, 1, 5], [2, 2], [5, 4, 3, 2, 1, 0]].toArray.mapM fun is => mkListLit t (is.map at')
    if type.isAppOf ``List then return lists else lists.mapM fun l => mkAppM ``List.toArray #[l]
  | (``Prod, #[a, b]) => zip (← valuesOf a deep) (← valuesOf b deep)
  | (n, _) =>
    let some (.inductInfo i) := (← getEnv).find? n | return #[]
    if i.numIndices != 0 || (← isProp type) || type.isSort then return #[]
    let us := type.getAppFn.constLevels!
    let mut out := #[]
    for c in i.ctors do
      let start := mkAppN (mkConst c us) (type.getAppArgs.extract 0 i.numParams)
      let own := (← getConstInfoCtor c)
      if deep == 0 && own.numFields > 0 then continue
      -- Three of each kind, and the first ones differ in each of their parts.
      for turn in [0:if own.numFields == 0 then 1 else 3] do
        if let some e ← fill start (← inferType start) turn then unless out.contains e do out := out.push e
    return out
where
  zip (as bs : Array Expr) : MetaM (Array Expr) := do
    if as.isEmpty || bs.isEmpty then return #[]
    (Array.range (max as.size bs.size)).mapM fun i => do mkAppM ``Prod.mk #[as[i % as.size]!, bs[(i + 1) % bs.size]!]
  fill (e t : Expr) (turn : Nat) : MetaM (Option Expr) := do
    let .forallE _ d b _ ← whnfR t | return some e
    if ← isProp d then
      let some p ← proofOf? d | return none
      fill (mkApp e p) (b.instantiate1 p) (turn + 1)
    else
      let vs ← valuesOf d (deep - 1)
      let some v := vs[turn % vs.size]? | return none
      fill (mkApp e v) (b.instantiate1 v) (turn + 1)

/-- A closed value of a type that `α` knows, worked out by Lean. -/
unsafe def workOut (α : Type) (type value : Expr) : MetaM α := do
  let name ← mkFreshUserName `corpusValue
  addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  for m in (← Core.getMessageLog).toList do if m.severity matches .error then throwError m.data
  ofExcept ((← getEnv).evalConst α {} name (checkMeta := false) |>.mapError IO.userError)

/-- Up to eight calls of `f`. -/
def callsOf (f : Name) : MetaM (Array Expr) := do
  let mut out := #[]
  for turn in [0:8] do
    let mut e := mkConst f
    let mut t ← whnf (← inferType e)
    let mut i := 0
    let mut fine := true
    repeat
      let .forallE _ d b _ := t | break
      let v? ← if ← isProp d then proofOf? d else
        let vs ← valuesOf d
        -- Every argument takes its next value with a step of its own, so they don't always go together.
        pure (if vs.isEmpty then none else vs[(turn * (1 + i) + i) % vs.size]?)
      let some v := v? | fine := false; break
      e := mkApp e v
      t ← whnf (b.instantiate1 v)
      i := i + 1
    if fine && i > 0 && !out.contains e then out := out.push e
  return out

/-- What the claim about `f` asks for first, and what isn't true for this call: a number that doesn't fit, for example. Then the claim says nothing about the call, and the code may do anything.
What it asks about memory doesn't count here, because that's about the pool, and there's plenty of room in it. -/
unsafe def outside (compiled : Name) (call : Expr) : MetaM (Option String) := do
  let (asks, _, said) ← forallMetaTelescope (← getConstInfo (compiled ++ `compiled)).type
  let args := said.getAppArgs
  let answer := args[args.size - if said.isAppOf ``LeanLean.Returns then 2 else 5]!
  unless ← isDefEq answer call do return none
  for ask in asks do
    let p ← instantiateMVars (← inferType ask)
    if p.hasExprMVar || !(← isProp p) then continue
    let some yes ← (try some <$> mkDecide p catch _ => pure none) | continue
    -- How deep a value goes is a function that only proofs use, so Lean's compiler doesn't have it. Then this takes Lean's rules, one step after the other.
    let no ← try pure !(← workOut Bool (mkConst ``Bool) yes) catch _ => pure ((← withTransparency .all (whnf yes)).isConstOf ``Bool.false)
    if no then return toString (← ppExpr p)
  return none

unsafe def valueOf (e : Expr) : MetaM Value := do workOut Value (← inferType e) e

/-- One call through both compilers: what Lean's says, and what ours says. In between it calls `next`. So if one of the two never ends, everybody can see which one. -/
unsafe def tryCall (e : Expr) (next : IO Unit) : MetaM (String × String) := do
  let some f := e.getAppFn.constName? | throwError "this isn't a call"
  let isDecided := (← getEnv).contains (f ++ `decided ++ `code)
  let compiled := if isDecided then f ++ `decided else f
  let (kinds, answer) ← howToCall compiled
  let mut args := #[]
  for a in e.getAppArgs do
    let t ← inferType a
    if (← isProp t) || (← isTypeFormerType t) then continue
    args := args.push (← valueOf a)
  if (kinds.filter fun k => k != "d" && k != "h").size != args.size then throwError "{kinds} doesn't fit {args.size} arguments"
  let bytes (n : Name) : MetaM ByteArray := do return ((← bytesOf n).map fun b => UInt8.ofNat b.toNat).toByteArray
  let makes := if (← getEnv).contains (compiled ++ `run ++ `making) then compiled ++ `run else compiled
  let block := makes ++ `making ++ `block
  let others ← if (← getEnv).contains block then bytes block else pure .empty
  let lean := say (← valueOf e) answer
  if lean.isEmpty then throwError "Lean gives no answer"
  next
  let ours ← run (← bytes (compiled ++ `code)) others (String.join kinds.toList) args answer
  return (lean, ours)

/-! ## The report -/

def shorten (s : String) : String := (s.take 1200).toString

def runMeta {α : Type} (env : Environment) (tk : Option IO.CancelToken) (x : TermElabM α) : EIO Exception (α × Environment) := do
  let opts : Options := ((({} : Options).setBool `Elab.async false).set `maxRecDepth (4000 : Nat)).setBool `linter.all false
  let ctx : Core.Context := { fileName := "corpus", fileMap := default, options := opts, maxRecDepth := 4000, maxHeartbeats := 0, cancelTk? := tk }
  let (((r, _), _), st) ← ((x.run {}).run {}).run ctx { env }
  return (r, st.env)

/-- With a limit on the time. If it works, the rest starts from what it made. -/
def limited (env : Environment) (secs : Nat) (x : TermElabM String) : IO (String × Environment × Nat) := do
  let t0 ← IO.monoMsNow
  let tk ← IO.CancelToken.new
  let over ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) do
    for _ in [0:secs * 10] do
      IO.sleep 100
      if ← over.get then return
    tk.set
  let r ← (runMeta env (some tk) x).toBaseIO
  over.set true
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok (r, env) => return (r, env, ms)
  | .error e =>
    let mut said ← e.toMessageData.toString
    if said.startsWith "I can't look into '" then
      match ← (runMeta env none (liftM (whatIs (((said.drop 19).toString.splitOn "'.")[0]!.toName)))).toBaseIO with
      | .ok (w, _) => said := s!"[{w}] " ++ said
      | .error _ => pure ()
    return (if e.isInterrupt then "too slow" else shorten said, env, ms)

unsafe def main (args : List String) : IO UInt32 := do
  let file :: out :: secs :: more := args | throw <| .userError "corpus PROGRAM OUT SECONDS [...]. The top of scripts/corpus/Corpus.lean says more."
  initSearchPath (← findSysroot) ((← IO.getEnv "LEAN_PATH").map (System.SearchPath.parse) |>.getD [])
  enableInitializersExecution
  let h ← IO.FS.Handle.mk out .write
  let put (j : Json) : IO Unit := do h.putStrLn j.compress; h.flush
  let text ← IO.FS.readFile file
  let ictx := Parser.mkInputContext text file
  let (header, pstate, _) ← Parser.parseHeader ictx
  let imports := (Elab.headerToImports header).map fun i => ({ module := i.module } : Import)
  let opts : Options := (({} : Options).setBool `Elab.async false).setBool `linter.all false
  let base ← importModules (imports ++ #[{ module := `LeanLean }, { module := `corpus.Said }]) {} (loadExts := true)
  let ways := [(true, false), (true, true), (false, false), (false, true)]
  let mut found : Option (Read × Bool × Bool) := none
  let mut said : Array (Name × String) := #[]
  for (s, p) in ways do
    let r ← readAll base text pstate.pos opts s p
    if r.errors.isEmpty then found := some (r, s, p); break
    if s && p then said := r.errors
    if !s && p then found := some (r, s, p)
  let some (r, isSaid, proofs) := found | return 1
  put <| Json.mkObj [("file", file), ("pure", isSaid), ("proofs", proofs), ("errors", toJson (r.errors.map fun (k, e) => s!"{k}: {shorten e}")), ("said errors", toJson (said.map fun (k, e) => s!"{k}: {shorten e}"))]
  let mut env := r.env
  -- Where it begins: `main`, or what the tests call.
  let find : MetaM (Array Name × Array Name × Array String × Array Name) := do
    let mut roots := #[]
    let start := if isSaid then `program else `main
    if (← getEnv).contains start && isOwn (← getEnv) start then roots := #[start]
    else
      for t in r.tests do for c in (← getConstInfo t).type.getUsedConstants do
        if isOwn (← getEnv) c && (← runs c) && !roots.contains c then roots := roots.push c
      if roots.isEmpty then
        let mut all := #[]
        for (c, _) in (← getEnv).constants.map₂.toList.reverse do if (← isWritten c) && (← runs c) then all := all.push c
        roots := all
    let ((), rs) ← (roots.forM reach).run #[]
    -- What makes a program one that isn't pure, though Lean's types don't say so.
    let mut odd : Array String := if r.before then #["something runs before `main`"] else #[]
    let env ← getEnv
    for n in rs do
      let info ← getConstInfo n
      -- Every type gets these from Lean itself.
      if n.toString.endsWith "ctorIdx" || n.toString.endsWith "ctorIdx._impl" then continue
      if info.isUnsafe && (Compiler.isUnsafeRecName? n).isNone then odd := odd.push s!"unsafe: {n}"
      if isExtern env n then odd := odd.push s!"C: {n}"
      if (Compiler.getImplementedBy? env n).isSome then odd := odd.push s!"implemented_by: {n}"
      for c in info.getUsedConstantsAsSet do
        let s := toString c
        if s.startsWith "Task." || s.startsWith "IO.Promise" || s == "BaseIO.asTask" then odd := odd.push s!"threads: {n} uses {c}"
        if s.startsWith "dbg" || s.startsWith "ptrAddr" || s.startsWith "ptrEq" || s.startsWith "withPtr" || s.startsWith "Runtime." || s == "withIsExclusive" || s == "unsafeIO" || s == "unsafeBaseIO" then odd := odd.push s!"looks at how it runs: {n} uses {c}"
    let closed ← r.tests.filterM fun t => return !(← getConstInfo t).type.isForall
    return (roots, ← rs.filterM (fun n => return (← isWritten n) && (← isFunction n)), odd, closed)
  let ((roots, fns, odd, closed), _) ← match ← (runMeta env none (liftM find)).toBaseIO with
    | .ok r => pure r
    | .error e => throw <| .userError (← e.toMessageData.toString)
  -- What each of them uses from Lean's own library.
  let uses := fns.map fun n => (shown n, toJson <| match env.find? n with
    | some i => ((i.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]).filter (fun c => !isOwn env c && !c.isInternalDetail) |>.map toString
    | none => #[])
  put <| Json.mkObj [("uses", Json.mkObj uses.toList), ("roots", toJson (roots.map shown)), ("functions", toJson (fns.map shown)), ("odd", toJson odd)]
  if more.contains "look" || !isSaid || !odd.isEmpty then
    put <| Json.mkObj [("done", true)]
    return 0
  let only := more.filterMap fun a => (a.dropPrefix? "only=").map (·.toString)
  let wants (n : String) : Bool := !more.contains ("no=" ++ n) && !more.contains "say" && (only.isEmpty || only.contains n)
  for n in fns.reverse do
    if roots.contains n && (n == `main || n == `program) then continue
    unless wants (shown n) do continue
    put <| Json.mkObj [("n", shown n), ("start", true)]
    let (r, env', ms) ← limited env secs.toNat! do
      let general ← isGeneral n
      let mut target := n
      if general then
        let some e ← (try atOneType n catch _ => pure none) | return "no one type"
        target := `corpusAt ++ n
        addAndCompile (.defnDecl { name := target, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }) (logCompileErrors := false)
        enableRealizationsForConst target
      discard <| auto target
      return if general then "ok, at one type" else "ok"
    env := env'
    put <| Json.mkObj [("n", shown n), ("r", r), ("ms", ms)]
  -- What the program says with an empty text at the start, as a function that gets the words of the command.
  let hasMain := roots == #[`program]
  if hasMain then
    match ← (runMeta env none (do
      let type := (← getConstInfo `program).type
      let value ← withLocalDeclD `args (mkApp (mkConst ``List [0]) (mkConst ``String)) fun args => do
        let m := if type.isForall then mkApp (mkConst `program) args else mkConst `program
        mkLambdaFVars #[args] (← mkAppM ``Said.all #[m])
      let value ← instantiateMVars value
      addAndCompile (.defnDecl { name := `said, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }) (logCompileErrors := false)
      enableRealizationsForConst `said)).toBaseIO with
    | .ok (_, env') => env := env'
    | .error e => throw <| .userError (← e.toMessageData.toString)
  if hasMain && wants "main" then
    put <| Json.mkObj [("n", "main"), ("start", true)]
    let (r, env', ms) ← limited env secs.toNat! (do discard <| auto `said; return "ok")
    env := env'
    put <| Json.mkObj [("n", "main"), ("r", r), ("ms", ms)]
  -- The calls that the program's own tests make, and then some more.
  let compiledNow (n : Name) : Bool := env.contains (n ++ `code) || env.contains (n ++ `decided ++ `code)
  let at' (n : Name) : Name := if compiledNow n then n else `corpusAt ++ n
  let fnsNow := (fns.map at').filter compiledNow
  let calls ← match ← (runMeta env none (do
      let mut out := #[]
      for t in closed do for c in ← callsIn fnsNow (← getConstInfo t).type do unless out.any (·.1 == c) do out := out.push (c, false)
      if hasMain && (compiledNow `said || more.contains "say") then out := out.push (mkApp (mkConst `said) (toExpr (more.filterMap fun a => (a.dropPrefix? "arg=").map (·.toString))), false)
      for f in fnsNow do
        if more.contains s!"quiet={shown f}" then continue
        for c in ← callsOf f do unless out.any (·.1 == c) do out := out.push (c, true)
      return out)).toBaseIO with
    | .ok r => pure r.1
    | .error e => throw <| .userError (← e.toMessageData.toString)
  for (c, made) in calls do
    let f := c.getAppFn.constName?.getD .anonymous
    let name := if let `corpusAt := f.getRoot then shown (f.replacePrefix `corpusAt .anonymous) else shown f
    let text ← match ← (runMeta env none (return toString (← ppExpr c))).toBaseIO with | .ok (t, _) => pure t | .error _ => pure ""
    let about : List (String × Json) := [("call", Json.str name), ("text", .str (shorten text)), ("made", .bool made)]
    put <| Json.mkObj (("start", .str "Lean") :: about)
    let r ← (runMeta env none (do
      if compiledNow f then
        if let some p ← outside (if (← getEnv).contains (f ++ `decided ++ `code) then f ++ `decided else f) c then throwError "The claim asks for this first, and it isn't so: {p}"
        tryCall c (put <| Json.mkObj (("start", .str "ours") :: about))
      else
        let lean := say (← valueOf c) "v"
        return (lean, lean))).toBaseIO
    match r with
    | .ok ((lean, ours), _) => put <| Json.mkObj (about ++ [("same", .bool (lean == ours)), ("lean", .str (if lean.length < 3000 || name == "said" then lean else shorten lean)), ("ours", .str (if ours == lean then "" else shorten ours))])
    | .error e => put <| Json.mkObj (about ++ [("no answer", .str (shorten (← e.toMessageData.toString)))])
  put <| Json.mkObj [("done", true)]
  return 0

end Corpus

unsafe def main := Corpus.main
