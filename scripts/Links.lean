import LeanLean.Compiler.Compile

/-! What uses what in LeanLean, read out of the compiled library. `site/make.py` runs it for the map on the site, once `lake build` is done:

    lake env lean --run scripts/Links.lean MODULE... > links.json

It goes over every constant in those modules and writes, for each one that a person wrote, what its statement and its proof mention directly. What Lean makes by itself
(helpers of a `match`, constructors, projections, parts of a proof) counts for the thing that it was made for. For everything from Lean's own library, it says only which axioms it rests on. -/

open Lean

-- This only writes down what's there, and no claim is built from it.
set_option linter.panic false

def unmangle (n : Name) : Name := (privateToUserName? n).getD n

/-- What our own commands add next to a function `f`: the program in the middle `f._program`, the bytes `f.code` and the proof `f.compiled`, sometimes `f.keeps`, the costs `f.cost` with their proof `f.cost_holds`, the same with `arm` in between, and
`f.native` for normal Lean programs. They have no place in a file of their own. -/
def isMade (n : Name) : Bool := match n with
  | .str p "code" | .str p "compiled" | .str p "_program" | .str p "native" | .str p "keeps" | .str p "cost" | .str p "cost_holds" => !p.isAnonymous
  | _ => false

def written (env : Environment) (n : Name) : Bool := (declRangeExt.find? (level := .server) env n).isSome && !(unmangle n).isInternalDetail

/-- The thing that a person wrote and that this constant belongs to. If there's none, it's the constant itself, and whoever reads this output looks through it. -/
partial def owner (env : Environment) (ours : Name → Bool) (n : Name) : Name := Id.run do
  if let some (.ctorInfo c) := env.find? n then return owner env ours c.induct
  if let some i := env.getProjectionFnInfo? n then return owner env ours i.ctorName
  if written env n || isMade n then return n
  match n with
  | .str (.str p "_program") _ | .str (.str p "code") _ | .str p "linked" | .str p "anywhere" => if ours (.str p "compiled") then return .str p "compiled"
  | .str p "native_eq" => if ours (.str p "native") then return .str p "native"
  | _ => pure ()
  let mut p := (unmangle n).getPrefix
  while !p.isAnonymous do
    -- the same name, for something that only its own file can see
    let hidden := match env.getModuleIdxFor? n with | some m => mkPrivateNameCore env.header.moduleNames[m]! p | none => p
    for q in [p, hidden] do
      if env.contains q && ours q then return owner env ours q
    p := p.getPrefix
  return n

/-! # What the compiler made

The site's explorer shows the machine code of each compiled function next to the function itself, and which part made which instructions. All of it is read out of the compiled library:

- **From a step to its instructions:** `f._program` is the function in the small language of the middle, and the compiler's own rules say which instructions each step becomes. `lines` goes through them once more and keeps the
  number of the step. What comes out has to be the proved bytes, one by one, or this ends with an error.
- **From the function to a step:** the proof of the claim says, for each question and each number in the middle, which Lean term it stands for. If the function has a term that Lean takes for the same one, the two belong together. If
  it has none, or more than one, the page says nothing about it. -/

namespace Listing
open Meta LeanLean LeanLean.Compile

/-- One instruction, the step that it was made for, and the byte where it starts. -/
structure Line (I : Type) where
  step  : Nat
  at_   : Nat
  instr : I

/-- The same walk as `Pieces.treeCode`, but each instruction keeps the number of its step. A step that only says what isn't needed any more, or puts something away, has the number of the one after it. This gives back the
instructions, the byte after them and the next free number. -/
def lines (P : Pieces) (start : Option Nat → Nat) (F : Frame) : (off g : Nat) → Live → Tree → (step : Nat) → Array (Line P.Instr) × Nat × Nat
  | off, g, l, .step (.forget keep) rest, k =>
    let (a, off) := put k off (P.pack (F.regs P.limits) l.regs 0 keep)
    let (b, off, k) := lines P start F off g { l with regs := keep } rest k
    (a ++ b, off, k)
  | off, g, l, .step (.save i at_) rest, k =>
    let (a, off) := put k off [P.storeSp (F.homes P.limits + at_) (P.work (F.regs P.limits) (l.regs.idxOf i))]
    let (b, off, k) := lines P start F off g { l with put := l.put.set at_ (some i) } rest k
    (a ++ b, off, k)
  | off, g, l, .step s rest, k =>
    let (a, off) := put k off (P.stepCode start (F.regs P.limits) off l.regs.length (s.at_ P.limits F l))
    let (b, off, k) := lines P start F off (s.after g) (s.live l g) rest (k + 1)
    (a ++ b, off, k)
  | off, g, l, .choose c yes no, k =>
    let (a, here) := put k off (P.condCode (F.regs P.limits) l.regs.length (c.at_ P.limits F l))
    let from_ := here + P.skipLength
    let (first, next, k') := lines P start F from_ g l yes (k + 1)
    let (skip, _) := put k here [P.skip c.isSame (next - from_)]
    let (b, off, k'') := lines P start F next g l no k'
    (a ++ skip ++ first ++ b, off, k'')
  | off, _, l, .done answer, k =>
    let (a, off) := put k off (P.answerCode (F.regs P.limits) l.regs.length (answer.map (·.at_ P.limits F l)) ++ (P.raise F ++ [P.ret]))
    (a, off, k + 1)
  | off, _, l, .again args, k =>
    let (a, off) := put k off (P.startOver F l args)
    let (b, off) := put k off [P.jump 0 off]
    (a ++ b, off, k + 1)
where
  put (k off : Nat) (is : List P.Instr) : Array (Line P.Instr) × Nat := is.foldl (fun (a, off) i => (a.push ⟨k, off, i⟩, off + (P.bytes i).length)) (#[], off)

/-- The whole function. Before its first step, it may take a part of the stack for itself, and that goes with the first step. -/
def allLines (P : Pieces) (start : Option Nat → Nat) (F : Frame) (t : Tree) : Array (Line P.Instr) :=
  let (a, off) := lines.put P 0 0 (P.enter F)
  a ++ (lines P start F off 0 F.start t 0).1

/-! ## Reading a program back

A program stands in the library as a term that nothing can run. This takes the term apart. -/

def nat? (e : Expr) : Option Nat := match e with
  | .lit (.natVal n) => some n
  | _ => e.nat?

partial def list? {α : Type} (f : Expr → Option α) (e : Expr) : Option (List α) := match e.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, a, l]) => return (← f a) :: (← list? f l)
  | _ => none

def option? {α : Type} (f : Expr → Option α) (e : Expr) : Option (Option α) := match e.getAppFnArgs with
  | (``Option.none, _) => some none
  | (``Option.some, #[_, a]) => return some (← f a)
  | _ => none

def op? (e : Expr) : Option Op := match e.constName? with
  | some ``Op.add => some .add | some ``Op.sub => some .sub | some ``Op.mul => some .mul | some ``Op.div => some .div | some ``Op.mod => some .mod
  | some ``Op.and => some .and | some ``Op.or => some .or | some ``Op.xor => some .xor | some ``Op.shl => some .shl | some ``Op.shr => some .shr
  | _ => none

partial def num? (e : Expr) : Option Num := match e.getAppFnArgs with
  | (``Num.arg, #[i]) => return .arg (← nat? i)
  | (``Num.got, #[k]) => return .got (← nat? k)
  | (``Num.lit, #[n]) => return .lit (← nat? n)
  | (``Num.two, #[op, a, b]) => return .two (← op? op) (← num? a) (← num? b)
  | (``Num.byte, #[a]) => return .byte (← num? a)
  | (``Num.not, #[a]) => return .not (← num? a)
  | _ => none

def place? (e : Expr) : Option Place := match e.getAppFnArgs with
  | (``Place.mk, #[b, o]) => return ⟨← num? b, ← option? nat? o⟩
  | _ => none

def step? (e : Expr) : Option Step := match e.getAppFnArgs with
  | (``Step.load, #[p]) => return .load (← place? p)
  | (``Step.store, #[p, v]) => return .store (← place? p) (← num? v)
  | (``Step.loadWord, #[p]) => return .loadWord (← place? p)
  | (``Step.storeWord, #[p, v]) => return .storeWord (← place? p) (← num? v)
  | (``Step.call, #[f, as, kept, info]) => return .call (← option? nat? f) (← list? num? as) (← nat? kept) (← nat? info)
  | (``Step.note, #[v]) => return .note (← num? v)
  | (``Step.forget, #[l]) => return .forget (← list? nat? l)
  | (``Step.save, #[k, i]) => return .save (← nat? k) (← nat? i)
  | _ => none

def cond? (e : Expr) : Option Cond := match e.getAppFnArgs with
  | (``Cond.same, #[a, b]) => return .same (← num? a) (← num? b)
  | (``Cond.below, #[a, b]) => return .below (← num? a) (← num? b)
  | _ => none

partial def tree? (e : Expr) : Option Tree := match e.getAppFnArgs with
  | (``Tree.step, #[s, rest]) => return .step (← step? s) (← tree? rest)
  | (``Tree.choose, #[c, yes, no]) => return .choose (← cond? c) (← tree? yes) (← tree? no)
  | (``Tree.done, #[l]) => return .done (← list? num? l)
  | (``Tree.again, #[l]) => return .again (← list? num? l)
  | _ => none

def frame? (e : Expr) : Option Frame := match e.getAppFnArgs with
  | (``Frame.mk, #[count, slots]) => return ⟨← nat? count, ← option? nat? slots⟩
  | _ => none

/-- How many numbers the argument of a program has and what it keeps on the stack, and its tree. -/
def whole? (env : Environment) (program : Name) : Option (Frame × Tree) := do
  match (← (← env.find? program).value?).getForallBody.getLambdaBody.getAppFnArgs with
  | (``Whole.mk, #[_, frame, _, _, _, _]) => return (← frame? frame, ← tree? (← (← env.find? (program ++ `tree)).value?))
  | _ => none

/-! ## What the proof says about each step -/

/-- One way through the function: the answers to its questions, the way they are in the tree, each with the question that the function asks and the answer to that one. Then what every thing on the way is, what
comes of it, and the numbers that the argument is made of. -/
structure Way where
  asked : Array (Bool × Expr × Bool)
  gots  : Array Expr
  ends  : Expr
  words : Expr

partial def items (e : Expr) (out : Array Expr := #[]) : Array Expr := match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => items l (out.push a)
  | _ => out

/-- Go through the proof, and call `k` for each way, with the function's arguments in place. -/
partial def ways (e : Expr) (asked : Array (Expr × Bool)) (k : Way → MetaM Unit) : MetaM Unit := do
  let here (e : Expr) := (e.find? (·.isAppOf ``Pieces.Way.of)).isSome
  match e.getAppFnArgs with
  | (``Classical.byCases, #[p, _, yes, no]) =>
    ways yes (asked.push (p, true)) k
    ways no (asked.push (p, false)) k
  | _ => match e with
    | .lam n d b bi => withLocalDecl n bi d fun x => ways (b.instantiate1 x) asked k
    | .mdata _ e => ways e asked k
    | .letE n t v b _ => withLetDecl n t v fun x => ways (b.instantiate1 x) asked k
    | _ =>
      if (e.find? fun e => e.isAppOf ``Classical.byCases || e.isLambda && here e).isNone then if let some w := e.find? (·.isAppOf ``Pieces.Way.of) then
        let a := w.getAppArgs
        let takes := a[12]!.getAppArgs
        let ends := match e.find? (·.isAppOf ``Pieces.Way.done), e.find? (·.isAppOf ``Pieces.Way.again) with
          | some d, _ => d.getArg! 9
          | _, some d => d.getArg! 12
          | _, _ => mkConst ``Unit
        return ← k { asked := ((items takes[4]!).zip asked).map fun (a, q, y) => (a.isConstOf ``Bool.true, q, y), gots := items a[6]!, ends, words := takes[1]! }
      for x in e.getAppArgs do if here x then ways x asked k

/-! ## The function as it's written -/

/-- A piece of the source with what it means to Lean: a term, as a function of the names in it. `mine` says which of those are the function's own arguments. The others are names that a pattern brings in. -/
structure Term where
  from_ : String.Pos.Raw
  to    : String.Pos.Raw
  term  : Expr
  names : Array (Name × FVarId × Bool)

abbrev Span := String.Pos.Raw × String.Pos.Raw

/-- A place where the function can end, and the questions of each `if` on the way there, with their answers. `sure` is no if there's a `match` on the way, because that asks in its own way. -/
structure Tail where
  span : Span
  way  : Array (Span × Bool) := #[]
  sure : Bool := true

/-- Where a name from a pattern comes from: the piece that the `match` looks at, and the way into it, as constructors with the number of the field. For `n + 2` that's `succ`, twice. -/
structure Origin where
  root : Span
  path : List (Name × Nat)

structure Source where
  terms : Array Term := #[]
  origins : Std.HashMap Name Origin := {}
  tails : Array Tail := #[]
  /-- Each `match`, from its first letter to the `with`, the pieces that it looks at, and the patterns of each line. -/
  matches_ : Array (Span × Array Span × Array (Array Syntax)) := #[]
  deriving Inhabited

def spanOf? (s : Syntax) : Option Span := return (← s.getPos? true, ← s.getTailPos? true)

/-- Where a function can end. -/
partial def tailsOf (s : Syntax) (t : Tail) : Array Tail := Id.run do
  let k := s.getKind
  let branch (c : Syntax) (yes no : Syntax) : Array Tail :=
    let way (b : Bool) := match spanOf? c with | some c => { t with way := t.way.push (c, b) } | none => { t with sure := false }
    tailsOf yes (way true) ++ tailsOf no (way false)
  if k == ``termIfThenElse then return branch s[1] s[3] s[5]
  if k == ``termDepIfThenElse then return branch s[3] s[5] s[7]
  if k == ``Parser.Term.match then return arms s[5]
  if k == ``Parser.Term.matchAlts then return arms s
  if k == ``Parser.Term.matchAltsWhereDecls then return arms s[0]
  if k == ``Parser.Term.paren then return tailsOf s[1] t
  -- A `do` block with one `return`, at its end.
  let returns := count s
  if k == ``Parser.Term.app && s[1].getArgs.back?.any (·.isOfKind ``Parser.Term.do) && returns == 1 then
    if let some last := (s[1].getArgs.back!)[1][0].getArgs.back? then if last[0].isOfKind ``Parser.Term.doReturn then if let some span := spanOf? last[0] then return #[{ t with span }]
  if [``Parser.Term.let, ``Parser.Term.have].contains k then return tailsOf s[s.getNumArgs - 1] t
  if k == ``Parser.Term.fun && s[1].getKind == ``Parser.Term.basicFun then return tailsOf s[1][3] t
  let some span := spanOf? s | return #[]
  return #[{ t with span }]
where
  count (s : Syntax) : Nat := s.getArgs.foldl (init := if s.isOfKind ``Parser.Term.doReturn then 1 else 0) fun n a => n + count a
  arms (s : Syntax) : Array Tail := s[0].getArgs.flatMap fun a => tailsOf a[3] { t with sure := false }

partial def matchesOf (s : Syntax) (out : Array (Span × Array Span × Array (Array Syntax)) := #[]) : Array (Span × Array Span × Array (Array Syntax)) := Id.run do
  let mut out := out
  if s.isOfKind ``Parser.Term.match then
    if let (some a, some b) := (s[0].getPos? true, s[4].getTailPos? true) then
      -- `| p, q | p', q' => …` is one line with two times two patterns.
      out := out.push ((a, b), s[3].getSepArgs.filterMap fun d => spanOf? d[1], s[5][0].getArgs.flatMap fun a => a[1].getSepArgs.map (·.getSepArgs))
  for a in s.getArgs do out := matchesOf a out
  return out

/-- Where the names in a pattern come from. `head` says which constructor a word is, and `name` which thing in Lean's proofs. -/
partial def originsIn (env : Environment) (head : Span → Option Name) (name : Span → Option FVarId) (p : Syntax) (o : Origin) : Array (Name × Origin) := Id.run do
  let into (c : Name) (l : List (Nat × Syntax)) := (l.toArray.flatMap fun (i, p) => originsIn env head name p { o with path := o.path ++ [(c, i)] })
  if p.isOfKind ``Parser.Term.paren then return originsIn env head name p[1] o
  if p.isOfKind ``Parser.Term.app then
    let some c := (spanOf? p[0]).bind head | return #[]
    let some (.ctorInfo info) := env.find? c | return #[]
    -- Only the fields that you write down.
    let mut fields := []
    let mut t := info.type
    let mut i := 0
    while true do
      let .forallE _ _ b bi := t | break
      if info.numParams ≤ i && bi.isExplicit then fields := fields ++ [i - info.numParams]
      t := b
      i := i + 1
    return into c (fields.zip p[1].getArgs.toList)
  if p.isOfKind `«term_::_» then return into ``List.cons [(0, p[0]), (1, p[2])]
  if p.isOfKind `«term_+_» then
    let some k := p[2].isNatLit? | return #[]
    return originsIn env head name p[0] { o with path := o.path ++ [(``Nat.succ, k)] }
  if p.isOfKind ``Parser.Term.tuple then
    if let #[b] := p[2].getSepArgs then return into ``Prod.mk [(0, p[1][0]), (1, b)]
  if p.isIdent then if let some x := (spanOf? p).bind name then return #[(x.name, o)]
  return #[]

/-- All the terms that Lean saw in a definition. -/
def termsOf (trees : PersistentArray Elab.InfoTree) (body : Span) : IO (Array Term × Std.HashMap (Nat × Nat) FVarId) := do
  let mut found := #[]
  let mut names : Std.HashMap (Nat × Nat) FVarId := {}
  -- The function's own arguments are the names that are there for the largest term. A pattern can bring in a new thing with an old name.
  let mut widest : Nat × FVarIdSet := (0, {})
  for t in trees do
    widest := t.foldInfo (init := widest) fun _ info best => Id.run do
      let .ofTermInfo i := info | return best
      let some (a, b) := spanOf? i.stx | return best
      if i.isBinder || a < body.1 || body.2 < b || b.byteIdx - a.byteIdx ≤ best.1 then return best
      return (b.byteIdx - a.byteIdx, i.lctx.foldl (init := {}) fun s d => s.insert d.fvarId)
    names := t.foldInfo (init := names) fun _ info names => Id.run do
      let .ofTermInfo i := info | return names
      let (some (a, b), .fvar x) := (spanOf? i.stx, i.expr) | return names
      return if i.isBinder then names.insert (a.byteIdx, b.byteIdx) x else names
  let args := widest.2
  for t in trees do
    found := found ++ (← t.foldInfo (init := (pure #[] : IO (Array Term))) fun ctx info out => do
      let out ← out
      let .ofTermInfo i := info | return out
      let some (a, b) := spanOf? i.stx | return out
      if i.isBinder || a < body.1 || body.2 < b then return out
      try
        ctx.runMetaM i.lctx do
          let mut e ← instantiateMVars i.expr
          if e.hasExprMVar || e.hasSyntheticSorry then return out
          -- A name for something on the way stands for that thing.
          for _ in [0:20] do
            let e' := e.replace fun | .fvar x => (i.lctx.find? x).bind (·.value?) | _ => none
            if e' == e then break
            e := (← instantiateMVars e').headBeta
          let own := (i.lctx.foldl (init := #[]) fun l d => if d.isImplementationDetail then l else l.push d.fvarId)
          let xs := own.filter fun x => (e.find? (· == .fvar x)).isSome
          if e.hasAnyFVar (!xs.contains ·) then return out
          let names ← xs.mapM fun x => return (← x.getUserName, x, args.contains x)
          return out.push { from_ := a, to := b, term := ← mkLambdaFVars (xs.map .fvar) e, names }
      catch _ => return out)
  return (found, names)

/-- One more command, in this file. A mistake in it changes nothing. -/
def after (input : Parser.InputContext) (c : Syntax) (s : Elab.Command.State) : IO Elab.Command.State := do
  let ctx : Elab.Command.Context := { fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  match ← ((Elab.Command.elabCommandTopLevel c).run ctx |>.run s).toBaseIO with
  | .ok (_, s) => return s
  | .error _ => return s

def around : List Name := [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open, ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.set_option]

/-- Add only these definitions of a file, with only these namespaces open. -/
def definitionsOf (env : Environment) (path : String) (opened wanted : List Name) : IO Environment := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path
  let (_, state, _) ← Parser.parseHeader input
  let mut state := state
  let mut s := Elab.Command.mkState env {} {}
  s := { s with scopes := s.scopes.map ({ · with openDecls := opened.map (.simple · []) }) }
  while true do
    let scope := s.scopes.head!
    let (c, state', _) := Parser.parseCommand input { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
    state := state'
    if Parser.isTerminalCommand c then break
    if (c.find? (·.isOfKind ``Parser.Command.declId)).any fun id => wanted.contains id[0].getId then s ← after input c s
  return s.env

/-- Read these functions of a file once more, with everything around them that tells Lean what a name means, and give back what Lean saw. The functions are all there already, so each one is read
under a second name. -/
unsafe def sourcesOf (env : Environment) (module : Name) (text : String) (wanted : NameSet) : IO (Environment × NameMap Source) := do
  let input := Parser.mkInputContext text module.toString
  let (_, state, _) ← Parser.parseHeader input
  let mut state := state
  let mut s : Elab.Command.State := { Elab.Command.mkState (env.setMainModule module) {} {} with infoState.enabled := true }
  let mut out : NameMap Source := {}
  while true do
    let scope := s.scopes.head!
    let (c, state', _) := Parser.parseCommand input { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
    state := state'
    if Parser.isTerminalCommand c then break
    if around.contains c.getKind then s := { ← after input c s with infoState := { enabled := true } }
    else
      let some id := c.find? (·.isOfKind ``Parser.Command.declId) | continue
      let name := scope.currNamespace ++ id[0].getId
      unless wanted.contains name do continue
      let second ← c.replaceM (m := Id) fun x =>
        if x.isOfKind ``Parser.Command.declId then some (x.setArg 0 (mkIdentFrom x[0] (x[0].getId.appendAfter "_again")))
        else if x.isOfKind ``Parser.Command.declModifiers then some (x.setArg 1 mkNullNode) else none
      let s' ← after input second s
      if let some d := c.find? fun x => [``Parser.Command.declValSimple, ``Parser.Command.declValEqns].contains x.getKind then if let some body := spanOf? d then
        let tails := if d.isOfKind ``Parser.Command.declValSimple then tailsOf d[1] { span := body } else tailsOf d[0] { span := body }
        let (terms, names) ← termsOf s'.infoState.trees body
        let looks := matchesOf d
        let head (at_ : Span) : Option Name := terms.findSome? fun t => if (t.from_, t.to) == at_ then t.term.getAppFn.constName? else none
        let mut origins := {}
        for (_, roots, lines) in looks do
          for l in lines do
            for (root, p) in roots.zip l do
              for (x, o) in originsIn s'.env head (fun (a, b) => names[(a.byteIdx, b.byteIdx)]?) p { root, path := [] } do origins := origins.insert x o
        out := out.insert name { terms, origins, tails, matches_ := looks }
      s := { s' with infoState := { enabled := true }, messages := {} }
  return (s.env, out)

/-! ## Putting the two next to each other -/

/-- The same term, without what only the compiler needs to see: a structure that's taken apart and put together again is that structure. -/
def tidied (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .proj s i x =>
      if let some v := field? env s i x then return .done v
      let some f := (getStructureInfo? env s).bind (·.fieldNames[i]?) | return .done e
      try return .done (← mkProjection x f) catch _ => return .done e
    | _ => match e.getAppFnArgs with
      | (``Erased.out, #[_, x]) => if x.isAppOf ``Erased.mk then return .done x.appArg! else return .done e
      | (c, args) =>
        if let some info := env.getProjectionFnInfo? c then if args.size == info.numParams + 1 then
          if let some v := field? env info.ctorName.getPrefix info.i args.back! then return .done v
        let some (.ctorInfo i) := env.find? c | return .done e
        unless isStructure env i.induct && args.size == i.numParams + i.numFields && 0 < i.numFields do return .done e
        let first := args[i.numParams]!
        let (.const f _, true) := (first.getAppFn, first.isApp) | return .done e
        unless ← isProjectionFn f do return .done e
        let x := first.appArg!
        if (← whnfR (← inferType x)).isAppOf i.induct then if ← withReducible (isDefEq x e) then return .done x
        return .done e)

where
  field? (env : Environment) (s : Name) (i : Nat) (x : Expr) : Option Expr := do
    let .const c _ := x.getAppFn | none
    let some (.ctorInfo info) := env.find? c | none
    guard (info.induct == s)
    x.getAppArgs[info.numParams + i]?

/-- The number itself, and not the way it's kept in a register. -/
partial def bare (e : Expr) : Expr := match e.getAppFnArgs with
  | (``UInt64.toBitVec, #[x]) | (``UInt8.toBitVec, #[x]) | (``BitVec.ofNat, #[_, x]) | (``BitVec.setWidth, #[_, _, x]) | (``UInt64.toNat, #[x]) => bare x
  | (``Value.word, #[x]) | (``Value.byte, #[x]) => bare x
  | (``Compile.Got.mk, args) => if h : 1 < args.size then bare args[1] else e
  | _ => e

/-- One step of the middle: how far in it stands, what it does, and what the proof says about it. -/
structure Node where
  depth : Nat
  text  : String
  says  : Option String := none
  spans : Array Span := #[]

def signOf : Op → String × Nat
  | .add => ("+", 65) | .sub => ("-", 65) | .mul => ("*", 70) | .div => ("/", 70) | .mod => ("%", 70)
  | .and => ("&&&", 60) | .or => ("|||", 55) | .xor => ("^^^", 58) | .shl => ("<<<", 75) | .shr => (">>>", 75)

/-- A number of the middle, written like Lean. `args` are the names of the argument's numbers. -/
def write (args : Array String) (inside : Nat := 0) : Num → String
  | .arg i => args[i]?.getD s!"arg{i + 1}"
  | .got k => s!"t{k + 1}"
  | .lit n => toString n
  | .two op a b => let (sign, p) := signOf op; around (p < inside) s!"{write args p a} {sign} {write args (p + 1) b}"
  | .byte a => s!"lowByte {write args 100 a}" |> around (90 < inside)
  | .not a => s!"~~~{write args 100 a}"
where around (yes : Bool) (s : String) : String := if yes then s!"({s})" else s

def writePlace (args : Array String) (p : Place) : String := match p.offset with
  | none | some 0 => write args 100 p.base
  | some i => s!"({write args 65 p.base} + {i})"

def tuple : List String → String
  | [a] => a
  | l => s!"({", ".intercalate l})"

/-- All the steps, in the order in which they stand in the code. Each side of a question that ends there doesn't need an `else`. -/
def nodes (args : Array String) (calls : Array String) (self : String) : (depth g : Nat) → Tree → Array Node
  | d, g, .step s rest =>
    let next := nodes args calls self d (s.after g) rest
    let t (k : Nat) := s!"t{k + 1}"
    match s with
    | .forget _ | .save .. => next
    | .load p => #[{ depth := d, text := s!"let {t g} ← byte at {writePlace args p}" }] ++ next
    | .loadWord p => #[{ depth := d, text := s!"let {t g} ← word at {writePlace args p}" }] ++ next
    | .store p v => #[{ depth := d, text := s!"byte at {writePlace args p} ← {write args 0 v}" }] ++ next
    | .storeWord p v => #[{ depth := d, text := s!"word at {writePlace args p} ← {write args 0 v}" }] ++ next
    | .note v => #[{ depth := d, text := s!"let {t g} := {write args 0 v}" }] ++ next
    | .call f as kept _ =>
      let gets := match kept with | 0 => "" | 1 => s!"let {t g} ← " | _ => s!"let ({t g}, {t (g + 1)}) ← "
      let name := match f with | none => self | some i => calls[i]?.getD "?"
      #[{ depth := d, text := s!"{gets}call {name} {" ".intercalate (as.map (write args 100))}" }] ++ next
  | d, g, .choose c yes no =>
    let q := match c with | .same a b => s!"{write args 50 a} = {write args 50 b}" | .below a b => s!"{write args 50 a} < {write args 50 b}"
    #[{ depth := d, text := s!"if {q} then" }] ++ nodes args calls self (d + 1) g yes ++ nodes args calls self d g no
  | d, _, .done answer => #[{ depth := d, text := if answer.isEmpty then "return" else s!"return {tuple (answer.map (write args))}" }]
  | d, _, .again as => #[{ depth := d, text := s!"start over with {tuple (as.map (write args))}" }]

/-- What a way passes: the number of each step, and what the proof says about it. -/
inductive Passed_ where
  | asks (q : Expr) (yes : Bool)
  | gets (g : Nat) (word : Bool)
  | writes
  | ends

def size : Tree → Nat
  | .step (.forget _) rest | .step (.save ..) rest => size rest
  | .step _ rest => size rest + 1
  | .choose _ yes no => 1 + size yes + size no
  | _ => 1

partial def along (w : Way) (t : Tree) (k g i : Nat) (out : Array (Nat × Passed_)) : Array (Nat × Passed_) := match t with
  | .step s rest =>
    let next := along w rest
    match s with
    | .forget _ | .save .. => next k g i out
    | .store .. | .storeWord .. => next (k + 1) g i (out.push (k, .writes))
    | .call _ _ 0 _ => next (k + 1) g i (out.push (k, .writes))
    | _ => next (k + 1) (s.after g) i (out.push (k, .gets g true))
  | .choose _ yes no => match w.asked[i]? with
    | some (a, q, y) =>
      let out := out.push (k, .asks q y)
      if a then along w yes (k + 1) g (i + 1) out else along w no (k + 1 + size yes) g (i + 1) out
    | none => out
  | _ => out.push (k, .ends)

/-- Words of the library that say how something is done inside, and mean nothing to a reader. -/
def readable (s : String) : Bool := s.length ≤ 90 && !["✝", "⋯", "Erased", "Permission", "Compile.", "\n", "sorry", "_again", "?m", "✻", ".casesOn", "_at.", "orZero", "CanFail", ".elim", "ctorIdx", "_for_", "UInt8.ofNat", "which "].any fun w => (s.splitOn w).length > 1

def say (e : Expr) : MetaM (Option String) := do
  let s := (← ppExpr e).pretty 100 |>.replace ".items.out[" "["
  return if readable s then some s else none

/-- What the names from patterns stand for on this way, as far as that's known. -/
abbrev Bound := Std.HashMap Name Expr

/-- The way into a value that a proof takes: what it starts from, and each constructor with the number of the field. -/
partial def wayInto (e : Expr) : MetaM (Expr × List (Name × Nat)) := do
  let e := bare e
  let (f, args) := e.getAppFnArgs
  if f == ``HSub.hSub && args.size == 6 then
    let some k := nat? args[5]! | return (e, [])
    let (r, p) ← wayInto args[4]!
    if let some (``Nat.succ, n) := p.getLast? then return (r, p.dropLast ++ [(``Nat.succ, n + k)])
    return (r, p ++ [(``Nat.succ, k)])
  if let .str c "elim" := f then
    let some (.ctorInfo _) := (← getEnv).find? c | return (e, [])
    let some i := lambdaBVar? args.back! 0 | return (e, [])
    let (r, p) ← wayInto args[args.size - 3]!
    return (r, p ++ [(c, i)])
  let some info := (← getEnv).getProjectionFnInfo? f | return (e, [])
  unless args.size == info.numParams + 1 do return (e, [])
  let (r, p) ← wayInto args.back!
  return (r, p ++ [(info.ctorName, info.i)])
where
  /-- In `fun x₀ … xₙ => xᵢ`, that's i. -/
  lambdaBVar? (e : Expr) (n : Nat) : Option Nat := match e with
    | .lam _ _ b _ => lambdaBVar? b (n + 1)
    | .bvar i => if i < n then some (n - 1 - i) else none
    | _ => none

/-- Is this term the same as that one, in this place? The function's own arguments have the names that they have here. A name from a pattern has to be the field that the pattern says. `flips` says that it's the same question
with the answers the other way around. -/
partial def same (s : Source) (bound : Bound) (part : Bool) (deep : Bool) (e : Expr) (c : Term) : MetaM (Option (Bool × Bound)) := withNewMCtxDepth (allowLevelAssignments := true) do
  let lctx ← getLCtx
  let mut xs := #[]
  let mut free := #[]
  let mut t ← inferType c.term
  for (n, id, mine) in c.names do
    let .forallE _ d b _ := t | return none
    let x ← match bound[id.name]?, if mine || part then lctx.findFromUserName? n else none with
      | some e, _ => pure e
      | _, some d => pure (.fvar d.fvarId)
      | _, _ => do
        let x ← mkFreshExprMVar d
        free := free.push (id, x)
        pure x
    xs := xs.push x
    t := b.instantiate1 x
  let c := c.term.beta xs
  -- Is this value what the pattern says that the name stands for?
  let comes (id : FVarId) (v : Expr) : MetaM Bool := do
    if v.hasExprMVar then return false
    let mut some o := s.origins[id.name]? | return false
    let (r, p) ← wayInto v
    let mut path := o.path
    for _ in [0:9] do
      -- What a `match` looks at can be a name from another pattern.
      let some root := s.terms.find? fun t => (t.from_, t.to) == o.root | return false
      let some (_, x, _) := if root.term.getLambdaBody.isBVar then root.names[0]? else none | return p == path && (← same s bound part false r root).isSome
      let some o' := s.origins[x.name]? | return p == path && (← same s bound part false r root).isSome
      o := o'
      path := o.path ++ path
    return false
  let all (l : List (Expr × Expr)) : MetaM Bool := l.allM fun (a, b) => isDefEq a b
  let test : MetaM (Option Bool) := do
    if (← whnf c).getAppFn.isMVar then return none
    if ← isDefEq c e then return some false
    match e.getAppFnArgs, c.getAppFnArgs with
    -- To ask if x is below y, or if y is at most x, is the same question with the answers the other way around.
    | (``LT.lt, #[_, _, x, y]), (``LE.le, #[_, _, y', x']) => return if ← all [(x', x), (y', y)] then some true else none
    | (``Eq, #[_, x, y]), (``BEq.beq, #[_, _, x', y']) => return if ← all [(x', x), (y', y)] then some false else none
    | (``Eq, #[_, x, y]), (``bne, #[_, _, x', y']) | (``Eq, #[_, x, y]), (``Ne, #[_, x', y']) => return if ← all [(x', x), (y', y)] then some true else none
    -- Item i of a block is item i of the list that says what's in it.
    | (``GetElem.getElem, #[_, _, _, _, _, l, i, _]), (``GetElem.getElem, #[_, _, _, _, _, b, j, _]) =>
      match l.getAppFnArgs with
      | (``Erased.out, #[_, l]) => match l.getAppFnArgs with
        | (``Buf.items, args) => return if ← (args.back?.toList.map (b, ·)).allM (fun (a, b) => isDefEq a b) <&&> isDefEq j i then some false else none
        | _ => return none
      | _ => return none
    | _, _ => return none
  tryCatchRuntimeEx (do
    let some flips ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000 * 1000 }) do
      withCurrHeartbeats <| (if deep then withTransparency .default else withTransparency .instances) test | return none
    let mut bound := bound
    for (id, x) in free do
      let v ← instantiateMVars x
      unless ← comes id v do return none
      bound := bound.insert id.name v
    return some (flips, bound)) fun _ => return none

/-- The one place in the source that's the same as this. If there's more than one, nobody can say which one it is. A place inside of another one with the same meaning counts as one with it. -/
def placeOf (s : Source) (bound : Bound) (part : Bool) (e : Expr) (ok : Term → Bool := fun _ => true) : MetaM (Array Span × Bound) := do
  for deep in [false, true] do
    let mut found : Array (Span × Bound) := #[]
    for c in s.terms do
      if !ok c || found.any (·.1 == (c.from_, c.to)) then continue
      if let some (_, bound) ← same s bound part deep e c then found := found.push ((c.from_, c.to), bound)
    let inner := found.filter fun ((a, b), _) => found.all fun ((c, d), _) => (c, d) == (a, b) || !(a ≤ c && d ≤ b)
    if let #[(span, bound)] := inner then return (#[span], bound)
    unless found.isEmpty do break
  return (#[], bound)

/-- The one place where the function can end on this way. -/
def tailOf (s : Source) (bound : Bound) (w : Way) (e : Expr) : MetaM (Array Span) := do
  let mut left : Array Tail := #[]
  for t in s.tails do
    let mut can := true
    for (c, side) in t.way do
      let some c := s.terms.find? fun x => (x.from_, x.to) == c | continue
      for (_, q, y) in w.asked do
        if let some (flips, _) ← same s bound false false q c then
          if (y != flips) != side then can := false
          break
    if can then left := left.push t
  if let #[t] := left then return #[t.span]
  for deep in [false, true] do
    let mut found := #[]
    for t in left do
      if ← (s.terms.filter fun c => (c.from_, c.to) == t.span).anyM fun c => return (← same s bound false deep e c).isSome then found := found.push t.span
    if found.size == 1 then return found
    unless found.isEmpty do break
  return #[]

/-- The names of the numbers that the argument is made of. -/
def argNames (words : Expr) : MetaM (Array String) := do
  let mut e := words
  let mut out := #[]
  for _ in [0:9] do
    e ← whnf e
    let (``List.cons, #[_, a, l]) := e.getAppFnArgs | break
    let a := bare (← tidied (← whnfR a))
    -- Where a value is that the function looks at.
    let a := match a.getAppFnArgs with | (``At.word, args) => args[3]?.getD a | _ => a
    let a ← match ← say a with
      | some s => if s.length ≤ 24 then pure s else pure s!"arg{out.size + 1}"
      -- A `Bool` or a name is a small number in a register.
      | none => match (collectFVars {} a).fvarIds with
        | #[x] => pure (← x.getUserName).eraseMacroScopes.toString
        | _ => pure s!"arg{out.size + 1}"
    out := out.push (if a.contains ' ' then s!"({a})" else a)
    e := l
  return out

/-- All the steps of a program, with what its proof says about them, and where in the source they come from. -/
def steps (proof : Expr) (tree : Tree) (calls : Array String) (self : String) (source? : Option Source) (part own : Bool) : MetaM (Array String × Array Node) := do
  let names ← IO.mkRef (#[] : Array String)
  let all ← IO.mkRef (#[] : Array Node)
  -- For each step that's done, what it said about names from patterns. The next way through it needs that too.
  let seen ← IO.mkRef ({} : Std.HashMap Nat (Array (Name × Expr)))
  let s := source?.getD {}
  -- Without a source, the first way has all there is to know: the names of the arguments.
  let through (k : Way → MetaM Unit) : MetaM Unit := if own then ways proof #[] k else try ways proof #[] fun w => do k w; throwError "enough" catch _ => pure ()
  through fun w => do
    if (← all.get).isEmpty then
      names.set (← argNames w.words)
      all.set (nodes (← names.get) calls self 0 0 tree)
    unless own do return
    let mut bound : Bound := {}
    for (k, p) in along w tree 0 0 0 #[] do
      if let some l := (← seen.get)[k]? then
        for (x, e) in l do bound := bound.insert x e
        continue
      let mut (says, spans, bound') := (none, #[], bound)
      match p with
      | .writes => pure ()
      | .asks q _ =>
        let q ← tidied q
        says ← say q
        (spans, bound') ← placeOf s bound part q
        -- A `match` asks which constructor something is, or which number.
        if spans.isEmpty then if let some (_, x, i) := q.eq? then
          let (x, ctor?) ← match x.getAppFnArgs with
            | (.str t "ctorIdx", args) => do
              let env ← getEnv
              let c? := match env.find? t, nat? i with | some (.inductInfo t), some i => t.ctors[i]? | _, _ => none
              pure (args.back!, c?)
            | _ => pure (x, none)
          if let some c := ctor? then says := (← say x).map fun x => s!"{x} is {c.getString!}"
          let mut found := #[]
          for (m, looks, lines) in s.matches_ do
            for (l, j) in looks.zipIdx do
              for c in s.terms do
                if (c.from_, c.to) == l && !(found.any (·.contains m)) then if (← same s bound part false x c).isSome then
                  -- The pattern belongs to it too, if there's just one with that constructor.
                  let which := lines.filterMap fun l => l[j]?.bind fun p => (spanOf? p).filter fun at_ => s.terms.any fun t =>
                    t.from_ == ((spanOf? p[0]).getD at_).1 && ctor? == t.term.getLambdaBody.getAppFn.constName?
                  found := found.push (#[m] ++ if ctor?.isSome && which.size == 1 then which else #[])
          if let #[l] := found then spans := l
      | .gets g _ =>
        if let some e := w.gots[g]? then
          let e := bare (← tidied e)
          unless e.isAppOf ``Inhabited.default do
            says ← say e
            (spans, bound') ← placeOf s bound part e fun c => let b := c.term.getLambdaBody; !b.isBVar && !b.isConst && !b.isAppOf ``OfNat.ofNat
      | .ends =>
        let e ← tidied w.ends
        says ← say (bare e)
        -- A part that the compiler split off, like the turns of a loop, ends in the middle of the function.
        unless part do spans ← tailOf s bound w e
      let new := bound'.toList.filter fun (x, _) => !bound.contains x
      bound := bound'
      seen.modify (·.insert k new.toArray)
      all.modify (·.modify k fun n => { n with says, spans })
  let out ← all.get
  return (← names.get, if out.isEmpty then nodes #[] calls self 0 0 tree else out)

end Listing

open Listing LeanLean LeanLean.Compile in
/-- The code of every compiled function in these modules: its instructions with the step that each one was made for, and the steps with what the proof says about them. `folder` has the Lean files, the way they were when they were built. -/
unsafe def allCode (env : Environment) (modules : Array Name) (folder : System.FilePath) (options : Options) : IO (Array Json) := do
  let bytesOf (code : Name) : IO (List Byte) := IO.ofExcept (env.evalConst (List Byte) {} (if env.contains (code ++ `packed) then code ++ `packed else code))
  -- How an instruction is written comes from the same place as in the comparison with real chips, and an assembler that other people wrote reads it there.
  let words {I : Type} (chip : Name) : IO (I → String) := do
    let env ← definitionsOf env s!"LeanLean/Compiler/{chip}/Spelled.lean" [`LeanLean, `LeanLean ++ chip] [`name, `nameX, `name32, `name8, `orSp, `place, `spelled]
    IO.ofExcept (unsafe env.evalConst (I → String) {} `spelled)
  let x86 : X86.Instr → String ← words `X86
  let arm : Arm.Instr → String ← words `Arm
  -- Each program, by the file of the function that it's for. What isn't in a file is a part that the compiler made for a function: the turns of a loop, or the version that takes care of memory.
  let mut programs : NameMap (Array (Name × Name × Bool)) := {}
  for m in modules do
    let some idx := env.getModuleIdx? m | throw <| .userError s!"no module {m}"
    for program in env.header.moduleData[idx]!.constNames do
      let .str p "_program" := program | continue
      -- The tests compile a few functions for made-up computers too.
      let some proof := env.find? (program ++ `shape_is) | continue
      let used := proof.type.getUsedConstants
      let isArm := used.contains ``Arm.pieces
      unless isArm || used.contains ``X86.pieces do continue
      -- And some for a computer where Lean's values look different.
      if p.components.any [`other, `otherArm, `tiny, `tinyArm].contains then continue
      let mut f := if isArm then p.getPrefix else p
      while !written env f && !f.isAnonymous do f := f.getPrefix
      let some i := env.getModuleIdxFor? f | throw <| .userError s!"I don't know which function {program} is for."
      let file := env.header.moduleNames[i]!
      -- A function of Lean's own, like the algebra behind `grind`, isn't in one of our files. So there's no place on the site for its code.
      unless modules.contains file do continue
      programs := programs.insert file (((programs.find? file).getD #[]).push (f, program, isArm))
  let mut rows := #[]
  for (file, l) in programs do
    let text ← IO.FS.readFile (folder / System.FilePath.mk ((file.toString.replace "." "/") ++ ".lean"))
    let map := text.toFileMap
    let began ← IO.monoMsNow
    let (env', sources) ← sourcesOf env file text (l.foldl (fun s x => s.insert (unmangle x.1)) {})
    for (f, program, isArm) in l do
      let p := program.getPrefix
      let some (frame, tree) := whole? env program | throw <| .userError s!"I can't read {program}."
      let part? := (Command.parts.getState env).find?
      let some part_ := part? p | throw <| .userError s!"I don't know what {program} calls."
      let calls := part_.others.toList
      -- Where each function stands in this one's code. All that this one needs is in there once.
      let mut alone : NameMap Nat := {}
      for (n, _) in Command.standing part? (fun _ => 0) p do if (part? n).isNone then alone := alone.insert n (← bytesOf (n ++ `code)).length
      let stand := Command.standing part? (fun n => (alone.find? n).getD 0) p
      let starts := calls.map fun f => ((stand.find? (·.1 == f)).map (·.2.1)).getD 0
      -- In a group that nobody proved to end, only the one that somebody asked for has code with a name. The others are what comes of their own part, with the calls filled in.
      let named := env.contains (p ++ `code)
      let shape : Shape ← if named then pure default else IO.ofExcept (env.evalConst Shape {} (if env.contains (program ++ `shape ++ `packed) then program ++ `shape ++ `packed else program ++ `shape))
      let filled := (if isArm then Arm.pieces.filled else X86.pieces.filled) 0 (startOf 0 fun f => starts[f]?.getD 0) shape
      let all ← if named then bytesOf (p ++ `code) else pure filled
      let own := all.take part_.length
      unless all.length == (if named then (stand.map (·.2.2)).sum else part_.length) do throw <| .userError s!"The code of {program} isn't put together the way I think."
      let out (P : Pieces) (words : P.Instr → String) (goes : P.Instr → Nat → Option Int) : IO (Array Json) := do
        let l := allLines P (startOf 0 fun f => starts[f]?.getD 0) frame tree
        unless l.toList.flatMap (fun x => P.bytes x.instr) == own do throw <| .userError s!"The steps of {program} don't come out as its bytes."
        return l.map fun x =>
          let bytes := P.bytes x.instr
          let hex := String.join (bytes.map fun b => b.toHex)
          Json.arr (#[toJson x.step, toJson x.at_, toJson hex, toJson (words x.instr)] ++ ((goes x.instr (x.at_ + bytes.length)).map toJson).toArray)
      let lines ← if isArm then out Arm.pieces arm fun i next => match i with | .b i => some (next - 4 + 4 * i.toInt) | .bl i => some (next - 4 + 4 * i.toInt) | .bne i | .bhs i => some (next - 4 + 4 * i.toInt) | _ => none
        else out X86.pieces x86 fun i next => match i with | .jmp i | .jne i | .jae i | .call i => some (next + i.toInt) | _ => none
      let some proof := (env.find? (program ++ `does)).bind (·.value? (allowOpaque := true)) | throw <| .userError s!"{program} has no proof."
      let part := (if isArm then p.getPrefix else p) != f
      -- What a function does with the values that it makes is a second function, and that one only talks about memory. So nothing in there stands in the first one.
      let direct := !p.components.any fun n => (n.toString.splitOn "making").length > 1
      let ctx : Core.Context := { fileName := "", fileMap := default, options, maxHeartbeats := 0, currNamespace := f.getPrefix, openDecls := [.simple `LeanLean []] }
      let ((args, steps), _) ← ((Meta.lambdaBoundedTelescope proof 5 fun _ proof => steps proof tree (calls.toArray.map (·.toString)) p.toString (sources.find? (unmangle f)) part direct).run' : CoreM _).toIO ctx { env := env' }
      let position (a : String.Pos.Raw) := let p := map.toPosition a; [p.line, p.column]
      rows := rows.push <| Json.mkObj [("for", toString f), ("name", toString p), ("arm", toJson isArm), ("own", toJson own.length), ("bytes", toJson all.length),
        ("calls", toJson (calls.map (·.toString))), ("starts", toJson starts), ("args", toJson args), ("lines", Json.arr lines),
        ("steps", Json.arr (steps.map fun s => Json.arr #[toJson s.depth, toJson s.text, toJson s.says, toJson (s.spans.map fun (a, b) => position a ++ position b)]))]
    IO.eprintln s!"{file}: {l.size} programs, {(← IO.monoMsNow) - began} ms"
  return rows

unsafe def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := mods.toArray.map String.toName
  do
    let env ← importModules (names.map fun n => { module := n, importAll := true }) {} (trustLevel := 0) (loadExts := true)
    let isOurs := names.foldl (init := ({} : NameSet)) (·.insert ·)
    let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
    let ours (n : Name) : Bool := (modOf n).any isOurs.contains
    -- The axioms that something rests on. Each constant gets looked at once, after all that it uses. A type and its constructors name each other, so the type takes over what theirs use.
    let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
    let axiomsOf (n : Name) : IO (Array Name) := do
      let needs (c : Name) : Array Name := match env.find? c with
        | none => #[]
        | some (.inductInfo v) => (v.all.foldl (fun l t => match env.find? t with
            | some (.inductInfo t) => l ++ t.type.getUsedConstants ++ t.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
            | _ => l) #[]).filter (!v.all.contains ·)
        | some (.ctorInfo v) => #[v.induct]
        | some i => i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let mut todo : Array (Name × Option (Array Name)) := #[(n, none)]
      -- Unsafe code can call itself in a circle. Then the second visit adds nothing.
      let mut seen : Std.HashSet Name := {}
      while !todo.isEmpty do
        let (c, uses?) := todo.back!
        todo := todo.pop
        let known ← memo.get
        if known.contains c then continue
        if let some uses := uses? then
          let start := if (env.find? c) matches some (.axiomInfo _) then #[c] else #[]
          memo.modify (·.insert c (uses.foldl (fun out u => ((known[u]?).getD #[]).foldl (fun out a => if out.contains a then out else out.push a) out) start))
        else unless seen.contains c do
          seen := seen.insert c
          let uses := needs c
          todo := todo.push (c, some uses) ++ (uses.filter (!known.contains ·)).map (·, none)
      return ((← memo.get)[n]?).getD #[]
    -- Who wrote the thing that something belongs to. The same few come up again and again.
    let owners ← IO.mkRef ({} : Std.HashMap Name Name)
    let ownerOf (n : Name) : IO Name := do
      if let some o := (← owners.get)[n]? then return o
      let o := owner env ours n
      owners.modify (·.insert n o)
      return o
    let mut says : NameMap NameSet := {}
    let mut proof : NameMap NameSet := {}
    let mut kinds : NameMap String := {}
    let mut count := 0
    for m in names do
      let some idx := env.getModuleIdx? m | throw <| .userError s!"no module {m}"
      for c in env.header.moduleData[idx]!.constNames do
        let some i := env.find? c | continue
        count := count + 1
        let o ← ownerOf c
        let of (e : Expr) : IO (Array Name) := do return (← e.getUsedConstants.mapM fun u => if ours u then ownerOf u else pure u).filter (· != o)
        let put (m : NameMap NameSet) (l : Array Name) : NameMap NameSet := m.insert o (l.foldl (·.insert ·) ((m.find? o).getD {}))
        if c == o || !(i matches .thmInfo _ | .defnInfo _ | .opaqueInfo _) then says := put says (← of i.type) else proof := put proof (← of i.type)
        if let some v := i.value? (allowOpaque := true) then proof := put proof (← of v)
        if c == o then
          kinds := kinds.insert o <| match i with
            | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => if isClass env c then "class" else if isStructure env c then "structure" else "inductive"
            | .opaqueInfo _ => "opaque" | _ => if (Lean.Meta.instanceExtension.getState env).instanceNames.contains c then "instance" else "def"
    IO.eprintln s!"{count} constants, {kinds.size} of them written by a person"
    let pretty : Options := (({} : Options).set `pp.fullNames false).set `pp.maxSteps 4000
    let mut lib : NameSet := {}
    let mut rows : Array Json := #[]
    -- What a claim says takes the longest to write down, and each one is about itself only. So a few of them go at the same time.
    let claims := (kinds.toList.toArray.filter fun (o, kind) => isMade o && !written env o && kind == "theorem").map (·.1)
    let tasks ← (Array.range (claims.size / 200 + 1)).mapM fun k => IO.asTask do
      (claims.extract (200 * k) (200 * k + 200)).mapM fun o => do
        let (f, _) ← (Meta.MetaM.run' (do return (← PrettyPrinter.ppSignature o).fmt)).toIO { fileName := "", fileMap := default, options := pretty } { env }
        return (o, f.pretty 100)
    let mut shown : NameMap String := {}
    for t in tasks do for (o, text) in ← IO.ofExcept t.get do shown := shown.insert o text
    for (o, kind) in kinds do
      let a := (says.find? o).getD {}
      let b := (proof.find? o).getD {}
      for u in a.toArray ++ b.toArray do unless ours u do lib := lib.insert u
      let r := declRangeExt.find? (level := .server) env o
      let doc ← findDocString? env o
      rows := rows.push <| Json.mkObj [("name", toString (unmangle o)), ("id", toString o), ("kind", kind), ("module", toString ((modOf o).getD .anonymous)), ("line", toJson (r.map (·.selectionRange.pos.line))), ("start", toJson (r.map (·.range.pos.line))), ("end", toJson (r.map (·.range.endPos.line))),
        ("made", toJson (isMade o && !written env o)),
        ("doc", toJson doc), ("shown", toJson (shown.find? o)), ("says", toJson (a.toArray.map toString)), ("uses", toJson ((b.toArray.filter (!a.contains ·)).map toString)),
        ("axioms", toJson ((← axiomsOf o).map toString))]
    let mut libRows : Array Json := #[]
    for u in lib do
      let some i := env.find? u | continue
      let kind := match i with | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | _ => "other"
      libRows := libRows.push <| Json.mkObj [("name", toString (unmangle u)), ("id", toString u), ("kind", kind), ("module", toString ((modOf u).getD .anonymous)), ("axioms", toJson ((← axiomsOf u).map toString))]
    let code ← allCode env names ((← IO.getEnv "SOURCES").getD ".") pretty
    IO.println <| Json.compress <| Json.mkObj [("ours", toJson rows), ("lib", toJson libRows), ("code", toJson code)]
