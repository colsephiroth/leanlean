import LeanLean.Panic
import LeanLean.Known

/-! # The same warning for math that has no answer, and for searches that find nothing

On natural numbers, `3 - 5` is 0, and `7 / 0` is 0 too. That's how Lean defines them, so a proof about a function that does this is true. But the function gives an answer where there
isn't one, and nobody tells you. `Panic.lean` has the same warning for things like `xs[i]!`, and the same switches count here.

Nearly every `-` is fine, so this only warns if Lean can't rule the odd case out. For `a - b` it tries to prove `b ≤ a`, from what's known at that spot:

- what the function asks for, like `(h : b ≤ a)`
- which way an `if` or a `match` went
- where a `for` loop is in its range
- a `have` above it
- the rule that a value has in its type, as in `{n : Nat // n ≤ 100}`

A search that finds nothing is here too. `[1, 2].idxOf 9` is 2, the length of the list, and `"ab".find 'x'` is the end of the text. People often look at the answer first and check it after
that, so an `if` or an `xs[i]?` that asks about it counts as well.

Lean's `omega` tries it first, and then `grind`. They get only a little time, so a warning doesn't mean that something is wrong. It means that nobody has shown that it's right.

A warning stands where the math is. The functions that call this one don't get one, and nobody looks inside other packages here, whatever `linter.panic.everything` says. -/

namespace LeanLean.Panic
open Lean Meta Elab Command Linter

/-- Some math that can have no answer, or a search that can find nothing. -/
structure Odd where
  /-- The odd case can't happen if this holds. -/
  fine  : Lean.Expr
  /-- How this shows in the message, if the source doesn't have it on its own. -/
  shown : MessageData
  /-- When it does happen, and what comes out. This gets what to call it. -/
  say   : MessageData → MessageData
  /-- What to do about it. -/
  fix   : MessageData
  /-- A search is also fine if somebody asks about the answer later. -/
  isSearch : Bool := false

/-- The numbers where dividing by zero gives an answer in Lean. A `Float` isn't here: it has a value of its own for this, and says so. -/
def numbers : List Name :=
  [``Nat, ``Int, ``Rat, ``BitVec, ``Fin, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``ISize]

/-- Functions that divide by their last number, or can't work with a 0 there, and what they give then. `none` stands for the number that they were asked to divide. -/
def noZero : List (Name × Option String) :=
  let zero := numbers.flatMap (fun t => [t ++ `div, t ++ `log2, t ++ `trailingZeros]) ++
    [``Int.ediv, ``Int.tdiv, ``Int.fdiv, ``Int.bdiv, ``BitVec.udiv, ``BitVec.sdiv, ``mkRat, ``Rat.divInt, ``Rat.inv, ``Dyadic.invAtPrec, ``Dyadic.divAtPrec]
  let same := numbers.flatMap (fun t => [t ++ `mod, t ++ `modn]) ++ [``Int.emod, ``Int.tmod, ``Int.fmod, ``Int.bmod, ``BitVec.umod, ``BitVec.srem, ``BitVec.smod]
  zero.map (·, some "0") ++ same.map (·, none) ++
    [(``BitVec.smtUDiv, some "a number with only ones in it"), (``BitVec.smtSDiv, some "1 or -1"), (``Nat.powMod, some "the whole power"), (``UInt64.powMod, some "the whole power"),
      (``UInt64.mulMod, some "the whole product")]

/-- Searches that give a number or a place even if they find nothing. With each one: what that is, what to compare it with, and what it is in words. -/
def searches : List (Name × Name × String) :=
  [(``List.idxOf, ``List.length, "the length of the list"), (``List.findIdx, ``List.length, "the length of the list"), (``Array.idxOf, ``Array.size, "the size of the array"),
    (``Array.findIdx, ``Array.size, "the size of the array"), (``String.find, ``String.endPos, "the end of the text"), (``String.Pos.find, ``String.endPos, "the end of the text"),
    (``String.Slice.find, ``String.Slice.endPos, "the end of the text"), (``String.Slice.Pos.find, ``String.Slice.endPos, "the end of the text")]

/-- How a number shows in a message. A long one would make it hard to read. -/
def short (e : Lean.Expr) (else_ : String) : MetaM MessageData := do
  if let some n := e.nat? <|> e.rawNatLit? then return m!"{n}"
  let text := (← withOptions (·.set `pp.sanitizeNames false) <| ppExpr e).pretty
  return if text.length ≤ 30 && !text.contains '\n' && !(← (collectFVars {} e).fvarIds.anyM fun x => return (← x.getUserName).hasMacroScopes) then m!"`{text}`" else else_

/-- Is this one of those, and what would have to hold? -/
def odd? (e : Lean.Expr) : MetaM (Option Odd) := do
  let .const f _ := e.getAppFn | return none
  let args := e.getAppArgs
  let itself ← short e "this"
  let notZero (x : Lean.Expr) (gives : MessageData) : MetaM (Option Odd) := do
    -- For a `Fin n`, there's only a 0 if `n` isn't 0. So ask about the number itself.
    let y ← if (← whnfR (← inferType x)).isAppOf ``Fin then mkAppM ``Fin.val #[x] else pure x
    let zero ← mkNumeral (← inferType y) 0
    let shown ← short x "the last number"
    return some {
      fine := mkNot (← mkEq y zero)
      shown := itself
      say := fun it => m!"If {shown} is 0, {it} quietly gives {gives}."
      fix := m!"Check for that first with an `if`, or prove above it that it can't happen." }
  let minus (a b : Lean.Expr) : MetaM (Option Odd) := do
    let a' ← short a "the first number"
    let b' ← short b "the second one"
    let when_ := if b.nat? == some 1 then m!"{a'} is 0" else m!"{a'} is smaller than {b'}"
    return some {
      fine := ← mkAppM ``LE.le #[b, a]
      shown := itself
      say := fun it => m!"If {when_}, {it} quietly gives 0."
      fix := m!"Check for that first with an `if`, prove above it that it can't happen, or use `Int`, which goes below 0." }
  let isNumber (type : Lean.Expr) : MetaM Bool := return (← whnfR type).getAppFn.constName?.any numbers.contains
  match f, args with
  | ``HSub.hSub, #[α, β, _, _, a, b] => if (← whnfR α).isConstOf ``Nat && (← whnfR β).isConstOf ``Nat then minus a b else return none
  | ``Nat.sub, #[a, b] => minus a b
  | ``Nat.pred, #[a] => notZero a m!"0"
  | ``Int.toNat, #[a] =>
    let a' ← short a "the number"
    return some {
      fine := ← mkAppM ``LE.le #[← mkNumeral (mkConst ``Int) 0, a]
      shown := itself
      say := fun it => m!"If {a'} is below 0, {it} quietly gives 0."
      fix := m!"Use `Int.toNat?`, which gives back an `Option`, or check it first with an `if`." }
  | ``HDiv.hDiv, #[α, β, _, _, _, b] => if (← isNumber α) && (← isNumber β) then notZero b m!"0" else return none
  | ``HMod.hMod, #[α, β, _, _, a, b] => if (← isNumber α) && (← isNumber β) then notZero b (← short a "the first number") else return none
  | ``Inv.inv, #[α, _, a] => if α.isConstOf ``Rat then notZero a m!"0" else return none
  | _, _ =>
    if let some (_, size, gives) := searches.find? (·.1 == f) then
      let type ← whnfR (← inferType e)
      -- A place in a text says in its type which text that is.
      let some whole := if type.isConstOf ``Nat then args.back? else type.getAppArgs.back? | return none
      let size ← mkAppM size #[whole]
      unless ← isDefEq type (← inferType size) do return none
      return some {
        fine := ← if type.isConstOf ``Nat then mkAppM ``LT.lt #[e, size] else pure (mkNot (← mkEq e size))
        shown := itself
        say := fun it => m!"If {it} finds nothing, it quietly gives {gives}."
        fix := m!"Use `{.ofConstName (f.appendAfter "?")}`, which gives back an `Option`, or check the answer with an `if`."
        isSearch := true }
    let some (_, gives) := noZero.find? (·.1 == f) | return none
    unless args.size == (← getConstInfo f).type.getNumHeadForalls do return none
    -- The last thing that these two want is how exact it should be.
    let args := if f == ``Dyadic.invAtPrec || f == ``Dyadic.divAtPrec then args.pop else args
    let some b := args.back? | return none
    let first := args.pop.back?.getD b
    notZero b (← match gives with | some g => pure m!"{g}" | none => short first "the first number")

/-- Can there be anything like that in this at all? Mostly there isn't, and then there's nothing to do. A `/` between file names doesn't count. -/
def hasOdd (env : Environment) (e : Lean.Expr) : Bool := (e.find? fun
  | .const f _ => [``Nat.sub, ``Nat.pred, ``Int.toNat].contains f || noZero.any (·.1 == f) || searches.any (·.1 == f)
  | .app (.const f _) type => [``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``Inv.inv].contains f &&
      type.getAppFn.constName?.all fun t => numbers.contains t || (getReducibilityStatusCore env t matches .reducible)
  | _ => false).isSome

/-- Can Lean show this with what's known here? -/
def holds (goal : Lean.Expr) (isSearch := false) : TermElabM Bool := tryCatchRuntimeEx (handler := fun _ => return false) <| withoutModifyingState do
  try
    let m@(.mvar id) ← mkFreshExprMVar goal | return false
    let id ← withRules id
    let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 5000 * 1000 }) <| withCurrHeartbeats do
      if isSearch then
        runTactic id (← `(tactic| grind [List.idxOf_lt_length_iff, List.findIdx_lt_length, List.idxOf_le_length, List.findIdx_le_length, Array.idxOf_lt_size_iff, Array.findIdx_lt_size,
          Array.idxOf_le_size, Array.findIdx_le_size]))
      else runTactic id (← `(tactic| first | omega | grind))
    return left.1.isEmpty && !(← instantiateMVars m).hasSorry
  catch _ => return false

/-- The same math in the function and in the source, where Lean has other names for the same things inside: `x` is called `x`, and proofs don't count. -/
def plain (e : Lean.Expr) : MetaM Lean.Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun e => do
    match e with
    | .mdata _ e => return .visit e
    | .fvar x => return .done (mkConst (← x.getUserName).eraseMacroScopes)
    | _ => if ← isProof e then return .done (mkConst `proof) else return .continue)

/-- If what would have to hold is only about what the function gets, then whoever calls it could show it. This says that as a rule, with the names in it. -/
def asRule? (odd : Odd) : MetaM (Option (String × Array Name)) := do
  if odd.isSearch then return none
  let vars := (collectFVars {} (← instantiateMVars odd.fine)).fvarIds
  if vars.isEmpty || (← vars.anyM fun x => return (← x.getDecl).isLet || (← x.getUserName).hasMacroScopes) then return none
  let rule ← match odd.fine.not?.bind (·.eq?) with
    | some (_, a, b) => mkAppM ``Ne #[a, b]
    | none => pure odd.fine
  let text := (← withOptions (·.set `pp.sanitizeNames false) <| ppExpr rule).pretty
  if text.length > 60 || text.contains '\n' then return none
  return some (text, ← vars.mapM (·.getUserName))

structure Place where
  expr : Lean.Expr
  /-- `expr` by its names, to find it in the source. -/
  what : Lean.Expr
  odd  : Odd
  fine : Bool
  /-- What the function could ask for, so that this is always fine. -/
  rule? : Option (String × Array Name) := none

structure Walked where
  places : Array Place := #[]
  /-- In a `do`, what comes after an `if` is a function of its own, and each branch calls it. If only one does, it's looked at from there. -/
  after  : FVarIdMap Lean.Expr := {}

abbrev Walk := StateRefT Walked TermElabM

/-- `do throw x; rest`: nobody gets to the rest. -/
def stops (e : Lean.Expr) : Bool := e.isAppOf ``Bind.bind && (e.getAppArgs[4]?.bind (·.getAppFn.constName?)).any
  [``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``failure, ``IO.Process.exit, ``Lean.throwError, ``Lean.throwErrorAt].contains

/-- How many times `e` can get to a call of `f`. -/
partial def callsTo (f : FVarId) (e : Lean.Expr) : Nat :=
  if !e.containsFVar f then 0 else match e with
    | .fvar _ => 1
    | .app g a => if stops e then callsTo f g else callsTo f g + callsTo f a
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => callsTo f b
    | .letE _ _ v b _ => callsTo f v + callsTo f b
    | _ => 0

/-- Somebody asks if `fact` holds. If that answers whether a search found something, then somebody checked it. -/
def asks (fact : Lean.Expr) : Walk Unit := do
  for p in (← get).places, i in 0...* do
    if p.fine || !p.odd.isSearch then continue
    let lctx ← getLCtx
    -- The search may be somewhere else, where none of this is known.
    if p.odd.fine.hasAnyFVar (!lctx.contains ·) then continue
    -- Does `fact` have the answer in it at all, maybe by another name?
    let mut names : FVarIdSet := {}
    let has (names : FVarIdSet) (e : Lean.Expr) : Bool := (e.find? fun e => e == p.expr || e.fvarId?.any names.contains).isSome
    for d in lctx do
      if d.value?.any (has names) then names := names.insert d.fvarId
      if let some (_, .fvar x, v) := d.type.eq? then if has names v then names := names.insert x
    unless has names fact do continue
    let settles (fact : Lean.Expr) : Walk Bool := withLocalDeclD `h fact fun _ => holds p.odd.fine (isSearch := true)
    if ← settles fact <||> settles (mkNot fact) then modify fun s => { s with places := s.places.modify i ({ · with fine := true }) }

/-- What a branch of a `match` knows: which values were matched, and that it wasn't one of the earlier branches. `k` gets that as facts. An earlier one only counts if each of its patterns is
a plain value or takes anything, like in `| 0, _ => …`. -/
def branches (m : MatcherApp) (k : Array Lean.Expr → Lean.Expr → Walk Unit) : Walk Unit := do
  let fn := mkAppN (mkConst m.matcherName m.matcherLevels.toList) m.params
  let mut before : Array (Array Lean.Expr) := #[]
  for h : i in [0:m.alts.size] do
    let some n := m.altNumParams[i]? | continue
    -- The type of the matcher says which pattern this branch is for.
    let patterns : Array Lean.Expr ← try
        let .forallE _ motiveType _ _ ← whnf (← inferType fn) | throwError "no motive"
        withLocalDeclD `motive motiveType fun motive => do
          let mut type ← inferType (mkAppN (mkApp fn motive) m.discrs)
          for _ in [0:i] do
            let .forallE _ _ rest _ ← whnfCore type | throwError "no branch"
            type := rest
          let .forallE _ branch _ _ ← whnfCore type | throwError "no branch"
          forallBoundedTelescope branch (some n) fun xs r => do
            unless r.getAppFn == motive do throwError "not a branch"
            r.getAppArgs.mapM (mkLambdaFVars xs ·)
      catch _ => pure #[]
    let earlier := before
    if patterns.all fun p => !p.getLambdaBody.hasLooseBVars || p.getLambdaBody.isBVar then before := before.push (patterns.map (·.getLambdaBody))
    lambdaBoundedTelescope m.alts[i] n fun xs body => do
      let same (d p : Lean.Expr) : MetaM (Option Lean.Expr) := do
        try
          if d == p || (← isProof d) then return none
          unless ← isDefEq (← inferType d) (← inferType p) do return none
          return some (← mkEq d p)
        catch _ => return none
      let mut facts := #[]
      for d in m.discrs, p in patterns do
        if let some fact ← same d (p.beta xs) then facts := facts.push fact
      for ps in earlier do
        let mut all := #[]
        for d in m.discrs, p in ps do
          unless p.isBVar || (← isProof d) do all := all.push (← same d p)
        -- If one of them can't be written down, this says nothing.
        if !all.isEmpty && all.all (·.isSome) then facts := facts.push (mkNot (mkAndN (all.filterMap id).toList))
      k facts body

/-- Go through everything that runs in `e`, and take along what's known on the way. -/
partial def walk (e : Lean.Expr) : Walk Unit := do
  let { places, after } ← get
  let env ← getEnv
  -- If a search still waits for somebody to ask about it, that can be anywhere.
  unless hasOdd env e || e.hasAnyFVar after.contains || places.any (fun p => p.odd.isSearch && !p.fine) do return
  match e with
  | .mdata _ e | .proj _ _ e => walk e
  | .lam .. => lambdaTelescope e fun _ e => walk e
  | .letE x type v e nonDep =>
    withLetDecl x type v (nondep := nonDep) fun x => do
      let .fvar id := x | return
      let e := e.instantiate1 x
      if v.isLambda && (← id.getUserName).eraseMacroScopes == `__do_jp && callsTo id e == 1 then
        modify fun s => { s with after := s.after.insert id v }
        walk e
        return
      walk v
      equal? x v fun _ => walk e
  | .const .. | .app .. =>
    let args := e.getAppArgs
    if let .fvar x := e.getAppFn then
      args.forM walk
      if let some v := after.get? x then
        lambdaBoundedTelescope v args.size fun xs body => do
          (xs.zip args).foldr (init := walk body) fun (x, a) k => equal? x a fun _ => k
      return
    let .const f levels := e.getAppFn | walk e.getAppFn; args.forM walk
    if stops e then
      args[4]?.forM walk
      return
    if let #[_, _, _, _, first, rest] := args then
      if f == ``Bind.bind && first.isAppOf ``guard then
        if let #[_, _, p, _] := first.getAppArgs then
          walk first
          asks p
          withLocalDeclD `h p fun _ => walk rest
          return
    let some gone ← goneOf f | return
    if let some odd ← (try odd? e catch _ => pure none) then
      let fine ← holds odd.fine odd.isSearch
      let place : Place := { expr := e, what := ← plain e, odd, fine, rule? := ← if fine then pure none else asRule? odd }
      modify fun s => { s with places := s.places.push place }
    if f == ``ite || f == ``dite then
      if let some c := args[1]? then
        for a in args.toList.drop 2, i in 2...* do
          if i == 3 then asks c
          let fact? := if i == 3 then some c else if i == 4 then some (mkNot c) else none
          if let some fact := fact? then withLocalDeclD `h fact fun h => walk (if f == ``dite then a.beta #[h] else a) else walk a
        return
    -- In `a && b`, nobody looks at `b` unless `a` is true.
    if let some (first, fact, second) := one? f args then
      walk first
      asks fact
      withLocalDeclD `h fact fun _ => walk second
      return
    if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
      m.discrs.forM walk
      branches m fun facts body => withLocalDeclsD (facts.map fun fact => (`h, fun _ => pure fact)) fun _ => walk body
      m.remaining.forM walk
      return
    let own ← notWritten f levels args
    for a in args, i in 0...* do
      if gone[i]?.getD false || own.contains i then continue
      if i + 1 == args.size && (f == ``ForIn.forIn || f == ``ForIn'.forIn') then
        if let some (from_, to) := args[i - 2]?.bind range? then
          lambdaTelescope a fun xs body => do
            let some x := xs[0]? | walk body
            if (← whnfR (← inferType x)).isConstOf ``Nat then
              withLocalDeclsD #[(`h, fun _ => mkAppM ``LE.le #[from_, x]), (`h, fun _ => mkAppM ``LT.lt #[x, to])] fun _ => walk body
            else walk body
          continue
      walk a
    match f, args with
    -- `xs[i]?` asks if there's an `i` in there.
    | ``getElem?, #[_, _, _, valid, _, xs, i] => asks (valid.beta #[xs, i])
    | ``Decidable.decide, #[p, _] => asks p
    | ``BEq.beq, _ | ``bne, _ => asks (← mkEq e (mkConst ``true))
    | _, _ => pure ()
  | _ => return
where
  /-- Remember that `x` is `v`, but only for data. A step of a `do` would only slow it down. -/
  equal? (x v : Lean.Expr) (k : Unit → Walk Unit) : Walk Unit := do
    let env ← getEnv
    let type ← whnfR (← inferType x)
    let isData := type.getAppFn.constName?.any fun t => env.find? t matches some (.inductInfo _)
    if isData && !(← isProp type) then withLocalDeclD `h (← mkEq x v) fun _ => k () else k ()
  /-- `a && b`, `a || b`, and the same with `∧` and `∨` in an `if`: what always runs, what's known after it, and what runs then. -/
  one? (f : Name) (args : Array Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) := match f, args with
    | ``and, #[a, b] => some (a, truth a true, b)
    | ``or, #[a, b] => some (a, truth a false, b)
    | ``instDecidableAnd, #[p, _, a, b] => some (a, p, b)
    | ``instDecidableOr, #[p, _, a, b] => some (a, mkNot p, b)
    | _, _ => none
  truth (a : Lean.Expr) (is : Bool) : Lean.Expr := match a, is with
    | .app (.app (.const ``Decidable.decide _) p) _, true => p
    | .app (.app (.const ``Decidable.decide _) p) _, false => mkNot p
    | _, _ => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a (toExpr is)
  /-- `[a:b]` and `a...b` -/
  range? (r : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
    if r.isAppOf ``Std.Legacy.Range.mk then return (← r.getAppArgs[0]?, ← r.getAppArgs[1]?)
    else if r.isAppOf ``Std.Rco.mk then return (← r.getAppArgs[1]?, ← r.getAppArgs[2]?)
    else none
  /-- Arguments that nobody wrote: implicit ones, and the ones that have a value of their own, like the `as.size - 1` of `qsort`. -/
  notWritten (f : Name) (levels : List Level) (args : Array Lean.Expr) : MetaM (Array Nat) := do
    let mut type ← inferType (mkConst f levels)
    let mut out := #[]
    for a in args, i in 0...* do
      let .forallE _ d b kind := type | break
      if kind.isImplicit || kind.isStrictImplicit || d.getOptParamDefault? == some a then out := out.push i
      type := b.instantiate1 a
    return out

/-- What the person wrote. For a function that calls itself, Lean turns that into something else, and keeps this for later. -/
def written? (env : Environment) (f : Name) : Option Lean.Expr :=
  (WF.eqnInfoExt.find? env f).map (·.value) <|> (Structural.eqnInfoExt.find? env f).map (·.value) <|> (PartialFixpoint.eqnInfoExt.find? env f).map (·.value) <|> body? env f

/-- Every spot in the source with something like that. -/
partial def mathSpots (ctx? : Option ContextInfo) : InfoTree → IO (Array Spot)
  | .context c t => mathSpots (c.mergeIntoOuter? ctx?) t
  | .hole _ => return #[]
  | .node info kids => do
    let mut mine := #[]
    if let (some ctx, .ofTermInfo i) := (ctx?, info) then
      let (gone, e?) ← ctx.runMetaM i.lctx do
        try
          let e := (← instantiateMVars i.expr).consumeMData
          let type ← inferType e
          if (type.isSort && !type.isProp) || (← isProp type) then return (true, none)
          if i.isBinder then return (false, none)
          if (← odd? e).isNone then return (false, none)
          return (false, some (← plain e))
        catch _ => return (false, none)
      if gone then return #[]
      if let (some expr, some range) := (e?, i.stx.getRange?) then mine := #[{ expr, range }]
    let inner ← kids.toArray.flatMapM (mathSpots ctx?)
    return inner ++ mine.filter fun s => !inner.any fun t => t.expr == s.expr

/-- The names that a command gives to what its functions get. -/
partial def argumentsIn (stx : Syntax) : Array Name :=
  if [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder].any (stx.isOfKind ·) then stx[1].getArgs.map (·.getId)
  -- What's behind the `:=` can have more of them, but those belong to a `fun`.
  else if [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns].any (stx.isOfKind ·) then #[]
  else stx.getArgs.flatMap argumentsIn

/-- Look at the math in the functions of one command. -/
def lookAtMath (stx : Syntax) : CommandElabM Unit := do
  unless getLinterValue linter.panic (← getLinterOptions) do return
  let env ← getEnv
  let names := (← newFunctions).filter fun f => (written? env f).any (hasOdd env)
  if names.isEmpty then return
  let places ← liftTermElabM do
    let mut out := #[]
    for f in names do
      let some e := written? env f | continue
      if (← goneOf f).isNone then continue
      let ((), s) ← (walk e).run {}
      out := out ++ s.places.map (f, ·)
    return out
  if places.all (·.2.fine) then return
  let spots := (← liftIO <| (← getInfoTrees).toArray.flatMapM (mathSpots none)).qsort (·.range.start < ·.range.start)
  let mut told : Array Syntax.Range := #[]
  for (f, p) in places, i in 0...* do
    if p.fine then continue
    -- The same math can be there more than once. Then they're in the same order.
    let all := places.filter (·.2.what == p.what)
    let there := (spots.filter (·.expr == p.what)).map (·.range)
    let nth := ((places.take i).filter (·.2.what == p.what)).size
    let place? := if there.size == all.size then there[nth]? else there[0]?
    let map ← getFileMap
    let text := (place?.map fun r => String.Pos.Raw.extract map.source r.start r.stop).getD ""
    let shown := if text.isEmpty || text.length > 30 || text.contains '\n' then p.odd.shown else m!"`{text}`"
    let some place := place? <|> (← liftCoreM (findDeclarationRanges? f)).map fun r => ⟨map.ofPosition r.selectionRange.pos, map.ofPosition r.selectionRange.endPos⟩ | continue
    if told.contains place then continue
    told := told.push place
    let ask := match p.rule? with
      | some (rule, names) => if names.all (argumentsIn stx).contains then m!"\nOr let whoever calls this show it: put `(_ : {rule} := by known)` behind the other arguments." else m!""
      | none => m!""
    logLint linter.panic (.ofRange place) m!"{p.odd.say shown} Lean can't rule that out here.\n{p.odd.fix}{ask}"

/-- Lean calls this after every command. -/
def panicMathLinter : Linter where
  run stx := do
    try withSetOptionIn (fun _ => withScope (fun s => { s with opts := maxHeartbeats.set s.opts 0 }) (lookAtMath stx)) stx
    catch e => logLint linter.panic stx m!"I couldn't find out if this always has a real answer.\n{e.toMessageData}"

initialize addLinter panicMathLinter

end LeanLean.Panic
