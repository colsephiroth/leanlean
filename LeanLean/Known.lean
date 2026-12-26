import LeanLean.Rules

/-! # Rules for values, and where Lean finds the proof

A rule says what has to hold for a value, like "the price is at most what you paid". Lean has two ways to write one, and both work here:

- **Next to the value:** `(paid price : Nat) (_ : price ≤ paid := by known)`. The price stays a plain number. Whoever calls the function writes only the two numbers, and Lean runs `known` to find
  the proof.
- **In the type:** `{n : Nat // n ≤ 100}`. That's for a rule that comes back in many places, or for an answer. `⟨n, by known⟩` is a number with that rule.

The proof is gone once the program runs, so a rule costs nothing.

This file adds what Lean doesn't have: the tactic `known`, an `if` that passes on what it found out, and calls that take a plain value where a rule is asked for. None of it has to be trusted. What they find is an ordinary proof, and Lean checks it. -/

namespace LeanLean
open Lean Meta Elab Term Tactic
open Lean.Parser.Term (doIf)

/-! ## Looking for the proof -/

/-- Put those rules in front of a goal, so that every tactic sees them. -/
def withRules (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut goal := goal
  for (rule, proof) in ← rulesIn #[← goal.getType] do
    goal := (← (← goal.assert `rule rule proof).intro1P).2
  return goal

/-- An `if` first tries it without a name for its question. While it does that, this is there, and `known` notes down if it didn't find something. -/
initialize trying : EnvExtension (Option (IO.Ref Bool)) ← registerEnvExtension (pure none) (asyncMode := .local)

/-- Looks for a proof in what's known at this spot: what the function asks for, an `if` or a `have` around it, and the rules that values have in their types.

It tries `omega`, `grind` and `decide`, one after the other, and it gets only a little time. So if it finds nothing, the goal can still be true. -/
syntax (name := known) "known" : tactic

@[tactic known, inherit_doc known] def evalKnown : Tactic := fun stx => withRef stx do
  let goal ← getMainGoal
  let before ← saveState
  let found ← tryCatchRuntimeEx (handler := fun _ => return false) <| Term.withoutErrToSorry do
    try
      let inner ← withRules goal
      let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
        Tactic.run inner do Tactic.withoutRecover do evalTactic (← `(tactic| first | assumption | omega | grind | decide))
      return left.isEmpty && !(← instantiateMVars (.mvar goal)).hasSorry
    catch _ => return false
  if found then
    replaceMainGoal []
    return
  before.restore
  if let some missed := trying.getState (← getEnv) then missed.set true
  let what ← instantiateMVars (← goal.getType)
  let message := m!"Lean can't show this here:{indentExpr what}\nPut an `if` around it that checks this, or prove it above with a `have`."
  -- If this runs because a function asks for a proof, Lean would put a line of its own in front, with a name that nobody wrote.
  let alone := match (← getThe Term.State).syntheticMVars.get? goal with
    | some { kind := .tactic code ctx why _, .. } => ctx.errToSorry && (why matches .autoParam .. | .fieldAutoParam ..) && code[1][0][0].getArgs.size == 1
    | _ => false
  unless (← read).recover || alone do throwError message
  logError message
  admitGoal goal

/-! ## An `if` that passes on what it found out

In Lean, `if p then a else b` forgets `p` as soon as it has chosen, and `if h : p then a else b` keeps a proof of it. Here the first one works like the second one, but only if something
in `a` or `b` asks for `known`. Every other `if` is exactly what it always was. -/

/-- `if c then t else e`, for somebody who may need to know about `c`. Nobody writes this. -/
syntax (name := knownIf) "known_if% " "(" term ") " "(" term ") " "(" term ")" : term

/-- Did any of what's new ask for `known`, and hasn't run yet? -/
def asksKnown (before : List MVarId) : TermElabM Bool := do
  let s ← get
  return s.pendingMVars.any fun m => !before.contains m && match s.syntheticMVars.get? m with
    | some { kind := .tactic code .., .. } => (code.find? (·.isOfKind ``known)).isSome
    | _ => false

/-- Do it the way Lean does. If something in there asked for `known` and didn't get it, forget that and do it the other way. -/
def unlessMissed {m : Type → Type} [Monad m] [MonadLiftT TermElabM m] [MonadExceptOf Exception m] (plain other : m Expr) : m Expr := do
  -- An `if` in another one that's only a try: it'll get its turn.
  if (trying.getState (← (getEnv : TermElabM _))).isSome then return ← plain
  let before ← (saveState : TermElabM _)
  let pending := (← (get : TermElabM Term.State)).pendingMVars
  let missed ← (IO.mkRef false : TermElabM _)
  let is (now : Option (IO.Ref Bool)) : TermElabM Unit := modifyEnv (trying.setState · now)
  is (some missed)
  let result ← try Except.ok <$> plain catch ex => pure (.error ex)
  is none
  if (← (missed.get : TermElabM _)) || (← asksKnown pending) then
    (before.restore : TermElabM _)
    return ← other
  match result with
  | .ok e => return e
  | .error ex => throw ex

@[term_elab knownIf] def elabKnownIf : TermElab := fun stx type? => do
  let `(known_if% ($c) ($t) ($e)) := stx | throwUnsupportedSyntax
  let run (e : Term) := Term.withMacroExpansion stx e <| Term.elabTerm e type?
  -- This is what Lean itself makes of it.
  let question ← withRef c `(?m)
  unlessMissed (run (← `(let_mvar% ?m := $c; wait_if_type_mvar% ?m; ite $question $t $e))) (run (← `(if _ : $c then $t else $e)))

/-- How one side of an `if` in a `do` ends. -/
inductive Side where
  /-- The rest of the `do` comes after it. -/
  | goesOn
  /-- It has a `return` or the like on every way through. -/
  | returns
  /-- The last thing in it is a `throw`. -/
  | throws
  deriving BEq

def sideOf (s : TSyntax ``Lean.Parser.Term.doSeq) : TermElabM (Option Side) := do
  let info ← Do.inferControlInfoSeq s
  unless info.reassigns.isEmpty do return none
  if info.numRegularExits == 0 then return some .returns
  let some last := (Lean.Parser.Term.getDoElems s).back? | return none
  if let `(doElem| $e:term) := last then
    let f := if e.raw.isOfKind ``Lean.Parser.Term.app then e.raw[0] else e.raw
    if f.isIdent && !info.returnsEarly && !info.breaks && !info.continues then
      if (← resolveGlobalName f.getId).any fun (f, fields) => fields.isEmpty && [``throw, ``throwThe, ``failure].contains f then return some .throws
  return if info.numRegularExits == 1 then some .goesOn else none

/-- An `if` in a `do`. If one side ends the function, as in `if p then return a` or `unless p do throw e`, then the rest of the `do` belongs to the other side. Lean works out the rest before
it looks at that. If something in there asks for `known`, the rest gets to know the answer here. -/
def elabKnownDoIf : Do.DoElab := fun stx rest => do
  let `(doIf| if $c:term then $t else $e) := stx | throwUnsupportedSyntax
  let (some one, some other) := (← sideOf t, ← sideOf e) | throwUnsupportedSyntax
  unless (one == .goesOn) != (other == .goesOn) do throwUnsupportedSyntax
  unlessMissed (Do.elabDoIf stx rest) do
    let type ← Do.mkMonadApp (← read).doBlockResultType
    let elabSide (side : Side) (s : TSyntax ``Lean.Parser.Term.doSeq) : Do.DoElabM Expr := match side with
      | .goesOn => Do.elabDoSeq s rest
      | .returns => Do.elabDoSeq s { rest with k := mkFreshExprMVar type }
      | .throws => do Term.elabTermEnsuringType (← `(do $s)) type
    Do.doElabToSyntax "one side of this" (elabSide one t) fun t => do
    Do.doElabToSyntax "the other side of this" (elabSide other e) fun e => do
      Term.elabTermEnsuringType (← `(if $c then $t else $e)) type

/-! ## A plain value where a rule is asked for

Lean lets you use a `{n : Nat // n ≤ 100}` as a plain number, but not the other way around: a function that asks for one gets `⟨20, by known⟩`. Here it gets `20`, and Lean looks for the proof
by itself. That's only for what a function gets. An answer, or something in a list, still says `⟨n, by known⟩`. -/

/-- `x`, or `⟨x, by known⟩` if that's what fits here. Nobody writes this. -/
syntax (name := withRule) "with_rule% " "(" term ")" : term

@[term_elab withRule] def elabWithRule : TermElab := fun stx type? => do
  let `(with_rule% ($x)) := stx | throwUnsupportedSyntax
  let some type := type? | Term.elabTerm x none
  tryPostponeIfMVar type
  let type ← instantiateMVars type
  let .app (.app (.const ``Subtype us) α) p := ← whnfR type | elabTermEnsuringType x type
  -- For the `x` of a `fun x => …`, it may not be clear yet what it is.
  if x.raw.isIdent then
    if let some (y, []) ← resolveLocalName x.raw.getId then tryPostponeIfMVar (← inferType y)
  let old ← saveState
  let pending := (← get).pendingMVars
  -- First the way Lean does it. If that gives something with the rule, then that's what it is.
  let lean? : Option (Expr × Bool) ← try
      let e ← withoutErrToSorry <| withSynthesizeLight <| Term.elabTerm x (some type)
      -- For a plain `20`, Lean would now look for numbers with this rule, and find none.
      let stuck ← (← get).pendingMVars.anyM fun m => do
        if pending.contains m then return false
        let some { kind := .typeClass .., .. } := (← get).syntheticMVars.get? m | return false
        (← instantiateMVars (← m.getType)).getAppArgs.anyM fun a => return (← whnfR a).isAppOf ``Subtype
      let found ← instantiateMVars (← inferType e)
      if stuck then pure none
      else if ← isDefEqGuarded found type then pure (some (e, true))
      else if ← isDefEqGuarded found α then pure (some (e, false))
      else pure none
    catch ex => if ex.isRuntime || ex matches .internal .. then throw ex else pure none
  if let some (e, true) := lean? then return e
  let value ← match lean? with
    | some (e, _) => pure e
    | none => do
      old.restore
      elabTermEnsuringType x α
  let proof ← mkTacticMVar (p.beta #[value]) (← `(by known)) .term
  return mkApp4 (mkConst ``Subtype.mk us) α p value proof

/-- Does a function of this type ask for a value with a rule? -/
partial def asksRule : Expr → MetaM Bool
  | .mdata _ e => asksRule e
  | .forallE _ d b kind => do
    if kind.isExplicit then
      if let .const f _ := d.getAppFn then
        if f == ``Subtype then return true
        -- It can be a rule with a name, like `Percent`.
        if (← getReducibilityStatus f) matches .reducible then
          let d := d.instantiate (Array.replicate d.looseBVarRange (mkConst ``Unit.unit))
          if (← try whnfR d catch _ => pure d).isAppOf ``Subtype then return true
    asksRule b
  | _ => return false

/-- A call of a function that asks for a value with a rule. Lean itself does all other calls. -/
def elabRuledCall : TermElab := fun stx type? => do
  let f := stx[0]
  if (← read).inPattern then throwUnsupportedSyntax
  let env ← getEnv
  if f.isOfKind ``Lean.Parser.Term.dotIdent then
    -- `.f a` is `T.f a`, where `T` is the type that's asked for.
    let some t := (← type?.mapM fun type => do return (← whnfR (← instantiateMVars type)).getAppFn.constName?).join | throwUnsupportedSyntax
    let some c := env.find? (t ++ f[1].getId) | throwUnsupportedSyntax
    unless ← asksRule c.type do throwUnsupportedSyntax
    return ← go stx type?
  unless f.isIdent do throwUnsupportedSyntax
  let typeOf (c : Name) : Option Expr := (env.find? c).map (·.type)
  -- `x.f a` is `T.f x a`, where `T` is the type of `x`.
  let method (type : Expr) (field : String) : TermElabM (List Expr) := do
    return ((← whnfCore (← instantiateMVars type)).getAppFn.constName?.bind fun t => typeOf (t.str field)).toList
  let long : TermElabM (List Expr) := do
    let .str x field := f.getId | return []
    try withoutModifyingState do method (← inferType (← Term.elabTerm (mkIdent x) none)) field catch _ => return []
  let types : List Expr ← match ← resolveLocalName f.getId with
    | some (x, []) => pure [← instantiateMVars (← inferType x)]
    | some (x, [field]) => method (← inferType x) field
    | some _ => long
    | none => (← resolveGlobalName f.getId).flatMapM fun (c, fields) => if fields.isEmpty then pure (typeOf c).toList else long
  unless ← types.anyM (asksRule ·) do throwUnsupportedSyntax
  go stx type?
where
  go (stx : Syntax) (type? : Option Expr) : TermElabM Expr := do
    let args ← stx[1].getArgs.mapM fun arg => do
      if arg.isOfKind ``Lean.Parser.Term.ellipsis then return arg
      if arg.isOfKind ``Lean.Parser.Term.namedArgument then return arg.setArg 3 (← `(with_rule% ($(⟨arg[3]⟩))))
      return (← `(with_rule% ($(⟨arg⟩)))).raw
    elabApp (stx.setArg 1 (mkNullNode args)) type?

-- From here on, Lean uses all this.
attribute [doElem_elab Lean.Parser.Term.doIf] elabKnownDoIf
attribute [term_elab Lean.Parser.Term.app] elabRuledCall

end LeanLean

macro_rules | `(if $c then $t else $e) => `(known_if% ($c) ($t) ($e))
