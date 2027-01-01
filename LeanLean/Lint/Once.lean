import LeanLean.Lint.Uses
import Lean

/-! # Layer 4: the use-it-once check

Lean runs this by itself on every new function, in every file that imports it. It follows each value through the function, and
finds the places where something is copied or forgotten. Then it looks at the type:

- If the type is marked `NoCopy` or `NoDrop`, or has something marked inside, that's an error, on the line where it happens.
- If it's a type that the function leaves open, like the `α` in `List α`, the check remembers what the function needs of it.
  Nobody has to write that down. `#needs f` shows it.

The rules, from the inside out:

- Handing something to a function uses it up. A parameter marked `@&`, Lean's own mark for "only lent", doesn't.
- Taking a value apart with `match` uses it up, and gives you its parts. Reading a field like `b.size`, when the field may be
  copied, doesn't use anything up. It does need `b` to be still there.
- Of the branches of a `match` or an `if`, only one runs. So each may use the same thing. It's the same with the second half of `a && b`, which may not run.
- In a `do` block, a line can end the whole block early, with `none` or with an error. What comes after it doesn't run then. So something that you must use can't wait
  until after a line that can fail, and in `New` that's every line that asks for memory. Use it first, or catch the error and use it in both cases:
  `match ← observing (Buf.new 16) with`. The check works out which lines can't fail, like `b.free`, or one with a `catch` around it.
- What you hand to a function is used up, also if that function then ends with an error. It's up to that function not to lose it, and Lean checks that where the function
  is written. Nobody checks it for a function that isn't written in Lean.
- What a function keeps for later, like the `b` in `fun x => f b x`, could be used any number of times, or never. The exception is
  when the check can see that it runs once. That's how the rest of a `do` block works.
- Proofs, types and `Erased` values are gone when a program runs, so they don't count.

It isn't proved, and it doesn't have to be trusted: it's there for early, readable errors. The
compiler keeps its own account of permissions, and that one is proved.
-/

namespace LeanLean.Once
open Lean Meta Elab Command

inductive Need where
  | copy | drop
  deriving BEq, Hashable, Inhabited, Repr

/-- Which part of a value: field 1 of field 0 is `[0, 1]`, and `[]` is all of it. -/
abbrev Path := List Nat

/-- One mention of a variable. `nth` counts the mentions of that variable from the top of the function. -/
structure Mention where
  path : Path
  nth  : Nat
  deriving Inhabited

/-- What some code does with one variable. -/
structure VarUse where
  /-- The parts that it may use up. -/
  used : Array Mention := #[]
  /-- The parts that it only looks at. -/
  read : Array Mention := #[]
  /-- The parts that it uses up in any case, whatever branch is taken. -/
  surely : Array Path := #[]
  deriving Inhabited

structure Uses where
  vars : Std.HashMap FVarId VarUse := {}
  /-- Nothing ever gets here, as after `absurd`. -/
  dead : Bool := false
  deriving Inhabited

/-- A mistake: what to say about it, and where. -/
structure Problem where
  say     : MessageData
  hint    : MessageData := m!""
  var     : Name := .anonymous
  /-- Which mention of `var` it's about, and the one before it that used `var` up. -/
  nth     : Option Nat := none
  earlier : Option Nat := none

/-- A function to look into. `sort` with one order and `sort` with another aren't the same: it's the order that says what happens. So
arguments that are type class instances, and the types those are about, are part of the question if we know them. -/
structure Question where
  f     : Name
  us    : List Level := []
  fixed : Array (Option Lean.Expr) := #[]
  /-- The arguments that we know don't stop early. What comes after one of those always runs. -/
  sure  : Array Nat := #[]
  deriving BEq, Hashable, Inhabited

/-- What a function needs of one of its arguments. -/
structure ArgNeeds where
  /-- For a type: may its values be copied or forgotten? For a function: may it be called twice, or never? -/
  needs : Array Need := #[]
  /-- For a function: how many arguments it always gets when it's called. -/
  calls : Nat := 100
  /-- For a function: may it still be running after the call is over? That's what a task does. -/
  outlives : Bool := false
  /-- For a function: does it run right here, and is nothing of it left when the call is over? That's what a `for` loop does with each turn. Then it may look at things
  that it was only lent, as often as it likes. It still can't use them up. -/
  inPlace : Bool := false
  deriving BEq, Inhabited

structure State where
  /-- What each function needs of each of its arguments. -/
  known    : Std.HashMap Question (Array ArgNeeds) := {}
  /-- Functions being worked out right now, with what we know so far. A function that calls itself needs this. -/
  open_    : Std.HashMap Question (Array ArgNeeds) := {}
  leaned   : Std.HashSet Question := {}
  /-- Does a function's answer always go on, or can it be an early way out? With the same two notes as above, for functions that call themselves. -/
  goes       : Std.HashMap Question Bool := {}
  goesOpen   : Std.HashSet Question := {}
  goesLeaned : Std.HashSet Question := {}
  -- The rest is about the function being worked out.
  params   : Array FVarId := #[]
  needs    : Array ArgNeeds := #[]
  problems : Array Problem := #[]
  mentions : Std.HashMap FVarId Nat := {}
  lent     : FVarIdSet := {}
  tracked  : FVarIdSet := {}
  /-- Values that aren't an early way out. -/
  sure     : FVarIdSet := {}
  /-- The rest of an action that somebody handed us, and the argument that it came with. -/
  restOf   : Std.HashMap FVarId FVarId := {}

abbrev M := StateRefT State MetaM

/-- We can't tell what happens to this argument, so anything might. -/
def ArgNeeds.unknown : ArgNeeds := { needs := #[.copy, .drop], calls := 0 }

/-! ## Types -/

/-- What decides whether a type may be copied or forgotten: an open type, a marked type, or something nobody can see into. -/
inductive Atom where
  | param (x : FVarId)
  | marked (type : Expr)
  deriving BEq, Inhabited

def markOf (n : Need) (type : Expr) : MetaM Bool := do
  -- Something with a proof is as good as the thing itself, and the proof can be long. So Lean doesn't get to see it.
  if type.isAppOf ``Subtype then return false
  let some u ← observing? (getDecLevel type) | return false
  unless ← isLevelDefEq u .zero do return false
  return (← synthInstance? (mkApp (mkConst (match n with | .copy => ``NoCopy | .drop => ``NoDrop)) type)).isSome

/-- Everything that decides about a type: go through all the types inside it, each one once. -/
partial def atoms (n : Need) (type : Expr) : MetaM (Array Atom) := do
  let ((), _, found) ← (go type).run ({}, #[])
  return found
where
  go (type : Expr) : StateRefT (Std.HashSet Expr × Array Atom) MetaM Unit := do
    -- Something like `List` on its own: look at `List` of anything.
    if let .forallE .. ← whnf (← inferType type) then
      return ← forallTelescopeReducing (← inferType type) fun xs _ => go (mkAppN type xs).headBeta
    let type := (← instantiateMVars type).consumeMData
    if type.isAppOf ``Erased || (← get).1.contains type then return
    modify fun (seen, found) => (seen.insert type, found)
    let type ← whnfR type
    if type.isAppOf ``Erased || type.isSort || type.isForall || (← isProp type) then return
    if let .fvar x := type then return ← add (.param x)
    if ← markOf n type then return ← add (.marked type)
    modify fun (seen, found) => (seen.insert type, found)
    let args := type.getAppArgs
    let fromArgs := for a in args do
      lambdaTelescope a fun _ a => do if (← whnf (← inferType a)).isSort then go a
    match type.getAppFn with
    | .fvar x => add (.param x); fromArgs
    | .const c us =>
      let some (.inductInfo info) := (← getEnv).find? c
        | -- Not something we can take apart. It may open up further, or else what it's made from decides.
          if let some type ← withTransparency .all (unfoldDefinition? type) then go type else fromArgs
      -- A type like `Vector α n` can have others of its kind in it, for every `n`. Look at them once.
      if info.numIndices > 0 then
        let family := mkAppN type.getAppFn args[:info.numParams]
        if (← get).1.contains family then return ← fromArgs
        modify fun (seen, found) => (seen.insert family, found)
      for ctor in info.ctors do
        let ctorType ← instantiateForall (← instantiateTypeLevelParams (← getConstVal ctor) us) args[:info.numParams]
        forallTelescopeReducing ctorType fun fields _ => do
          for f in fields do go (← inferType f)
          -- A type that is itself a field isn't ours to ask about. Whoever filled it in had to answer for it.
          modify fun (seen, found) => (seen, found.filter fun | .param x => !fields.contains (.fvar x) | .marked _ => true)
    | _ => return
  add (a : Atom) := modify fun (seen, found) => (seen, if found.contains a then found else found.push a)

/-- Is something of this type gone when the program runs? -/
def isGoneType (type : Expr) : MetaM Bool := do
  if type.isAppOf ``Erased || type.isSort then return true
  let type' ← whnf type
  if type'.isSort then return true
  if type'.isForall then
    if ← forallTelescopeReducing type' fun _ r => return r.isSort then return true
  isProp type

/-- Is this gone when the program runs? -/
def isGone (e : Expr) : MetaM Bool := do isGoneType (← instantiateMVars (← inferType e))

/-- May values of this type be copied and forgotten, whatever the open types are? Then there's nothing to follow. -/
def isPlain (type : Expr) : MetaM Bool :=
  return (← atoms .copy type).isEmpty && (← atoms .drop type).isEmpty

/-! ## Following values -/

def problem (p : Problem) : M Unit := do
  let say ← addMessageContextFull p.say
  let hint ← addMessageContextFull p.hint
  modify fun s => { s with problems := s.problems.push { p with say, hint } }

/-- "a `Buf`", and why, if the mark is on something inside. -/
def because (type marked : Expr) : MetaM MessageData := do
  if ← isDefEq type marked then return m!"" else return m!", because there's a `{← nameOf marked}` in it"
where nameOf (e : Expr) : MetaM MessageData := do
  return if let some c := e.getAppFn.constName? then m!"{MessageData.ofConstName c}" else m!"{e}"

/-- The argument that this is, or that it's the rest of. -/
def argument? (x : FVarId) : M (Option Nat) := return (← get).params.idxOf? ((← get).restOf.getD x x)

/-- The function needs this of its own argument `x`, as well as what it needed before. -/
def need (x : FVarId) (n : ArgNeeds) : M Unit := do
  if let some i ← argument? x then
    modify fun s => { s with needs := s.needs.modify i fun old =>
      { needs := n.needs.foldl (fun ns n => if ns.contains n then ns else ns.push n) old.needs, calls := min old.calls n.calls
        outlives := old.outlives || n.outlives } }

/-- This spot copies or forgets something of this type. Either that's a mistake, or the function needs it from an open type. -/
def require (n : Need) (type : Expr) (p : MessageData → Problem) : M Unit := do
  for atom in ← atoms n type do
    match atom with
    | .param x =>
      need x { needs := #[n] }
    | .marked marked =>
      let may := match n with | .copy => "copied" | .drop => "forgotten"
      problem (p m!"a `{← instantiateMVars type}` may not be {may}{← because type marked}")
      return

/-- Something in `New` is a list of things to do, and it does them when it runs. So what's inside is kept for later, as in a function. -/
def isAction (type : Expr) : MetaM Bool := return (← whnf type).isAppOf `LeanLean.Asks

/-- Is this something that runs later? -/
def isFunction (type : Expr) : MetaM Bool := return (← whnf type).isForall || (← isAction type)

/-- The same as `require`, for a part of a variable. If that's a function the caller gave us, the caller has to know. -/
def requireOf (n : Need) (x : FVarId) (type : Expr) (p : MessageData → Problem) : M Unit := do
  if (← argument? x).isSome && (← isFunction (← x.getType)) then need x { needs := #[n] }
  require n type p

def meets (p q : Path) : Bool := p.isPrefixOf q || q.isPrefixOf p
def covered (ps : Array Path) (q : Path) : Bool := ps.any (·.isPrefixOf q)

/-- The type of a part of a variable. -/
def typeOfPart (x : FVarId) (path : Path) : MetaM Expr := do
  let mut e := .fvar x
  for i in path do
    let .const s _ := (← whnf (← inferType e)).getAppFn | return ← inferType e
    e := .proj s i e
  inferType e

/-- First this, then that. -/
def Uses.andThen (a b : Uses) : M Uses := do
  let mut vars := a.vars
  for (x, v) in b.vars do
    let some u := a.vars[x]? | vars := vars.insert x v
    let name ← x.getUserName
    for (again, isRead) in v.used.map (·, false) ++ v.read.map (·, true) do
      if let some first := u.used.find? (meets ·.path again.path) then
        let part := if isRead || first.path.length > again.path.length then first.path else again.path
        requireOf .copy x (← typeOfPart x part) fun why =>
          { say := if isRead then m!"`{name}` is gone here." else m!"`{name}` is used twice."
            hint := m!"There's only one: {why}.{if isRead then "\nTo look at it, do that before you use it up." else ""}"
            var := name, nth := again.nth, earlier := first.nth }
    vars := vars.insert x { used := u.used ++ v.used, read := u.read ++ v.read, surely := u.surely ++ v.surely }
  return { vars, dead := a.dead || b.dead }

/-- One of these, and nobody knows which. -/
def Uses.oneOf (us : Array Uses) : Uses := Id.run do
  let live := us.filter (!·.dead)
  if live.isEmpty then return { us.foldl merge {} with dead := true }
  let mut out := us.foldl merge {}
  for (x, v) in out.vars do
    let each := live.map fun u => (u.vars[x]?.getD {}).surely
    let surely := each.flatten.filter fun p => each.all (covered · p)
    out := { out with vars := out.vars.insert x { v with surely } }
  return out
where merge (a b : Uses) : Uses :=
  { vars := b.vars.fold (init := a.vars) fun m x v =>
      let u := m[x]?.getD {}
      m.insert x { used := u.used ++ v.used, read := u.read ++ v.read } }

/-- `x` ends here. Whatever of it wasn't used up is forgotten. -/
partial def finish (x : FVarId) (u : Uses) : M Uses := do
  let s ← get
  if s.tracked.contains x && !s.lent.contains x && !u.dead then
    left x [] (u.vars[x]?.getD {})
  return { u with vars := u.vars.erase x }
where left (x : FVarId) (path : Path) (v : VarUse) : M Unit := do
  if covered v.surely path then return
  if v.surely.any (path.isPrefixOf ·) then
    -- Some parts are used up. Look at the others one by one.
    let type ← whnf (← typeOfPart x path)
    if let .const s _ := type.getAppFn then
      if let some info := getStructureInfo? (← getEnv) s then
        for i in [0:info.fieldNames.size] do left x (path ++ [i]) v
        return
  let user ← x.getUserName
  let name := if user.hasMacroScopes then m!"A part that has no name here" else m!"`{user}`"
  requireOf .drop x (← typeOfPart x path) fun why =>
    { say := if v.used.size > 0 then m!"{name} is forgotten in some cases." else m!"{name} is forgotten."
      hint := m!"It has to go somewhere: {why}.", var := user }

/-! ## Reading a function -/

/-- The field that a projection function like `Buf.size` reads, if `f` is one of a plain structure. -/
def fieldOf? (f : Name) : MetaM (Option (Name × Nat × Nat)) := do
  let some info ← getProjectionFnInfo? f | return none
  if info.fromClass then return none
  return some (info.ctorName.getPrefix, info.numParams, info.i)

/-- `b`, `b.size`, `b.1.size` and so on: a variable, and which part of it. -/
partial def partOf? (e : Expr) : MetaM (Option (FVarId × Path)) := do
  match e.consumeMData with
  | .fvar x => return some (x, [])
  | .proj _ i e => return (← partOf? e).map fun (x, p) => (x, p ++ [i])
  | e =>
    let .const f _ := e.getAppFn | return none
    let some (_, params, i) ← fieldOf? f | return none
    unless e.getAppNumArgs = params + 1 do return none
    return (← partOf? e.appArg!).map fun (x, p) => (x, p ++ [i])

/-- A value is looked at (`lend`), or used up. -/
def mention (x : FVarId) (path : Path) (lend : Bool) : M Uses := do
  let nth := (← get).mentions.getD x 0
  modify fun s => { s with mentions := s.mentions.insert x (nth + 1) }
  unless (← get).tracked.contains x do return {}
  let m : Mention := { path, nth }
  let type ← typeOfPart x path
  if lend || (path ≠ [] && (← isPlain type)) then return { vars := .ofList [(x, { read := #[m] })] }
  if (← get).lent.contains x then
    let name ← x.getUserName
    require .copy type fun why =>
      { say := m!"`{name}` is only lent to this function, so it can't be used up.", hint := m!"There's only one: {why}."
        var := name, nth }
    return { vars := .ofList [(x, { read := #[m] })] }
  return { vars := .ofList [(x, { used := #[m], surely := #[path] })] }

/-- The same thing, without notes at the front, and with `(fun x => …) a` worked out. -/
partial def tidy (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .mdata _ f => tidy (mkAppN f e.getAppArgs)
  | .lam .. => if e.isApp then tidy e.headBeta else e
  | _ => e

/-- What to ask about a call. -/
def question (f : Name) (us : List Level) (args : Array Lean.Expr) : MetaM Question := do
  let info ← getFunInfo (mkConst f us)
  let known (a : Lean.Expr) := !a.hasFVar && !a.hasMVar && !a.hasLooseBVars
  let mut fixed : Array (Option Lean.Expr) := info.paramInfo.map fun _ => none
  for i in [0:min info.paramInfo.size args.size] do
    let p := info.paramInfo[i]!
    let a ← instantiateMVars args[i]!
    if p.isInstImplicit && known a && !(← isProp (← inferType a)) then
      fixed := fixed.set! i (some a)
      for d in p.backDeps do
        let a ← instantiateMVars args[d]!
        if known a then fixed := fixed.set! d (some a)
  if fixed.all (·.isNone) then return { f } else return { f, us, fixed }

/-- What a function does, if we can look into it. For a `partial` one that's the version Lean runs. -/
def body? (f : Name) : MetaM (Option Lean.Expr) := do
  if let some value := (← getConstInfo f).value? then return value
  return ((← getEnv).find? (Compiler.mkUnsafeRecName f)).bind (·.value?)

/-- Is this a `for` loop over a range of numbers, in a plain `Id.run do`? Then it calls the turns one after the other, and forgets about them. -/
def isPlainLoop (monad range : Lean.Expr) : MetaM Bool := do
  let r ← whnfR range
  return (← whnfR monad).isConstOf ``Id && (r.isConstOf ``Std.Legacy.Range || r.isAppOf ``Std.Rco)

/-- `Eq.rec` and the like for something that can't be, and `absurd`. Nothing ever gets there. -/
def isDeadEnd (f : Name) : Bool :=
  f == ``absurd || f == ``False.elim || f == ``False.rec || f == ``Empty.rec || f == ``False.casesOn || f == ``Empty.casesOn

/-- Short names, where the value of an argument isn't worked out first. What `return`, `break` and `continue` turn into are some, and so is `getD`, which only
works out its last argument if it has to. So look at what's behind them, with the monad that's really there. -/
def openUp? (f : Name) (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  if Compiler.hasMacroInlineAttribute env f || (env.getModuleIdxFor? f).any fun i => env.header.moduleNames[i.toNat]! == `Init.Control.Do then withOptions (smartUnfolding.set · false) (unfoldDefinition? e) else return none

/-- What a `match` looks like in each branch: the patterns, one for each thing that it looks at. The branch's own variables are left open. -/
def patternsOf {α : Type} (m : MatcherApp) (k : Array Expr → M α) : M α := do
  let f := mkAppN (mkConst m.matcherName m.matcherLevels.toList) m.params
  let .forallE _ motiveType _ _ ← whnf (← inferType f) | k #[]
  withLocalDeclD `motive motiveType fun motive => do
    let mut type ← inferType (mkAppN (mkApp f motive) m.discrs)
    let mut out := #[]
    for _ in m.alts do
      let .forallE _ alt rest _ ← whnf type | break
      out := out.push alt
      type := rest
    k out

/-- The patterns of one branch, with these variables in them. -/
def patterns (alt? : Option Expr) (xs : Array Expr) : MetaM (Array Expr) := do
  let some alt := alt? | return #[]
  let mut alt := alt
  for x in xs do
    let .forallE _ _ rest _ := alt | break
    alt := rest.instantiate1 x
  forallTelescope alt fun _ result => return result.getAppArgs

/-- The function's own arguments, and what it does with them. This comes from a theorem that Lean proves about each function, `f xs =
…`, so it's what you wrote, and not what Lean makes of a function that calls itself. -/
def withBody {α : Type} (q : Question) (k : Array Expr → Expr → M α) : M (Option α) := do
  let some value ← body? q.f | return none
  let info ← getConstVal q.f
  let levels (e : Lean.Expr) := if q.fixed.isEmpty then e else e.instantiateLevelParams info.levelParams q.us
  if let some eqn ← (try getUnfoldEqnFor? q.f catch _ => return none : MetaM _) then
    return ← forallTelescope (levels (← getConstVal eqn).type) fun xs eq => do
      let some (_, _, rhs) := eq.eq? | return none
      some <$> all rhs fun ys body => fix xs ys body
  some <$> all (levels value) fun ys body => fix #[] ys body
where
  fix (xs ys : Array Lean.Expr) (body : Lean.Expr) : M α := do
    let zs := xs ++ ys
    -- Put in what we know. Later arguments can have types that depend on it.
    let pairs := (zs.zip q.fixed).filterMap fun (z, a?) => a?.map (z, ·)
    if pairs.isEmpty then return ← k zs body
    let body ← mkLambdaFVars zs body
    let rec go (i : Nat) (body : Lean.Expr) (out : Array Lean.Expr) : Nat → M α
      | 0 => all body fun more body => k (out ++ more) body   -- knowing a type can show that it's a function
      | n + 1 => do
        let .lam x type b _ := body | k out body
        if let some (some a) := q.fixed[i]? then
          -- Its place in the list stays, so that the numbers still fit.
          withLocalDeclD x type fun z => go (i + 1) (b.instantiate1 a) (out.push z) n
        else withLocalDeclD x type fun z => go (i + 1) (b.instantiate1 z) (out.push z) n
    go 0 body #[] zs.size
  /-- Give it all its arguments, also the ones that it doesn't name. `IO` has one like that: the state of the world. -/
  all (e : Expr) (k : Array Expr → Expr → M α) : M α := do
    forallTelescopeReducing (← inferType e) fun xs _ => do
      -- Keep the names from the source.
      let names ← lambdaTelescope e fun ys _ => ys.mapM (·.fvarId!.getUserName)
      let lctx := (xs.zip names).foldl (fun lctx (x, n) => lctx.setUserName x.fvarId! n) (← getLCtx)
      withLCtx' lctx (k xs (mkAppN e xs).headBeta)

/-! ## Early ways out

In a `do` block, one line can end the whole block: `none` in `Option`, and an error in `Except`, `IO` and `New`. What comes after that line doesn't run then. So if you
still have something that you must use, it's gone.

`bind` says so itself, because it forgets the rest if there's an error. But often there can't be one: `Buf.free` never fails, and neither does a line with a `catch`
around it. So this part finds out if something can be an early way out. If not, `bind` keeps the rest. -/

/-- An early way out. -/
def isStop (c : Name) : Bool := c == ``Except.error || c == ``Option.none || c == ``EST.Out.error || c == ``EStateM.Result.error || c == `LeanLean.Asks.fail

/-- The other way: here's an answer, so go on with that. What the answer is doesn't matter here. -/
def isAnswer (c : Name) : Bool := c == ``Except.ok || c == ``Option.some || c == ``EST.Out.ok || c == ``EStateM.Result.ok || c == `LeanLean.Asks.done

/-- Could a value of this type be an early way out, or have one in it? If it's an open type, nobody knows, and then this is `ifOpen`. -/
partial def couldStop (type : Expr) (ifOpen := true) : MetaM Bool := do
  forallTelescopeReducing type fun _ type => do
    let type ← whnf type
    if type.isSort || (← isProp type) then return false
    let .const c _ := type.getAppFn | return ifOpen
    if [``Except, ``Option, ``EST.Out, ``EStateM.Result, `LeanLean.Asks].contains c then return true
    type.getAppArgs.anyM fun a => do if (← whnf (← inferType a)).isSort then couldStop a ifOpen else return false

/-- Something that isn't an early way out has been taken apart like this. So its parts aren't either. It's `false` if that can't be. -/
partial def takeApart (pattern : Expr) : M Bool := do
  let p := pattern.consumeMData
  if let .fvar x := p then
    -- Some types don't show that there's something in them that can stop, like `IO.FS.Stream`. About those we know nothing.
    if ← couldStop (← x.getType) then modify fun s => { s with sure := s.sure.insert x }
    return true
  let some c := p.getAppFn.constName? | return true
  let some (.ctorInfo info) := (← getEnv).find? c | return true
  if isStop c then return false
  if isAnswer c then return true
  p.getAppArgs[info.numParams:].toArray.allM takeApart

/-- Do we know already that this isn't an early way out? -/
partial def isSure (e : Expr) : M Bool := do
  match e.consumeMData.getAppFn with
  | .fvar x => return (← get).sure.contains x
  | .proj _ _ e => isSure e
  | _ => return false

mutual
/-- Does this always go on? For a function: does it, whatever you give it? If we can't tell, that's a no. -/
partial def goesOn (e : Expr) : M Bool := do
  let type ← inferType e
  unless ← couldStop type do return true
  if (← whnf type).isForall then return ← forallTelescopeReducing type fun xs _ => goesOn (mkAppN e xs)
  let e := tidy (← instantiateMVars e)
  if ← isSure e then return true
  match e.getAppFn with
  | .letE n type v body _ =>
    let rest (x : Expr) := goesOn (mkAppN (body.instantiate1 x) e.getAppArgs)
    if ← isFunction type then rest v
    else withLetDecl n type v fun x => do
      if (← couldStop type) && (← goesOn v) then discard <| takeApart x
      rest x
  | .proj _ _ e => partGoesOn e
  | .const f us =>
    let args := e.getAppArgs
    if isDeadEnd f then return true
    if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
      let sure ← m.discrs.mapM fun d => do return !(← isGone d) && (← couldStop (← inferType d)) && (← goesOn d)
      return ← patternsOf m fun types => do
        for (alt, n) in m.alts.zip m.altNumParams, i in [0:m.alts.size] do
          let fine ← lambdaBoundedTelescope alt n fun xs body => do
            let mut body := mkAppN body m.remaining
            for p in ← patterns types[i]? xs, d in m.discrs, s in sure do
              if p.isFVar && (← isFunction (← inferType d)) then body := body.replaceFVar p d
              else if s then unless ← takeApart p do return true
            goesOn body
          unless fine do return false
        return true
    if (f == ``ite || f == ``dite || f == ``cond) && args.size ≥ (if f == ``cond then 4 else 5) then
      let first := if f == ``cond then 2 else 3
      return ← #[args[first]!, args[first + 1]!].allM fun a => goesOn (mkAppN a args[first + 2:])
    if (f == ``Eq.rec || f == ``Eq.ndrec) && args.size ≥ 6 then return ← goesOn (mkAppN args[3]! args[6:])
    if let some e ← unfoldProjInst? e then return ← goesOn e
    if let some e ← openUp? f e then return ← goesOn e
    if let some (_, params, _) ← fieldOf? f then
      if h : params < args.size then return ← partGoesOn args[params]
    if let some (.ctorInfo info) := (← getEnv).find? f then
      if isStop f then return false
      if isAnswer f then return true
      return ← args[info.numParams:].toArray.allM fun a => return (← isGone a) || (← goesOn a)
    let q ← question f us args
    let sure ← (Array.range args.size).filterM fun i => do
      let a := args[i]!
      return !(← isGone a) && (← couldStop (← inferType a)) && (← goesOn a)
    answerGoesOn { q with sure }
  | _ => return false

/-- The same for a part of this. A type like `IO.FS.Stream` has functions in it that can fail, and doesn't say so. -/
partial def partGoesOn (e : Expr) : M Bool := do return (← couldStop (← inferType e)) && (← goesOn e)

/-- The same for a function's answer. While we're still at it, a function that calls itself goes on as far as we know: if it stops, then somewhere else. -/
partial def answerGoesOn (q : Question) : M Bool := do
  if let some known := (← get).goes[q]? then return known
  if (← get).goesOpen.contains q then
    modify fun s => { s with goesLeaned := s.goesLeaned.insert q }
    return true
  modify fun s => { s with goesOpen := s.goesOpen.insert q }
  let found? ← withBody q fun xs body => do
    for i in q.sure do if let some x := xs[i]? then discard <| takeApart x
    goesOn body
  let found := found?.getD false
  modify fun s => { s with goesOpen := s.goesOpen.erase q, goesLeaned := s.goesLeaned.erase q }
  if !found || (← get).goesLeaned.isEmpty then modify fun s => { s with goes := s.goes.insert q found }
  return found
end

/-- Follow the values through `e`. `call` finds out what another function needs. -/
partial def visit (call : Question → M (Array ArgNeeds)) (e : Expr) (lend := false) : M Uses := do
  let e := tidy (← instantiateMVars e)
  if let .letE n type v body nonDep := e.getAppFn then
    if e.isApp then return ← visit call (.letE n type v (mkAppN body e.getAppArgs) nonDep) lend
  if ← isGone e then return {}
  if let some (x, path) ← partOf? e then return ← mention x path lend
  match e with
  | .lit _ | .sort _ | .forallE .. | .mvar _ | .bvar _ | .fvar _ => return {}
  | .mdata _ e => visit call e lend
  | .letE n type v body _ =>
    -- A function with a name is as good as writing it out where it's used.
    if ← isFunction type then return ← visit call (body.instantiate1 v) lend
    let first ← visit call v
    withLetDecl n type v fun x => do
      track x.fvarId!
      first.andThen (← finish x.fvarId! (← visit call (body.instantiate1 x) lend))
  | .lam .. => later call e .unknown
  | .proj s i e => part call s i e
  | .const .. | .app .. =>
    let out ← app call e
    if (← whnf (← inferType e)).isForall then
      -- A function that still waits for something, like `f b`. It keeps what it already has.
      for a in e.getAppArgs do
        if !(← isGone a) && !(← isFunction (← inferType a)) then
          let mut p : Problem := { say := m!"" }
          if let some (x, _) ← partOf? a then
            p := { p with var := ← x.getUserName, nth := (← get).mentions[x]?.map (· - 1) }
          kept (← inferType a) p
      lendsLater e
    return out
where
  /-- A function that runs later: a `fun`, or something like `f b` that still waits for an argument. `n` says how it's going to be
  used. If it runs exactly once, it's as good as running it here. If it doesn't run because something else stops early, that's `step`. -/
  later (call) (e : Expr) (n : ArgNeeds) (step : Option Expr := none) : M Uses := do
    forallBoundedTelescope (← inferType e) (some (if e.isLambda then 100 else n.calls)) fun xs _ => do
      xs.forM (track ·.fvarId!)
      let mut inside ← finishAll xs (← visit call (mkAppN e xs))
      if n.outlives then inside ← takesAll inside
      if n.needs.isEmpty then return inside
      -- If it only ever gets called, with all its arguments, then it runs right there, and nobody keeps it. So it may look at things as often as it likes.
      let inPlace := n.inPlace || !n.outlives && xs.size ≤ n.calls && !(← whnf (← inferType (mkAppN e xs))).isForall
      for (x, v) in inside.vars do
        for m in if inPlace then v.used else v.used ++ v.read do
          let type ← typeOfPart x m.path
          if ← isFunction type then need x { needs := n.needs, calls := if inPlace then 100 else 0 }
          kept type { say := m!"", var := ← x.getUserName, nth := m.nth } n.needs step
      return { inside with dead := false }
  /-- Nobody knows when a task is done with something that it looks at. So a loan isn't enough, and it has to take it. -/
  takesAll (u : Uses) : M Uses := do
    let mut out := u
    for (x, v) in u.vars do
      for m in v.read do
        if covered v.surely m.path || (← isPlain (← typeOfPart x m.path)) then continue
        let name ← x.getUserName
        if (← get).lent.contains x then
          problem { say := m!"`{name}` is only lent to this function, and this task could still look at it when that's over."
                    hint := m!"Nobody could tell when it's safe to write there again.", var := name, nth := m.nth }
        let v := out.vars[x]?.getD {}
        let v : VarUse := { used := v.used.push m, read := v.read.filter (·.nth != m.nth), surely := v.surely.push m.path }
        out := { out with vars := out.vars.insert x v }
    return out
  /-- This is inside a function now, which could run many times, or never. -/
  kept (type : Expr) (p : Problem) (needs := #[Need.copy, .drop]) (step : Option Expr := none) : M Unit := do
    let what := if p.var.isAnonymous || p.var.hasMacroScopes then m!"Something here" else m!"`{p.var}`"
    for n in needs do
      if n == .drop then
        if let some step := step then
          let (when_, instead) ← wayOut step
          require n type fun why =>
            { p with say := m!"{what} gets lost {when_}."
                     hint := m!"What comes after that doesn't run then, and {why}.\nUse it {instead}." }
          continue
      require n type fun why =>
        { p with say := m!"{what} is kept inside a function that {if n == .copy then "could run many times" else "might never run"}."
                 hint := m!"That isn't possible: {why}." }
  /-- How to say that this step stops early, and how to look at that first. -/
  wayOut (step : Expr) : MetaM (MessageData × MessageData) := do
    let mut step := tidy step
    while [``liftM, ``monadLift, ``MonadLift.monadLift, ``MonadLiftT.monadLift].contains (step.getAppFn.constName?.getD .anonymous) do step := tidy step.appArg!
    let type ← whnf (← inferType step)
    let f := step.getAppFn.constName?.getD .anonymous
    if [``throw, ``throwThe, ``MonadExcept.throw, ``failure].contains f then return (m!"at the `{.ofConstName f}`", m!"before that")
    let text := toString (← ppExpr step)
    if text.length > 60 || text.contains '\n' then
      let name := if f == ``forIn || f == ``forIn' then m!"the loop before it" else if f == ``tryCatch || f == ``tryCatchThe then m!"the `try` before it" else m!"the step before it"
      return (m!"if {name} stops early", m!"before that, or catch the error and use it in both cases")
    if type.isAppOf ``Option then return (m!"if `{step}` is `none`", m!"before that, or in both cases of a `match {step} with`")
    if type.isAppOf ``Except then return (m!"if `{step}` is an error", m!"before that, or in both cases of a `match {step} with`")
    return (m!"if `{step}` fails", m!"before that, or in both cases of a `match ← observing {if step.isApp then m!"({step})" else m!"{step}"} with`")
  /-- A function that only looks, handed over as a value. Whoever calls it doesn't know that the thing is still there. -/
  lendsLater (e : Expr) : M Unit := do
    let .const f us := e.getAppFn | return
    let type ← instantiateForall (← instantiateTypeLevelParams (← getConstVal f) us) (e.getAppArgs[:arity (← getConstVal f).type])
    forallTelescope type fun xs _ => do
      for x in xs do
        let dom ← inferType x
        if isMarkedBorrowed dom then
          require .drop dom fun why =>
            { say := m!"`{.ofConstName f}` only looks at what it's given, so here that's forgotten."
              hint := m!"It has to go somewhere: {why}." }
  arity : Expr → Nat
    | .forallE _ _ b _ => arity b + 1
    | _ => 0
  track (x : FVarId) : M Unit := do
    let type ← x.getType
    unless ← isGone (.fvar x) do
      if !(← isPlain type) || ((← argument? x).isSome && (← isFunction type)) then modify fun s => { s with tracked := s.tracked.insert x }
  finishAll (xs : Array Expr) (u : Uses) : M Uses := xs.foldlM (fun u x => finish x.fvarId! u) u
  all (call) (es : Array Expr) : M Uses := do
    let mut out := {}
    for e in es do out ← out.andThen (← visit call e)
    return out
  /-- One part of something that has no name. The other parts are forgotten. -/
  part (call) (s : Name) (i : Nat) (e : Expr) : M Uses := do
    let out ← visit call e
    if let some info := getStructureInfo? (← getEnv) s then
      for j in [0:info.fieldNames.size] do
        if j ≠ i then
          let type ← inferType (.proj s j e)
          require .drop type fun why =>
            { say := m!"This takes one part of `{e}`, and forgets the others.", hint := m!"They have to go somewhere: {why}." }
    return out
  /-- The branches of a `match`. Each gets the parts, and whatever the match itself is applied to. -/
  branches (call) (alts : Array (Expr × Nat)) (lent : Bool) (more : Nat) (discrs : Array Expr := #[]) (types : Array Expr := #[]) : M Uses := do
    let mut out := #[]
    for (alt, n) in alts, i in [0:alts.size] do
      out := out.push (← lambdaBoundedTelescope alt n fun xs body => do
       forallBoundedTelescope (← inferType body) (some more) fun ys _ => do
        let mut xs := xs ++ ys
        let mut body := (mkAppN body ys).headBeta
        for p in ← patterns types[i]? xs, d in discrs do
          if (← isGone d) then continue
          if p.isFVar && (← whnf (← inferType d)).isForall then
            -- A function can't be taken apart. So this is only another name for it.
            body := body.replaceFVar p d
            xs := xs.erase p
          else
            if ← isSure d then unless ← takeApart p do return { dead := true }
            if ← isAction (← inferType d) then
              if let some (x, _) ← partOf? d then
                if (← argument? x).isSome then
                  for y in p :: p.getAppArgs.toList do if let .fvar y := y then
                    if ← isFunction (← y.getType) then modify fun s => { s with restOf := s.restOf.insert y (s.restOf.getD x x) }
        xs.forM (track ·.fvarId!)
        if lent then modify fun s => { s with lent := s.lent.insertMany (xs.map (·.fvarId!)) }
        finishAll xs (← visit call body))
    return Uses.oneOf out
  app (call) (e : Expr) : M Uses := do
    let args := e.getAppArgs
    let .const f us := e.getAppFn
      | -- A function that somebody handed us, or that a value has in it.
        let first ← match ← partOf? e.getAppFn with
          | some (x, []) =>
            need x { calls := args.size }
            mention x [] (lend := false)
          | _ => visit call e.getAppFn (lend := true)
        for a in args do
          if (← whnf (← inferType a)).isSort then
            for n in [Need.copy, .drop] do
              require n a fun why => { say := m!"Nobody can see what `{e.getAppFn}` does with this.", hint := m!"But {why}." }
        return ← first.andThen (← all call args)
    if isDeadEnd f then return { dead := true }
    if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
      -- Matching on something that's only lent gives parts that are only lent.
      let mut first : Uses := {}
      let mut lent := false
      for d in m.discrs do
        if (← whnf (← inferType d)).isForall then continue   -- each branch uses it in its own way
        let onLoan ← match ← partOf? d with
          | some (x, _) => (·.lent.contains x) <$> get
          | none => pure false
        lent := lent || onLoan
        first ← first.andThen (← visit call d (lend := onLoan))
      first ← first.andThen (← all call m.remaining)
      return ← patternsOf m fun types => do first.andThen (← branches call (m.alts.zip m.altNumParams) lent m.remaining.size m.discrs types)
    if (f == ``ite || f == ``dite) && args.size ≥ 5 then
      let first ← (← visit call args[2]!).andThen (← all call args[5:])
      return ← first.andThen (← branches call #[(args[3]!, if f == ``dite then 1 else 0), (args[4]!, if f == ``dite then 1 else 0)]
        false (args.size - 5))
    if (f == ``cond) && args.size ≥ 4 then
      let first ← visit call args[1]!
      return ← first.andThen (← branches call #[(args[2]!, 0), (args[3]!, 0)] false (args.size - 4))
    if (f == ``Bool.and || f == ``Bool.or) && args.size = 2 then
      -- `a && b` only looks at `b` if `a` is true.
      return ← (← visit call args[0]!).andThen (← branches call #[(args[1]!, 0), (mkConst ``Bool.true, 0)] false 0)
    if (f == ``Eq.rec || f == ``Eq.ndrec) && args.size ≥ 6 then
      return ← (← visit call args[3]!).andThen (← all call args[6:])
    if let some (s, params, i) ← fieldOf? f then
      if h : params < args.size then
        return ← (← part call s i args[params]).andThen (← all call args[params + 1:])
    let inPlace ← if (f == ``ForIn.forIn || f == ``ForIn'.forIn') && args.size ≥ 2 then isPlainLoop args[0]! args[1]! else pure false
    unless inPlace do if let some e' ← unfoldProjInst? e then return ← visit call e'
    if let some e' ← openUp? f e then return ← visit call e'
    if let some (.ctorInfo info) := (← getEnv).find? f then
      madeUp e info
      for a in args[info.numParams:] do
        if (← whnf (← inferType a)).isSort then
          for n in [Need.copy, .drop] do
            require n a fun why =>
              { say := m!"This hides what type it is.", hint := m!"Nobody could see any more that {why}." }
      -- The rest of an action runs once. Any other function that's put into something could be used in any way.
      let n := if [`LeanLean.Asks.ask, `LeanLean.Asks.back, `LeanLean.Asks.make].contains f then {} else .unknown
      let mut out := {}
      for a in args[info.numParams:] do
        out ← out.andThen (← if !(← isGone a) && (← isFunction (← inferType a)) then handOver call a n none else visit call a)
      return out
    ordinary call f us args e inPlace lend
  /-- A function that goes to somebody else, who needs `n` of it. -/
  handOver (call) (e : Expr) (n : ArgNeeds) (step : Option Expr) : M Uses := do
    if let some (x, []) ← partOf? e then
      need x n
      mention x [] (lend := false)
    else if e.hasAnyFVar (← get).tracked.contains then later call e n step
    else visit call e
  /-- If something stops early, `f` may forget argument `i`. But not if we know that nothing does. Otherwise, if it's a mistake for sure, this also says what
  could. -/
  early (call) (q : Question) (args : Array Expr) (i : Nat) (n : ArgNeeds) (forGood : Bool) : M (ArgNeeds × Option Expr) := do
    let mut sure := #[]
    let mut others := #[]
    for h : j in [0:args.size] do
      if j ≠ i && !(← isGone args[j]) && (← couldStop (← inferType args[j]) (ifOpen := false)) then
        if ← goesOn args[j] then sure := sure.push j else others := others.push j
    let ask (sure : Array Nat) : M ArgNeeds := return ((← call { q with sure := sure.qsort (· < ·) })[i]?).getD .unknown
    let n ← if sure.isEmpty then pure n else ask sure
    if n.needs.contains .drop && forGood then
      for j in others do unless (← ask (sure.push j)).needs.contains .drop do return (n, args[j]?)
    return (n, none)
  /-- Is there something in here that can't simply be forgotten? And is that a mistake for sure, or could whoever calls us still say that it's fine? -/
  mattersIfLost (e : Expr) : M (Bool × Bool) := do
    let mut matters := false
    for x in (collectFVars {} e).fvarIds do
      unless (← get).tracked.contains x do continue
      if (← argument? x).isSome && (← isFunction (← x.getType)) then matters := true
      for atom in ← atoms .drop (← x.getType) do
        matters := true
        if atom matches .marked _ then return (true, true)
    return (matters, false)
  /-- An ordinary call. -/
  ordinary (call) (f : Name) (us : List Level) (args : Array Expr) (e : Expr) (inPlace lend : Bool) : M Uses := do
    let mut asked? : Option (Array ArgNeeds) := none
    let waits := (← whnf (← inferType e)).isForall
    -- Something that isn't written in Lean and makes a `Task` runs what it's given on the side.
    let onTheSide := isExtern (← getEnv) f && ((← getConstVal f).type.find? (·.isConstOf ``Task)).isSome
    if (← body? f).isNone || ((← getConstInfo f).isUnsafe && !f.isInternal) then
      if let some (.marked type) := (← atoms .copy (← inferType e)).find? fun | .marked _ => true | _ => false then
        problem { say := m!"Nobody can see where `{.ofConstName f}` gets a `{type}` from.", hint := m!"It isn't written in Lean." }
    let type ← instantiateTypeLevelParams (← getConstVal f) us
    let mut type := type
    let mut out : Uses := {}
    -- First all the arguments are worked out, and only then does `f` get them. So `b.set 0 (b[1])` is fine: it looks, and then hands `b`
    -- over. What's lent to `f` comes last, because it has to be there for as long as `f` runs.
    let mut handed : Uses := {}
    let mut onLoan : Uses := {}
    for h : i in [0:args.size] do
      let arg := args[i]
      unless type.isForall do type ← whnf (type.instantiateRevRange 0 0 #[])
      let .forallE _ dom body _ := type | break
      type := body.instantiate1 arg
      let gone ← isGone arg
      -- Looking into `f` takes time, so only do it if something here depends on the answer.
      let tracked := (← get).tracked
      let matters ← if gone then
          if ← isProp (← inferType arg) then pure false else if (← inferType arg).isAppOf ``Erased then pure false
          else pure !(← isPlain arg)
        else if arg.hasAnyFVar tracked.contains then isFunction (← inferType arg) else pure false
      if matters && asked?.isNone then asked? := some (← call (← question f us args))
      let n := if matters then ((asked?.getD #[])[i]?).getD .unknown else {}
      if gone then
        -- What a loop has goes into a turn and comes back out of it. It's never copied on the way.
        let mut n := n
        if n.needs.contains .drop && !inPlace && !(← atoms .drop arg).isEmpty then n := (← early call (← question f us args) args i n false).1
        unless inPlace do for need in n.needs do
          require need arg fun why =>
            { say := m!"`{.ofConstName f}` {if need == .copy then "makes copies" else "may forget some"} of what you give it."
              hint := m!"That isn't possible here: {why}.", var := f, nth := some 0 }
      else if ← isFunction (← inferType arg) then
        let n := if waits then { n with needs := #[.copy, .drop] } else n
        let n := if inPlace then { ArgNeeds.unknown with inPlace } else { n with outlives := n.outlives || onTheSide }
        let mut n := n
        let mut step := none
        if n.needs.contains .drop && !waits && !inPlace then
          let (matters, forGood) ← mattersIfLost arg
          if matters then (n, step) ← early call (← question f us args) args i n forGood
        if let some (x, []) ← partOf? arg then
          need x n
          out ← out.andThen (← mention x [] lend)
        else if !matters || (n.calls = 0 && !arg.isLambda && !(← isAction (← inferType arg))) then
          out ← out.andThen (← visit call arg)
        else
          -- It runs once everything else is worked out, so what it looks at has to be there after that.
          onLoan ← onLoan.andThen (← later call arg n step)
      else
        let u ← visit call arg (lend := isMarkedBorrowed dom)
        if (← partOf? arg).isNone then out ← out.andThen u
        else if isMarkedBorrowed dom then onLoan ← onLoan.andThen u
        else handed ← handed.andThen u
        if isMarkedBorrowed dom && (← partOf? arg).isNone then
          require .drop (← inferType arg) fun why =>
            { say := m!"`{arg}` is only lent to `{.ofConstName f}`, and then forgotten."
              hint := m!"It has to go somewhere: {why}." }
    (← out.andThen handed).andThen onLoan
  /-- Only the file of a type may use its private constructor. Lean checks that when you write it out, but not for tactics. -/
  madeUp (e : Expr) (info : ConstructorVal) : M Unit := do
    let env ← getEnv
    unless isPrivateName info.name do return
    if (env.getModuleIdxFor? info.name).isNone then return
    for n in [Need.copy, .drop] do
      let type ← inferType e
      if type.isForall then continue
      if ← markOf n type then
        problem { say := m!"This makes up a `{.ofConstName info.induct}` out of nothing."
                  hint := m!"You can only get one from somebody who has one." }
        return

/-- Work one function out: what it needs, and its mistakes. -/
partial def work (q : Question) : M (Array ArgNeeds × Array Problem) := do
  let outer ← get
  -- The first guess is that it needs nothing. Whatever turns up is added, until nothing new does.
  let n ← forallTelescopeReducing (← getConstVal q.f).type fun xs _ => return xs.size
  let mut guess : Array ArgNeeds := outer.open_[q]?.getD (.replicate n {})
  repeat
    modify fun s => { s with
      open_ := s.open_.insert q guess, params := #[], needs := #[], problems := #[], mentions := {}, lent := {}, tracked := {} }
    if (← body? q.f).isNone then
      -- We can't look, so it might do anything with what it's given.
      guess := .replicate n .unknown
      break
    let _ ← withBody q fun xs body => do
      modify fun s => { s with params := xs.map (·.fvarId!), needs := xs.map fun _ => {} }
      let binders := (← getConstVal q.f).type
      let mut type := binders
      for x in xs do
        visit.track x.fvarId!
        if let .forallE _ dom body _ := type then
          if isMarkedBorrowed dom then modify fun s => { s with lent := s.lent.insert x.fvarId! }
          type := body
      for i in q.sure do if let some x := xs[i]? then discard <| takeApart x
      discard <| visit.finishAll xs (← visit needsOf body)
    let s ← get
    if s.needs == guess then break
    guess := s.needs
  let s ← get
  -- With the types filled in, a mistake can show up that the function on its own doesn't have. Then those types are the reason.
  unless s.problems.isEmpty do
    for a? in q.fixed, i in [0:guess.size] do
      if a?.isSome then guess := guess.set! i .unknown
  set { outer with known := s.known, leaned := s.leaned.erase q, goes := s.goes }
  return (guess, s.problems)
where
  needsOf (g : Question) : M (Array ArgNeeds) := do
    let s ← get
    if let some n := s.known[g]? then return n
    if let some n := s.open_[g]? then
      modify fun s => { s with leaned := s.leaned.insert g }
      return n
    let (n, _) ← work g
    -- A result that leaned on an unfinished guess about another function isn't final.
    if (← get).leaned.isEmpty then modify fun s => { s with known := s.known.insert g n }
    return n

/-! ## Telling the person -/

/-- `#needs f` shows what the check worked out about `f`. -/
elab "#needs " f:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let ((needs, problems), _) ← (work { f := name }).run {}
  forallTelescope (← getConstVal name).type fun xs _ => do
    let mut lines : Array MessageData := #[]
    for x in xs, { needs := n, .. } in needs do
      let isType ← isGone x
      unless n.isEmpty || !isType do
        let may := if n.contains .copy && n.contains .drop then "copied and forgotten"
          else if n.contains .copy then "copied" else "forgotten"
        lines := lines.push m!"{x} may be {may}"
    if !problems.isEmpty then logInfo m!"{.ofConstName name} has mistakes in it."
    else if lines.isEmpty then logInfo m!"{.ofConstName name} works for anything."
    else logInfo m!"{.ofConstName name} works if {.joinSep lines.toList ", and "}."

/-- What the check knows about functions from other files. It doesn't change, so it's worked out once. -/
initialize cache : IO.Ref (Std.HashMap Question (Array ArgNeeds)) ← IO.mkRef {}

/-- Every place in the source that mentions a variable and is still there when the program runs. -/
partial def places (ctx? : Option ContextInfo) : InfoTree → IO (Array (FVarId × Name × Bool × Syntax))
  | .context c t => places (c.mergeIntoOuter? ctx?) t
  | .hole _ => return #[]
  | .node info kids => do
    let mut out := #[]
    if let some ctx := ctx? then
      if let .ofTermInfo i := info then
        let isOriginal := (i.stx.getRange? (canonicalOnly := true)).isSome
        let (gone, name) ← ctx.runMetaM i.lctx do
          try
            let e ← instantiateMVars i.expr
            return (← isGone e, ← if let .fvar x := e then x.getUserName else pure .anonymous)
          catch _ => return (false, .anonymous)
        if gone then return #[]
        if let .fvar x := i.expr.consumeMData then
          if isOriginal then out := out.push (x, name, i.isBinder, i.stx)
        if let .const c _ := i.expr.consumeMData.getAppFn then
          if isOriginal && i.stx.isIdent then out := out.push (⟨c⟩, c, i.isBinder, i.stx)
    for t in kids do out := out ++ (← places ctx? t)
    return out

/-- Where a problem is, and the line where the value was used up before. -/
def Problem.place (p : Problem) (found : Array (FVarId × Name × Bool × Syntax)) : Option (Syntax × Option Syntax) := do
  let found := found.filter (·.2.1 == p.var)
  let (binders, others) := found.partition (·.2.2.1)
  let some n := p.nth | return (← binders[0]?.map (·.2.2.2), none)
  let (x, _) ← others[0]?
  guard (others.all (·.1 == x) && (x.name != p.var || others.size == 1))   -- two variables with the same name: better no place than a wrong one
  let start (s : Syntax) := s.getPos?.getD 0
  let sorted := others.map (·.2.2.2) |>.qsort (start · < start ·)
  let mentions := sorted.foldl (init := #[]) fun out s => if out.back?.any (start · == start s) then out else out.push s
  return (← mentions[n]?, p.earlier.bind (mentions[·]?))

/-- Is this a type with something marked in it? Types don't change, so each is looked at once. -/
initialize markedTypes : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- Does this function have to do with anything marked? Most don't, and then there's nothing to check: the type of everything in a
function is written in it somewhere. -/
def concerns (f : Name) : MetaM Bool := do
  let info ← getConstInfo f
  let names := info.type.getUsedConstants ++ ((← body? f).map (·.getUsedConstants)).getD #[]
  names.anyM fun c => do
    let env ← getEnv
    let c := if let some (.ctorInfo i) := env.find? c then i.induct else c
    if let some known := (← markedTypes.get).find? c then return known
    let some i := env.find? c | return false
    let found ← forallTelescopeReducing i.type fun xs result => do
      unless result.isSort do return false
      try
        let type := mkAppN (mkConst c (i.levelParams.map fun _ => .zero)) xs
        return ((← atoms .copy type) ++ (← atoms .drop type)).any fun | .marked _ => true | _ => false
      catch _ => return true
    -- The mark comes right after the type, so a type from this file isn't settled yet.
    if (env.getModuleIdxFor? c).isSome then markedTypes.modify (·.insert c found)
    return found

/-- Check one new function, and put each mistake where it happens. -/
def check (f : Name) (name : Syntax) (found : Array (FVarId × Name × Bool × Syntax)) : CommandElabM Unit := do
  let problems ← liftTermElabM do
    unless ← concerns f do return #[]
    try
      let ((_, problems), s) ← (work { f }).run { known := ← cache.get }
      let env ← getEnv
      cache.set (s.known.filter fun g _ => (env.getModuleIdxFor? g.f).isSome && g.fixed.all fun | some a => a.getUsedConstants.all fun c => (env.getModuleIdxFor? c).isSome | none => true)
      return problems
    catch e =>
      return #[{ say := m!"I couldn't follow what this function does with things that may not be copied or forgotten."
                 hint := e.toMessageData }]
  let mut seen : Array (Name × Option Nat) := #[]
  for p in problems do
    if p.var != .anonymous && seen.contains (p.var, p.nth) then continue
    seen := seen.push (p.var, p.nth)
    let (at_, before) := (p.place found).getD (name, none)
    let map ← getFileMap
    let line (s : Syntax) := (map.toPosition (s.getPos?.getD 0)).line
    let earlier := match before with
      | some b => if line b == line at_ then m!"It was already used up on this line. " else m!"It was already used up on line {line b}. "
      | none => m!""
    logErrorAt at_ m!"{p.say}\n{earlier}{p.hint}"

/-- Lean calls this after every command. -/
def onEveryCommand : Linter where
  run _ := do
    for tree in ← getInfoTrees do
      let names := tree.deepestNodes fun _ info _ => match info with
        | .ofTermInfo i => match i.isBinder, i.expr with
          | true, .const n _ => some (n, i.stx)
          | _, _ => none
        | _ => none
      let mut found? := none
      let mut done : NameSet := {}
      for (n, stx) in names do
        if done.contains n then continue
        done := done.insert n
        let some info := (← getEnv).find? n | continue
        unless info matches .defnInfo _ | .opaqueInfo _ do continue
        if ← liftCoreM (isProjectionFn n) then continue
        -- Two names that only the proofs about asking for memory use, and two for calling a function that somebody handed over. They stand for an answer that other code gives, and Lean makes no code for them.
        if (← getMainModule) matches `LeanLean.Runtime.Alloc.New | `LeanLean.Compiler.Functions | `LeanLean.Compiler.FunctionsOn && isNoncomputable (← getEnv) n then continue
        let found ← match found? with | some f => pure f | none => places none tree
        found? := some found
        check n stx found

initialize addLinter onEveryCommand

end LeanLean.Once
