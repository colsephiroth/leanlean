import LeanLean.Uses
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
- Of the branches of a `match` or an `if`, only one runs. So each may use the same thing.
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
  -- The rest is about the function being worked out.
  params   : Array FVarId := #[]
  needs    : Array ArgNeeds := #[]
  problems : Array Problem := #[]
  mentions : Std.HashMap FVarId Nat := {}
  lent     : FVarIdSet := {}
  tracked  : FVarIdSet := {}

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

/-- The function needs this of its own argument `x`, as well as what it needed before. -/
def need (x : FVarId) (n : ArgNeeds) : M Unit := do
  if let some i := (← get).params.idxOf? x then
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

def isFunction (type : Expr) : MetaM Bool := return (← whnf type).isForall

/-- The same as `require`, for a part of a variable. If that's a function the caller gave us, the caller has to know. -/
def requireOf (n : Need) (x : FVarId) (type : Expr) (p : MessageData → Problem) : M Unit := do
  if (← get).params.contains x && (← isFunction (← x.getType)) then need x { needs := #[n] }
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
  used. If it runs exactly once, it's as good as running it here. -/
  later (call) (e : Expr) (n : ArgNeeds) : M Uses := do
    forallBoundedTelescope (← inferType e) (some (if e.isLambda then 100 else n.calls)) fun xs _ => do
      xs.forM (track ·.fvarId!)
      let mut inside ← finishAll xs (← visit call (mkAppN e xs))
      if n.outlives then inside ← takesAll inside
      if n.needs.isEmpty then return inside
      for (x, v) in inside.vars do
        for m in if n.inPlace then v.used else v.used ++ v.read do
          let type ← typeOfPart x m.path
          if ← isFunction type then need x { needs := n.needs, calls := 0 }
          kept type { say := m!"", var := ← x.getUserName, nth := m.nth } n.needs
      return { vars := inside.vars.fold (fun m x v => m.insert x { v with surely := #[] }) {} }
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
  kept (type : Expr) (p : Problem) (needs := #[Need.copy, .drop]) : M Unit := do
    let what := if p.var.isAnonymous || p.var.hasMacroScopes then m!"Something here" else m!"`{p.var}`"
    for n in needs do
      require n type fun why =>
        { p with say := m!"{what} is kept inside a function that could run {if n == .copy then "many times" else "not at all"}."
                 hint := m!"That isn't possible: {why}." }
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
      if !(← isPlain type) || ((← get).params.contains x && (← isFunction type)) then modify fun s => { s with tracked := s.tracked.insert x }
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
  branches (call) (alts : Array (Expr × Nat)) (lent : Bool) (more : Nat) : M Uses := do
    let mut out := #[]
    for (alt, n) in alts do
      out := out.push (← lambdaBoundedTelescope alt n fun xs body => do
       forallBoundedTelescope (← inferType body) (some more) fun ys _ => do
        let xs := xs ++ ys
        let body := (mkAppN body ys).headBeta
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
    if f == ``absurd || f == ``False.elim || f == ``False.rec || f == ``Empty.rec || f == ``False.casesOn || f == ``Empty.casesOn then
      return { dead := true }
    if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
      -- Matching on something that's only lent gives parts that are only lent.
      let mut first : Uses := {}
      let mut lent := false
      for d in m.discrs do
        let onLoan ← match ← partOf? d with
          | some (x, _) => (·.lent.contains x) <$> get
          | none => pure false
        lent := lent || onLoan
        first ← first.andThen (← visit call d (lend := onLoan))
      first ← first.andThen (← all call m.remaining)
      return ← first.andThen (← branches call (m.alts.zip m.altNumParams) lent m.remaining.size)
    if (f == ``ite || f == ``dite) && args.size ≥ 5 then
      let first ← (← visit call args[2]!).andThen (← all call args[5:])
      return ← first.andThen (← branches call #[(args[3]!, if f == ``dite then 1 else 0), (args[4]!, if f == ``dite then 1 else 0)]
        false (args.size - 5))
    if (f == ``cond) && args.size ≥ 4 then
      let first ← visit call args[1]!
      return ← first.andThen (← branches call #[(args[2]!, 0), (args[3]!, 0)] false (args.size - 4))
    if (f == ``Eq.rec || f == ``Eq.ndrec) && args.size ≥ 6 then
      return ← (← visit call args[3]!).andThen (← all call args[6:])
    if let some (s, params, i) ← fieldOf? f then
      if h : params < args.size then
        return ← (← part call s i args[params]).andThen (← all call args[params + 1:])
    let inPlace ← if (f == ``ForIn.forIn || f == ``ForIn'.forIn') && args.size ≥ 2 then isPlainLoop args[0]! args[1]! else pure false
    unless inPlace do if let some e' ← unfoldProjInst? e then return ← visit call e'
    -- What `return`, `break` and `continue` turn into. These are only short names, so look at what's behind them, with the monad that's really there.
    let env ← getEnv
    if (env.getModuleIdxFor? f).any fun i => env.header.moduleNames[i.toNat]! == `Init.Control.Do then
      if let some e' ← unfoldDefinition? e then return ← visit call e'
    if let some (.ctorInfo info) := (← getEnv).find? f then
      madeUp e info
      for a in args[info.numParams:] do
        if (← whnf (← inferType a)).isSort then
          for n in [Need.copy, .drop] do
            require n a fun why =>
              { say := m!"This hides what type it is.", hint := m!"Nobody could see any more that {why}." }
      return ← all call args[info.numParams:]
    -- An ordinary call.
    let mut asked? : Option (Array ArgNeeds) := none
    let waits ← isFunction (← inferType e)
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
        unless inPlace do for n in n.needs do
          require n arg fun why =>
            { say := m!"`{.ofConstName f}` {if n == .copy then "makes copies" else "may forget some"} of what you give it."
              hint := m!"That isn't possible here: {why}.", var := f, nth := some 0 }
      else if ← isFunction (← inferType arg) then
        let n := if waits then { n with needs := #[.copy, .drop] } else n
        let n := if inPlace then { ArgNeeds.unknown with inPlace } else { n with outlives := n.outlives || onTheSide }
        if let some (x, []) ← partOf? arg then
          need x n
          out ← out.andThen (← mention x [] lend)
        else if !matters || (n.calls = 0 && !arg.isLambda) then
          out ← out.andThen (← visit call arg)
        else if inPlace then
          -- The loop starts once everything else is worked out, so what each turn looks at has to be there after that.
          onLoan ← onLoan.andThen (← later call arg n)
        else
          out ← out.andThen (← later call arg n)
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
      discard <| visit.finishAll xs (← visit needsOf body)
    let s ← get
    if s.needs == guess then break
    guess := s.needs
  let s ← get
  -- With the types filled in, a mistake can show up that the function on its own doesn't have. Then those types are the reason.
  unless s.problems.isEmpty do
    for a? in q.fixed, i in [0:guess.size] do
      if a?.isSome then guess := guess.set! i .unknown
  set { outer with known := s.known, leaned := s.leaned.erase q }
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
        -- Two names that only the proofs about asking for memory use, and one for calling a function that somebody handed over. They stand for an answer that other code gives, and Lean makes no code for them.
        if (← getMainModule) matches `LeanLean.New | `LeanLean.Functions && isNoncomputable (← getEnv) n then continue
        let found ← match found? with | some f => pure f | none => places none tree
        found? := some found
        check n stx found

initialize addLinter onEveryCommand

end LeanLean.Once
