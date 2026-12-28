import Lean

/-! # Names for long things, and what they speak of

What a function knows after fifty steps speaks of all fifty. If a long part gets a name, everything that uses it only says that name. And if the name is for something that holds in general, then Lean checks it once. -/

namespace LeanLean.Compile.Command
open Lean Meta Elab

/-- Of a proof that got a name, or of what a function gave back, only the type counts. So a theorem that uses it holds for all others like it too, and Lean doesn't have to go through that call again each time. -/
def onlyItsType (d : LocalDecl) : MetaM Bool := do return d.isLet && (d.type.isAppOfArity ``Subtype 2 || (← isProp d.type))

/-- The names that something speaks of. For some of them it's always only about the value in it (`x.val`, or what `x` says exists), and never about what's known of that value. Then this says how it's written. -/
structure Speaks where
  whole : FVarIdSet := {}
  value : Std.HashMap FVarId Expr := {}

/-- The name in `x.val` or `Classical.choose x`. -/
def valueOf? (e : Expr) : Option FVarId :=
  if (e.isAppOfArity ``Subtype.val 3 || e.isAppOfArity ``Classical.choose 3) && e.appArg!.isFVar then some e.appArg!.fvarId! else none

def Speaks.add (u : Speaks) (e : Expr) : MetaM Speaks := do
  let u ← IO.mkRef u
  e.forEach' fun e => do
    if !e.hasFVar then return false
    if let some x := valueOf? e then
      u.modify fun u => if u.value.contains x then u else { u with value := u.value.insert x e }
      return false
    if e.isFVar then u.modify fun u => { u with whole := u.whole.insert e.fvarId! }
    return true
  u.get

def Speaks.and (u v : Speaks) : Speaks :=
  { whole := v.whole.foldl (·.insert ·) u.whole, value := v.value.fold (fun m x e => m.insertIfNew x e) u.value }

/-- What `namedAs` has worked out: what the names for parts stand for, and the types without them, with everything that those speak of. -/
structure Spoken where
  parts : Std.HashMap FVarId Expr := {}
  types : Std.HashMap FVarId (Expr × Speaks) := {}

/-- `e` with something else for some names. What stands there has none of them in it. -/
def instead (put : Std.HashMap FVarId Expr) (e : Expr) : Expr := e.replace fun x => if !x.hasFVar then some x else if x.isFVar then put[x.fvarId!]? else none

/-- `x` is a new name. Is it only a name for a part of something? -/
partial def Spoken.learn (c : IO.Ref Spoken) (x : FVarId) : MetaM Unit := do
  let some v ← x.getValue? | return
  unless isPart v do return
  let v := instead (← c.get).parts v
  c.modify fun c => { c with parts := c.parts.insert x v }
where
  isPart (v : Expr) : Bool := match v.consumeMData with
    | .proj _ _ b => b.isFVar || isPart b
    | .fvar _ | .lit _ | .const .. => true
    -- A fixed number.
    | .app (.app (.const ``BitVec.ofNat _) _) n => n.isRawNatLit || n.isAppOfArity ``OfNat.ofNat 3
    | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit _)) _ => true
    | v => (v.isAppOfArity ``Subtype.val 3 || v.isAppOfArity ``Prod.fst 3 || v.isAppOfArity ``Prod.snd 3) && (v.appArg!.isFVar || isPart v.appArg!)

/-- Close `value` over all that it and its type speak of. This gives what those names are here, then the names, then the closed type and value. `open_` are names that are gone, because something else stands there. -/
def over (cache : IO.Ref Spoken) (open_ : Std.HashMap FVarId Expr) (type value : Expr) : MetaM (Array Expr × Array Expr × Expr × Expr) := do
  let parts := (← cache.get).parts
  let typeOf (x : FVarId) : MetaM (Expr × Speaks) := do
    if let some r := (← cache.get).types[x]? then return r
    let t := ShareCommon.shareCommon' (instead parts (← instantiateMVars (← x.getType)))
    let r := (t, ← Speaks.add {} t)
    cache.modify fun c => { c with types := c.types.insert x r }
    return r
  let said (e : Expr) : Expr := if open_.isEmpty then e else instead open_ e
  -- From the last name to the first, because the type of a name only speaks of earlier ones.
  let mut uses ← (← Speaks.add {} type).add value
  let mut xs : Array (LocalDecl × Expr) := #[]
  let mut values : Std.HashMap FVarId Expr := {}
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    let x := d.fvarId
    if uses.whole.contains x then
      let (t, u) ← typeOf x
      let t' := said t
      uses ← if open_.isEmpty || t' == t then pure (uses.and u) else uses.add t'
      xs := xs.push (d, t')
    else if let some e := uses.value[x]? then
      -- Any value would do here, so this doesn't have to say where it's from. That's what keeps these short: what the pool is after a step is only known from the pool before it, and so on.
      let t := e.getAppArgs[0]!
      uses ← uses.add t
      xs := xs.push (d, t)
      values := values.insert x e
  xs := xs.reverse
  let ys := xs.map (·.1.toExpr)
  let plain (e : Expr) : Expr := if values.isEmpty then e else e.replace fun e => do
    if !e.hasFVar then return e
    let x ← valueOf? e
    if values.contains x then some (.fvar x) else none
  let close (forall_ : Bool) (e : Expr) : MetaM Expr := do
    xs.size.foldRevM (init := (plain e).abstract ys) fun i _ e => do
      let (d, t) := xs[i]
      let type := (plain t).abstractRange i ys
      return if forall_ then .forallE d.userName type e .default else .lam d.userName type e .default
  return (ys.map fun x => values[x.fvarId!]?.getD x, ys, ← close true type, ← close false value)

/-- A definition for `e`, or a theorem if it's a proof, applied to everything that it speaks of. That's only possible if it makes sense without knowing what the names in it stand for. A name for a part of
something is the exception, because the part can stand there itself. If that's not enough for a proof, it's nearly always about the last thing that got a name or two, so then it says what those are. -/
partial def namedAs (cache : IO.Ref Spoken) (name : Name) (type e : Expr) : MetaM (Option Expr) := do
  let isThm ← isProp type
  let parts := (← cache.get).parts
  let (type, e) := ShareCommon.shareCommon' (instead parts type, instead parts e)
  let mut open_ : Std.HashMap FVarId Expr := {}
  for _ in [0:if isThm then 4 else 1] do
    let said (e : Expr) : Expr := if open_.isEmpty then e else instead open_ e
    let (type, value) := (said type, said e)
    let (xs, ys, type, value) ← over cache open_ type value
    let d := if isThm then Declaration.thmDecl { name, levelParams := [], type, value } else .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
    let env ← getEnv
    -- When something is missing, Lean's checker can look for it a very long time. A proof where nothing is missing takes far less than that.
    let there ← tryCatchRuntimeEx (withOptions (maxHeartbeats.set · 4000) (withOptions (Elab.async.set · false) (addDecl d)) *> return true) fun e => if e.isInterrupt then throw e else return false
    if there then return some (mkAppN (mkConst name) xs)
    setEnv env
    let some x ← ys.reverse.findM? fun x => do let d ← x.fvarId!.getDecl; return d.isLet && !(← onlyItsType d) | return none
    let some v ← x.fvarId!.getValue? | return none
    let v := instead parts v
    open_ := (open_.map fun _ w => instead (({} : Std.HashMap FVarId Expr).insert x.fvarId! v) w).insert x.fvarId! v
  return none

end LeanLean.Compile.Command
