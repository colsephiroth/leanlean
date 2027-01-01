import LeanLean.Compiler.Making
import LeanLean.Compiler.Ends
import Init.Internal.Order.While

/-! # `f.within`: what a function comes to if its calls end

This writes `f.once` and `f.within` from the text of `f`, as `Compiler/Ends.lean` says, and proves that they fit: if `f.within k x` gives an answer, that's what `f x` is. The compiler gets a third function, `f.run`, which does what `f` does, and
asks for the proof that this call ends within `k` calls. That's a function that ends, like every other one here.

Nothing in here has to be trusted. A mistake can only end in an error, because Lean checks each function and each proof. What a claim says is in `f.within`, and that's for people to read. -/

namespace LeanLean.Compile.Command
open Lean Meta Elab

-- This runs while Lean does, and never in a program that comes out.
set_option linter.panic false

namespace Within

/-- What's written already for a function: `what` is the function, as something that gets only what's there when the program runs. `name.within`, `name.run` and so on are about it. -/
structure Known where
  what : Expr
  name : Name
  /-- Does it call itself? Then a call takes one off the limit. -/
  again : Bool
  /-- The `partial` functions in there. Lean knows nothing about those, so what's proved about this one starts with "if they do what somebody wrote". -/
  assumes : Array Expr := #[]
  deriving Inhabited

initialize known : SimplePersistentEnvExtension Known (Array Known) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (fun m e => m ++ e) #[] }

/-- The function that's being written right now, and what stands for it: `self x`, which may give nothing, `run x h`, where `h` says that it doesn't, and the proofs of `Gives (self x) (f x)` and `self x = some (run x h)`. -/
structure Self where
  what  : Expr
  self  : Expr
  gives : Expr
  run   : Expr
  runIs : Expr
  /-- `(self x).isSome`, for the proof that `once` gives an answer if every inner call does. -/
  there : Expr
  /-- For a loop: what it does in one turn. -/
  turn? : Option Expr := none
  deriving Inhabited

/-- A function that's about to be written, or one that calls it back: what it is, and the name that it gets. -/
structure Member where
  what : Expr
  name : Name
  deriving Inhabited

/-- What a function does in one call, as functions of its arguments. The parts are those of `Out`. -/
structure Wrote where
  opt    : Expr
  gives  : Expr
  run    : Expr
  runIs  : Expr
  there? : Option Expr
  /-- What it does as somebody wrote it, without any `Option`. -/
  text   : Expr
  /-- `f x = text x`, if that isn't true by definition. -/
  same?  : Option Expr
  deriving Inhabited

structure Ctx where
  /-- The function that somebody wants to compile, and what all the names here begin with. -/
  given : Name
  root  : Name
  /-- The names that are taken. The functions for those come as soon as they're written. -/
  names : IO.Ref NameSet
  /-- What's being written right now, from the inside out. Functions that call each other are written together. -/
  writing : IO.Ref (List (Array Expr))
  /-- When it turns out that some functions call each other: all of them, before everything starts again from the first one. -/
  circle : IO.Ref (Array Expr)
  /-- A `return` in the middle of a loop gives the loop's state one more part, which is `none` in every turn. Then that isn't handed around. -/
  still : Bool := true
  /-- The limit for all other functions. -/
  limit : Expr
  /-- For each `partial` function, a proof that it does what somebody wrote. There isn't one, so whoever uses it has to assume it. -/
  sure  : IO.Ref (Array (Expr × Expr))
  self? : Option Self := none
  /-- The others that call this one back. -/
  mates : Array Self := #[]
  /-- How many steps of `go` are inside of each other right now. -/
  deep : Nat := 0

abbrev WithinM := ReaderT Ctx TermElabM

/-- Something that may give nothing, for an `e` that nobody proved to end. -/
structure Out where
  /-- What takes the place of `e`. -/
  opt   : Expr
  /-- `Gives opt e` -/
  gives : Expr
  /-- `(h : opt.isSome) → β` -/
  run   : Expr
  /-- `(h : opt.isSome) → opt = some (run h)` -/
  runIs : Expr
  /-- `opt.isSome`, if every inner call gives an answer. Nobody says so about other functions that may go on forever. -/
  there? : Option Expr

/-! ## Which functions are those? -/

/-- Can a call of this one go on forever by itself? -/
def endless (env : Environment) (c : Name) : Bool :=
  c == ``repeatM || (Elab.PartialFixpoint.eqnInfoExt.find? env c).isSome || (env.find? c matches some (.opaqueInfo _)) && env.contains (Compiler.mkUnsafeRecName c)

/-- Lean keeps the text of a `partial` function under another name, and calls itself by that in there. -/
def textOfPartial? (env : Environment) (c : Name) : Option ConstantInfo := match env.find? c with
  | some (.opaqueInfo _) => env.find? (Compiler.mkUnsafeRecName c)
  | _ => none

/-- All constants in the text of a function, but not in its proofs. -/
def textOf (env : Environment) (c : Name) : Array Name := match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants
  | _ => #[]

/-- What somebody wrote for a `partial` function, as an equation: `∀ x, f x = …`. It's only a proposition, and nothing says that it's true. -/
def asWritten (c : Expr) : MetaM Expr := do
  let .const n us := c | throwError "no name"
  let env ← getEnv
  let some text := (textOfPartial? env n).bind (·.value? (allowOpaque := true)) | throwError "I can't look into '{n}'."
  let text := (text.instantiateLevelParams ((← getConstInfo n).levelParams) us).replace fun e => match e with
    | .const m us => (Compiler.isUnsafeRecName? m).map (mkConst · us)
    | _ => none
  lambdaTelescope text fun xs body => do mkForallFVars xs (← mkEq (mkAppN c xs) body)

initialize reached : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- Does the text of `c` lead to one of those? -/
partial def leads (c : Name) : MetaM Bool := do
  let env ← getEnv
  if let some yes := (← reached.get).find? c then if yes || env.contains c then return yes
  -- Lean's loop over an iterator ends if somebody can show it, and the rules for those loops do. So that's an ordinary function.
  if [``WellFounded.extrinsicFix, ``WellFounded.extrinsicFix₂, ``WellFounded.extrinsicFix₃].contains c then return false
  if endless env c then reached.modify (·.insert c true); return true
  let some (.defnInfo d) := env.find? c | return false
  -- While it's being looked at, the answer is no. What it calls can lead back here.
  reached.modify (·.insert c false)
  if ← isProp d.type then return false
  for c' in textOf env c do
    if c' != c then if ← leads c' then reached.modify (·.insert c true); return true
  return false

/-- Is there something in `e` that may go on forever? What stands in a proof doesn't count. -/
partial def mayGoOn (e : Expr) : WithinM Bool := do
  let some hit ← findIn e | return false
  return hit
where
  findIn (e : Expr) : WithinM (Option Bool) := do
    for c in e.getUsedConstants do
      if ← leads c then if !(← isProp (← inferType (← mkConstWithFreshMVarLevels c))) then return some true
    return none

/-! ## The function of what's there when the program runs -/

/-- Is this clear from the start, so that a function gets written for each one of these? -/
def isStatic (type : Expr) : MetaM Bool := do
  if ← isProp type then return false
  let t ← whnf type
  if t.isForall || t.isSort then return true
  return t.getAppFn.constName?.any (isClass (← getEnv))

/-- The state of a loop is often a pair, or a pair with another one inside, like `(i, (sum, out))`. Here each part is something of its own. -/
partial def pairParts (x : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← inferType x)
  let (c, two) := if t.isAppOfArity ``Prod 2 then (``Prod, true) else (``MProd, t.isAppOfArity ``MProd 2)
  unless two do return #[x]
  if x.isAppOfArity (c ++ `mk) 4 then return (← pairParts (x.getArg! 2)) ++ (← pairParts x.appArg!)
  let part (n : Name) := mkApp3 (mkConst (c ++ n) t.getAppFn.constLevels!) t.appFn!.appArg! t.appArg! x
  return (← pairParts (part `fst)) ++ (← pairParts (part `snd))

/-- Names for those parts, and the pair of them. One that's always `none` gets no name. -/
partial def withParts {α : Type} (names : Array Name) (type : Expr) (none_ : Array Bool) (k : Array Expr → Expr → MetaM α) : MetaM α := go type 0 fun _ xs x => k xs x
where
  go (type : Expr) (i : Nat) (k : Nat → Array Expr → Expr → MetaM α) : MetaM α := do
    let t ← whnfR type
    if t.isAppOfArity ``Prod 2 || t.isAppOfArity ``MProd 2 then
      let (a, b) := (t.appFn!.appArg!, t.appArg!)
      go a i fun i xs x => go b i fun i ys y => k i (xs ++ ys) (mkApp4 (mkConst (t.getAppFn.constName! ++ `mk) t.getAppFn.constLevels!) a b x y)
    else if t.isConstOf ``PUnit then k (i + 1) #[] (mkConst ``PUnit.unit t.constLevels!)
    else if none_[i]?.getD false then k (i + 1) #[] (mkApp (mkConst ``Option.none t.getAppFn.constLevels!) t.appArg!)
    else withLocalDeclD (names[i]?.getD `now) type fun x => k (i + 1) #[x] x

/-- `(a, b).1` is `a`. -/
partial def openPairs (e : Expr) : Expr := e.replace fun e =>
  let part (s : Expr) (i : Nat) : Option Expr :=
    let s := openPairs s
    if s.isAppOfArity ``Prod.mk 4 || s.isAppOfArity ``MProd.mk 4 then some (s.getArg! (i + 2)) else none
  match e with
  | .proj _ i s => part s i
  | .app (.app (.app (.const c _) _) _) s => if c == ``Prod.fst || c == ``MProd.fst then part s 0 else if c == ``Prod.snd || c == ``MProd.snd then part s 1 else none
  | _ => none

/-- What somebody called the variables of a loop. A `do` block takes the state apart again at the start of each turn, like in `have i := s.1`, and that's where the names are. -/
def namesIn (f : Expr) (type : Expr) : MetaM (Array Name) := do
  let found ← IO.mkRef (#[] : Array (List Bool × Name))
  let rec path (v : Expr) : Option (List Bool) := match v with
    | .bvar _ => some []
    | .app (.app (.app (.const c _) _) _) s => if c == ``Prod.fst || c == ``MProd.fst then (path s).map (· ++ [false]) else if c == ``Prod.snd || c == ``MProd.snd then (path s).map (· ++ [true]) else none
    | _ => none
  let rec look : Expr → Nat → MetaM Unit
    | .letE n _ v b _, k => do
      if let some p := path v then unless (← found.get).any (·.1 == p) do found.modify (·.push (p, n.eraseMacroScopes))
      look b k
    | .lam _ _ b _, k => look b k
    | .app f a, k => do look f k; look a k
    | .mdata _ b, k => look b k
    | _, _ => return
  look f 0
  let found ← found.get
  let rec all (t : Expr) (p : List Bool) (fuel : Nat) : MetaM (Array Name) := do
    let name := ((found.find? (·.1 == p)).map (·.2)).getD `now
    let fuel + 1 := fuel | return #[name]
    let t ← whnfR t
    if t.isAppOfArity ``Prod 2 || t.isAppOfArity ``MProd 2 then return (← all t.appFn!.appArg! (p ++ [false]) fuel) ++ (← all t.appArg! (p ++ [true]) fuel)
    return #[name]
  all type [] 40

/-- Lean's loop, and the plain ones from `Runtime/Core/Loop.lean` and `Runtime/Core/RowWays.lean`: where the state stands among their arguments. -/
def loops : List (Name × Nat) := [(``repeatM, 6), (``turns, 4), (``turnsBy, 6), (``countOver, 5), (``countBy, 8), (``loopOver, 5), (``goOver, 5), (``goBack, 5), (``eachIn, 6), (``eachItem, 7), (``eachNumber, 6), (``eachBy, 8)]

/-- A loop without its state: what it does in one turn. Two loops with the same one are the same loop, somewhere on the way. -/
def turnOf (e : Expr) : MetaM (Option Expr) := do
  let some at_ := e.getAppFn.constName?.bind fun g => loops.lookup g | return none
  let args ← e.getAppArgs.zipIdx.filterM fun (a, i) => do pure (i < at_) <&&> isStatic (← inferType a)
  return some (mkAppN e.getAppFn (args.map (·.1)))

/-- Is this `none`? -/
def isNone (e : Expr) : Bool := e.isAppOfArity ``Option.none 1

/-- Is it a small thing, so that it may stand there twice? -/
partial def isSmall (e : Expr) : Bool := match e with
  | .mdata _ e => isSmall e
  | e => e.isFVar || e.isLit || e.isConst || e.isAppOfArity ``OfNat.ofNat 3 || (match e with | .proj _ _ s => isSmall s | .app .. => e.isAppOfArity ``Limit.calls 1 | _ => false)

/-- Does this function use its argument once at most, and not inside of another function? -/
def usedOnce (c : Expr) : Bool := match c with
  | .lam _ _ b _ => count b 0 ≤ 1
  | _ => false
where count (e : Expr) (i : Nat) : Nat := if !e.hasLooseBVar i then 0 else match e with
  | .bvar j => if i == j then 1 else 0
  | .app f a => count f i + count a i
  | .mdata _ b | .proj _ _ b => count b i
  | .letE _ t v b _ => count t i + count v i + count b (i + 1)
  | .lam _ t b _ | .forallE _ t b _ => 2 * (count t i + count b (i + 1))
  | _ => 0

/-- Is this a step of a `do` block, or the name of a function that's written right here? It's only a way to write things down, so it gets opened right away. -/
def isDo (e : Expr) : MetaM Bool := do
  if e.isLet || e.getAppFn.isLambda then return true
  let .const c _ := e.getAppFn | return false
  if c == ``Id.run || c == ``Function.comp && e.getAppNumArgs > 5 then return true
  -- What `bind` and the others do in a monad often has a name of its own.
  if let .str i s := c then
    if s.startsWith "_aux_" && (← isInstance i) then return true
    if [``EST, ``ST, ``EStateM, ``StateT, ``ExceptT, ``ReaderT, ``OptionT, ``Except, ``Option, ``StateRefT'].contains i && ["bind", "pure", "map", "throw", "run", "run'", "get", "set", "modifyGet", "lift", "read", "mk", "bindCont"].contains s then return true
  if [``get, ``set, ``modify, ``getThe, ``modifyThe, ``getModify, ``throwThe, ``liftM, ``read, ``readThe].contains c then return true
  let some info ← getProjectionFnInfo? c | return false
  return info.fromClass && [``Bind, ``Pure, ``Functor, ``Seq, ``SeqLeft, ``SeqRight, ``MonadExcept, ``MonadExceptOf, ``MonadState, ``MonadStateOf, ``MonadLift, ``MonadLiftT, ``MonadReader, ``MonadReaderOf, ``Alternative].contains c.getPrefix && e.getAppNumArgs > info.numParams + 1

/-- One step into the definition of what stands in front. What it gets can turn up there more than once, and then it keeps a name, so that nothing is worked out twice. -/
partial def inFront (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  if e.getAppFn.isConst then
    for i in [0:args.size] do
      let a := args[i]!
      let t ← inferType a
      if isSmall a || (← isProof a) || (← isStatic t) then continue
      let b ← withLocalDeclD `x t fun x => do return (← inFront (mkAppN e.getAppFn (args.set! i x))).abstract #[x]
      let c := Expr.lam `x t b .default
      return if usedOnce c then b.instantiate1 a else .letE `x t a b false
  step e
where step (e : Expr) : MetaM Expr := do
  let e' ← withConfig (fun c => { c with zetaDelta := false, zeta := false }) (whnfCore e)
  if e' != e then return e'
  if let .proj _ i b := e.getAppFn then if let some v ← projectCore? (← whnf b) i then return v.beta e.getAppArgs
  if let some e' ← unfoldProjInst? e then return e'.headBeta
  if let some e' ← unfoldDefinition? e then return e'.headBeta
  throwError "So far I can't follow this:{indentExpr e}"

/-- `(a, b).1` is `a`, and a `match` that looks at a constructor goes only one way. -/
def tidy (e : Expr) : MetaM Expr := do
  let e' ← Meta.transform (openPairs e) (post := fun e => do
    let e' := openPairs e
    if e' != e then return .visit e'
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .letE n t v b nd := e.getAppFn then
      if v.isFVar then return .visit ((b.instantiate1 v).beta e.getAppArgs)
      if !e.isLet then return .visit (.letE n t v (mkAppN b (e.getAppArgs.map (·.liftLooseBVars 0 1))) nd)
    if !e.isLet && (← isDo e) && !(← isStatic (← inferType e)) then return .visit (← inFront e)
    let some app ← matchMatcherApp? e | return .done e
    unless ← app.discrs.anyM fun d => isConstructorApp d do return .done e
    let e' ← withConfig (fun c => { c with zetaDelta := false, zeta := false }) (whnfCore e)
    return if e' == e then .done e else .visit e')
  return if ← isTypeCorrect e' then e' else e

/-- `c e` as a function of what's there when the program runs, and those arguments. Two calls of the same function have the same one. Without a `c`, it's `e` itself. -/
def split (e : Expr) (c? : Option Expr) (still : Bool) : MetaM (Expr × Array Expr) := do
  let c? ← c?.mapM fun c => tidy c
  let c? := c?.filter fun c => !(c matches .lam _ _ (.bvar 0) _)
  let f := e.getAppFn
  let args := e.getAppArgs
  let state? := (f.constName?.bind fun g => loops.lookup g).filter (· < args.size)
  let loop := f.isConstOf ``repeatM && args.size ≥ 7
  let clear ← args.mapM fun a => do isStatic (← inferType a)
  -- Whoever starts a loop knows that there's a state to begin with, so nobody has to hand that over.
  let here (i : Nat) : Bool := !clear[i]! && !(i == 4 && loop)
  let mut used : FVarIdSet := {}
  let mut todo := (c?.map fun c => (collectFVars {} c).fvarIds.toList).getD []
  for i in [0:args.size] do if clear[i]! then todo := (collectFVars {} args[i]!).fvarIds.toList ++ todo
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail
    if used.contains x then continue
    used := used.insert x
    todo := (collectFVars {} (← x.getType)).fvarIds.toList ++ todo
  let outside := (← getLCtx).foldl (init := #[]) fun xs d => if used.contains d.fvarId then xs.push d.toExpr else xs
  let mut dyn := outside
  let mut state := #[]
  for i in [0:args.size] do
    if here i then
      if some i == state? then
        state ← pairParts args[i]!
        dyn := dyn ++ (← state.filterM fun x => return !(still && isNone x) && !(← whnfR (← inferType x)).isConstOf ``PUnit)
      else dyn := dyn.push args[i]!
  let what ← go outside outside.toList #[] fun ys => do
    let front := args.map (·.replaceFVars outside ys)
    let c? := c?.map (·.replaceFVars outside ys)
    let rec more (i : Nat) (xs out : Array Expr) : MetaM Expr := do
      if h : i < args.size then
        if here i then
          let .forallE n t _ _ ← whnf (← inferType (mkAppN f out)) | throwError "I didn't expect this type."
          if some i == state? then
            let turn := (front.zip clear).filterMap fun (a, clear) => if clear && a.isLambda then some a else none
            let names ← match turn.back? with | some turn => namesIn turn t | none => pure #[]
            return ← withParts names t (state.map fun x => still && isNone x) fun zs x => do
              let out ← if loop then pure (out.set! 4 (← startOf front x)) else pure out
              more (i + 1) (xs ++ zs) (out.push x)
          withLocalDeclD (if n.hasMacroScopes || n.isAnonymous then `x else n) t fun x => more (i + 1) (xs.push x) (out.push x)
        else more (i + 1) xs (out.push front[i]!)
      else
        let e := mkAppN f out
        mkLambdaFVars (ys ++ xs) (match c? with | none => e | some c => .app c e)
    more 0 #[] #[]
  if what.hasFVar || what.hasMVar then throwError "So far I can't follow this:{indentExpr e}"
  return (what, dyn)
where
  /-- The answer of a loop is a part of its state, so there's one to begin with if there's a state. -/
  startOf (args : Array Expr) (state : Expr) : MetaM Expr := do
    if ← isDefEq args[0]! args[3]! then return mkApp2 (mkConst ``Nonempty.intro [← getLevel args[3]!]) args[3]! state
    return args[4]!
  go (outside : Array Expr) (l : List Expr) (ys : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
    match l with
    | [] => k ys
    | x :: l =>
      let type := (← instantiateMVars (← inferType x)).replaceFVars outside[:ys.size].toArray ys
      withLocalDeclD (← x.fvarId!.getUserName).eraseMacroScopes type fun y => go outside l (ys.push y) k

/-- The same, whatever the names in it are. -/
partial def nameless (e : Expr) : Expr := match e with
  | .lam _ t b i => .lam .anonymous t (nameless b) i
  | e => e

/-! ## Writing it -/

def someOf (β y : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) β y
def isSome (β o : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Option.isSome [0]) β o) (mkConst ``true)

/-- Is there a way through `e` that gives an answer? `ends` says for each of the functions in `selves` if one of its calls can end. Everything else in here has been written already, so some call of it does. -/
partial def canEnd (env : Environment) (selves : Array Expr) (ends : Array Bool) (e : Expr) : Bool :=
  let go := canEnd env selves ends
  match e with
  | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => go b
  | _ =>
    let args := e.getAppArgs
    if let some i := selves.idxOf? e.getAppFn then ends[i]! else match e.getAppFn.constName? with
    | some ``Option.none => false
    -- First one thing, then the next. Both have to come to an end.
    | some ``Option.bind => args.size < 4 || go args[2]! && go args[3]!
    | some ``ite | some ``dite => args.size < 5 || go args[3]! || go args[4]!
    | some c =>
      if let some m := Match.Extension.getMatcherInfo? env c then args.size < m.arity || (args[m.getFirstAltPos:m.getFirstAltPos + m.numAlts].toArray.any go)
      else if let (true, some (.inductInfo i)) := (isCasesOnRecursor env c, env.find? c.getPrefix) then
        let first := i.numParams + 1 + i.numIndices + 1
        args.size < first + i.numCtors || args[first:first + i.numCtors].toArray.any go
      else true
    | none => true

/-- `β`, for `Id β`. -/
partial def plainType (t : Expr) : Expr := if t.isAppOfArity ``Id 1 then plainType t.appArg! else t

def typeOf (e : Expr) : MetaM Expr := do return plainType (← instantiateMVars (← inferType e))

/-- An answer that's there already. -/
def Out.plain (y : Expr) : MetaM Out := do
  let y ← tidy y
  let β ← typeOf y
  let o := someOf β y
  withLocalDeclD `h (isSome β o) fun h => do
    return { opt := o, gives := mkApp2 (mkConst ``Ends.Gives.plain) β y, run := ← mkLambdaFVars #[h] y, runIs := ← mkLambdaFVars #[h] (mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``Option [0]) β) o), there? := some (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)) }

/-- Can somebody look at such a value to see which way to go on? -/
def isParts (type : Expr) : MetaM Bool := do
  return [``ForInStep, ``Sum, ``Prod, ``Except, ``Option, ``PProd, ``MProd, ``EStateM.Result, ``EST.Out, ``ST.Out].any fun c => type.getAppFn.isConstOf c

def letting (x : Expr) (o : Out) : MetaM Out := do
  let l (e : Expr) : MetaM Expr := mkLetFVars (usedLetOnly := true) #[x] e
  let β := (← whnfR (← instantiateMVars (← inferType o.opt))).appArg!
  let opt ← l o.opt
  withLocalDeclD `h (isSome β opt) fun h => do
    return { opt, gives := ← l o.gives, run := ← mkLambdaFVars #[h] (← l (o.run.beta #[h])), runIs := ← mkLambdaFVars #[h] (← l (o.runIs.beta #[h])), there? := ← o.there?.mapM fun e => l e }

/-- `c e` -/
def after (c? : Option Expr) (e : Expr) : Expr := match c? with
  | none => e
  -- Written down once, however often it's used.
  | some c => match c with
    | .lam n t b _ => if usedOnce c || isSmall e then b.instantiate1 e else .letE n t e b false
    | _ => c.beta #[e]

mutual
partial def branch? (e : Expr) : WithinM (Option Expr) := do
  let env ← getEnv
  if (e.find? fun e => e.isConstOf ``ite || e.isConstOf ``dite || e.isConstOf ``cond || (e.constName?.any fun c => (Match.Extension.getMatcherInfo? env c).isSome)).isNone then return none
  look e
partial def look (e : Expr) : WithinM (Option Expr) := do
  match e with
  | .mdata _ b => look b
  | .proj _ _ b => look b
  | .letE _ _ v b _ => do if let some x ← look v then return some x else look (b.instantiate1 v)
  | .app .. => do
    if e.isAppOf ``ite || e.isAppOf ``dite || (← matchMatcherApp? e).isSome then
      if ← isStatic (← inferType e) then return none
      return if ← isProof e then none else some e
    for a in e.getAppArgs do
      let t ← inferType a
      if (← isProp t) || (← isStatic t) then continue
      if let some x ← look a then return some x
    return none
  | _ => return none
end
/-- Is there an `if` or a `match` in here that isn't inside of a function? -/
def branches (e : Expr) : WithinM Bool := do return (← branch? e).isSome

/-- A part of a question that may go on forever, and isn't a question itself. -/
partial def partOf (p : Expr) : WithinM Expr := do
  for a in p.getAppArgs do
    if ← mayGoOn a then
      let t ← inferType a
      if (← isStatic t) then continue
      if t.isProp then return ← partOf a
      return a
  throwError "So far I can't follow this question:{indentExpr p}"

mutual

/-- What `c e` comes to, or `e` itself without a `c`. With `ways`, everything that goes two ways goes them right here. -/
partial def go (e : Expr) (c? : Option Expr) (ways := false) : WithinM Out := do
  let deep := (← read).deep
  -- Without this, a mistake in here would take Lean down with it, because a full stack is nothing that Lean can catch.
  if deep == 10000 then throwError "So far I can't follow this. I've gone ten thousand steps into it, and it doesn't get any simpler:{indentExpr e}"
  withReader ({ · with deep := deep + 1 }) do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let goes ← mayGoOn e
  if let .letE n t v b _ := e then
    let v := openPairs v
    if v.isFVar || (← isStatic t) then return ← go (b.instantiate1 v) c? ways
    if (← isParts (← whnfR (plainType t))) && (← isConstructorApp v) then return ← go (b.instantiate1 v) c? ways
    if ← mayGoOn v then return ← go v (some (.lam n t (after c? b) .default)) ways
    if b.hasLooseBVars && (← branches v) then return ← go v (some (.lam n t (after c? b) .default)) true
    return ← withLetDecl n t v fun x => do
      let o ← go (b.instantiate1 x) c? ways
      letting x o
  if ← isDo e then unless e.getAppFn.isLambda do return ← go (← inFront e) c? ways
  if let .letE n t v b _ := e.getAppFn then return ← go (.letE n t v (mkAppN b (e.getAppArgs.map (·.liftLooseBVars 0 1))) false) c? ways
  if goes || ways then
    if let some (e', h) ← castAway? e then return ← same e e' h (← go e' c? ways) c?
    if let some o ← twoWays? e c? ways then return o
  unless goes do
    let some c := c? | do
      -- What a loop goes on with can still have an `if` in it. That's fine at the end.
      return ← Out.plain e
    -- Give the parts names, so that nothing is worked out twice.
    return ← if usedOnce c then go (c.beta #[e]) none else naming e fun e => do go (c.beta #[e]) none
  let f := e.getAppFn
  match e with
  | .proj s i b =>
    let t ← inferType b
    return ← go b (some (.lam `x t (← withLocalDeclD `x t fun x => do return (after c? (.proj s i x)).abstract #[x]) .default)) true
  | _ => pure ()
  if f.isLambda then
    let .lam n t b _ := f | unreachable!
    let args := e.getAppArgs
    return ← go (.letE n t args[0]! (mkAppN b (args[1:].toArray.map (·.liftLooseBVars 0 1))) false) c? ways
  let .const g _ := f | return ← go (← inFront e) c? ways
  let env ← getEnv
  let args := e.getAppArgs
  let recursive ← pure (g == ``repeatM || endless env g) <||> callsItself g
  -- A function that goes on forever can also come in as an argument, like the body of a `for` loop.
  let itself ← leads g <||> args.anyM fun a => do pure (← isStatic (← inferType a)) <&&> mayGoOn a
  if inside_ g then if itself then
    -- A `for` loop has a plain way too.
    if let some (e', h) ← otherWay? e then return ← same e e' h (← go e' c? ways) c?
  if recursive && itself then
    -- What goes in has to be there first.
    for i in [0:args.size] do
      let a := args[i]!
      let t ← inferType a
      if (← isStatic t) || (← isProp t) then continue
      let goesOn ← mayGoOn a
      if goesOn || (← branches a) then
        return ← pulling e i c?
    if let some c := c? then
      if (loops.lookup g).isSome then
        -- What comes after a loop goes in where the loop ends. Then nobody has to hand its state back.
        let (what, dyn) ← split e c (← read).still
        let turn? ← turnOf e
        let same ← match (← read).self? with
          | some s => pure (s.what == nameless what) <||> (pure (s.turn? == turn?) <&&> isDefEq s.what what)
          | none => pure false
        if same || (← read).self?.isNone || !(← mayGoOn c) then return ← calling (c.beta #[e]) what dyn (← turnOf e)
      let (what, dyn) ← split e none (← read).still
      return ← binding (← calling e what dyn (← turnOf e)) e (← typeOf e) c
    let (what, dyn) ← split e none (← read).still
    return ← calling e what dyn (← turnOf e)
  -- A function that gets one of those has to be looked into, and so has one that's written to look at only some of its arguments.
  if itself || Compiler.hasMacroInlineAttribute env g then
    if (env.find? g matches some (.defnInfo _)) || (← isProjectionFn g) then return ← go (← inFront e) c? ways
    throwError "I can't look into '{g}'."
  -- An ordinary function. What it gets has to be there first.
  for i in [0:args.size] do
    if ← mayGoOn args[i]! then return ← pulling e i c?
  throwError "So far I can't follow this:{indentExpr e}"
where
  inside_ (g : Name) : Bool := rowWays.any (·.1 == g)
  /-- `o` is right for `e'`, and that's the same as `e`. -/
  same (e e' h : Expr) (o : Out) (c? : Option Expr) : WithinM Out := do
    let β ← typeOf (match c? with | none => e | some c => c.beta #[e])
    let same ← match c? with | none => pure h | some c => mkCongrArg c h
    let (x, y) := match c? with | none => (e, e') | some c => (c.beta #[e], c.beta #[e'])
    return { o with gives := mkAppN (mkConst ``Ends.Gives.of_eq) #[β, o.opt, x, y, o.gives, same] }
  /-- Once Lean knows that `n` is 3, it says that a value is still the same one. Here it's that value right away. -/
  castAway? (e : Expr) : WithinM (Option (Expr × Expr)) := do
    let .const f [u, v] := e.getAppFn | return none
    let some rule := [(``Eq.ndrec_symm, ``ndrec_same), (``Eq.ndrec, ``ndrec_same'), (``Eq.rec, ``rec_same)].lookup f | return none
    let args := e.getAppArgs
    unless args.size ≥ 6 do return none
    let .lam _ _ β _ := args[2]! | return none
    let β := (if f == ``Eq.rec then β.bindingBody! else β).headBeta
    if β.hasLooseBVars then return none
    let h := mkAppN (mkConst rule [v, u]) #[args[0]!, β, args[1]!, args[4]!, args[3]!, args[5]!]
    return some (args[3]!.beta args[6:], ← args[6:].toArray.foldlM (fun h x => mkCongrFun h x) h)

/-- Names for the parts of a value, where they are something to work out. -/
partial def naming (e : Expr) (k : Expr → WithinM Out) : WithinM Out := do
  if isSmall e || (← isProof e) then return ← k e
  if ← isConstructorApp e then
    let some c ← isConstructorApp? e | return ← k e
    let args := e.getAppArgs
    let rec each (i : Nat) (out : Array Expr) : WithinM Out := do
      if h : i < args.size then
        if i < c.numParams then each (i + 1) (out.push args[i]) else naming args[i] fun a => each (i + 1) (out.push a)
      else k (mkAppN e.getAppFn out)
    return ← each 0 #[]
  let t ← inferType e
  if (← isStatic t) then return ← k e
  withLetDecl `x t e fun x => do letting x (← k x)

/-- Work out argument `i` first, and go on with what comes of it. -/
partial def pulling (e : Expr) (i : Nat) (c? : Option Expr) : WithinM Out := do
  let args := e.getAppArgs
  let a := args[i]!
  -- What's asked can be in a proposition, and there it's only a part of it.
  let t ← inferType a
  let part ← if ← mayGoOn a then (if (← isStatic t) || (← isProp a) || t.isProp then partOf a else pure a) else do
    let way := (← branch? a).getD a
    -- It can stand behind a name that `a` gives to something, like in `have r := x.1; match r with …`. Then it isn't in `a` as it is, so all of `a` comes first.
    pure (if (a.find? (· == way)).isSome then way else a)
  let α ← inferType part
  let rest ← withLocalDeclD `r α fun r => do
    let e' := e.replace fun x => if x == part then some r else none
    mkLambdaFVars #[r] (after c? e')
  let rest ← instantiateMVars rest
  go part (some rest) (← pure (!(← mayGoOn a)) <||> isParts (← whnfR (plainType α)))

/-- `o`, and then `c` with what comes of it. -/
partial def binding (o : Out) (e α c : Expr) : WithinM Out := do
  let .lam n _ b _ := c | throwError "not a function"
  if b == .bvar 0 then return o
  let n := if n.isAnonymous || n.hasMacroScopes then `r else n
  let (β, f, gives, run, runIs, there?) ← withLocalDeclD n α fun r => do
    let k ← go (b.instantiate1 r) none
    let β := (← whnfR (← instantiateMVars (← inferType k.opt))).appArg!
    let l (e : Expr) := mkLambdaFVars #[r] e
    return (β, ← l k.opt, ← l k.gives, ← l k.run, ← l k.runIs, ← k.there?.mapM fun e => l e)
  let opt := mkApp4 (mkConst ``Option.bind [0, 0]) α β o.opt f
  let cT ← withLocalDeclD n α fun r => do mkLambdaFVars #[r] (b.instantiate1 r)
  withLocalDeclD `h (isSome β opt) fun h => do
    let h₁ := mkApp5 (mkConst ``Ends.first) α β o.opt f h
    withLetDecl n α (o.run.beta #[h₁]) fun r => do
      let is := o.runIs.beta #[h₁]
      let h₂ := mkAppN (mkConst ``Ends.then_) #[α, β, o.opt, f, r, is, h]
      let y := run.beta #[r, h₂]
      return {
        opt, gives := mkAppN (mkConst ``Ends.Gives.next) #[α, β, o.opt, e, f, cT, o.gives, gives]
        run := ← mkLambdaFVars #[h] (← mkLetFVars #[r] y)
        runIs := ← mkLambdaFVars #[h] (← mkLetFVars #[r] (mkAppN (mkConst ``Ends.bound) #[α, β, o.opt, f, r, y, is, runIs.beta #[r, h₂]]))
        there? := do some (mkAppN (mkConst ``Ends.some_first) #[α, β, o.opt, f, ← o.there?, ← there?]) }

/-- Is it clear what this comes to? -/
partial def clear? (p : Expr) : Option Bool := match p with
  | .const ``True _ => some true
  | .const ``False _ => some false
  | .app (.app (.app (.const ``Eq _) _) (.const a _)) (.const b _) => if [``true, ``false].contains a && [``true, ``false].contains b then some (a == b) else none
  | _ => none

/-- An `if` or a `match`. -/
partial def twoWays? (e : Expr) (c? : Option Expr) (ways : Bool) : WithinM (Option Out) := do
  let args := e.getAppArgs
  let after (e : Expr) : Expr := match c? with | none => e | some c => c.beta #[e]
  if e.isAppOf ``ite && args.size ≥ 5 || e.isAppOf ``dite && args.size ≥ 5 then
    let (α, p, inst) := (args[0]!, args[1]!, args[2]!)
    if ← mayGoOn p then return some (← pulling e 1 c?)
    -- `while true` never stops here, and `false` never goes in.
    if let some yes := clear? p then return some (← go (((if yes then args[3]! else args[4]!).beta (if e.isAppOf ``ite then #[] else #[mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p inst (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst (if yes then ``true else ``false)))])).beta args[5:]) c? ways)
    -- In a monad, what comes of it can be a function, and here it gets its arguments.
    let more := args[5:].toArray
    let x := e
    let β ← typeOf (after e)
    let c ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (after (mkAppN z more))
    if x.isAppOf ``ite then
      let (a, b) := (← go (args[3]!.beta more) c? ways, ← go (args[4]!.beta more) c? ways)
      let opt := mkAppN (mkConst ``ite [1]) #[mkApp (mkConst ``Option [0]) β, p, inst, a.opt, b.opt]
      return ← withLocalDeclD `h (isSome β opt) fun h => do
        let side (yes : Bool) (o : Out) : MetaM Expr := withLocalDeclD `q (if yes then p else mkNot p) fun q => do
          mkLambdaFVars #[q] (o.run.beta #[mkAppN (mkConst (if yes then ``Ends.yes else ``Ends.no)) #[β, p, inst, a.opt, b.opt, q, h]])
        return some {
          opt, gives := mkAppN (mkConst ``Ends.Gives.either) #[α, β, p, inst, a.opt, b.opt, c, args[3]!, args[4]!, a.gives, b.gives]
          run := ← mkLambdaFVars #[h] (mkAppN (mkConst ``dite [1]) #[β, p, inst, ← side true a, ← side false b])
          runIs := ← mkLambdaFVars #[h] (mkAppN (mkConst ``Ends.either) #[β, p, inst, a.opt, b.opt, a.run, b.run, a.runIs, b.runIs, h])
          there? := do some (mkAppN (mkConst ``Ends.some_either) #[β, p, inst, a.opt, b.opt, ← a.there?, ← b.there?]) }
    let sideOf (yes : Bool) (f : Expr) : WithinM Out := withLocalDeclD `q (if yes then p else mkNot p) fun q => do
      let o ← go (f.beta (#[q] ++ more)) c? ways
      let l (e : Expr) := mkLambdaFVars #[q] e
      return ⟨← l o.opt, ← l o.gives, ← l o.run, ← l o.runIs, ← o.there?.mapM fun e => l e⟩
    let (a, b) := (← sideOf true args[3]!, ← sideOf false args[4]!)
    let opt := mkAppN (mkConst ``dite [1]) #[mkApp (mkConst ``Option [0]) β, p, inst, a.opt, b.opt]
    return ← withLocalDeclD `h (isSome β opt) fun h => do
      let side (yes : Bool) (o : Out) : MetaM Expr := withLocalDeclD `q (if yes then p else mkNot p) fun q => do
        mkLambdaFVars #[q] (o.run.beta #[q, mkAppN (mkConst (if yes then ``Ends.yes' else ``Ends.no')) #[β, p, inst, a.opt, b.opt, q, h]])
      return some {
        opt, gives := mkAppN (mkConst ``Ends.Gives.either') #[α, β, p, inst, a.opt, b.opt, c, args[3]!, args[4]!, a.gives, b.gives]
        run := ← mkLambdaFVars #[h] (mkAppN (mkConst ``dite [1]) #[β, p, inst, ← side true a, ← side false b])
        runIs := ← mkLambdaFVars #[h] (mkAppN (mkConst ``Ends.either') #[β, p, inst, a.opt, b.opt, a.run, b.run, a.runIs, b.runIs, h])
        there? := do some (mkAppN (mkConst ``Ends.some_either') #[β, p, inst, a.opt, b.opt, ← a.there?, ← b.there?]) }
  if let .const f _ := e.getAppFn then if let some info ← getSparseCasesOnInfo f then if args.size ≥ info.arity then return ← someCases e info c? ways
  let some app ← matchMatcherApp? e (alsoCasesOn := true) | return none
  -- It may be clear which one it is.
  let e' ← if ← app.discrs.anyM fun d => isConstructorApp d then withConfig (fun c => { c with zetaDelta := false, zeta := false }) (whnfCore e) else pure e
  if e' != e && !(← matchMatcherApp? e' (alsoCasesOn := true)).isSome then return some (← go e' c? ways)
  for i in [0:app.discrs.size] do
    let at_ := app.params.size + 1 + i
    if ← isStatic (← inferType app.discrs[i]!) then continue
    if ← mayGoOn app.discrs[i]! <||> branches app.discrs[i]! <||> isDo app.discrs[i]! then return some (← pulling e at_ c?)
  if ← isProof e then return none
  -- A function that somebody hands over goes right to where it's used.
  if ← app.discrs.anyM fun d => do isStatic (← inferType d) then if let some e' ← delta? e then return some (← go e'.headBeta c? ways)
  matching e app c? ways

/-- A `casesOn` that has a way of its own only for some of the constructors, and all others go the same way. Here each constructor gets one. -/
partial def someCases (e : Expr) (info : SparseCasesOnInfo) (c? : Option Expr) (ways : Bool) : WithinM (Option Out) := do
  let args := e.getAppArgs
  let after (e : Expr) : Expr := match c? with | none => e | some c => c.beta #[e]
  let x := args[info.majorPos]!
  if ← mayGoOn x <||> branches x <||> isDo x then return some (← pulling e info.majorPos c?)
  let more := args[info.arity:].toArray
  let .lam _ _ other _ := args[info.arity - 1]! | return none
  if other.hasLooseBVars then throwError "So far I can't follow this `match`:{indentExpr e}"
  -- What it does if this constructor made it.
  let way (ctor : Name) (fields : Array Expr) : Expr := match info.insterestingCtors.idxOf? ctor with
    | some i => (args[info.majorPos + 1 + i]!.beta fields).beta more
    | none => other.beta more
  if let some (ctor, fields) ← constructorApp'? (← whnfCore x) then return some (← go (way ctor.name fields[ctor.numParams:].toArray) c? ways)
  let type ← whnfR (← inferType x)
  let .const I us := type.getAppFn | return none
  let ind ← getConstInfoInduct I
  let at_ := info.majorPos
  unless ind.numIndices == 0 do throwError "So far I can't follow this `match`:{indentExpr e}"
  let β ← typeOf (after e)
  let params := type.getAppArgs
  let ways' ← ind.ctors.toArray.mapM fun ctor => do
    forallTelescope (← inferType (mkAppN (mkConst ctor us) params)) fun ys _ => do
      let o ← go (way ctor ys) c? ways
      let l (e : Expr) := mkLambdaFVars ys e
      return (⟨← l o.opt, ← l o.gives, ← l o.run, ← l o.runIs, ← o.there?.mapM fun e => l e⟩ : Out)
  let cases (u : Level) (motive : Expr) (t : Expr) (alts : Array Expr) : Expr := mkAppN (mkConst (mkCasesOnName I) (u :: us)) (params ++ #[motive, t] ++ alts)
  let over (k : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `t type fun t => do mkLambdaFVars #[t] (← k t)
  let motive ← over fun _ => return mkApp (mkConst ``Option [0]) β
  let optAt (t : Expr) : Expr := cases 1 motive t (ways'.map (·.opt))
  -- The same `match` about something else. The last way gets a proof about that, and doesn't use it.
  let back (t : Expr) : MetaM Expr := do
    let front := mkAppN e.getAppFn (args[:at_].toArray ++ #[t] ++ args[at_ + 1:info.arity - 1])
    let .forallE n d _ bi ← whnf (← inferType front) | throwError "I can't look into this:{indentExpr e}"
    let .forallE n' d' _ _ ← pure d | throwError "I can't look into this:{indentExpr e}"
    return after (mkAppN (.app front (.lam (if n'.isAnonymous then n else n') d' other bi)) more)
  let motiveG ← over fun t => return mkApp3 (mkConst ``Ends.Gives) β (optAt t) (← back t)
  let motiveR ← over fun t => mkArrow (isSome β (optAt t)) β
  let runAt (t : Expr) : Expr := cases 1 motiveR t (ways'.map (·.run))
  let motiveI ← over fun t => withLocalDeclD `h (isSome β (optAt t)) fun h => do mkForallFVars #[h] (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) β) (optAt t) (someOf β (mkApp (runAt t) h)))
  let motiveT ← over fun t => return isSome β (optAt t)
  let there? := do some (cases 0 motiveT x (← ways'.mapM (·.there?)))
  let (gives, runIs) := (cases 0 motiveG x (ways'.map (·.gives)), cases 0 motiveI x (ways'.map (·.runIs)))
  return some { opt := optAt x, gives, run := ← withLocalDeclD `h (isSome β (optAt x)) fun h => do mkLambdaFVars #[h] (mkApp (runAt x) h), runIs, there? }

partial def matching (e : Expr) (app : MatcherApp) (c? : Option Expr) (ways : Bool) : WithinM (Option Out) := do
  let after (e : Expr) : Expr := match c? with | none => e | some c => c.beta #[e]
  let β ← typeOf (after e)
  let optType := mkApp (mkConst ``Option [0]) β
  let elim (motive : Expr) (u : Level) : Expr :=
    let us := match app.uElimPos? with | some i => app.matcherLevels.set! i u | none => app.matcherLevels
    mkAppN (mkConst app.matcherName us.toList) (app.params ++ #[motive])
  let over (k : Array Expr → MetaM Expr) : MetaM Expr := lambdaTelescope app.motive fun xs _ => do mkLambdaFVars xs (← k xs)
  let motiveT ← over fun _ => return optType
  let mut type ← whnf (← inferType (mkAppN (elim motiveT 1) app.discrs))
  let mut outs : Array Out := #[]
  for alt in app.alts do
    let .forallE _ a b _ ← whnf type | throwError "I can't look into this:{indentExpr e}"
    let o ← forallTelescope a fun ys _ => do
      let o ← go ((alt.beta ys).beta app.remaining) c? ways
      let l (e : Expr) := mkLambdaFVars ys e
      return ⟨← l o.opt, ← l o.gives, ← l o.run, ← l o.runIs, ← o.there?.mapM fun e => l e⟩
    outs := outs.push o
    type := b.instantiate1 o.opt
  let optAt (xs : Array Expr) : Expr := mkAppN (mkAppN (elim motiveT 1) xs) (outs.map (·.opt))
  let opt := optAt app.discrs
  let back (xs : Array Expr) : Expr := after (mkAppN (mkAppN (elim app.motive (app.uElimPos?.elim 1 (app.matcherLevels[·]!))) xs) (app.alts ++ app.remaining))
  let motiveG ← over fun xs => return mkApp3 (mkConst ``Ends.Gives) β (optAt xs) (back xs)
  let motiveR ← over fun xs => mkArrow (isSome β (optAt xs)) β
  let runAt (xs : Array Expr) : Expr := mkAppN (mkAppN (elim motiveR 1) xs) (outs.map (·.run))
  let motiveI ← over fun xs => withLocalDeclD `h (isSome β (optAt xs)) fun h => do mkForallFVars #[h] (mkApp3 (mkConst ``Eq [1]) optType (optAt xs) (someOf β (mkApp (runAt xs) h)))
  let gives := mkAppN (mkAppN (elim motiveG 0) app.discrs) (outs.map (·.gives))
  let run := runAt app.discrs
  let runIs := mkAppN (mkAppN (elim motiveI 0) app.discrs) (outs.map (·.runIs))
  let motiveT ← over fun xs => return isSome β (optAt xs)
  let there? := do
    let all ← outs.mapM (·.there?)
    some (mkAppN (mkAppN (elim motiveT 0) app.discrs) all)
  -- Some of these `match`es are opened already. That's the same by definition, but Lean only sees it if it looks into the others too.
  let correct (e : Expr) : MetaM Bool := isTypeCorrect e <||> withOptions (smartUnfolding.set · false) (isTypeCorrect e)
  let fine ← pure app.uElimPos?.isSome <&&> correct gives <&&> correct run <&&> correct runIs
  if fine then
    return some { opt, gives, run := ← withLocalDeclD `h (isSome β opt) fun h => do mkLambdaFVars #[h] (mkApp run h), runIs, there? }
  -- Some ways only count if none of the ones before does. Then it's one constructor after the other.
  let some e' ← delta? e | throwError "I can't look into this:{indentExpr e}"
  return some (← go e'.headBeta c? ways)

/-- A call of something that has a `within`, or gets one now. -/
partial def calling (e what : Expr) (dyn : Array Expr) (turn? : Option Expr) : WithinM Out := do
  let ctx ← read
  let β ← typeOf e
  let same := nameless what
  let made (opt gives run runIs there : Expr) : MetaM Out := do
    withLocalDeclD `h (isSome β opt) fun h => do
      return { opt, gives, run := ← mkLambdaFVars #[h] (mkApp run h), runIs := ← mkLambdaFVars #[h] (mkApp runIs h), there? := some there }
  -- What comes after the loop may be written down in another way there.
  for s in ctx.self?.toArray ++ ctx.mates do if s.what == same || (turn?.isSome && s.turn? == turn? && (← isDefEq s.what same)) then
    return ← made (mkAppN s.self dyn) (mkAppN s.gives dyn) (mkAppN s.run dyn) (mkAppN s.runIs dyn) (mkAppN s.there dyn)
  if turn?.isSome && ctx.still then if (ctx.self?.bind (·.turn?)) == turn? then throwError .tagged `still "It isn't `none` in every turn."
  let k ← match (known.getState (← getEnv)).find? (·.what == same) with
    | some k => pure k
    | none => write what
  let calls := mkApp (mkConst ``Limit.calls) ctx.limit
  let sure' ← k.assumes.mapM assuming
  let opt := mkAppN (mkConst (k.name ++ `within)) (#[calls] ++ dyn)
  withLocalDeclD `h (isSome β opt) fun h => do
    let sure := if k.again then #[mkAppN (mkConst (k.name ++ `some_call)) (#[calls] ++ dyn ++ #[h]), h] else #[h]
    let args := dyn ++ #[ctx.limit] ++ sure
    return { there? := none, opt, gives := mkAppN (mkConst (k.name ++ `within_is)) (sure' ++ #[calls] ++ dyn), run := ← mkLambdaFVars #[h] (mkAppN (mkConst (k.name ++ `run)) args), runIs := ← mkLambdaFVars #[h] (mkAppN (mkConst (k.name ++ `run_is)) args) }

/-- A proof that a `partial` function does what somebody wrote. It has to be assumed further out. -/
partial def assuming (c : Expr) : WithinM Expr := do
  if let some (_, h) := (← (← read).sure.get).find? (·.1 == c) then return h
  let type ← asWritten c
  let h ← withLCtx {} {} do mkFreshExprMVar type .syntheticOpaque
  (← read).sure.modify (·.push (c, h))
  return h

/-- What a function does, once its name is opened, and the proof that this is the same. -/
partial def opening (e : Expr) : WithinM (Expr × Option Expr) := do
  if e.getAppFn.isLambda then
    let c := e.getAppFn
    let (body, some h) ← opening e.appArg! | throwError "no equation"
    return (.app c body, some (← mkCongrArg c h))
  let .const c us := e.getAppFn | throwError "no name"
  let args := e.getAppArgs
  let equation (h : Expr) (more : Array Expr) : MetaM (Expr × Option Expr) := do
    let h ← more.foldlM (fun h x => mkCongrFun h x) h
    let some (_, _, rhs) := (← instantiateMVars (← inferType h)).eq? | throwError "I can't look into '{c}'."
    return (rhs.headBeta, some h)
  if c == ``repeatM then
    let tail ← mkAppOptM ``Lean.Order.MonadTail #[args[1]!, ← mkAppOptM ``Monad.toBind #[args[1]!, args[2]!]]
    let some i ← synthInstance? tail | throwError "So far I can't say what a loop in this monad does if nobody proved that it ends:{indentExpr args[1]!}"
    return ← equation (mkAppN (mkConst ``repeatM.Internal.eq_of_monadTail us) #[args[0]!, args[1]!, args[2]!, args[3]!, i, args[4]!, args[5]!, args[6]!]) args[7:].toArray
  if (textOfPartial? (← getEnv) c).isSome then
    let h ← assuming (mkConst c us)
    let many := (← inferType h).getNumHeadForalls
    unless many ≤ args.size do throwError "So far I can't follow this:{indentExpr e}"
    return ← equation (mkAppN h args[:many]) args[many:].toArray
  if endless (← getEnv) c || (← callsItself c) then
    let some thm ← getUnfoldEqnFor? c (nonRec := true) | throwError "I can't look into '{c}'."
    let many := (← getConstInfo thm).type.getNumHeadForalls
    return ← equation (mkAppN (mkConst thm us) args[:many]) args[many:].toArray
  let some e' ← unfoldDefinition? e | throwError "I can't look into '{c}'."
  return (e'.headBeta, none)

/-- Write `once`, `within`, `run` and their proofs for one function. If it turns out that others call it back, all of them get written together. -/
partial def write (what : Expr) (name? : Option Name := none) : WithinM Known := do
  let ctx ← read
  let same := nameless what
  let around ← ctx.writing.get
  -- Somebody further out is this very function. Then everybody from there to here calls each other.
  if let some i := around.findIdx? (·.contains same) then
    ctx.circle.set <| (around.take (i + 1)).reverse.foldl (· ++ ·) #[]
    throwError .tagged `circle "These functions call each other."
  let before ← (saveState : TermElabM _)
  let names ← ctx.names.get
  let sure ← ctx.sure.get
  let rec tries (whats : Array Expr) (more : Nat) : WithinM Known := do
    ctx.writing.set (whats.map nameless :: around)
    let ks ← try some <$> writeAll (← named whats name?) catch e =>
      unless e.toMessageData.hasTag (· == `circle) && more > 0 && (← ctx.circle.get)[0]? == some same do throw e
      pure none
    if let some ks := ks then
      ctx.writing.set around
      return ks[0]!
    let all ← ctx.circle.get
    before.restore
    ctx.names.set names
    ctx.sure.set sure
    tries (#[what] ++ all[1:].toArray) (more - 1)
  tries #[what] 1000
where
  inner (e : Expr) : Expr := if e.getAppFn.isLambda then e.appArg! else e
  /-- Every one of them gets a name. Those that somebody wrote next to the function that's asked for have one of their own already. -/
  named (whats : Array Expr) (name? : Option Name) : WithinM (Array Member) := do
    let (given, root) := ((← read).given, (← read).root)
    let mut out := #[]
    for h : i in [0:whats.size] do
      let what := whats[i]
      let .const c _ := (inner what.getLambdaBody).getAppFn | throwError "no name"
      let taken (n : Name) : WithinM Bool := return (← getEnv).contains (n ++ `within) || (← (← read).names.get).contains n
      let mut name := root ++ if (loops.lookup c).isSome then `loop else .mkSimple c.components.getLast!.toString
      if i == 0 && name?.isSome then name := name?.get! else
        let own := c ++ root.replacePrefix given .anonymous
        if whats[0]!.getLambdaBody.getAppFn.isConstOf given && (← etaReduced what) && !(← taken own) then name := own else
          let base := name
          let mut i := 1
          while ← taken name do i := i + 1; name := base.appendIndexAfter i
      (← read).names.modify (·.insert name)
      out := out.push { what, name }
    return out
  /-- Is it a function with a name, and nothing else? -/
  etaReduced (what : Expr) : MetaM Bool := lambdaTelescope what fun xs e => return e.getAppFn.isConst && e.getAppArgs == xs

/-- The same for functions that call each other. Usually it's one.

With one function, `f.within k` is `f.once`, `k` times inside of itself. With several, that's done with all of them side by side: `f.together k` is a pair with what comes of `f` and of `g`, and `f.within k` is the first part of it. -/
partial def writeAll (ms : Array Member) : WithinM (Array Known) := do
  let given := (← read).given
  let one := ms.size == 1
  let first := ms[0]!
  let nat := mkConst ``Nat
  let limitType := mkConst ``Limit
  let define (n : Name) (type value : Expr) (code : Bool) : MetaM Unit := do
    let (type, value) := (← instantiateMVars type, ← instantiateMVars value)
    let d : DefinitionVal := { name := n, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
    if code then try addAndCompile (.defnDecl d) catch _ => unless (← getEnv).contains n do addDecl (.defnDecl d)
    else addDecl (.defnDecl d)
    enableRealizationsForConst n
    if n matches .str _ "within" then modifyEnv (fromText.addEntry · n)
  let prove (n : Name) (type value : Expr) : MetaM Unit := do
    addDecl <| .thmDecl { name := n, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value }
  -- What has to be assumed comes first, one line for each `partial` function in there.
  let assuming_ (n : Name) (xs : Array Expr) (type value : Expr) : WithinM (Array (Expr × Expr)) := do
    let value ← instantiateMVars (← mkLambdaFVars xs value)
    let type ← mkForallFVars xs type
    let needed := (← (← read).sure.get).filter fun (_, h) => (value.find? (· == h)).isSome
    let rec each (l : List (Expr × Expr)) (hs : Array Expr) (value : Expr) : MetaM Unit := do match l with
      | [] => prove n (← mkForallFVars hs type) (← mkLambdaFVars hs value)
      | (_, m) :: l => withLocalDeclD `as_written (← inferType m) fun h => each l (hs.push h) (value.replace fun e => if e == m then some h else none)
    each needed.toList #[] value
    return needed
  let nameOf (m : Member) : Name := (inner m.what.getLambdaBody).getAppFn.constName!
  let c := nameOf first
  let callsBack := !one || c == ``repeatM || endless (← getEnv) c || (← callsItself c)
  let option (β : Expr) : Expr := mkApp (mkConst ``Option [0]) β
  -- `f x = body`, so what's right for one is right for the other.
  let givesAll (β opt e body : Expr) (same? : Option Expr) (gives : Expr) : Expr := match same? with | none => gives | some h => mkAppN (mkConst ``Ends.Gives.of_eq) #[β, opt, e, body, gives, h]
  withLocalDeclD `limit limitType fun limit => do
  -- `(limit).calls` is `k` in what people read.
  let atK (k e : Expr) : Expr := (e.replaceFVar limit (mkApp (mkConst ``Limit.mk) k)).replace fun e =>
    if e.isAppOfArity ``Limit.calls 1 && e.appArg!.isAppOfArity ``Limit.mk 1 then some e.appArg!.appArg! else none
  let known_ (assumes : Array (Expr × Expr)) (again : Bool) : WithinM (Array Known) := ms.mapM fun m => do
    let k : Known := { what := nameless m.what, name := m.name, again, assumes := assumes.map (·.1) }
    modifyEnv (known.addEntry · k)
    return k
  let of (m : Member) (part : Name) : Name := m.name ++ part
  if !callsBack then
    let assumes ← lambdaTelescope first.what fun xs e => do
      let β ← typeOf e
      let (body, same?) ← opening e
      let o ← withReader (fun ctx => { ctx with limit, self? := none, mates := #[] }) (go body none)
      -- Then every call of it ends anyway.
      unless mentions limit (← instantiateMVars o.opt) do throwError .tagged `ordinary m!"'{c}' always ends."
      let assumes ← withLocalDeclD `k nat fun k => do
        define (of first `within) (← mkForallFVars (#[k] ++ xs) (option β)) (← mkLambdaFVars (#[k] ++ xs) (atK k o.opt)) true
        let within := mkAppN (mkConst (of first `within)) (#[k] ++ xs)
        assuming_ (of first `within_is) (#[k] ++ xs) (mkApp3 (mkConst ``Ends.Gives) β within e) (givesAll β (atK k o.opt) e body same? (atK k o.gives))
      let within := mkAppN (mkConst (of first `within)) (#[mkApp (mkConst ``Limit.calls) limit] ++ xs)
      withLocalDeclD `ends (isSome β within) fun h => do
        let all := xs ++ #[limit, h]
        define (of first `run) (← mkForallFVars all β) (← mkLambdaFVars all (o.run.beta #[h])) false
        prove (of first `run_is) (← mkForallFVars all (mkApp3 (mkConst ``Eq [1]) (option β) within (someOf β (mkAppN (mkConst (of first `run)) all)))) (← mkLambdaFVars all (o.runIs.beta #[h]))
      return assumes
    return ← known_ assumes false
  -- They call themselves, or each other. These say something about one of them, for all its arguments.
  let about {α : Type} [Inhabited α] (m : Member) (k : Array Expr → Expr → Expr → WithinM α) : WithinM α := lambdaTelescope m.what fun xs e => do k xs e (← typeOf e)
  let selfTypes ← ms.mapM fun m => about m fun xs _ β => mkForallFVars xs (option β)
  let givesOf (m : Member) (s : Expr) : WithinM Expr := about m fun xs e β => mkForallFVars xs (mkApp3 (mkConst ``Ends.Gives) β (s.beta xs) e)
  let shown (m : Member) : Name := if (loops.lookup (nameOf m)).isSome then `again else .mkSimple (nameOf m).components.getLast!.toString
  let withAll (ds : Array (Name × Expr)) (k : Array Expr → WithinM (Array Known)) : WithinM (Array Known) := withLocalDeclsDND ds k
  withAll ((ms.zip selfTypes).map fun (m, t) => (shown m, t)) fun selves => do
  let here := ms.zip selves
  withAll (← here.mapM fun (m, s) => return (`gives, ← givesOf m s)) fun gives => do
  withAll (← here.mapM fun (m, s) => return (`run, ← about m fun xs _ β => withLocalDeclD `h (isSome β (mkAppN s xs)) fun h => mkForallFVars (xs ++ #[h]) β)) fun runs => do
  withAll (← (here.zip runs).mapM fun ((m, s), r) => return (`runIs, ← about m fun xs _ β => withLocalDeclD `h (isSome β (mkAppN s xs)) fun h =>
    mkForallFVars (xs ++ #[h]) (mkApp3 (mkConst ``Eq [1]) (option β) (mkAppN s xs) (someOf β (mkAppN r (xs ++ #[h])))))) fun runIs => do
  withAll (← here.mapM fun (m, s) => return (`there, ← about m fun xs _ β => mkForallFVars xs (isSome β (mkAppN s xs)))) fun there => do
    let all ← ms.mapIdxM fun i m => return ({ what := nameless m.what, self := selves[i]!, gives := gives[i]!, run := runs[i]!, runIs := runIs[i]!, there := there[i]!, turn? := none } : Self)
    -- What each of them does in one call.
    let wrote ← ms.mapIdxM fun i m => about m fun xs e _ => do
      let (body, same?) ← opening e
      let (c?, inside) := if body.getAppFn.isLambda && e.getAppFn.isLambda then (some body.getAppFn, body.appArg!) else (none, body)
      -- The turn of a loop is about the arguments, so it has to be about these.
      let turn? ← turnOf (inner e)
      let o ← withReader (fun ctx => { ctx with limit, self? := some { all[i]! with turn? }, mates := (all.zipIdx.filter (·.2 != i)).map (·.1) }) (go inside c? (ways := (loops.lookup (nameOf m)).isSome))
      let l (e : Expr) : MetaM Expr := do mkLambdaFVars xs (← instantiateMVars e)
      return ({ opt := ← l o.opt, gives := ← l o.gives, run := ← l o.run, runIs := ← l o.runIs, there? := ← o.there?.mapM fun e => l e, text := ← l body, same? := ← same?.mapM fun e => l e } : Wrote)
    -- Whatever else may go on forever gets what's left of the limit.
    let others := wrote.any (mentions limit ·.opt)
    -- Can it end at all? At first nobody knows that of any of them, and each round finds more, until nothing changes.
    let env ← getEnv
    let mut ends := ms.map fun _ => false
    for _ in ms do ends := wrote.map fun w => canEnd env selves ends w.opt
    let never := (ms.zip ends).filterMap fun (m, yes) => if yes then none else some (nameOf m)
    unless never.isEmpty do
      throwError (if never[0]! == ``repeatM then m!"There's a loop in '{given}' that never stops, whatever happens. So no call that gets there ever ends, and a claim about the calls that end would say nothing."
        else if never.size == 1 then m!"'{never[0]!}' calls itself on every way through, so no call of it ever ends, and a claim about the calls that end would say nothing."
        else m!"{MessageData.andList (never.toList.map fun n => m!"'{n}'")} call each other on every way through, so no call of them ever ends, and a claim about the calls that end would say nothing.")
    -- All of them side by side, `(f, g)`, and what's in place `i`.
    let sideType := (selfTypes.pop).foldr (init := selfTypes.back!) fun a b => mkApp2 (mkConst ``Prod [0, 0]) a b
    let side (es : Array Expr) : Expr := ((es.zip selfTypes).pop.foldr (init := (es.back!, selfTypes.back!)) fun (e, a) (r, b) => (mkApp4 (mkConst ``Prod.mk [0, 0]) a b e r, mkApp2 (mkConst ``Prod [0, 0]) a b)).1
    let place (w : Expr) (i : Nat) : Expr := Id.run do
      let mut w := w
      let mut t := sideType
      for _ in [0:i] do
        w := mkApp3 (mkConst ``Prod.snd [0, 0]) t.appFn!.appArg! t.appArg! w
        t := t.appArg!
      return if i + 1 == ms.size then w else mkApp3 (mkConst ``Prod.fst [0, 0]) t.appFn!.appArg! t.appArg! w
    let places (w : Expr) : Array Expr := (Array.range ms.size).map (place w)
    -- The same for several propositions, all of them true.
    let bothType (ps : Array Expr) : Expr := ps.pop.foldr (init := ps.back!) (mkApp2 (mkConst ``And))
    let both (ps hs : Array Expr) : Expr := ((ps.zip hs).pop.foldr (init := (ps.back!, hs.back!)) fun (p, h) (q, r) => (mkApp2 (mkConst ``And) p q, mkApp4 (mkConst ``And.intro) p q h r)).2
    let which (h : Expr) (i : Nat) (ps : Array Expr) : Expr := Id.run do
      let mut h := h
      for j in [0:i] do h := mkApp3 (mkConst ``And.right) ps[j]! (bothType ps[j + 1:].toArray) h
      return if i + 1 == ms.size then h else mkApp3 (mkConst ``And.left) ps[i]! (bothType ps[i + 1:].toArray) h
    let timesOf (once k nothing : Expr) : MetaM Expr := do
      unless others do return mkAppN (mkConst ``Nat.repeat [0]) #[sideType, once, k, nothing]
      let f ← withLocalDeclD `i nat fun i => do withLocalDeclD `h (← mkAppM ``LT.lt #[i, k]) fun h => do mkLambdaFVars #[i, h] (once.beta #[i])
      return mkAppN (mkConst ``Nat.fold [0]) #[sideType, k, f, nothing]
    let pick (plain left : Name) : Expr := mkConst (if others then left else plain)
    let nothings ← ms.mapM fun m => about m fun xs _ β => mkLambdaFVars xs (mkApp (mkConst ``Option.none [0]) β)
    let nothing := side nothings
    -- One call of all of them. It gets what's left of the limit first, if anybody wants that.
    let onceOf (m : Member) (k : Expr) (inner : Array Expr) : Expr := mkAppN (mkConst (of m `once)) ((if others then #[k] else #[]) ++ inner)
    let once ← if one then pure (mkConst (of first `once)) else withLocalDeclD `k nat fun k => withLocalDeclD `w sideType fun w => do
      return Expr.lam `k nat ((← mkLambdaFVars #[w] (side (ms.map fun m => onceOf m k (places w)))).abstract #[k]) .default
    let once := if one || others then once else once.bindingBody!
    let withinAt (m : Member) (k : Expr) : Expr := mkApp (mkConst (of m `within)) k
    let assumes ← withLocalDeclD `k nat fun k => do
      let ks := if others then #[k] else #[]
      for (m, w) in ms.zip wrote do about m fun xs _ β => do
        define (of m `once) (← mkForallFVars (ks ++ selves ++ xs) (option β)) (← mkLambdaFVars (ks ++ selves ++ xs) (atK k (w.opt.beta xs))) true
      if one then
        define (of first `within) (← mkForallFVars #[k] selfTypes[0]!) (← mkLambdaFVars #[k] (← timesOf once k nothing)) true
      else
        define (of first `together) (← mkForallFVars #[k] sideType) (← mkLambdaFVars #[k] (← timesOf once k nothing)) true
        for (m, i) in ms.zipIdx do about m fun xs _ β => do
          define (of m `within) (← mkForallFVars (#[k] ++ xs) (option β)) (← mkLambdaFVars (#[k] ++ xs) (mkAppN (place (mkApp (mkConst (of first `together)) k) i) xs)) true
      -- If one gives an answer, that's what the function is.
      let P ← withLocalDeclD `w sideType fun w => do mkLambdaFVars #[w] (bothType (← ms.mapIdxM fun i m => givesOf m (place w i)))
      let start := both (← ms.mapIdxM fun i m => givesOf m nothings[i]!) <| ← ms.mapM fun m => about m fun xs e β => do
        mkLambdaFVars xs (← withLocalDeclD `r β fun r => do
          withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) (option β) (mkApp (mkConst ``Option.none [0]) β) (someOf β r)) fun h => do
            mkLambdaFVars #[r, h] (← mkNoConfusion (mkApp3 (mkConst ``Eq [1]) β e r) h))
      let next ← (ms.zip wrote).mapM fun (m, w) => about m fun xs e β => do
        mkLambdaFVars xs (givesAll β (mkAppN (onceOf m k selves) xs) e (w.text.beta xs) (w.same?.map (·.beta xs)) (atK k (w.gives.beta xs)))
      let step ← if one then mkLambdaFVars (ks ++ selves ++ gives) next[0]! else withLocalDeclD `w sideType fun w => do
        let types ← ms.mapIdxM fun i m => givesOf m (place w i)
        withLocalDeclD `gives (bothType types) fun h => do
          let put (e : Expr) : Expr := (e.replaceFVars selves (places w)).replaceFVars gives ((Array.range ms.size).map fun i => which h i types)
          mkLambdaFVars (ks ++ #[w, h]) (both (← ms.mapIdxM fun _ m => givesOf m (onceOf m k (places w))) (next.map put))
      let all (more : Array Expr) : Expr := mkAppN (pick ``Ends.each ``Ends.each_left) (#[sideType, once, nothing, P, start, step, k] ++ more)
      let assumes ← if one then about first fun xs e β => assuming_ (of first `within_is) (#[k] ++ xs) (mkApp3 (mkConst ``Ends.Gives) β (mkAppN (withinAt first k) xs) e) (all xs)
        else do
          let types ← ms.mapM fun m => givesOf m (withinAt m k)
          let assumes ← assuming_ (of first `together_is) #[k] (bothType types) (all #[])
          let is := mkAppN (mkConst (of first `together_is)) (assumes.map (·.2) ++ #[k])
          for (m, i) in ms.zipIdx do about m fun xs e β => do
            -- All of them assume the same, in the same order, also if one of them doesn't need all of that.
            discard <| assuming_ (of m `within_is) (#[k] ++ xs) (mkApp3 (mkConst ``Ends.Gives) β (mkAppN (withinAt m k) xs) e) (mkAppN (which is i types) xs)
          pure assumes
      -- Nobody can prove what a `partial` function does. But for any function at all: if the inner calls give what that one gives, then `once` gives what somebody wrote, with that one inside.
      let consts ← ms.mapM fun m => about m fun _ e _ => return e.getAppFn
      let env ← getEnv
      if consts.all fun f => f.isConst && (textOfPartial? env f.constName!).isSome then if let some wrote' := wrote.mapM (fun w => w.there?.map (w, ·)) then
        let gTypes ← consts.mapM fun f => inferType f
        withLocalDeclsDND (gTypes.zipIdx.map fun (t, i) => (if one then `g else (`g).appendIndexAfter (i + 1), t)) fun gs => do
          let forG (e : Expr) : Expr := e.replace fun e => (consts.idxOf? e).map (gs[·]!)
          let isType (m : Member) (s : Expr) : WithinM Expr := about m fun xs e β => mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) (option β) (mkAppN s xs) (someOf β (forG e)))
          withLocalDeclsDND (← here.mapM fun (m, s) => return (`inner, ← isType m s)) fun inner => do
            let gives' ← (here.zip inner).mapM fun ((m, s), h) => about m fun xs e β => do
              mkLambdaFVars xs (mkAppN (mkConst ``Ends.Gives.of_some) #[β, mkAppN s xs, forG e, forG e, mkAppN h xs, mkApp2 (mkConst ``rfl [1]) β (forG e)])
            let there' ← (here.zip inner).mapM fun ((m, s), h) => about m fun xs e β => mkLambdaFVars xs (mkAppN (mkConst ``Ends.some_of) #[β, mkAppN s xs, forG e, mkAppN h xs])
            for (m, w, o_there) in ms.zip wrote' do about m fun xs _ β => do
              let all := gs ++ selves ++ inner ++ xs
              let opt := mkAppN (onceOf m k selves) xs
              let text := forG (w.text.beta xs)
              let value := mkAppN (mkConst ``Ends.Gives.some_of) #[β, opt, text, (forG (w.gives.beta xs)).replaceFVars gives gives', (o_there.beta xs).replaceFVars there there']
              prove (of m `once_is) (← mkForallFVars all (mkApp3 (mkConst ``Eq [1]) (option β) opt (someOf β text))) (← mkLambdaFVars all value)
      -- With many functions, taking all of them apart again for each one would take Lean minutes. So what's needed about all of them side by side is said once.
      unless one do
        let whole := mkApp (mkConst (of first `together)) k
        withLocalDeclD `α (mkSort 1) fun α => do
          withLocalDeclD `at_ (← mkArrow sideType (option α)) fun g => do
          withLocalDeclD `none_ (mkApp3 (mkConst ``Eq [1]) (option α) (mkApp g nothing) (mkApp (mkConst ``Option.none [0]) α)) fun none_ => do
          withLocalDeclD `ends (isSome α (mkApp g whole)) fun h => do
            let all := #[k, α, g, none_, h]
            prove (of first `together_some) (← mkForallFVars all (← mkAppM ``LT.lt #[mkNatLit 0, k])) (← mkLambdaFVars all (mkAppN (pick ``Ends.some_call ``Ends.some_call_left) #[α, sideType, once, nothing, k, g, none_, h]))
          withLocalDeclD `at_ (← mkArrow sideType α) fun g => do
          withLocalDeclD `some_call (← mkAppM ``LT.lt #[mkNatLit 0, k]) fun pos => do
            let all := #[k, α, g, pos]
            let less ← mkAppM ``HSub.hSub #[k, mkNatLit 1]
            let after := mkAppN once ((if others then #[less] else #[]).push (mkApp (mkConst (of first `together)) less))
            prove (of first `together_call) (← mkForallFVars all (mkApp3 (mkConst ``Eq [1]) α (mkApp g whole) (mkApp g after.headBeta))) (← mkLambdaFVars all (mkAppN (pick ``Ends.one_call ``Ends.one_call_left) #[α, sideType, once, nothing, k, g, pos]))
      -- Whoever gives an answer had at least one call.
      for (m, i) in ms.zipIdx do about m fun xs _ β => do
        withLocalDeclD `ends (isSome β (mkAppN (withinAt m k) xs)) fun h => do
          let g ← withLocalDeclD `w sideType fun w => do mkLambdaFVars #[w] (mkAppN (place w i) xs)
          prove (of m `some_call) (← mkForallFVars (#[k] ++ xs ++ #[h]) (← mkAppM ``LT.lt #[mkNatLit 0, k]))
            (← mkLambdaFVars (#[k] ++ xs ++ #[h]) (mkAppN (if one then mkAppN (pick ``Ends.some_call ``Ends.some_call_left) #[β, sideType, once, nothing, k] else mkApp2 (mkConst (of first `together_some)) k β)
              #[g, mkApp2 (mkConst ``rfl [1]) (option β) (mkApp (mkConst ``Option.none [0]) β), h]))
      return assumes
    let calls := mkApp (mkConst ``Limit.calls) limit
    for m in ms do about m fun xs _ β => do
      let within := mkAppN (withinAt m calls) xs
      withLocalDeclD `some_call (← mkAppM ``LT.lt #[mkNatLit 0, calls]) fun pos => do
      withLocalDeclD `ends (isSome β within) fun h => do
        let all := xs ++ #[limit, pos, h]
        define (of m `run) (← mkForallFVars all β) (← mkLambdaFVars all (mkApp3 (mkConst ``Option.get [0]) β within h)) false
        prove (of m `run_is) (← mkForallFVars all (mkApp3 (mkConst ``Eq [1]) (option β) within (someOf β (mkAppN (mkConst (of m `run)) all)))) (← mkLambdaFVars all (mkApp3 (mkConst ``Ends.got) β within h))
    -- What it does: the inner calls have a limit that's one less.
    let less ← mkAppM ``HSub.hSub #[calls, mkNatLit 1]
    let limit' := mkApp (mkConst ``Limit.mk) less
    let calls' := mkApp (mkConst ``Limit.calls) limit'
    let inners := ms.map (withinAt · calls')
    let sured ← (ms.zip inners).mapM fun (m, inner) => about m fun xs _ β => withLocalDeclD `h (isSome β (mkAppN inner xs)) fun h => do
      let sureOf (part : Name) : MetaM Expr := mkLambdaFVars (xs ++ #[h]) (mkAppN (mkConst (of m part)) (xs ++ #[limit', mkAppN (mkConst (of m `some_call)) (#[calls'] ++ xs ++ #[h]), h]))
      return (← sureOf `run, ← sureOf `run_is)
    let put (e : Expr) : MetaM Expr := do Core.betaReduce (e.replaceFVars (#[limit] ++ selves ++ runs ++ runIs) (#[limit'] ++ inners ++ sured.map (·.1) ++ sured.map (·.2)))
    for (m, i) in ms.zipIdx do about m fun xs _ β => do
      let w := wrote[i]!
      let within := mkAppN (withinAt m calls) xs
      withLocalDeclD `some_call (← mkAppM ``LT.lt #[mkNatLit 0, calls]) fun pos => do
      withLocalDeclD `ends (isSome β within) fun h => do
        let all := xs ++ #[limit, pos, h]
        let g ← withLocalDeclD `w sideType fun w => do mkLambdaFVars #[w] (mkAppN (place w i) xs)
        let start := if one then mkAppN (pick ``Ends.one_call ``Ends.one_call_left) #[option β, sideType, once, nothing, calls, g, pos] else mkAppN (mkConst (of first `together_call)) #[calls, option β, g, pos]
        let opt ← put (w.opt.beta xs)
        let start := mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) (option β) within opt) start
        let motive ← withLocalDeclD `o (option β) fun z => do mkLambdaFVars #[z] (isSome β z)
        let h' := mkAppN (mkConst ``Eq.mp [0]) #[isSome β within, isSome β opt, ← mkCongrArg motive start, h]
        let value ← Core.betaReduce ((← put (w.run.beta xs)).beta #[h'])
        let is ← Core.betaReduce ((← put (w.runIs.beta xs)).beta #[h'])
        prove (of m `turn) (← mkForallFVars all (mkApp3 (mkConst ``Eq [1]) β (mkAppN (mkConst (of m `run)) all) value))
          (← mkLambdaFVars all (mkAppN (mkConst ``Ends.get_is) #[β, within, opt, value, start, is, h]))
        modifyEnv (forLoops.addEntry · (of m `run, ← mkLambdaFVars all calls, of m `turn))
    unless one do for m in ms do modifyEnv (families.addEntry · (of m `run, ms.map (of · `run)))
    known_ assumes true
where
  inner (e : Expr) : Expr := if e.getAppFn.isLambda then e.appArg! else e

end

/-- `f.within` and what goes with it, for a function that somebody wants to compile. For Arm it's `f.arm.within`, because another file can have the ones for x86-64 already, and then somebody may want both files.
If they're known right here, there's no need for others. -/
def start (backend : Backend) (f : Name) : TermElabM Known := do
  let root := f ++ backend.names
  if let some k := (known.getState (← getEnv)).find? fun k => k.name == f || k.name == root then return k
  let info ← getConstInfo f
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  let what ← forallTelescopeReducing info.type fun xs _ => do
    for x in xs do if (← whnf (← inferType x)).isSort then throwError "So far I can only compile functions for one fixed type, and '{x}' can be any type."
    mkLambdaFVars xs (mkAppN (mkConst f) xs)
  let names ← IO.mkRef {}
  let writing ← IO.mkRef []
  let circle ← IO.mkRef #[]
  let sure ← IO.mkRef #[]
  let before ← saveState
  try (write what (some root)).run { given := f, root, limit := default, names, writing, circle, sure }
  catch e =>
    unless e.toMessageData.hasTag (· == `still) do throw e
    before.restore
    names.set {}
    writing.set []
    sure.set #[]
    (write what (some root)).run { given := f, root, limit := default, names, writing, circle, sure, still := false }

/-! ## The claim -/

/-- `e`, with `k` in the place of `(Limit.mk k).calls`. -/
partial def plainCalls (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity ``Limit.calls 1 && e.appArg!.isAppOfArity ``Limit.mk 1 then some (plainCalls e.appArg!.appArg!) else none

/-- `f.compiled`, from the claim about `f.run`: if the call ends within `k` calls, the code comes back with what `f` gives. -/
def claiming (backend : Backend) (k : Known) (f : Name) : MetaM Unit := do
  let of (n : Name) (part : Name) := n ++ backend.names ++ part
  let run := k.name ++ `run
  let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  addAndCompile <| .defnDecl { name := of f `code, levelParams := [], type := list, value := mkConst (of run `code), hints := .abbrev, safety := .safe }
  let old ← getConstInfo (of run `compiled)
  let room := of run `room
  forallTelescope old.type fun ys _ => do
    let some at_ ← ys.findIdxM? fun y => return (← inferType y).isConstOf ``Limit | throwError "I can't read the claim about '{run}'."
    let limit := ys[at_]!
    let many := if k.again then 2 else 1
    -- The function's own arguments stand right in front of the limit.
    let count ← lambdaTelescope k.what fun xs _ => return xs.size
    let xs := ys[at_ - count:at_].toArray
    let front := ys[:at_].toArray
    withLocalDeclD `k (mkConst ``Nat) fun calls => do
      let β ← typeOf (k.what.beta xs)
      let within := mkAppN (mkConst (k.name ++ `within)) (#[calls] ++ xs)
      -- What `f x` is, Lean doesn't know about a `partial` function. So the claim names the answer.
      let named := !k.assumes.isEmpty
      withLocalDeclD `y β fun answer => do
      withLocalDeclD `ends (if named then mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) β) within (someOf β answer) else isSome β within) fun ended => do
        let ends := if named then mkAppN (mkConst ``Ends.some_of) #[β, within, answer, ended] else ended
        let limit' := mkApp (mkConst ``Limit.mk) calls
        let sure := if k.again then #[mkAppN (mkConst (k.name ++ `some_call)) (#[calls] ++ xs ++ #[ends]), ends] else #[ends]
        let old' := mkAppN (mkConst old.name) (front ++ #[limit'] ++ sure)
        let ran := mkAppN (mkConst run) (xs ++ #[limit'] ++ sure)
        let plain (e : Expr) : Expr := plainCalls (e.replaceFVar limit limit')
        -- How much room it needs gets a name without the limit in it.
        let rooms ← if (← getEnv).contains room then do
            let r ← withLocalDeclD `ends (isSome β within) fun there => do forallTelescope (← getConstInfo room).type fun zs _ => do
              let some i ← zs.findIdxM? fun y => return (← inferType y).isConstOf ``Limit | return none
              let args := zs[:i - count].toArray ++ xs ++ #[limit'] ++ sure ++ zs[i + 1 + many:].toArray
              let own := zs[:i - count].toArray ++ xs ++ #[calls, there] ++ zs[i + 1 + many:].toArray
              let value := (mkAppN (mkConst room) args).replace fun e => if e == ends then some there else none
              addDecl <| .defnDecl { name := of f `room, levelParams := [], type := ← mkForallFVars own (mkConst ``Nat), value := ← mkLambdaFVars own value, hints := .abbrev, safety := .safe }
              return some i
            pure r
          else pure none
        let short (e : Expr) : Expr := match rooms with
          | none => e
          | some i => e.replace fun e =>
            if e.isAppOf room && e.getAppNumArgs ≥ i + 1 + many then
              let args := e.getAppArgs
              some (mkAppN (mkConst (of f `room)) (args[:i].toArray ++ #[calls, args[i + many]!] ++ args[i + 1 + many:].toArray)) else none
        let rest ← instantiateForall old.type (front ++ #[limit'] ++ sure)
        let rest := (short (plain rest)).replace fun e => if e.isConstOf (of run `code) then some (mkConst (of f `code)) else none
        let y := if named then answer else k.what.beta xs
        -- Now `f x` in the place of `f.run x`.
        let ranIs := mkAppN (mkConst (k.name ++ `run_is)) (xs ++ #[limit'] ++ sure)
        let is ← if named then mkEqSymm (mkAppN (mkConst ``Ends.one_answer) #[β, within, ran, answer, ranIs, ended]) else pure <| mkAppN (mkConst (k.name ++ `within_is)) (#[calls] ++ xs ++ #[ran, ranIs])
        let motive ← withLocalDeclD `y β fun z => do
          mkLambdaFVars #[z] (rest.replace fun e => if e.isAppOf run && e.getAppNumArgs == ran.getAppNumArgs then some z else none)
        unless ← isDefEq (motive.beta #[ran]) (← inferType old') do throwError "I can't read the claim about '{run}':{indentExpr (← inferType old')}"
        let proof ← mkAppOptM ``Eq.rec #[none, some ran, some (← withLocalDeclD `y β fun z => do withLocalDeclD `h (← mkEq ran z) fun h => do mkLambdaFVars #[z, h] (motive.beta #[z])), some old', some y, some (← mkEqSymm is)]
        let all := front ++ #[calls] ++ (if named then #[answer] else #[]) ++ #[ended]
        let type ← mkForallFVars all (motive.beta #[y])
        addDecl <| .thmDecl { name := of f `compiled, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars (← mkLambdaFVars all proof) }
  addDocStringCore (of f `code) s!"The {backend.name} machine code of `{f}`."
  addDocStringCore (of f `compiled) s!"If a call of `{f}` ends, its {backend.name} machine code comes back with the same answer, and it's Safe. Nobody proved that every call ends, so this is about the ones that do: `{f}.within k` gives an answer if there are \
    never more than `k` calls inside of each other. It says nothing about a call that goes on forever."

/-- This function and all the others that nobody proved to end and that it needs, in the order in which one needs the other. Some of them may have been written for another function that has the same loop. -/
partial def neededFor (k : Known) (all : Array Known := #[]) (around : List Name := []) : MetaM (Array Known) := do
  if all.any (·.name == k.name) || around.contains k.name then return all
  let env ← getEnv
  let there := known.getState env
  let text := if k.again then (env.find? (k.name ++ `turn)).map (·.type) else (env.find? (k.name ++ `run)).bind (·.value?)
  let mut all := all
  for c in (text.map (·.getUsedConstants)).getD #[] do
    if let .str f "run" := c then if f != k.name then if let some k' := there.find? (·.name == f) then all ← neededFor k' all (k.name :: around)
  return all.push k

/-- The code for `f.run`, and the claim about `f`. Code that only uses registers comes first, as everywhere. With `values`, it goes right to the way for functions that make values. -/
def compileEnding (backend : Backend) (stx : Syntax) (f : Name) (values := false) : TermElabM Unit := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let k ← start backend f
  let run := k.name ++ `run
  let all ← neededFor k
  let pool := compileMaking backend (mkIdent run)
  let registers : TermElabM Unit := do
    for k' in all do
      let run := k'.name ++ `run ++ backend.names
      -- When one of several functions that call each other is written, all of them are. Then only the one that somebody asked for needs all of the code in one piece.
      let env ← getEnv
      let there := if k'.name == k.name then env.contains (run ++ `code) else ((parts.getState env).find? run).isSome
      unless there do compile backend (mkIdent (k'.name ++ `run))
  if ← pure values <||> makesValue run then pool else
    let before ← saveState
    if ← keepsValue run then
      try pool catch e =>
        before.restore
        if e.toMessageData.hasTag (· == `swapped) then throw e
        registers
    else
      try registers catch e =>
        -- A loop inside of another one hands back where it stands, and with a `return` in it that's a value in memory.
        unless ← hasNat run <||> all.anyM fun k' => valuesInside (k'.name ++ `run) do throw e
        before.restore
        try pool catch _ => before.restore; throw e
  claiming backend k f
  Costs.withCost backend.toComputer stx f

/-- Is there something in `f` that nobody proved to end? Then its claim is about the calls that do end, and this writes it. For every other function, the answer is `false` and nothing has happened. -/
def compileMaybe (backend : Backend) (stx : Ident) (f : Name) (values := false) : TermElabM Bool := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  unless ← pure (endless (← getEnv) f) <||> leads f do return false
  let before ← saveState
  try discard <| start backend f catch e =>
    before.restore
    let ordinary := e.toMessageData.hasTag (· == `ordinary)
    let (stx', f') ← decided backend stx f
    try compileEither backend stx' f'; return true catch e' => throw (if ordinary then e' else e)
  compileEnding backend stx f values
  return true

def command (backend : Backend) (stx : Ident) : Lean.Elab.Command.CommandElabM Unit := do
  let f ← Lean.Elab.Command.liftCoreM (realizeGlobalConstNoOverload stx)
  unless ← Lean.Elab.Command.liftTermElabM (withRef stx (compileMaybe backend stx f)) do throwUnsupportedSyntax

end Within

elab_rules : command
  | `(command| compile_def $f:ident) => Within.command x86 f
  | `(command| compile_def $f:ident for arm) => Within.command arm f

end LeanLean.Compile.Command
