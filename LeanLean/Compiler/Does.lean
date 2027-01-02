import LeanLean.Compiler.Doings
import LeanLean.Compiler.Read
import LeanLean.Compiler.RowMade
import LeanLean.Runtime.Core.RowWays
import LeanLean.Runtime.Core.TextWays
import LeanLean.Runtime.Core.MoreIters
import LeanLean.Runtime.Core.PieceWays
import LeanLean.Runtime.Alloc.RowFill
import LeanLean.Runtime.Alloc.IterFill
import LeanLean.Runtime.Alloc.TextFill
import LeanLean.Runtime.Alloc.BigText
import LeanLean.Runtime.Alloc.PointText
import LeanLean.Runtime.Alloc.PointWhole
import LeanLean.Compiler.Compile

/-! # `f.does`: what a function does with references

This writes the second way to say what `f` does, for a function in `ST`, `EST` or `IO`: a list of the references that it reads, writes and makes, one step after the other. With each one comes `f.does_is`, the proof that it's still `f`,
if Lean's own `get`, `swap` and `mkRef` take those steps. -/

namespace LeanLean

/-! ## Each kind of step, and the proof that it's the same -/

namespace Doing
variable {σ ε α β : Type}

theorem real_get [MadeOf α] (r : ST.Ref σ α) : (read r done : Doing σ α).real = ST.Prim.Ref.get r := by
  funext w; show ST.bind (ST.Prim.Ref.get r) (fun x => ST.pure x) w = _; unfold ST.bind; cases ST.Prim.Ref.get r w; rfl
theorem real_swap [MadeOf α] (r : ST.Ref σ α) (x : α) : (write r x done : Doing σ α).real = ST.Prim.Ref.swap r x := by
  funext w; show ST.bind (ST.Prim.Ref.swap r x) (fun x => ST.pure x) w = _; unfold ST.bind; cases ST.Prim.Ref.swap r x w; rfl
theorem real_make [MadeOf α] (x : α) : (new x done : Doing σ (ST.Ref σ α)).real = ST.Prim.mkRef x := by
  funext w; show ST.bind (ST.Prim.mkRef x) (fun x => ST.pure x) w = _; unfold ST.bind; cases (ST.Prim.mkRef x : ST σ (ST.Ref σ α)) w; rfl
theorem real_then {t : Doing σ α} {f : α → Doing σ β} {e : ST σ α} {g : α → ST σ β} (h : t.real = e) (k : ∀ a, (f a).real = g a) : (t.bind f).real = ST.bind e g := by
  rw [real_bind, h, funext k]
theorem realE_then {t : Doing σ (Except ε α)} {f : α → Doing σ (Except ε β)} {e : EST ε σ α} {g : α → EST ε σ β} (h : t.realE = e) (k : ∀ a, (f a).realE = g a) : (t.andThen f).realE = EST.bind e g := by
  rw [realE_andThen, h, funext k]
theorem realE_catch {t : Doing σ (Except ε α)} {f : ε → Doing σ (Except ε α)} {e : EST ε σ α} {g : ε → EST ε σ α} (h : t.realE = e) (k : ∀ a, (f a).realE = g a) : (t.orElse f).realE = EST.tryCatch e g := by
  rw [realE_orElse, h, funext k]
theorem realE_plain {t : Doing σ α} {e : ST σ α} (h : t.real = e) : (t.lift : Doing σ (Except ε α)).realE = fun w => match e w with | .mk a w => .ok a w := by
  rw [realE_lift, h]
/-! What comes next can end another way: with another kind of error, or with none at all. Lean writes that as a `match` on what came of the first step. -/
theorem real_plain_next {t : Doing σ α} {f : α → Doing σ β} {e : ST σ α} {g : α → ST σ β} (h : t.real = e) (k : ∀ a, (f a).real = g a) : (t.bind f).real = fun w => match e w with | .mk a w => g a w := by
  rw [real_bind, h, funext k]; rfl
theorem realE_plain_next {t : Doing σ α} {f : α → Doing σ (Except ε β)} {e : ST σ α} {g : α → EST ε σ β} (h : t.real = e) (k : ∀ a, (f a).realE = g a) : (t.bind f).realE = fun w => match e w with | .mk a w => g a w := by
  rw [realE_bind, h, funext k]
theorem real_next {t : Doing σ (Except ε α)} {f : α → Doing σ β} {f' : ε → Doing σ β} {e : EST ε σ α} {g : α → ST σ β} {g' : ε → ST σ β} (h : t.realE = e) (k : ∀ a, (f a).real = g a) (k' : ∀ e, (f' e).real = g' e) :
    (t.either f f').real = fun w => match e w with | .ok a w => g a w | .error e w => g' e w := by
  rw [real_either, h, funext k, funext k']; rfl
theorem realE_next {ε' : Type} {t : Doing σ (Except ε α)} {f : α → Doing σ (Except ε' β)} {f' : ε → Doing σ (Except ε' β)} {e : EST ε σ α} {g : α → EST ε' σ β} {g' : ε → EST ε' σ β} (h : t.realE = e) (k : ∀ a, (f a).realE = g a)
    (k' : ∀ e, (f' e).realE = g' e) : (t.either f f').realE = fun w => match e w with | .ok a w => g a w | .error e w => g' e w := by
  rw [realE_either, h, funext k, funext k']; rfl

/-- What a proof `a = b` is for in here: the type of `x` could speak of `a`. If it doesn't, nothing happens. -/
theorem same_type.{u, v} {α : Sort v} {a b : α} {δ : Sort u} (x : δ) (h : a = b) : @Eq.rec α a (fun _ _ => δ) x b h = x := by cases h; rfl
theorem in_ite {γ : Type 1} {δ δ' : Type} {F : γ → δ} {G : δ' → δ} {p : Prop} [Decidable p] {a b : γ} {x y : δ'} (h : F a = G x) (k : F b = G y) : F (if p then a else b) = G (if p then x else y) := by split <;> assumption
theorem in_dite {γ : Type 1} {δ δ' : Type} {F : γ → δ} {G : δ' → δ} {p : Prop} [Decidable p] {a : p → γ} {b : ¬p → γ} {x : p → δ'} {y : ¬p → δ'} (h : ∀ q, F (a q) = G (x q)) (k : ∀ q, F (b q) = G (y q)) :
    F (dite p a b) = G (dite p x y) := by
  split
  · exact h _
  · exact k _
end Doing

namespace Compile.Command
open Lean Meta Elab

-- This runs while Lean does, and never in a program that comes out.
set_option linter.panic false

/-- The text, and what's known about the functions in it, for everything that gets written here. It's always the same variable, so nobody has to hand it on. In the functions that come out it's the first argument,
if they need it. -/
def libVar : Expr := .fvar ⟨`LeanLean.lib⟩
def usesLib (e : Expr) : Bool := (e.find? (· == libVar)).isSome

/-- Does a function of this type get the functions that a program hands around first? -/
def takesLib : Expr → Bool
  | .forallE _ d _ _ => d.isAppOf ``Lib
  | _ => false

/-- This function, with `lib` if it takes that. -/
def withLib (f : Name) : MetaM Expr := return if takesLib (← getConstInfo f).type then mkApp (mkConst f) libVar else mkConst f

/-- `ST σ α`, or `EST ε σ α`, where the answer can be an error too. -/
structure Doer where
  σ  : Expr
  α  : Expr
  ε? : Option Expr := none

/-- Is this one of those? `IO`, `BaseIO` and `EIO` are only names for them. -/
partial def doer? (type : Expr) : MetaM (Option Doer) := do
  let t ← whnfCore type
  match t.getAppFnArgs with
  | (``ST, #[σ, α]) => return some { σ, α }
  | (``EST, #[ε, σ, α]) => return some { σ, α, ε? := some ε }
  | _ =>
    -- That's what it is, once somebody has looked into it.
    if let .forallE _ w r _ := t then
      unless ← isWorld w do return none
      match r.getAppFnArgs with
      | (``ST.Out, #[σ, α]) => return some { σ, α }
      | (``EST.Out, #[ε, σ, α]) => return some { σ, α, ε? := some ε }
      | _ => return none
    unless t.isApp || t.isConst do return none
    let some t ← unfoldDefinition? t | return none
    doer? t

/-- `k` gets the arguments of a function that ends in one of those, and what it ends in. With a `ReaderT` or a `StateRefT` around it, there are more arguments than Lean shows. -/
partial def withDoer {α : Type} (type : Expr) (k : Array Expr → Option Doer → MetaM α) (xs : Array Expr := #[]) : MetaM α := do
  if let some d ← doer? type then return ← k xs (some d)
  let .forallE n a b i ← whnf type | k xs none
  withLocalDecl n i a fun x => withDoer (b.instantiate1 x) k (xs.push x)

def Doer.type (d : Doer) : Expr := match d.ε? with | none => mkApp2 (mkConst ``ST) d.σ d.α | some ε => mkApp3 (mkConst ``EST) ε d.σ d.α
/-- What `f.does` answers with. -/
def Doer.answer (d : Doer) : Expr := match d.ε? with | none => d.α | some ε => mkApp2 (mkConst ``Except [0, 0]) ε d.α
def Doer.doing (d : Doer) : Expr := mkApp2 (mkConst ``Doing) d.σ d.answer
def Doer.real (d : Doer) (t : Expr) : Expr := match d.ε? with | none => mkApp3 (mkConst ``Doing.real) d.σ d.α t | some ε => mkApp4 (mkConst ``Doing.realE) d.σ ε d.α t
/-- What comes of `t`, with what's in the references and the world. -/
def Doer.ran (d : Doer) (t S w : Expr) : Expr := match d.ε? with | none => mkAppN (mkConst ``Doing.ran) #[d.σ, d.α, t, S, w] | some ε => mkAppN (mkConst ``Doing.ranE) #[d.σ, ε, d.α, t, S, w]
/-- `real t = e` -/
def Doer.is (d : Doer) (t e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) d.type (d.real t) e

/-- Loops that are written another way here, with the proof that it's the same. -/
def rowWays : List (Name × Name) := [(``Array.foldl, ``foldl_way), (``Array.foldr, ``foldr_way), (``Array.forIn', ``forIn_way), (``Array.any, ``any_way), (``Array.all, ``all_way), (``Array.map, ``map_way), (``Array.mapIdx, ``mapIdx_way), (``Array.filter, ``filter_way), (``Array.filterMap, ``filterMap_way),
  (``Array.toList, ``toList_way), (``List.toArray, ``toArray_way), (``Array.mk, ``toArray_way), (``Array.replicate, ``replicate_way), (``Array.range, ``range_way), (``Array.extract, ``extract_way), (``Array.reverse, ``reverse_way),
  (``Std.Legacy.Range.forIn', ``count_way), (``Std.Legacy.Range.forIn', ``count_way_in), (``Std.Legacy.Range.forIn', ``step_way), (``Std.Legacy.Range.forIn', ``step_way_in), (``ForIn'.forIn', ``dots_way), (``ForIn'.forIn', ``dots_way_in),
  (``ForIn'.forIn', ``closed_dots), (``ForIn'.forIn', ``over_dots), (``ForIn'.forIn', ``over_closed_dots), (``ForIn'.forIn', ``up_dots), (``ForIn'.forIn', ``up_closed_dots),
  (``List.forIn', ``each_way), (``Array.forIn', ``item_way), (``Std.Legacy.Range.forIn', ``number_way), (``Std.Legacy.Range.forIn', ``number_step_way), (``ForIn'.forIn', ``between_way),
  (``Std.IteratorLoop.forIn, ``letters_way), (``Std.IteratorLoop.forIn, ``backwards_way), (``Std.IteratorLoop.forIn, ``closed_way), (``Std.IteratorLoop.forIn, ``open_way), (``Std.IteratorLoop.forIn, ``pieces_way), (``Std.IteratorLoop.forIn, ``cut_way), (``Std.IteratorLoop.forIn, ``part_way),
  (``Std.IteratorLoop.forIn, ``mapped_way), (``Std.IteratorLoop.forIn, ``filtered_way), (``Std.IteratorLoop.forIn, ``takeWhile_way), (``Std.IteratorLoop.forIn, ``iter_way), (``Std.IterM.toList, ``collect_way),
  (``Std.IterM.toArray.go, ``push_letters_way), (``Std.IterM.toArray.go, ``push_closed_way), (``Std.IterM.toArray.go, ``push_open_way), (``Std.IterM.toArray.go, ``push_each_way), (``Std.IterM.toListRev.go, ``cons_each_way), (``String.toList, ``toList_letters), (``String.ofList, ``ofList_way),
  (``String.Slice.copy, ``copy_way), (``String.map, ``map_letters_way), (``String.Slice.Pattern.ForwardSliceSearcher.startsWith, ``startsWith_way), (``String.Slice.contains, ``contains_way), (``String.Slice.contains, ``contains_letter_way), (``String.Slice.contains, ``contains_ask_way), (``String.Slice.all, ``all_fit_way), (``String.Slice.all, ``all_letter_way), (``String.Slice.all, ``all_ask_way), (``Float.toString, ``Point.toString_way), (``Float.ofInt, ``Point.signed_way), (``Nat.log2, ``Point.log2_way)]

-- What `overWalk` and the others do in one turn, and what gets smaller.
run_cmd Lean.Elab.Command.liftTermElabM do
  for (f, turn, steps, state) in [(``overWalk, ``overWalk_turn, 3, 7)] do
    let measure ← forallTelescope (← getConstInfo f).type fun xs _ => do
      mkLambdaFVars xs (mkApp4 (mkConst ``OneByOne.left) xs[0]! xs[1]! xs[steps]! xs[state]!)
    modifyEnv (forLoops.addEntry · (f, measure, turn))

/-- The other way to do `e`, and the proof that it's the same. -/
def otherWay? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some c := e.getAppFn.constName? | return none
  for (c', thm) in rowWays do
    unless c' == c do continue
    let h ← mkConstWithFreshMVarLevels thm
    let (xs, _, t) ← forallMetaTelescope (← inferType h)
    let some (_, a, b) := t.eq? | continue
    -- In `IO`, a loop gets the world too, after everything else.
    let args := e.getAppArgs
    let many := a.getAppNumArgs
    if args.size < many then continue
    -- One argument after the other. If Lean gets to compare the two as a whole and one of them is off, it opens up the loop and runs it, and that can be very long.
    if ← isDefEq a.getAppFn e.getAppFn <&&> (a.getAppArgs.zip args).allM fun (a, b) => isDefEq a b then
      let known ← xs.allM fun x => do if ← x.mvarId!.isAssigned then return true else lawful x
      unless known do continue
      let same ← args[many:].foldlM (fun h x => mkCongrFun h x) (← instantiateMVars (mkAppN h xs))
      return some ((← Core.betaReduce (← plainly (← instantiateMVars b))).beta args[many:], same)
  if c == ``Std.Legacy.Range.forIn' then throwError "So far a loop in `IO`, or in anything else than a plain `Id.run do`, can't use that `i` is in the range. Ask for it inside of the loop, with `if h : i < n`."
  return none
where
  /-- Nobody has to say that steps in this monad can be put together in any way, if that's known. -/
  lawful (x : Expr) : MetaM Bool := do
    let goal ← instantiateMVars (← inferType x)
    unless (← isClass? goal).isSome do return false
    if let some i ← synthInstance? goal then return ← isDefEq x i
    for h in [← mkConstWithFreshMVarLevels ``lawful_est, ← mkConstWithFreshMVarLevels ``lawful_st] do
      let (ys, _, t) ← forallMetaTelescope (← inferType h)
      if ← withTransparency .default <| isDefEq t goal then return ← isDefEq x (mkAppN h ys)
    return false
  /-- What an iterator is, and what it does, is written down with its kind. -/
  plainly (e : Expr) : MetaM Expr := do
    if (e.find? fun x => [``Walks.State, ``Walks.steps, ``Walks.enter, ``outcome].any x.isConstOf).isNone then return e
    Meta.transform (← instantiateMVars e) (pre := fun x => do
      if let (``outcome, #[_, y]) := x.getAppFnArgs then
        let (``Subtype.mk, #[_, _, v, _]) := (← whnf (← mkAppM ``Std.Iterators.PostconditionT.operation #[y])).getAppFnArgs | return .continue
        return .visit v.headBeta
      let some i := [``Walks.State, ``Walks.steps, ``Walks.enter].findIdx? x.isAppOf | return .continue
      let args := x.getAppArgs
      unless args.size > 3 do return .continue
      let there ← whnf args[3]!
      unless there.isAppOf ``Walks.mk do return .continue
      return .visit ((there.getArg! (3 + i)).beta args[4:]))
      (post := fun x => return match x with
        | .app (.app (.const ``ULift.down _) _) (.app (.app (.const ``ULift.up _) _) v) => .done v
        | _ => .done x)

/-- What's written already: the function, and the name of `does` for it. -/
initialize doesFor : SimplePersistentEnvExtension (Expr × Name) (Array (Expr × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (fun m e => m ++ e) #[] }

/-- For each `f.does` there's also `f.does_ran`: what comes of it, given what's in the references and the world. This says which one that is, and what's proved about it: it takes the first step of `f.does`. -/
initialize ranFor : SimplePersistentEnvExtension (Name × Name × Name) (NameMap (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (does, ran) => m.insert does ran
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (does, ran) => m.insert does ran) m) {} }
/-- The equation for one of those. -/
def ranStep? (env : Environment) (ran : Name) : Option Name := (ranFor.getState env).foldl (fun out _ (r, eq) => if r == ran then some eq else out) none

/-- Something that has two ways to say it by now: the function itself, the other way, and the proof. -/
structure Said where
  what : Expr
  does : Expr
  is   : Expr
  /-- For a function that somebody handed over: the same with all its arguments in one, as the machine gets them. -/
  whole? : Option (Expr × Expr) := none
  deriving Inhabited

structure DoesCtx where
  /-- The function that somebody wants to compile. -/
  root : Name
  /-- That function itself. -/
  first : Expr := default
  /-- The name for the rest of a `do` block, and functions that are being written right now. -/
  said : List Said := []
  /-- The names of those. Each one gets another name, also while nothing has been written down yet. -/
  names : List Name := []

abbrev DoesM := ReaderT DoesCtx TermElabM


/-- Is this argument gone when the program runs, or is it a function? Then a function gets written for each one of these. -/
def staysOut (type : Expr) : MetaM Bool := do
  if ← isGoneType type then return true
  let t ← whnf type
  if t.isForall || t.isSort then return true
  return t.getAppFn.constName?.any (isClass (← getEnv))

/-! ### Functions that somebody hands over

If they work with references too, `f.does` gets the list of what they do in their place. All their arguments are in one there, as `(x, y)`, because the machine gets them that way. -/

/-- `α`, `α × β`, … for the types of these, or `Unit` if there are none. -/
def tupleType : List Expr → Expr
  | [] => mkConst ``Unit
  | [α] => α
  | α :: l => mkApp2 (mkConst ``Prod [0, 0]) α (tupleType l)
/-- `(x, y, …)` -/
def tuple : List (Expr × Expr) → Expr
  | [] => mkConst ``Unit.unit
  | [(_, x)] => x
  | (α, x) :: l => mkApp4 (mkConst ``Prod.mk [0, 0]) α (tupleType (l.map (·.1))) x (tuple l)
/-- What's in `p`, which has things of these types in it. -/
def untuple (p : Expr) : List Expr → List Expr
  | [] => []
  | [_] => [p]
  | α :: l =>
    let β := tupleType l
    mkApp3 (mkConst ``Prod.fst [0, 0]) α β p :: untuple (mkApp3 (mkConst ``Prod.snd [0, 0]) α β p) l

/-- If this is the type of a function that could work with references: what it gets and what it ends in. -/
def acting? (type : Expr) : MetaM (Option (List Expr × Doer)) := do
  if type.isSort || (← isProp type) then return none
  withDoer type fun ys d? => do
    let some d := d? | return none
    let types ← ys.toList.mapM fun y => do inferType y
    if types.any (·.hasAnyFVar fun x => ys.contains (.fvar x)) || d.doing.hasAnyFVar (ys.contains <| .fvar ·) then
      throwError "So far a function can't get another one in `IO` when a type in there depends on what that one gets:{indentExpr type}"
    for t in types do
      if (← isGoneType t) || (← whnf t).isSort then throwError "So far a function can't get another one in `IO` that wants a type or a proof:{indentExpr type}"
      if (← withDoer t fun _ d? => return d?.isSome) then throwError "So far a function that somebody hands over can't get another one in `IO` itself:{indentExpr type}"
    return some (types, d)

/-- `α × β → Doing σ γ`, for `α → β → IO γ`. -/
def actingType (types : List Expr) (d : Doer) : Expr := .forallE `x (tupleType types) d.doing .default

/-- What's known about a function that somebody handed over. -/
def Said.handed (f F is : Expr) (types : List Expr) : MetaM Said := do
  withLocalDeclsDND (types.toArray.map (`x, ·)) fun ys => do
    return { what := f, does := ← mkLambdaFVars ys (mkApp F (tuple (types.zip ys.toList))), is := ← mkLambdaFVars ys (mkAppN is ys), whole? := some (F, is) }

/-- `f` with the arguments that never change, as a function of what's there when the program runs, and those arguments. -/
def splitDoes (e : Expr) (handOver : Bool := false) : MetaM (Expr × Array Expr) := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let out ← args.mapM fun a => do
    let type ← inferType a
    -- A function in `IO` that somebody handed over is an argument like any other. With `handOver`, one that's written out here is one too.
    if (a.isFVar || handOver) && !(args.any fun b => b != a && a.isFVar && mentions a b) then if (← acting? type).isSome then return false
    staysOut type
  -- A proof about something that becomes an argument has to be about that argument. So it becomes one too.
  let out ← forallBoundedTelescope (← inferType f) args.size fun ps _ => do
    let mut out := out
    for p in ps, i in [0:ps.size] do
      let t ← inferType p
      if out[i]! && (← isProp t) && (List.range i).any fun j => !out[j]! && mentions ps[j]! t then out := out.set! i false
    return out
  let mut used : FVarIdSet := {}
  let mut todo := []
  for (a, o) in args.zip out do if o then todo := (collectFVars {} a).fvarIds.toList ++ todo
  -- What such an argument uses from outside is an argument too.
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail
    if used.contains x then continue
    used := used.insert x
    todo := (collectFVars {} (← x.getType)).fvarIds.toList ++ todo
  let outside := (← getLCtx).foldl (init := #[]) fun xs d => if used.contains d.fvarId then xs.push d.toExpr else xs
  let dyn := (args.zip out).filter (!·.2) |>.map (·.1)
  let rec go (l : List Expr) (ys : Array Expr) : MetaM Expr := do
    match l with
    | x :: l =>
      let type := (← instantiateMVars (← inferType x)).replaceFVars outside[:ys.size].toArray ys
      withLocalDeclD (← x.fvarId!.getUserName).eraseMacroScopes type fun y => go l (ys.push y)
    | [] => do
      let args := args.map (·.replaceFVars outside ys)
      let rec put (l : List (Expr × Bool)) (all xs : Array Expr) : MetaM Expr := do
        match l with
        | [] => mkLambdaFVars (ys ++ xs) (mkAppN f all)
        | (a, true) :: l => put l (all.push a) xs
        | (a, false) :: l =>
          let type ← inferType a
          let type ← if ← isProp type then instantiateForall (← inferType f) all <&> (·.bindingDomain!.headBeta) else pure type
          withLocalDeclD (← freshName) type fun x => put l (all.push x) (xs.push x)
      put (args.zip out).toList #[] #[]
  let what ← go outside.toList #[]
  if what.hasFVar then throwError "So far I can't follow this:{indentExpr e}"
  return (plain what, outside ++ dyn)
where
  freshName : MetaM Name := return `x
  /-- Two of these are the same if they only have other names in them. -/
  plain (e : Expr) (i : Nat := 1) : Expr := match e with
    | .lam _ t b _ => .lam ((`x).appendIndexAfter i) t (plain b (i + 1)) .default
    | e => e

/-- One step into the definition of what stands in front. -/
def inFront (e : Expr) : MetaM Expr := do
  let e' ← withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
  if e' != e then return e'
  if let .proj _ i b := e.getAppFn then if let some v ← projectCore? (← whnf b) i then return v.beta e.getAppArgs
  if let some e' ← unfoldProjInst? e then return e'.headBeta
  if let some e' ← unfoldDefinition? e then return e'.headBeta
  throwError "I can't say what this does with references:{indentExpr e}"

/-- `a`, for `Function.const β a b`. -/
def plain (a : Expr) : Expr := if a.isAppOfArity ``Function.const 4 then a.getArg! 2 else a.headBeta

/-- Put `k a` in the place of the answer `a`, if there's only one way through `t`. -/
def atTheEnd (type : Expr) (k : Expr → Option Expr) (t : Expr) (name : Name := `x) : Option Expr := match t with
  | .app (.app (.app (.const ``Doing.done _) _) _) a => k a
  | .app f (.lam n α b i) =>
    if [``Doing.read, ``Doing.write, ``Doing.new].any f.isAppOf then do
      let args := f.getAppArgs
      let n := if b.isAppOf ``Doing.done && b.appArg!.hasLooseBVar 0 then name else n
      return .app (mkAppN f.getAppFn (args.set! 1 type)) (.lam n α (← atTheEnd type k b name) i)
    else none
  | .app f (.app (.app (.const ``Doing.done _) _) α) =>
    if [``Doing.read, ``Doing.write, ``Doing.new].any f.isAppOf then do
      return .app (mkAppN f.getAppFn (f.getAppArgs.set! 1 type)) (.lam name α (← k (.bvar 0)) .default)
    else none
  | _ => none

/-- `t` with an answer that could be an error too, but never is. -/
def lifted (σ ε α type t : Expr) : Expr :=
  (atTheEnd type (fun a => some (mkApp3 (mkConst ``Doing.done) σ type (mkApp3 (mkConst ``Except.ok [0, 0]) ε α a))) t).getD (mkApp4 (mkConst ``Doing.lift) σ ε α t)

/-- `f a`, where `a` gets worked out only once. -/
def giveTo (f a : Expr) : Option Expr := match f with
  | .lam n α b _ => if a.isFVar || a.isBVar || a.isLit || a.isConst || !b.hasLooseBVar 0 then some (b.instantiate1 a) else some (.letE n α a b false)
  | _ => none

/-- `t` and then `f`. If it's clear what `t` answers, `f` gets that right away. Lean sees by itself that it's the same. With `plain`, `f` gets the answer as it is, also if that's an `Except`. -/
def thenDo (t type f : Expr) (otherwise : Expr → Expr) (catches : Bool := false) (plain : Bool := false) : Expr :=
  let next (a : Expr) : Option Expr := do
    if plain then return ← giveTo f a
    let error := a.isAppOfArity ``Except.error 3
    if a.isAppOfArity ``Except.ok 3 || error then
      if error == catches then giveTo f a.appArg! else
        let σ := t.getArg! 0
        some (mkApp3 (mkConst ``Doing.done) σ type (if error then mkApp3 (mkConst ``Except.error [0, 0]) (a.getArg! 0) (type.getArg! 1) a.appArg! else a))
    else if type.isAppOf ``Except && (t.getArg! 1).isAppOf ``Except then none else giveTo f a
  (atTheEnd type next t (if f.isLambda then f.bindingName! else `x)).getD (otherwise t)

/-- `t`, and then `f` after an answer and `h` after an error. If it's clear which one comes, that's the only one. -/
def eitherDo (σ ε α type t f h : Expr) : Expr :=
  let next (a : Expr) : Option Expr :=
    if a.isAppOfArity ``Except.ok 3 then giveTo f a.appArg! else if a.isAppOfArity ``Except.error 3 then giveTo h a.appArg! else none
  (atTheEnd type next t).getD (mkAppN (mkConst ``Doing.either) #[σ, ε, α, type, t, f, h])

/-- Is this `match x with | c a => … | _ => …`, the way Lean says it with one line for all the constructors that aren't named? Here, that's like any other `match`. -/
def someCases? (e : Expr) : MetaM (Option MatcherApp) := do
  let .const c us := e.getAppFn | return none
  let some info ← getSparseCasesOnInfo c | return none
  let args := e.getAppArgs
  unless args.size ≥ info.arity do return none
  let .inductInfo ind ← getConstInfo info.indName | return none
  return some {
    numParams := ind.numParams, numDiscrs := info.majorPos - ind.numParams, altInfos := #[], uElimPos? := some 0, discrInfos := #[], overlaps := {}
    matcherName := c, matcherLevels := us.toArray, params := args[:ind.numParams], motive := args[ind.numParams]!, discrs := args[ind.numParams + 1:info.majorPos + 1]
    alts := args[info.majorPos + 1:info.arity], remaining := args[info.arity:] }

mutual

/-- The other way to say `e`, and the proof that it's the same. -/
partial def toDoes (e : Expr) : DoesM (Expr × Expr) := do
  let some d ← doer? (← inferType e) | throwError "I didn't expect this in `IO`:{indentExpr e}"
  let e ← instantiateMVars e
  let made (t h : Expr) : DoesM (Expr × Expr) := return (t, mkApp2 (mkConst ``id [0]) (d.is t e) (if h.isAppOfArity ``id 2 then h.appArg! else h))
  let same (e' : Expr) (h? : Option Expr := none) : DoesM (Expr × Expr) := do
    let (t, h) ← toDoes e'
    made t (← match h? with | none => pure h | some is => do mkEqTrans h (← mkEqSymm is))
  let mk (f : Name) (args : Array (Option Expr)) : MetaM Expr := mkAppOptM f args
  -- What comes after a step, as a function of what the step gave.
  let after (f : Expr) : DoesM (Expr × Expr) := do
    let .forallE n α _ _ ← whnf (← inferType f) | throwError "I didn't expect this in `IO`:{indentExpr f}"
    let n := match f with | .lam n .. => n | _ => n
    withLocalDeclD n α fun x => do
      let (t, h) ← toDoes (f.beta #[x])
      return (← mkLambdaFVars #[x] t, ← mkLambdaFVars #[x] h)
  let f := e.getAppFn
  let args := e.getAppArgs
  match e with
  | .mdata _ b => return ← toDoes b
  | .letE n t v b _ =>
    if v.isFVar || (← staysOut t) && (← withDoer t fun _ d? => return d?.isNone) then return ← same (b.instantiate1 v)
    -- A step that has a name of its own, like the one behind `finally`. It takes place wherever the name stands.
    if (← doer? t).isSome then return ← same (b.instantiate1 v)
    let rest? ← withDoer t fun ys r? => do if ys.isEmpty then return none else r?.mapM fun r => mkForallFVars ys r.doing
    let some t' := rest? |
      return ← withLetDecl n t v fun x => do
        let (t, h) ← toDoes (b.instantiate1 x)
        made (← mkLetFVars (usedLetOnly := false) #[x] t) (← mkLetFVars (usedLetOnly := false) #[x] h)
    -- It's a name for the rest of a `do` block.
    let ctx ← read
    let (v', hv) ← controlAt MetaM fun run => withDoer t fun ys _ => run do
      let (t, h) ← (toDoes (v.beta ys)).run ctx
      return (← mkLambdaFVars ys t, ← mkLambdaFVars ys h)
    return ← withLocalDeclD n t fun x => withLocalDeclD n t' fun x' => do
      let is ← withDoer t fun ys r? => do
        let some r := r? | throwError "I didn't expect this in `IO`:{indentExpr e}"
        mkForallFVars ys (r.is (mkAppN x' ys) (mkAppN x ys))
      withLocalDeclD `is is fun is => do
        let (t, h) ← withReader (fun c => { c with said := { what := x, does := x', is } :: c.said }) (toDoes (b.instantiate1 x))
        made (.letE n t' v' (t.abstract #[x']) false) (h.replaceFVars #[x, x', is] #[v, v', hv])
  | .lam n w b _ =>
    unless ← isWorld w do throwError "I can't say what this does with references:{indentExpr e}"
    -- `fun w => f w` is `f`.
    if let .app f (.bvar 0) := b then if !f.hasLooseBVars && !f.getAppFn.constName?.any (← getEnv).isConstructor then return ← same f
    -- A step of `ST` as a step of `EST`: Lean goes through what came of it.
    if let some app ← matchMatcherApp? b then
      if let #[.app x (.bvar 0)] := app.discrs then
        if !x.hasLooseBVars then
          if let some { ε? := none, .. } ← doer? (← inferType x) then
            let (t, h) ← toDoes x
            if let some ε := d.ε? then
              let is ← mk ``Doing.realE_plain #[none, ε, none, none, none, h]
              if ← isDefEq (← inferType is).appArg! e then return ← made (lifted d.σ ε d.α d.answer t) is
            -- Or as another step of `ST`, and then there's nothing to do.
            else if ← isDefEq x e then return ← made t h
    return ← withLocalDeclD n w fun s => do
      match b.instantiate1 s with
      | .mdata _ b => same (← mkLambdaFVars #[s] b)
      | .letE n α v b _ =>
        if v.containsFVar s.fvarId! then return ← same (← mkLambdaFVars #[s] (b.instantiate1 v))
        withLocalDeclD n α fun x => do same (.letE n α v ((← mkLambdaFVars #[s] (b.instantiate1 x)).abstract #[x]) false)
      | b => match b.getAppFnArgs with
        | (``ST.Out.mk, #[_, _, a, _]) => same (mkApp3 (mkConst ``ST.pure) d.α d.σ a)
        | (``EST.Out.ok, #[ε, _, _, a, _]) => same (mkApp4 (mkConst ``EST.pure) d.α ε d.σ a)
        | (``EST.Out.error, #[ε, _, _, a, _]) => same (mkApp4 (mkConst ``EST.throw) ε d.σ d.α a)
        | _ => onward e d s b
  | _ => pure ()
  if f.isLambda then
    let .lam n t b _ := f | unreachable!
    return ← same (.letE n t args[0]! (mkAppN b (args[1:].toArray.map (·.liftLooseBVars 0 1))) false)
  if f.isFVar then
    let some s := (← read).said.find? (·.what == f) | throwError "So far something to do in `IO` can't come out of another value, like a list, in a function that works with references:{indentExpr e}"
    return ← made (s.does.beta args) (mkAppN s.is args)
  let .const c _ := f | return ← same (← inFront e)
  match c, args with
  | ``ST.pure, #[_, _, a] => return ← made (mkApp3 (mkConst ``Doing.done) d.σ d.α (plain a)) (← mkEqRefl e)
  | ``EST.pure, #[_, ε, _, a] => return ← made (mkApp3 (mkConst ``Doing.done) d.σ d.answer (mkApp3 (mkConst ``Except.ok [0, 0]) ε d.α (plain a))) (← mkEqRefl e)
  | ``EST.throw, #[ε, _, _, a] => return ← made (mkApp3 (mkConst ``Doing.done) d.σ d.answer (mkApp3 (mkConst ``Except.error [0, 0]) ε d.α a)) (← mkEqRefl e)
  | ``ST.bind, #[σ, α, β, x, g] =>
    let (t, h) ← toDoes x
    let (t', h') ← after g
    return ← made (thenDo t β t' (plain := true) fun t => mkAppN (mkConst ``Doing.bind) #[σ, α, β, t, t']) (← mk ``Doing.real_then #[σ, α, β, t, t', x, g, h, h'])
  | ``EST.bind, #[ε, σ, α, β, x, g] =>
    let (t, h) ← toDoes x
    let (t', h') ← after g
    return ← made (thenDo t d.answer t' fun t => mkAppN (mkConst ``Doing.andThen) #[σ, ε, α, β, t, t']) (← mk ``Doing.realE_then #[σ, ε, α, β, t, t', x, g, h, h'])
  | ``EST.tryCatch, #[ε, σ, α, x, g] =>
    let (t, h) ← toDoes x
    let (t', h') ← after g
    return ← made (thenDo t d.answer t' (catches := true) fun t => mkAppN (mkConst ``Doing.orElse) #[σ, ε, α, t, t']) (← mk ``Doing.realE_catch #[σ, ε, α, t, t', x, g, h, h'])
  | ``ST.Prim.Ref.get, #[σ, α, r] => return ← made (← mk ``Doing.read #[σ, α, α, ← describes α, r, mkApp2 (mkConst ``Doing.done) σ α]) (← mk ``Doing.real_get #[σ, α, ← describes α, r])
  | ``ST.Prim.Ref.swap, #[σ, α, r, x] => return ← made (← mk ``Doing.write #[σ, α, α, ← describes α, r, x, mkApp2 (mkConst ``Doing.done) σ α]) (← mk ``Doing.real_swap #[σ, α, ← describes α, r, x])
  | ``ST.Prim.mkRef, #[σ, α, x] => return ← made (← mk ``Doing.new #[σ, d.α, α, ← describes α, x, mkApp2 (mkConst ``Doing.done) σ d.α]) (← mk ``Doing.real_make #[σ, α, ← describes α, x])
  | _, _ => pure ()
  if c == ``ite && args.size ≥ 5 then
    let (p, inst, more) := (args[1]!, args[2]!, args[5:].toArray)
    let (a, b) := (args[3]!.beta more, args[4]!.beta more)
    let ((ta, ha), (tb, hb)) := (← toDoes a, ← toDoes b)
    let F ← withLocalDeclD `t d.doing fun t => do mkLambdaFVars #[t] (d.real t)
    return ← made (mkAppN (mkConst ``ite [2]) #[d.doing, p, inst, ta, tb]) (← mk ``Doing.in_ite #[none, none, none, F, ← given args[0]! more, p, inst, ta, tb, args[3]!, args[4]!, ha, hb])
  if c == ``dite && args.size ≥ 5 then
    let (p, inst, more) := (args[1]!, args[2]!, args[5:].toArray)
    let side (p f : Expr) : DoesM (Expr × Expr) := withLocalDeclD `h p fun h => do
      let a := f.beta (#[h] ++ more)
      let (t, k) ← toDoes a
      return (← mkLambdaFVars #[h] t, ← mkLambdaFVars #[h] k)
    let ((ta, ha), (tb, hb)) := (← side p args[3]!, ← side (mkNot p) args[4]!)
    let F ← withLocalDeclD `t d.doing fun t => do mkLambdaFVars #[t] (d.real t)
    return ← made (mkAppN (mkConst ``dite [2]) #[d.doing, p, inst, ta, tb]) (← mk ``Doing.in_dite #[none, none, none, F, ← given args[0]! more, p, inst, ta, tb, args[3]!, args[4]!, ha, hb])
  if c == ``Eq.rec && args.size ≥ 6 then
    -- In a `match` with a number in it, like `| 5 => …`, there's a proof that it's that number, and mostly nothing depends on it.
    let .lam _ _ (.lam _ _ δ _) _ := (← Core.betaReduce args[2]!) | throwError "I can't look into this yet:{indentExpr e}"
    if δ.hasLooseBVars then throwError "So far I can't look at something when the type of the rest depends on it:{indentExpr e}"
    let h ← args[6:].foldlM (fun h x => mkCongrFun h x) (← mk ``Doing.same_type #[args[0]!, args[1]!, args[4]!, δ, args[3]!, args[5]!])
    return ← same (args[3]!.beta args[6:].toArray) (some h)
  if let some app ← matchMatcherApp? e (alsoCasesOn := true) then
    -- It may be clear which one it is.
    let e' ← withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)
    if e' != e && !(← isMatcherAux e') then return ← same e'
    return ← matching e d app
  -- The same for one that only names some of the constructors, and has one thing to do for all others.
  if let some app ← someCases? e then
    let e' ← whnfCore (((← delta? e).getD e).headBeta)
    if !e'.getAppFn.constName?.any (isRecCore (← getEnv)) then return ← same e'
    return ← matching e d app
  if let some (e', h) ← otherWay? e then return ← same e' (some h)
  if let some e' ← default? e then return ← same e'
  -- A function: this one, one that has been written before, or a new one.
  let env ← getEnv
  let .defnInfo info ← getConstInfo c | throwError "There's no rule for what '{c}' does:{indentExpr e}"
  let itself ← callsItself c
  let calls ← if itself || Compiler.hasNoInlineAttribute env c then pure true else do
    if (← getProjectionFnInfo? c).isSome || info.hints.isAbbrev || Compiler.hasInlineAttribute env c then pure false else (!·) <$> args.anyM fun a => do staysOut (← inferType a)
  unless calls do return ← same (← inFront e)
  let (what, dyn) ← splitDoes e
  let said := (← read).said
  let there (what : Expr) : Option Said := said.find? (·.what == what)
  let (what, dyn) ← if (there what).isSome then pure (what, dyn) else do
    -- If it's in the middle of the same function, and that would get a new version each time, then it gets one version, and what's handed over is a value.
    if said.any (·.what.getLambdaBody.getAppFn.isConstOf c) then splitDoes e (handOver := true) else pure (what, dyn)
  let (forDoes, forIs) ← handing dyn
  if let some s := there what then return ← made (s.does.beta forDoes) (mkAppN s.is forIs)
  let name ← makeDoes what
  made (mkAppN (← withLib name) forDoes) (mkAppN (← withLib (name.appendAfter "_is")) forIs)
where
  /-- The arguments for `f.does`, and the ones for the proof. That one gets each function in `IO` three times: as it is, what it does, and the proof that it's the same. -/
  handing (dyn : Array Expr) : DoesM (Array Expr × Array Expr) := do
    let mut forDoes := #[]
    let mut forIs := #[]
    for a in dyn do
      let some (types, _) ← acting? (← inferType a) | do
        forDoes := forDoes.push a; forIs := forIs.push a
        continue
      let known := ((← read).said.find? (·.what == a)).bind (·.whole?)
      let (F, is) ← if let some whole := known then pure whole else withLocalDeclsDND (types.toArray.map (`x, ·)) fun ys => do
        let (t, h) ← toDoes (a.beta ys)
        let F ← withLocalDeclD `x (tupleType types) fun p => do mkLambdaFVars #[p] (t.replaceFVars ys (untuple p types).toArray)
        pure (F, ← mkLambdaFVars ys h)
      forDoes := forDoes.push F; forIs := forIs ++ #[a, F, is]
    return (forDoes, forIs)
  isMatcherAux (e : Expr) : MetaM Bool := do
    let some c := e.getAppFn.constName? | return false
    return isRecCore (← getEnv) c || (← matchMatcherApp? e (alsoCasesOn := true)).isSome
  /-- What's there gets these arguments. -/
  given (type : Expr) (more : Array Expr) : MetaM Expr := withLocalDeclD `f type fun f => do mkLambdaFVars #[f] (mkAppN f more)
  describes (α : Expr) : DoesM Expr := do
    let some i ← madeOf? α | throwError "I can't describe yet what's in this reference:{indentExpr α}"
    -- `α` can be another name for a type, like `def Marks := List Nat`. From here on, Lean has to find by itself what that's made of.
    let goal ← mkAppM ``MadeOf #[α]
    if let some i ← synthInstance? goal then return i
    let α ← instantiateMVars α
    if α.hasFVar || α.hasMVar then return i
    if usesLib i then discard <| sameAs α α []
    else addInstance (← define (.mkSimple s!"_same_{hash α}") goal (mkApp2 (mkConst ``id [1]) goal i)) .global (eval_prio high)
    return (← synthInstance? goal).getD i

/-- One step, and then one thing after an answer and another one after an error, written as a `match` on what came of the step. That's how Lean turns an error of one kind into another kind. `s` is the world, and `b` is what `e` does with it. -/
partial def onward (e : Expr) (d : Doer) (s b : Expr) : DoesM (Expr × Expr) := do
  let no {α : Type} : DoesM α := throwError "I can't say what this does with references:{indentExpr e}"
  let some app ← matchMatcherApp? b (alsoCasesOn := true) | no
  let #[.app x s'] := app.discrs | no
  unless s' == s && !x.containsFVar s.fvarId! && app.remaining.isEmpty do no
  let some first ← doer? (← inferType x) | no
  let (t, h) ← toDoes x
  -- What comes after one of the two, as a function of the answer or the error.
  let after (alt α : Expr) : DoesM (Expr × Expr × Expr) := do
    let n := match alt with | .lam n .. => n | _ => `x
    let world ← inferType s
    withLocalDeclD n α fun a => withLocalDeclD `w world fun w => do
      let g ← mkLambdaFVars #[w] (alt.beta #[a, w])
      if g.containsFVar s.fvarId! then no
      let (t, h) ← toDoes g
      return (← mkLambdaFVars #[a] g, ← mkLambdaFVars #[a] t, ← mkLambdaFVars #[a] h)
  let (t, is) ← match first.ε?, app.alts with
    | none, #[k] =>
      let (g, f, hf) ← after k first.α
      let t' := thenDo t d.answer f (plain := true) fun t => mkAppN (mkConst ``Doing.bind) #[d.σ, first.α, d.answer, t, f]
      let is ← match d.ε? with
        | none => mkAppOptM ``Doing.real_plain_next #[d.σ, first.α, d.α, t, f, x, g, h, hf]
        | some ε => mkAppOptM ``Doing.realE_plain_next #[d.σ, ε, first.α, d.α, t, f, x, g, h, hf]
      pure (t', is)
    | some ε, #[k, k'] =>
      let (g, f, hf) ← after k first.α
      let (g', f', hf') ← after k' ε
      let t' := eitherDo d.σ ε first.α d.answer t f f'
      let is ← match d.ε? with
        | none => mkAppOptM ``Doing.real_next #[d.σ, ε, first.α, d.α, t, f, f', x, g, g', h, hf, hf']
        | some ε' => mkAppOptM ``Doing.realE_next #[d.σ, ε, first.α, d.α, ε', t, f, f', x, g, g', h, hf, hf']
      pure (t', is)
    | _, _ => no
  let is ← instantiateMVars is
  -- It could look at the two in another order, for example.
  unless Kernel.isDefEqGuarded (← getEnv) (← getLCtx) (← instantiateMVars (← inferType is)).appArg! e do no
  return (t, mkApp2 (mkConst ``id [0]) (d.is t e) is)

/-- Something that depends on which constructor it is. The proof goes the same ways. -/
partial def matching (e : Expr) (d : Doer) (app : MatcherApp) : DoesM (Expr × Expr) := do
  let discrs := app.discrs
  -- A function that somebody handed over can stand in a line of a `match`, as in `List.foldlM`. It has no constructors, so Lean's own version of that `match` only passes it on. Then it keeps its name.
  if ← discrs.anyM fun x => return (← acting? (← inferType x)).isSome then if let some e' ← delta? e then
    let (t, h) ← toDoes e'.headBeta
    return (t, mkApp2 (mkConst ``id [0]) (d.is t e) h)
  lambdaTelescope app.motive fun xs b => do
    let some b ← instantiateForall? b app.remaining | throwError "I can't look into this yet:{indentExpr e}"
    let some k ← doer? b | throwError "I didn't expect this in `IO`:{indentExpr e}"
    if xs.any (mentions · k.doing) then throwError "So far I can't look at something when the type of the rest depends on it:{indentExpr e}"
  let elim (motive : Expr) (u : Level) : Expr :=
    let us := match app.uElimPos? with | some i => app.matcherLevels.set! i u | none => app.matcherLevels
    mkAppN (mkConst app.matcherName us.toList) (app.params ++ #[motive])
  let over (k : Array Expr → MetaM Expr) : MetaM Expr := lambdaTelescope app.motive fun xs _ => do mkLambdaFVars xs (← k xs)
  let motiveT ← over fun _ => return d.doing
  let front := mkAppN (elim motiveT 2) discrs
  let mut type ← whnf (← inferType front)
  let mut ts := #[]
  let mut hs := #[]
  for alt in app.alts do
    let .forallE _ a b _ ← whnf type | throwError "I can't look into this:{indentExpr e}"
    let (x, h) ← forallTelescope a fun ys _ => do
      let (x, h) ← toDoes ((alt.beta ys).beta app.remaining)
      return (← mkLambdaFVars ys x, ← mkLambdaFVars ys h)
    ts := ts.push x; hs := hs.push h
    type := b.instantiate1 x
  let all := mkAppN front ts
  if let some info ← getSparseCasesOnInfo app.matcherName then
    return (all, mkApp2 (mkConst ``id [0]) (d.is all e) (← othersToo info front ts hs))
  let back (xs : Array Expr) : MetaM Expr := do
    let e' := mkAppN (mkAppN (elim app.motive (app.uElimPos?.elim 1 (app.matcherLevels[·]!))) xs) (app.alts ++ app.remaining)
    return d.is (mkAppN (mkAppN (elim motiveT 2) xs) ts) e'
  let proof := mkAppN (mkAppN (elim (← over back) 0) discrs) hs
  trace[Meta.debug] "{← (do Meta.check proof; pure m!"ok" : MetaM MessageData) |> (tryCatch · fun e => return e.toMessageData)}"
  if ← isTypeCorrect proof then return (all, mkApp2 (mkConst ``id [0]) (d.is all e) proof)
  -- Some ways only count if none of the ones before does. Then it's one constructor after the other.
  let some e' ← delta? e | throwError "I can't look into this:{indentExpr e}"
  let (t, h) ← toDoes e'.headBeta
  return (t, mkApp2 (mkConst ``id [0]) (d.is t e) h)
where
  /-- The proof for a `match` with one line for all other constructors. What stands in that line gets a proof that it's one of the others, so it goes through all of them, and has that proof ready for each. -/
  othersToo (info : SparseCasesOnInfo) (front : Expr) (ts hs : Array Expr) : DoesM Expr := do
    let #[x] := app.discrs | throwError "I can't look into this yet:{indentExpr e}"
    let .const _ (_ :: us) := front.getAppFn | throwError "I can't look into this yet:{indentExpr e}"
    let named ← info.insterestingCtors.mapM fun c => return (← getConstInfoCtor c).cidx
    let ours (t : Expr) := mkAppN (mkApp front.appFn! t) ts.pop
    let theirs (t : Expr) := mkAppN (mkApp (mkApp (mkAppN (mkConst app.matcherName app.matcherLevels.toList) app.params) app.motive) t) app.alts.pop
    let motive ← withLocalDeclD `t (← inferType x) fun t => do
      let .forallE _ w _ _ ← whnf (← inferType (ours t)) | throwError "I can't look into this:{indentExpr e}"
      let .forallE _ w' _ _ ← whnf (← inferType (theirs t)) | throwError "I can't look into this:{indentExpr e}"
      withLocalDeclD `f w fun f => withLocalDeclD `g w' fun g => do
        let same ← forallBoundedTelescope w (some 1) fun h _ => do mkForallFVars h (d.is (mkAppN f h) (mkAppN (mkAppN g h) app.remaining))
        withLocalDeclD `same same fun same => do mkLambdaFVars #[t] (← mkForallFVars #[f, g, same] (d.is (mkApp (ours t) f) (mkAppN (mkApp (theirs t) g) app.remaining)))
    let ways ← (← getConstInfoInduct info.indName).ctors.toArray.mapM fun c => do
      let ctor ← getConstInfoCtor c
      let c := mkAppN (mkConst c us) app.params
      forallBoundedTelescope (← inferType c) (some ctor.numFields) fun ys _ => do
        forallBoundedTelescope (motive.beta #[mkAppN c ys]) (some 3) fun fg _ => do
          mkLambdaFVars (ys ++ fg) (← match named.idxOf? ctor.cidx with
            | some i => pure (hs[i]!.beta ys)
            | none => pure (mkApp fg[2]! (← mkHasNotBitProof (mkRawNatLit ctor.cidx) named)))
    return mkAppN (mkApp2 (mkAppN (mkConst (mkCasesOnName info.indName) (.zero :: us)) app.params) motive x) (ways ++ #[ts.back!, app.alts.back!, hs.back!])
  instantiateForall? (b : Expr) (args : Array Expr) : MetaM (Option Expr) := do
    let mut b := b
    for a in args do
      let .forallE _ _ r _ ← whnf b | return none
      b := r.instantiate1 a
    return some b

/-- Write `f.does` and `f.does_is`, and say what the first one is called. -/
partial def makeDoes (what : Expr) : DoesM Name := do
  for (what', name) in doesFor.getState (← getEnv) do
    unless what' == what do continue
    -- One that says something about values that nobody can describe is for one computer.
    if let .forallE _ t _ _ := (← getConstInfo name).type then if t.isAppOf ``Lib then unless ← isDefEq t (← inferType libVar) do continue
    return name
  let .const c us := what.getLambdaBody.getAppFn | throwError "no name"
  -- Two files can both need this for the same function, and a third one can import them both. So only the function that's being compiled has it under its own name, with the chip in it.
  let root := (← read).root
  let mut name := if (← read).first == what then root ++ `does else root ++ .mkSimple s!"does_{c.components.getLast!}"
  let base := name
  let mut i := 1
  while (← getEnv).contains name || (← read).names.contains name do i := i + 1; name := base.appendIndexAfter i
  let is := name.appendAfter "_is"
  let what' := what
  let what := (← lambdaTelescope what fun xs e => do
    -- The names that the function itself has for its arguments.
    let names ← forallTelescope (← inferType e.getAppFn) fun ys _ => ys.mapM (·.fvarId!.getUserName)
    return (xs.toList.map fun x => (e.getAppArgs.idxOf? x).bind (names[·]?))).foldr (init := fun e => e) (fun n k e => match e with | .lam m t b i => .lam (n.getD m) t (k b) i | e => e) what
  let (value, proof, type, typeIs, again, lib) ← lambdaTelescope what fun xs e => do
    let some d ← doer? (← inferType e) | throwError "I didn't expect this in `IO`:{indentExpr e}"
    withHanded xs fun xs xsIs handed => do
    let type ← mkForallFVars xs d.doing
    let typeIs (does : Expr) : MetaM Expr := do mkForallFVars xsIs (d.is (mkAppN does xs) e)
    withLocalDeclD name type fun does => do
    withLocalDeclD is (← typeIs does) fun same => do
      let (e', h?) ← opening c us e
      let (t, h) ← withReader (fun ctx => { ctx with said := { what := what', does, is := same } :: handed, names := name :: ctx.names }) (toDoes e')
      let (t, h) := (← instantiateMVars t, ← instantiateMVars h)
      for s in handed do if let .fvar x := s.what then if t.containsFVar x then
        throwError "So far a function that works with references can call a function in `IO` that it gets, or hand it to another function, but it can't keep it in a value or a reference. This one keeps '{(← x.getUserName).eraseMacroScopes}'."
      let h ← match h? with | none => pure h | some k => mkEqTrans h (← mkEqSymm k)
      let again := mentions same h
      let lib := if usesLib t || usesLib h then #[libVar] else #[]
      let named (e : Expr) : Expr := e.replaceFVars #[does, same] #[mkAppN (mkConst name) lib, mkAppN (mkConst is) lib]
      return (← Core.betaReduce (named (← mkLambdaFVars xs t)), named (← mkLambdaFVars xsIs (mkApp2 (mkConst ``id [0]) (d.is t e) h)), type, named (← typeIs does), again, lib)
  -- With what's known about the rest of the program in front, if it's about that.
  let (value, proof) := (← mkLambdaFVars lib value, ← mkLambdaFVars lib proof)
  let (type, typeIs) := (← mkForallFVars lib type, ← mkForallFVars lib typeIs)
  let define (kind : DefKind) (declName : Name) (type value : Expr) : TermElabM Unit := withLCtx {} {} do
    addPreDefinitions ({}, {}) #[{ ref := .missing, kind, levelParams := [], modifiers := { computeKind := .noncomputable }, declName, binders := .missing, type, value, termination := .none }]
  if !again then
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
    addDecl <| .thmDecl { name := is, levelParams := [], type := typeIs, value := proof }
  else
    define .def name type value
    let some eq ← getUnfoldEqnFor? name | throwError "I can't look into '{name}'."
    let proof ← lambdaTelescope what fun xs e => do
      let some d ← doer? (← inferType e) | throwError "I didn't expect this in `IO`:{indentExpr e}"
      withHanded xs fun xs xsIs _ => do
      let F ← withLocalDeclD `t d.doing fun t => do mkLambdaFVars #[t] (d.real t)
      mkLambdaFVars xsIs (← mkEqTrans (← mkCongrArg F (mkAppN (mkConst eq) (lib ++ xs))) (proof.beta (lib ++ xsIs)))
    define .theorem is typeIs (← mkLambdaFVars lib proof)
  modifyEnv (doesFor.addEntry · (what', name))
  -- And what comes of it.
  let ran := name.appendAfter "_ran"
  let eq := name.appendAfter "_ran_eq"
  lambdaTelescope what fun xs e => do
    let some d ← doer? (← inferType e) | throwError "I didn't expect this in `IO`:{indentExpr e}"
    withHanded xs fun xs _ _ => do
    withLocalDeclD `S (mkConst ``LeanLean.Store) fun S => withLocalDeclD `world (mkApp (mkConst ``ST.Internal.Void) d.σ) fun w => do
      let all := lib ++ xs ++ #[S, w]
      let does := mkAppN (mkConst name) (lib ++ xs)
      let value := d.ran does S w
      addDecl <| .defnDecl { name := ran, levelParams := [], type := ← mkForallFVars all (← inferType value), value := ← mkLambdaFVars all value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
      let (body, h) ← if again then
          let some unfold ← getUnfoldEqnFor? name | throwError "I can't look into '{name}'."
          let h := mkAppN (mkConst unfold) (lib ++ xs)
          let some (_, _, body) := (← inferType h).eq? | throwError "I can't look into '{name}'."
          pure (body, h)
        else pure ((← unfoldDefinition does).headBeta, ← mkEqRefl does)
      let F ← withLocalDeclD `t d.doing fun t => do mkLambdaFVars #[t] (d.ran t S w)
      let type ← mkEq (mkAppN (mkConst ran) all) (d.ran body S w)
      addDecl <| .thmDecl { name := eq, levelParams := [], type := ← mkForallFVars all type, value := ← mkLambdaFVars all (← mkExpectedTypeHint (← mkCongrArg F h) type) }
      -- What gets smaller, for the count of its turns.
      if again then
        let _ : Size := ⟨64⟩
        let measure := (← measureOf name).beta (lib ++ xs)
        modifyEnv (forLoops.addEntry · (ran, ← mkLambdaFVars all measure, eq))
  modifyEnv (ranFor.addEntry · (name, ran, eq))
  if Compiler.hasNoInlineAttribute (← getEnv) c then
    for f in [name, ran] do setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) f .noinline))
  return name
where
  /-- For each argument that's a function in `IO`, `f.does` gets what it does instead. `k` gets the arguments for that, the ones for the proof, and what's known about each. -/
  withHanded {α : Type} (xs : Array Expr) (k : Array Expr → Array Expr → List Said → DoesM α) : DoesM α := do
    let rec go (l : List Expr) (forDoes forIs : Array Expr) (said : List Said) : DoesM α := do
      match l with
      | [] => k forDoes forIs said
      | x :: l => do
        let some (types, d) ← acting? (← inferType x) | go l (forDoes.push x) (forIs.push x) said
        let n := (← x.fvarId!.getUserName).eraseMacroScopes
        withLocalDeclD n (actingType types d) fun F => do
          let is ← withLocalDeclsDND (types.toArray.map (`x, ·)) fun ys => do mkForallFVars ys (d.is (mkApp F (tuple (types.zip ys.toList))) (mkAppN x ys))
          withLocalDeclD (n.appendAfter "_is") is fun is => do go l (forDoes.push F) (forIs ++ #[x, F, is]) ((← Said.handed x F is types) :: said)
    go xs.toList #[] #[] []
  opening (c : Name) (us : List Level) (e : Expr) : MetaM (Expr × Option Expr) := do
    if let some thm ← getUnfoldEqnFor? c (nonRec := true) then
      let some eq := (← getEnv).find? thm | throwError "I can't look into '{c}'."
      let many := eq.type.getNumHeadForalls
      let args := e.getAppArgs
      let h ← args[many:].foldlM (fun h x => mkCongrFun h x) (mkAppN (mkConst thm us) args[:many])
      if let some (_, _, rhs) := (← inferType h).eq? then return (rhs.headBeta, some h)
    let some e' ← unfoldDefinition? e | throwError "I can't look into '{c}'."
    return (e'.headBeta, none)

end

/-- What comes of a new function that works with references: `f_ran c x S w`, for `f c x`. It never calls itself. This gives back the name of that. -/
def ranOfNew (name : Name) : MetaM Name := do
  let (ran, eq) := (name.appendAfter "_ran", name.appendAfter "_ran_eq")
  forallTelescope (← getConstInfo name).type fun xs type => do
    let (``Doing, #[σ, _]) := type.getAppFnArgs | throwError "I didn't expect this type:{indentExpr type}"
    withLocalDeclD `S (mkConst ``LeanLean.Store) fun S => withLocalDeclD `world (mkApp (mkConst ``ST.Internal.Void) σ) fun w => do
      let (all, does) := (xs ++ #[S, w], mkAppN (mkConst name) xs)
      let value ← mkAppM ``Doing.ran #[does, S, w]
      addDecl <| .defnDecl { name := ran, levelParams := [], type := ← mkForallFVars all (← inferType value), value := ← mkLambdaFVars all value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
      let is ← mkEq (mkAppN (mkConst ran) all) (← mkAppM ``Doing.ran #[(← unfoldDefinition does).headBeta, S, w])
      addDecl <| .thmDecl { name := eq, levelParams := [], type := ← mkForallFVars all is, value := ← mkLambdaFVars all (← mkExpectedTypeHint (← mkEqRefl value) is) }
  modifyEnv (ranFor.addEntry · (name, ran, eq))
  return ran

/-- Does this function read, write or make a reference, or one that it calls? -/
partial def usesRefs (f : Name) : CoreM Bool := do
  let env ← getEnv
  let rec visit (f : Name) : StateM NameSet Bool := do
    if [``ST.Prim.Ref.get, ``ST.Prim.Ref.swap, ``ST.Prim.mkRef].contains f then return true
    if (← get).contains f then return false
    modify (·.insert f)
    let some (.defnInfo info) := env.find? f | return false
    info.value.getUsedConstants.anyM visit
  return (visit f).run' {}

/-- Does this function get one that does something in `IO`? And does it get a reference with it, so that the other one can do something with that? -/
def getsActing (f : Name) : MetaM (Bool × Bool) := do
  return (← withDoer (← getConstInfo f).type fun xs d? => do
    if d?.isNone then return (false, false)
    let acts ← xs.anyM fun x => return (← try acting? (← inferType x) catch _ => pure none).isSome
    return (acts, acts && (← xs.anyM fun x => return (← whnf (← inferType x)).isAppOf ``ST.Ref)))

/-- What comes of `f`, as a function of its arguments, what's in the references and the world. `lib` has to be there. This writes `root.does` first. There's nothing if `f` has nothing to do with references. -/
def ranOf? (f root : Name) : TermElabM (Option Expr) := do
  let some what ← withDoer (← getConstInfo f).type (fun xs d? => d?.mapM fun _ => return (← splitDoes (mkAppN (mkConst f) xs)).1) | return none
  unless (← usesRefs f) || (← getsActing f).2 do return none
  let does ← (makeDoes what).run { root, first := what }
  let some (ran, _) := (ranFor.getState (← getEnv)).find? does | throwError "I lost '{does}'."
  let ran ← withLib ran
  forallTelescope (← inferType ran) fun xs _ => return some (← mkLambdaFVars xs (mkAppN ran xs))

end Compile.Command
end LeanLean
