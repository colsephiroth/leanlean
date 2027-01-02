import LeanLean.Machine.Layout
import LeanLean.Machine.LeanLayout
import LeanLean.Compiler.Functions
import LeanLean.Compiler.FunctionsOn
import Lean.Compiler.LCNF.ToImpureType
import Lean.Elab.ComputedFields

/-! # Layer 5: what the values of a type are made of

`compile_def` works out for each type which cells its values have. This file does that for a type of your own, and writes down the `MadeOf` for it.

Which cells there are has to be the same as in Lean's own programs, because that's where the values come from. So once it's done, it asks Lean's compiler where it puts each part, and there's
an error if that's not what `leanLayout` says. A mistake in here can't make a wrong claim: every claim says which `MadeOf` it's about.

The constructors in the type aren't always the ones that run. A type with a `@[computed_field]` has others, and Lean's own `Expr`, `Level` and `Name` are like that. Those keep something more in the cell, and
`hiddenIn` says what. If Lean runs anything else in the place of a constructor, nobody here looks into such a value or makes one. -/

namespace LeanLean.Compile.Command
open Lean Meta

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

deriving instance ToExpr for Special
deriving instance ToExpr for LeanLean.Kind

/-- What a field of a constructor is. -/
inductive Role where
  /-- A proof or a type. That's gone when the program runs. -/
  | gone
  /-- A number that sits in the cell. -/
  | inside (size : Nat)
  /-- A `USize` or a `Float`. Those sit in the cell too. -/
  | special (kind : Special)
  | linked
  deriving Inhabited, BEq, Repr

/-- What the layout wants to know about it, if there's anything left of it when the program runs. -/
def Role.kind? : Role → Option LeanLean.Kind
  | .gone => none
  | .inside size => some (.inside size)
  | .special kind => some (.special kind)
  | .linked => some .linked

/-- Is it a number in the cell? -/
def Role.isInside : Role → Bool
  | .inside _ | .special _ => true
  | .gone | .linked => false

/-- Numbers that come with Lean, and how many boxes they take. -/
def sizeOfNumber : List (Name × Nat) := [(``UInt8, 1), (``Bool, 1), (``UInt16, 2), (``UInt32, 4), (``Char, 4), (``UInt64, 8)]

/-- Numbers that Lean says nothing certain about: how many bits a `USize` has, and which ones a `Float` that isn't a number has. `Machine/Along.lean` says which bits stand for them. They're 64 bits in a register too. -/
def alongTypes : List (Name × Special) := [(``USize, .usize), (``Float, .float)]

/-- Types that Lean's compiler treats in a way of its own. What's written about them in Lean says nothing about what's in memory. -/
def ownWay : List Name := [``String, ``USize, ``Float, ``Float32, ``Thunk, ``Task, ``Array, ``ByteArray, ``FloatArray, ``Int, ``ST.Ref]

/-- What's known about the constructors that really run, for the types that somebody asked about: what was in the place of each one then, and the computed fields in each cell, or why nobody can look into such a value. -/
initialize runs : EnvExtension (NameMap (List (Option Name × Bool) × Except MessageData (NameMap (Array Name)))) ← registerEnvExtension (pure {})

/-- With `@[computed_field] hash : Tm → UInt64`, Lean makes `Tm.one deep sub` with another constructor. That one is `Tm.one._impl`, and it has the hash in front of `deep`. It gets the hash from `Tm.one._override`,
which runs in the place of `Tm.one`.

This goes through what `Tm.one._override` says, and makes sure that it's nothing but that: first `hash (Tm.one deep sub)`, then `deep` and `sub`. What comes back is the names of the computed fields, or nothing if it's
something else. -/
def computedIn? (info : InductiveVal) (ctor other : Name) : MetaM (Option (Array Name)) := do
  let env ← getEnv
  unless other == ctor ++ `_override do return none
  let some (.ctorInfo c) := env.find? ctor | return none
  let some (.ctorInfo impl) := env.find? (ctor ++ `_impl) | return none
  let some (.defnInfo run) := env.find? other | return none
  unless impl.induct == info.name ++ `_impl && impl.cidx == c.cidx && impl.numParams == c.numParams && c.numFields ≤ impl.numFields do return none
  let us := c.levelParams.map Level.param
  forallTelescope c.type fun xs _ => do
    let value := mkAppN (mkConst ctor us) xs
    let e := ((run.value.instantiateLevelParams run.levelParams us).beta xs).consumeMData
    unless e.isAppOfArity ``unsafeCast 3 do return none
    let e := e.appArg!
    unless e.isAppOfArity (ctor ++ `_impl) (impl.numParams + impl.numFields) do return none
    let (params, fields) := (xs[:c.numParams].toArray, xs[c.numParams:].toArray)
    let more := impl.numFields - c.numFields
    unless e.getAppArgs[:c.numParams].toArray == params && e.getAppArgs[c.numParams + more:].toArray == fields do return none
    let names ← forallTelescope impl.type fun ys _ => ys[c.numParams:c.numParams + more].toArray.mapM fun y => return info.name ++ (← y.fvarId!.getUserName)
    for (f, x) in names.zip e.getAppArgs[c.numParams:].toArray do
      unless Elab.ComputedFields.computedFieldAttr.hasTag env f do return none
      let asked ← mkAppOptM f ((Array.replicate (info.numParams + info.numIndices) none).push (some value))
      unless ← isDefEq x asked do return none
    return some names

/-- What does Lean's compiler run in place of this type's constructors? What's in memory comes from that, and not from the type. What comes back is the computed fields that each of them keeps in the cell. If it's anything else,
then this says why nobody can look into such a value. Asking Lean where the parts are is no help there, because `leansPlaces` gets the answer for a constructor that never runs. -/
def whatRuns (c : Name) : MetaM (Except MessageData (NameMap (Array Name))) := do
  if ownWay.contains c || sizeOfNumber.any (·.1 == c) then return .ok {}
  let .inductInfo info ← getConstInfo c | return .ok {}
  let env ← getEnv
  let place := info.ctors.map fun ctor => (Compiler.getImplementedBy? env ctor, isExtern env ctor)
  let known? := (runs.getState env).find? c
  if let some (before, known) := known? then if before == place then return known
  let because (why : MessageData) : MessageData := .tagged `swapped m!"So far I can't look into a value of type '{c}', or make one. {why}, so the type doesn't say what's in memory."
  let look : MetaM (Except MessageData (NameMap (Array Name))) := do
    let mut all := {}
    for ctor in info.ctors do
      if let some other := Compiler.getImplementedBy? env ctor then
        let some names ← computedIn? info ctor other | return .error (because m!"When a program runs, '{other}' takes the place of '{ctor}'")
        all := all.insert ctor names
      if isExtern env ctor then return .error (because m!"When a program runs, code that isn't Lean takes the place of '{ctor}'")
    return .ok all
  let found ← withoutModifyingState look
  -- Somebody can put something in the place of a constructor later on. Then what's written down about the type isn't true any more, even if this is a computed field.
  if let (some (_, .ok _), .ok _) := (known?, found) then return .error (because "Something else takes the place of its constructors than before")
  modifyEnv (runs.modifyState · (·.insert c (place, found)))
  return found

/-- Why nobody can look into a value of this type, if Lean runs something in place of its constructors that we don't know. -/
def swapped? (c : Name) : MetaM (Option MessageData) := return match ← whatRuns c with | .error why => some why | .ok _ => none

def notSwapped (c : Name) : MetaM Unit := do if let some why ← swapped? c then throwError why

/-- The computed fields that are in the cell of this constructor, in front of its own fields. A constructor without fields has no cell, so there are none. -/
def hiddenIn (ctor : Name) : MetaM (Array Name) := do
  let .ctorInfo info ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  match ← whatRuns info.induct with
  | .error why => throwError why
  | .ok all => return (all.find? ctor).getD #[]

/-- What's in those, for the value `e` that this constructor makes: `hash (Tm.one deep sub)`. -/
def hiddenOf (e : Expr) : MetaM (Array Expr) := do
  let .const ctor _ := e.getAppFn | throwError "not a constructor"
  let .ctorInfo info ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  (← hiddenIn ctor).mapM fun f => mkAppOptM f ((Array.replicate info.numParams none).push (some e))

/-- Is this Lean's name for the world? Every `IO` function gets it and hands it on, and there's nothing in it when the program runs. What's in the references is only there for the proofs too, and so is how many calls something may take. -/
def isWorld (type : Expr) : MetaM Bool := do
  if type.isConstOf `LeanLean.Store || type.isConstOf `LeanLean.Limit then return true
  if type.isAppOf ``ST.Internal.Void then return true
  let e ← match ← whnf type with
    | .proj ``Subtype 0 e => pure e
    | e => pure (if e.isAppOfArity ``Subtype.val 3 then e.appArg! else e)
  return e.isAppOf ``ST.Internal.Void.nonemptyType

/-- Is a function in there that works with references, as a list of what it does with them? That's a bigger type for Lean than the other ones. -/
def isOnRefsType (type : Expr) : Bool := (type.find? (·.isConstOf `LeanLean.Doing)).isSome
/-- The universe of a type of values. -/
def madeLevel (type : Expr) : List Level := if isOnRefsType type then [1] else [0]

/-- Is there nothing of this left when the program runs? -/
def isGoneType (type : Expr) : MetaM Bool := isProp type <||> isTypeFormerType type <||> isWorld type

/-- What `rolesIn` has found out. That's asked for the same few types all the time, thousands of times for a long function. -/
initialize rolesKnown : EnvExtension (NameMap (Array Nat)) ← registerEnvExtension (pure {}) (asyncMode := .local)
/-- The constructors for which Lean was asked already, and sees it the same way. -/
initialize sameForLean : EnvExtension NameSet ← registerEnvExtension (pure {}) (asyncMode := .local)

/-- What Lean's own compiler says: what kind of part each one is, and where, counted from the start of the cell. That's for the constructor that really runs: see `hiddenIn`. -/
def leansPlaces (ctor : Name) : MetaM (Array (LeanLean.Kind × Nat)) := do
  let ctor := if (← hiddenIn ctor).isEmpty then ctor else ctor ++ `_impl
  let layout ← Lean.Compiler.LCNF.getCtorLayout ctor
  let links := layout.ctorInfo.size + layout.ctorInfo.usize
  layout.fieldInfo.filterMapM fun
    | .object i _ => return some (.linked, 8 + 8 * i)
    | .usize i => return some (.special .usize, 8 + 8 * i)
    | .scalar size offset type => return some (if type.isConstOf ``Float then .special .float else .inside size, 8 + 8 * links + offset)
    | .erased | .void => return none
    | _ => throwError "So far I can't describe '{ctor}', because Lean puts its parts in memory in another way."

/-- The same in words: `a link at 8, a number of 1 box at 16`. -/
def placesInWords (ps : Array (LeanLean.Kind × Nat)) : String := ", ".intercalate <| ps.toList.map fun (k, at_) => match k with
  | .linked => s!"a link at {at_}"
  | .special .usize => s!"a USize at {at_}"
  | .special .float => s!"a Float at {at_}"
  | .inside size => s!"a number of {if size == 1 then "1 box" else s!"{size} boxes"} at {at_}"

mutual

/-- What the fields of a constructor are. That comes from how the type was written down, so what a type like `List` holds is always a link. -/
partial def rolesOf (ctor : Name) : MetaM (Array Role) := do
  let .ctorInfo info ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  notSwapped info.induct
  forallTelescopeReducing info.type fun xs _ => (xs[info.numParams:].toArray).mapM fun x => do roleOf (← inferType x)

/-- What's in the cell of a constructor, in the order that `leanLayout` wants: the computed fields first, and then the fields. If Lean sees a part as something else, or puts it somewhere else, that's an error. It can come to that with a name that
Lean's own compiler opens and Lean doesn't, like one marked `@[irreducible]`. -/
partial def rolesInCell (ctor : Name) : MetaM (Array Role) := do
  let .ctorInfo info ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  let hidden ← hiddenIn ctor
  let first ← if hidden.isEmpty then pure #[] else forallTelescopeReducing info.type fun xs _ => do
    (← hiddenOf (mkAppN (mkConst ctor (info.levelParams.map .param)) xs)).mapM fun x => do roleOf (← inferType x)
  let roles := first ++ (← rolesOf ctor)
  if (sameForLean.getState (← getEnv)).contains ctor then return roles
  let kinds := roles.filterMap Role.kind?
  let ours := kinds.mapIdx fun i k => (k, leanLayout.partAt kinds.toList i)
  unless kinds.isEmpty || (← onlyField? info.induct).isSome do
    let leans ← leansPlaces ctor
    unless ours == leans do throwError "I can't look into a value of type '{info.induct}': in '{ctor}', Lean has {placesInWords leans}, and I'd look for {placesInWords ours}."
  modifyEnv (sameForLean.modifyState · (·.insert ctor))
  return roles

partial def roleOf (type : Expr) : MetaM Role := do
  if ← isGoneType type then return .gone
  let type ← whnf type
  let some c := type.getAppFn.constName? | return .linked
  if let some (_, size) := sizeOfNumber.find? (·.1 == c) then return .inside size
  if let some (_, kind) := alongTypes.find? (·.1 == c) then return .special kind
  if c == ``Float32 then throwError "So far I can't describe a cell with something of this type in it:{indentExpr type}"
  if ownWay.contains c || c == ``Nat then return .linked
  if ← isChoice c then return .inside 1
  if let some i ← onlyField? c then
    let .inductInfo info ← getConstInfo c | return .linked
    let ctor := mkAppN (mkConst info.ctors.head! type.getAppFn.constLevels!) type.getAppArgs[:info.numParams]
    return ← forallTelescopeReducing (← inferType ctor) fun xs _ => do roleOf (← inferType xs[i]!)
  return .linked

/-- Is this type only a choice between two names or more? -/
partial def isChoice (c : Name) : MetaM Bool := do
  if ownWay.contains c then return false
  let .inductInfo info ← getConstInfo c | return false
  if info.ctors.length < 2 || info.numIndices > 0 then return false
  let empty ← info.ctors.allM fun ctor => return (← rolesIn ctor).isEmpty
  unless empty do return false
  notSwapped c
  -- With a proof in it, it isn't only a name, and then it can have a computed field.
  if ← info.ctors.anyM fun ctor => return !(← hiddenIn ctor).isEmpty then return false
  if info.ctors.length ≥ 256 then throwError "So far I can only describe a type with fewer than 256 names, and '{c}' has {info.ctors.length}."
  return true

/-- The fields that are there when the program runs, each with its place. This doesn't look at what they are. -/
partial def rolesIn (ctor : Name) : MetaM (Array Nat) := do
  if let some there := (rolesKnown.getState (← getEnv)).find? ctor then return there
  let .ctorInfo info ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  let there ← forallTelescopeReducing info.type fun xs _ => do
    (Array.range info.numFields).filterM fun i => do return !(← isGoneType (← inferType xs[info.numParams + i]!))
  modifyEnv (rolesKnown.modifyState · (·.insert ctor there))
  return there

/-- A structure with only one thing in it, apart from proofs, is that thing. Lean's compiler does it this way, and it's the number of the field. -/
partial def onlyField? (c : Name) : MetaM (Option Nat) := do
  if ownWay.contains c || sizeOfNumber.any (·.1 == c) || c == ``Nat then return none
  let .inductInfo info ← getConstInfo c | return none
  let [ctor] := info.ctors | return none
  if info.numIndices > 0 || info.isRec then return none
  let #[i] ← rolesIn ctor | return none
  notSwapped c
  return some i

end

theorem same_back {α : Type} {which : α → Nat} {back : Nat → α} (h : ∀ x, back (which x) = x) (x y : α) (e : which x = which y) : x = y :=
  (h x).symm.trans ((congrArg back e).trans (h y))

/-- A structure with only one thing in it goes in registers the way that thing does. Two of them with the same thing in them are the same, so nothing gets lost.

**Math:** words = words ∘ get, and the same for the others, for an injective map get -/
@[reducible] def passedThrough {bits : Nat} {α β : Type} [Passed α bits] (get : β → α) (once : ∀ x y, get x = get y → x = y) : Passed β bits where
  words x := Passed.words bits (get x)
  memory x := Passed.memory (get x)
  lent x := Passed.lent (get x)
  whole x := Passed.whole bits (get x)
  known x y := Passed.known bits (get x) (get y)
  long x y := Passed.long (get x) (get y)
  one hx hy h k mx my lx ly := once _ _ (Passed.one hx hy h k mx my lx ly)

/-- The proof that `get`, which takes the only thing out of a structure, never gives the same for two that differ. -/
def onceBy (type get : Expr) : MetaM Expr := do
  let goal ← withLocalDeclD `x type fun x => withLocalDeclD `y type fun y => do
    mkForallFVars #[x, y] (← mkArrow (← mkEq (get.beta #[x]) (get.beta #[y])) (← mkEq x y))
  let proof ← mkFreshExprMVar goal
  let (hs, g) ← proof.mvarId!.introN 3
  let #[one] ← g.cases hs[0]! | throwError "not a structure"
  let #[two] ← one.mvarId.cases (one.subst.get hs[1]!).fvarId! | throwError "not a structure"
  let same := two.subst.get (one.subst.get hs[2]!).fvarId!
  two.mvarId.withContext do
    let some (_, a, b) := (← inferType same).eq? | throwError "not an equation"
    let (same, g) ← two.mvarId.note `same same (← mkEq (← whnf a) (← whnf b))
    (← subst g same).refl
  instantiateMVars proof

def partType (α : Expr) : Expr := mkApp (mkConst ``Part) α
def madeType : Expr := mkConst ``Made
def partOf (α : Expr) (ps : List Expr) : Expr := ps.foldr (fun p r => mkApp3 (mkConst ``List.cons [0]) (partType α) p r) (mkApp (mkConst ``List.nil [0]) (partType α))
def cellOf (tag : Nat) (parts : List Expr) : Expr := mkApp2 (mkConst ``Made.cell) (mkNatLit tag) (partOf madeType parts)
def insidePart (size : Nat) (n : Expr) : Expr := mkApp3 (mkConst ``Part.inside) madeType (mkNatLit size) n
def specialPart (kind : Special) (n : Expr) : Expr := mkApp3 (mkConst ``Part.special) madeType (toExpr kind) n
def isAlongType (type : Expr) : Bool := alongTypes.any (type.isConstOf ·.1)
/-- The bits that Lean says for this `USize` or `Float`. -/
def plainOf (x : Expr) : MetaM Expr := mkAppM ``Along.plain #[x]
def linkedPart (m : Expr) : Expr := mkApp2 (mkConst ``Part.linked) madeType m

/-- What this file wrote down about types, in this file and in all that it imports. Somebody can write a `MadeOf` by hand too, and then nobody knows if it's true of Lean's own values. -/
initialize described : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension { addEntryFn := NameSet.insert, addImportedFn := fun es => es.foldl (fun s e => e.foldl NameSet.insert s) {} }

/-- Define something for the compiler's own use. Two files can both do that for the same type, so the name has the file in it. -/
def define (name : Name) (type value : Expr) : MetaM Name := do
  let name := mkPrivateName (← getEnv) name
  addDecl <| .defnDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value, hints := .abbrev, safety := .safe }
  setReducibleAttribute name
  modifyEnv (described.addEntry · name)
  return name

/-- Something in here that somebody wrote down by hand. Then it may not be true of Lean's own values. -/
def byHand? (inst : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  inst.getUsedConstants.findM? fun c => do
    let ends := (← getConstInfo c).type.getForallBody.getAppFn
    return [``MadeOf, ``Choice, ``Along].any ends.isConstOf && !(described.getState env).contains c && ![``MadeOf, ``Along].any (env.getModuleIdxFor? c == env.getModuleIdxFor? ·)

/-- `Passed.one` is what makes sure that all of a value counts, and `lent` and `known` make exceptions to it. For an answer, only the heap needs one, and a pool, where the claim about a function that makes values says the same thing in words. So this looks for a `Passed` that
somebody wrote by hand and that makes one too. -/
def makesException? (inst : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  inst.getUsedConstants.findM? fun c => do
    let info ← getConstInfo c
    unless info.type.getForallBody.getAppFn.isConstOf ``Passed do return false
    if (env.getModuleIdxFor? c).any (env.header.moduleNames[·.toNat]! == `LeanLean.Runtime.Alloc.Pool) then return false
    if (described.getState env).contains c || [``Passed, ``Heap].any (env.getModuleIdxFor? c == env.getModuleIdxFor? ·) then return false
    forallTelescope info.type fun xs type => do
      let #[α, bits] := type.getAppArgs | return true
      let own := mkAppN (mkConst c (info.levelParams.map .param)) xs
      withLocalDeclD `x α fun x => withLocalDeclD `y α fun y => do
        let none_ := mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``Piece) bits)
        return !((← isDefEq (mkApp4 (mkConst ``Passed.lent) α bits own x) none_) && (← isDefEq (mkApp5 (mkConst ``Passed.known) α bits own x y) (mkConst ``True)))

/-- Go through the cases of a type: `f` says what to answer for each constructor, from its fields and the answers for those of them that are built the same way. It also gets all the
types and this one. `answer` says what type the answer has for each of them.

Types can have each other in them, like a tree with a list of trees in it. Then this answers for all of them at once. What comes back is each of those types, with the function for it. -/
def byCases (info : InductiveVal) (us : List Level) (params : Array Expr) (answer : Array Expr → Expr → MetaM Expr) (f : Name → Array Expr → (Expr → Option Expr) → Array Expr → Expr → MetaM Expr) : MetaM (Array (Expr × Expr)) := do
  let .recInfo r ← getConstInfo (mkRecName info.name) | throwError "no recursor"
  let recursor (name : Name) := mkAppN (mkConst name (.succ .zero :: us)) params
  forallBoundedTelescope (← inferType (recursor (mkRecName info.name))) (some r.numMotives) fun motives rest => do
    let types ← motives.filterMapM fun m => return if let .forallE _ type (.sort _) _ := ← inferType m then some type else none
    let theirs ← motives.mapM fun m => do forallTelescope (← inferType m) fun ys _ => do mkLambdaFVars ys (← answer types (← inferType ys.back!))
    let minors ← forallBoundedTelescope rest (some r.numMinors) fun minors _ => minors.mapM fun minor => do
      forallTelescope (← inferType minor) fun ys result => do
        let ctor := result.appArg!
        let some (.ctorInfo c) := ctor.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
        let recs ← ys.filterMapM fun y => do
          let type ← inferType y
          return if type.isApp && motives.contains type.getAppFn then some (type.appArg!, y) else none
        let v ← f c.name ctor.getAppArgs[c.numParams:].toArray (fun x => (recs.find? (·.1 == x)).map (·.2)) types (← inferType ctor)
        return (← mkLambdaFVars ys v).replaceFVars motives theirs
    motives.zipIdx.filterMapM fun (m, j) => do
      let .forallE _ type (.sort _) _ ← inferType m | return none
      let name := if h : j < info.all.length then mkRecName info.all[j] else info.all.head! ++ .mkSimple s!"rec_{j - info.all.length + 1}"
      unless (← getEnv).contains name do return none
      return some (type, ← withLocalDeclD `x type fun x => mkLambdaFVars #[x] (mkApp (mkAppN (mkAppN (recursor name) theirs) minors) x))

/-- The fields of this constructor that are built the same way as the value itself. -/
def fieldsLikeIt (ctor : Name) : MetaM (Array Nat) := do
  let .ctorInfo c ← getConstInfo ctor | throwError "'{ctor}' isn't a constructor"
  let .recInfo r ← getConstInfo (mkRecName c.induct) | throwError "no recursor"
  forallTelescope r.type fun xs _ => do
    let motives := xs[r.numParams:r.numParams + r.numMotives].toArray
    for minor in xs[r.numParams + r.numMotives:r.numParams + r.numMotives + r.numMinors].toArray do
      let found? ← forallTelescope (← inferType minor) fun ys result => do
        unless result.appArg!.isAppOf ctor do return none
        let fields := result.appArg!.getAppArgs[c.numParams:].toArray
        return some <| ← ys.filterMapM fun y => do
          let type ← inferType y
          return if type.isApp && motives.contains type.getAppFn then fields.findIdx? (· == type.appArg!) else none
      if let some found := found? then return found
    return #[]

/-- Is this a type of values, or one for each of something, like the `β : α → Type` of a hash map whose values can have a type that depends on the key? -/
def isFamily (p : Expr) : MetaM Bool := do
  let type ← inferType p
  return if type.isForall then type.getForallBody == .sort 1 else type == .sort 1

/-- Say something about a type with all its parameters: `k` gets those, and the type. For every parameter that's a type, there's something known about what it's made of. -/
def forType {α : Type} [Inhabited α] (info : InductiveVal) (us : List Level) (k : Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let type := info.type.instantiateLevelParams info.levelParams us
  forallBoundedTelescope type (some info.numParams) fun params result => do
    unless ← isDefEq result (.sort 1) do throwError "So far I can't describe values of type '{info.name}'."
    let types ← params.filterM isFamily
    withLocalDeclsD (← types.mapM fun p => return (`made, .instImplicit, fun _ => do forallTelescope (← inferType p) fun xs _ => do mkForallFVars xs (← mkAppM ``MadeOf #[mkAppN p xs]))) fun insts =>
      k params insts (mkAppN (mkConst info.name us) params)
where withLocalDeclsD {β : Type} [Inhabited β] (ds : Array (Name × BinderInfo × (Array Expr → MetaM Expr))) (k : Array Expr → MetaM β) : MetaM β := withLocalDecls ds k

/-- This type, with other names for types in it opened up. -/
def withoutNames (type : Expr) : MetaM Expr := return mkAppN type.getAppFn (← type.getAppArgs.mapM fun a => do if (← inferType a) == .sort 1 then whnf a else return a)

/-- What the instance for an array inside another type says is the same as what the one for arrays says. The proof has the name of the instance with this behind it. -/
def sameItems : Name := `_items

/-- The variable for everything that's known about the rest of the program, if there's one around. With that, a claim can also be about values that nobody can describe. -/
def lib? : MetaM (Option Expr) := return ((← getLocalInstances).findRev? (·.className == ``Lib)).map (·.fvar)

/-- Which descriptions leave something out, as far as anybody asked. -/
initialize leaving : EnvExtension (NameMap Bool) ← registerEnvExtension (pure {})

/-- Does this description say `other` about a part of the value? Then any word stands for that part, and nobody can hand it on. It's the same for a `ByteArray`: so far a function can only look at one. -/
partial def leavesOut (inst : Expr) : MetaM Bool := inst.getUsedConstants.anyM fun c => do
  if c == ``Made.other || c == ``Made.bytes then return true
  if let some b := (leaving.getState (← getEnv)).find? c then return b
  let info ← getConstInfo c
  unless info.type.getForallBody.getAppFn.isConstOf ``MadeOf do return false
  let b ← (info.value?.map leavesOut).getD (pure false)
  modifyEnv (leaving.modifyState · (·.insert c b))
  return b

/-- A number that nobody here can work with, and that Lean's compiler puts in a register as it is, without a cell. -/
partial def bareNumber? (type : Expr) : MetaM Bool := do
  let type ← whnf type
  let some c := type.getAppFn.constName? | return false
  if c == ``Float32 then return true
  let some i ← onlyField? c | return false
  let .inductInfo info ← getConstInfo c | return false
  let ctor := mkAppN (mkConst info.ctors.head! type.getAppFn.constLevels!) type.getAppArgs[:info.numParams]
  forallTelescopeReducing (← inferType ctor) fun xs _ => do bareNumber? (← inferType xs[i]!)

/-- With what's known about the rest of the program, for any chip and any layout. What gets written down about a type is for all of them. -/
def anyLib {α : Type} (k : MetaM α) : MetaM α := do
  if let some lib ← lib? then if (← inferType lib).getAppArgs.all (·.isFVar) then return ← k
  withLocalDecl `T .implicit (mkApp (mkConst ``Target) (mkNatLit 64)) fun T => withLocalDecl `L .implicit (mkConst ``Layout) fun L => do
    withLocalDecl `C .implicit (mkApp (mkConst ``Counts) L) fun C => withLocalDecl `lib .instImplicit (mkApp3 (mkConst ``Lib) T L C) fun _ => k

/-- What such a value is made of. -/
def otherOf (lib x : Expr) : MetaM Expr := return mkAppN (mkConst ``Lib.other) ((← inferType lib).getAppArgs ++ #[lib, ← inferType x, x])

/-- Another name for a number, like `def Data := UInt64`, goes in a register the same way. This writes that down, and says if it's one. -/
def numberReady (name type : Expr) : MetaM Bool := do
  let (.const d _, some c) := (name, type.getAppFn.constName?) | return false
  unless d != c && (sizeOfNumber.any (·.1 == c) || c == ``Nat) do return false
  withLocalDecl `bits .implicit (mkConst ``Nat) fun bits => do
    let goal := mkApp2 (mkConst ``Passed) name bits
    if (← synthInstance? goal).isSome then return
    let some i ← synthInstance? (mkApp2 (mkConst ``Passed) type bits) | return
    addInstance (← define (d ++ `_passed) (← mkForallFVars #[bits] goal) (← mkLambdaFVars #[bits] i)) .global (eval_prio default)
  return true

mutual

/-- The `MadeOf` for a type. If there's none yet, this makes one. There's none for a type that we can't describe, except where something is known about the rest of the program: then that says what the value is made of. -/
partial def madeOf? (type : Expr) (working : List Name := []) : MetaM (Option Expr) := do
  let some lib ← lib? | madeOfKnown? type working
  if isOnRefsType type then return ← madeOfActing? type working
  -- Only a function that somebody hands over gets the world as a word.
  if ← isWorld type then return ← synthInstance? (← mkAppM ``MadeOf #[type])
  if (← isGoneType type) || !(← isDefEq (← inferType type) (.sort 1)) then return none
  let s ← saveState
  let known ← try madeOfKnown? type working catch e => if e.isRuntime then throw e else do s.restore; pure none
  if known.isSome then return known
  let other (lib : Expr) : MetaM Expr := do return mkApp2 (mkConst ``MadeOf.mk [0]) type (← withLocalDeclD `x type fun x => do mkLambdaFVars #[x] (← otherOf lib x))
  let type ← instantiateMVars type
  -- The name says that, so something with this type in it finds it too.
  if type.hasFVar || type.hasMVar || type.getUsedConstants.any working.contains then return some (← other lib)
  anyLib do
    let some lib ← lib? | return
    let args := (← inferType lib).getAppArgs.push lib
    let value ← mkLambdaFVars args (← other lib)
    addInstance (← define (.mkSimple s!"_other_{hash type}") (← inferType value) value) .global (eval_prio high)
  return some (← other lib)

/-- The same for a function that works with references, and for a pair with one in it. Everything that it gets and answers has to be described first. -/
partial def madeOfActing? (type : Expr) (working : List Name) : MetaM (Option Expr) := do
  let parts ← match ← whnfCore type with
    | .forallE _ a b _ => if b.hasLooseBVars then return none else pure [a, b.appArg!]
    | t => match t.getAppFnArgs with
      | (``Prod, #[a, b]) => pure [a, b]
      | (``Held, #[a]) => pure [a]
      | _ => return none
  for t in parts do if (← madeOf? t working).isNone then return none
  synthInstance? (← mkAppM ``MadeOf #[type])

/-- Another name for a type is made of the same. This writes it down, so that something with this type in it finds it too. -/
partial def sameAs (type same : Expr) (working : List Name) : MetaM (Option Expr) := do
  let type ← instantiateMVars type
  if type.hasFVar || type.hasMVar || type.getUsedConstants.any working.contains then return ← madeOf? same working
  anyLib do
    let some lib ← lib? | return
    let some inst ← madeOf? same working | return
    let args := (← inferType lib).getAppArgs.push lib
    let value ← mkLambdaFVars args (mkApp2 (mkConst ``id [1]) (← mkAppM ``MadeOf #[type]) inst)
    addInstance (← define (.mkSimple s!"_same_{hash type}") (← inferType value) value) .global (eval_prio high)
  synthInstance? (← mkAppM ``MadeOf #[type])

/-- `inst` may say that nobody can know what's in an `Id α`, because some other function needed that for every α at once. For `Id Nat` we do know, and then this writes it down in front of the other one. Without that, it would
depend on what got compiled before. -/
partial def knownBetter (type inst : Expr) (working : List Name) : MetaM Expr := do
  let type ← instantiateMVars type
  unless inst.getAppFn.constName?.any fun | .str _ n => n.startsWith "_others_" | _ => false do return inst
  let same ← whnf type
  if same == type || type.hasFVar || type.hasMVar || type.getUsedConstants.any working.contains then return inst
  if (← lib?).isSome then return (← sameAs type same working).getD inst
  let some known ← madeOf? same working | return inst
  let goal ← mkAppM ``MadeOf #[type]
  addInstance (← define (.mkSimple s!"_same_{hash type}_plain") goal (mkApp2 (mkConst ``id [1]) goal known)) .global (eval_prio high)
  return (← synthInstance? goal).getD inst

partial def madeOfKnown? (type : Expr) (working : List Name) : MetaM (Option Expr) := do
  let goal ← mkAppM ``MadeOf #[type]
  let find : MetaM (Option Expr) := do
    let some i ← synthInstance? goal | return none
    return if (← lib?).isSome && (← leavesOut i) then none else some i
  if let some i ← find then return some (← knownBetter type i working)
  -- Another name for a type that's there already, like `def Offset := Int`.
  let same ← whnf type
  if same.isForall && !type.isForall && (← lib?).isSome then return ← sameAs type same working
  if let .forallE _ a b _ := same then
    unless (← lib?).isSome && !b.hasLooseBVars do return none
    for t in [a, b] do if (← madeOf? t working).isNone then return none
    return ← find
  let some c := same.getAppFn.constName? | return none
  unless type.getAppFn.isConstOf c do return (← madeOf? same working).map (mkApp2 (mkConst ``id [1]) goal)
  -- An array is described already, but maybe not what's in it.
  if c == ``Array then
    let α := (← whnf type).appArg!
    unless (← inferType α) == .sort 1 && (← madeOf? α working).isSome do return none
    return ← find
  -- What comes of an `IO` is described too, but maybe not the answer or the error in it. The world between those is nothing.
  if [``EST.Out, ``ST.Out].contains c then
    let args := (← whnf type).getAppArgs
    for i in [0:args.size] do if i + 2 != args.size then if (← madeOf? args[i]! working).isNone then return none
    if let some i ← find then return some i
    -- One of those can be another name for a type.
    let plain ← withoutNames type
    return ← if plain == type then pure none else madeOf? plain working
  if working.contains c || ownWay.contains c then return none
  let .inductInfo info ← getConstInfo c | return none
  if info.numIndices > 0 || info.isUnsafe then return none
  unless (← inferType type) == .sort 1 do return none
  -- What's in it first.
  for a in (← whnf type).getAppArgs do if ← isFamily a then unless ← inFamily a working do return none
  if let some i ← find then return some i
  -- What's in it can have another name too, and only without that Lean finds what's written down.
  let plain ← withoutNames type
  if plain != type then return ← madeOf? plain working
  if (← lib?).isSome then anyLib do describe info (← whnf type).getAppFn.constLevels! (c :: working)
  else describe info (← whnf type).getAppFn.constLevels! (c :: working)
  find

/-- Get ready for each type in here, like for `Nat` in `fun _ => Nat`. If it's another type for each `x`, then nobody knows which one it is when the program runs, and it's only something that somebody links to. -/
partial def inFamily (a : Expr) (working : List Name) : MetaM Bool := do
  unless (← inferType a).isForall do return (← madeOf? a working).isSome
  forallTelescope (← inferType a) fun xs _ => do
    let type := (mkAppN a xs).headBeta
    unless xs.any (type.containsFVar ·.fvarId!) do return (← madeOf? type working).isSome
    let goal ← mkForallFVars xs (← mkAppM ``MadeOf #[type])
    if (← synthInstance? goal).isSome then return true
    if goal.hasMVar || goal.hasFVar then return false
    let write : MetaM Unit := do
      let value ← withLocalDeclD `v type fun v => do mkLambdaFVars xs (mkApp2 (mkConst ``MadeOf.mk [0]) type (← mkLambdaFVars #[v] (← leftOut v)))
      let value ← if let some lib ← lib? then mkLambdaFVars ((← inferType lib).getAppArgs.push lib) value else pure value
      addInstance (← define (.mkSimple s!"_others_{hash goal}{if (← lib?).isSome then "_other" else ""}") (← inferType value) value) .global (if (← lib?).isSome then eval_prio high else eval_prio default)
    if (← lib?).isSome then anyLib write else write
    return true

/-- What to say about a part that nobody can describe. -/
partial def leftOut (x : Expr) : MetaM Expr := do
  if let some lib ← lib? then otherOf lib x else return mkConst ``Made.other

/-- The number that a value is, for a type that `roleOf` calls `inside` or `special`. -/
partial def numberIn (type x : Expr) : MetaM Expr := do
  let type ← whnf type
  let some c := type.getAppFn.constName? | throwError "not a number"
  if (sizeOfNumber.find? (·.1 == c)).isSome then return mkApp (mkConst (c ++ `toNat)) x
  if (alongTypes.find? (·.1 == c)).isSome then return mkApp (mkConst ``UInt64.toNat) (← plainOf x)
  if let some i ← onlyField? c then return ← numberIn (← inferType (.proj c i x)) (.proj c i x)
  discard <| madeOf? type
  mkAppM ``Choice.which #[x]

/-- What a field is, as a part of a cell. -/
partial def partFor (role : Role) (x : Expr) (working : List Name := []) (same : Expr → Option Expr := fun _ => none) : MetaM (Option Expr) := do
  let type ← inferType x
  match role with
  | .gone => return none
  | .inside size => return some (insidePart size (← numberIn type x))
  | .special kind => return some (specialPart kind (← numberIn type x))
  | .linked =>
    if let some m := same x then return some (linkedPart m)
    match ← madeOf? type working with
    | some i => return some (linkedPart (mkApp3 (mkConst ``MadeOf.made [0]) type i x))
    | none => return some (linkedPart (← leftOut x))

/-- What a value is made of, if this constructor made it from these fields. -/
partial def madeWith (working : List Name) (c : Name) (fields : Array Expr) (type : Expr) (same : Expr → Option Expr) : MetaM Expr := do
  let .ctorInfo ctor ← getConstInfo c | throwError "no constructor"
  if let some i ← onlyField? ctor.induct then
    if let some m := same fields[i]! then return m
    let α ← inferType fields[i]!
    let some i' ← madeOf? α working | return ← leftOut fields[i]!
    return mkApp3 (mkConst ``MadeOf.made [0]) α i' fields[i]!
  let roles ← rolesInCell c
  let fields := (← hiddenOf (mkAppN (mkConst c type.getAppFn.constLevels!) (type.getAppArgs[:ctor.numParams].toArray ++ fields))) ++ fields
  let parts ← (roles.zip fields).filterMapM fun (role, x) => partFor role x working same
  return cellOf ctor.cidx parts.toList

/-- Write down what a type is made of. -/
partial def describe (info : InductiveVal) (us : List Level) (working : List Name) : MetaM Unit := do
  let name := info.name
  -- If it says something about values that nobody can describe, it's only there where somebody knows more about those. Then it comes first.
  let lib? ← lib?
  let libFor (value : Expr) : MetaM (Array Expr) := do
    let some lib := lib? | return #[]
    unless value.containsFVar lib.fvarId! do return #[]
    return (← inferType lib).getAppArgs.push lib
  -- What nobody asked for isn't needed: an order says nothing about what it orders.
  let instanceFor (what : Name) (value : Expr) (params insts : Array Expr) : MetaM Name := do
    let lib ← libFor value
    let value ← mkLambdaFVars (lib ++ params ++ insts.filter fun i => value.containsFVar i.fvarId!) value
    let name ← define (name ++ if lib.isEmpty then what else what.appendAfter "_other") (← inferType value) value
    addInstance name .global (if lib.isEmpty then eval_prio default else eval_prio high)
    return name
  -- Something with such a value in it is fine, and so is a list of them, as long as nobody looks into one.
  if (← swapped? name).isSome then
    return ← forType info us fun params insts type => withLocalDeclD `x type fun x => do
      discard <| instanceFor `_made (mkApp2 (mkConst ``MadeOf.mk [0]) type (← mkLambdaFVars #[x] (← leftOut x))) params insts
  if ← isChoice name then
    return ← forType info us fun params insts type => withLocalDeclD `x type fun x => do
      let which ← mkLambdaFVars #[x] (mkApp (mkAppN (mkConst (name ++ `ctorIdx) us) params) x)
      let below ← mkAppM ``LT.lt #[mkApp which x |>.headBeta, mkNatLit 256]
      let small ← mkFreshExprMVar below
      for goal in ← small.mvarId!.cases x.fvarId! do goal.mvarId.assign (← mkDecideProof (← goal.mvarId.getType))
      -- From the number, you get the name back. So two names with the same number are the same.
      let nat := mkConst ``Nat
      let ctors := info.ctors.toArray.map fun c => mkAppN (mkConst c us) params
      let back ← withLocalDeclD `n nat fun n => do
        mkLambdaFVars #[n] <| ctors.zipIdx.pop.foldr (init := ctors.back!) fun (c, i) rest =>
          mkApp4 (mkConst ``cond [1]) type (mkApp2 (mkConst ``Nat.beq) n (mkNatLit i)) c rest
      let isBack ← do
        let motive ← mkLambdaFVars #[x] (mkApp3 (mkConst ``Eq [1]) type (mkApp back (mkApp which x)) x)
        mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName name) (.zero :: us)) (params ++ #[motive, x] ++ ctors.map fun c => mkApp2 (mkConst ``rfl [1]) type c))
      let same := mkAppN (mkConst ``same_back) #[type, which, back, isBack]
      discard <| instanceFor `_choice (mkAppN (mkConst ``Choice.mk) #[type, which, ← mkLambdaFVars #[x] (← instantiateMVars small), same]) params insts
  if let some i ← onlyField? name then
    return ← forType info us fun params insts type => withLocalDeclD `x type fun x => do
      let field ← mkProjection x (getStructureFields (← getEnv) name)[i]!
      let α ← inferType field
      -- For `Trans` it depends on the relations if that's a proof, and then nothing is left. In Lean's own programs, a word says that too.
      let made ← if ← isGoneType α then pure (cellOf 0 []) else match ← madeOf? α working with
        | some i => pure (mkApp3 (mkConst ``MadeOf.made [0]) α i field)
        | none => leftOut field
      discard <| instanceFor `_made (mkApp2 (mkConst ``MadeOf.mk [0]) type (← mkLambdaFVars #[x] made)) params insts
      if ← isGoneType α then return
      -- In a register it's the same as what's in it.
      withLocalDecl `bits .implicit (mkConst ``Nat) fun bits => do
      let types ← params.filterM fun p => return (← inferType p) == .sort 1
      withLocalDecls (types.map fun p => (`passed, .instImplicit, fun _ => return mkApp2 (mkConst ``Passed) p bits)) fun passed => do
        let some inner ← synthInstance? (mkApp2 (mkConst ``Passed) α bits) | return
        if (← synthInstance? (mkApp2 (mkConst ``Passed) type bits)).isSome then return
        let get ← mkLambdaFVars #[x] field
        let through := mkAppN (mkConst ``passedThrough) #[bits, α, type, inner, get, ← onceBy type get]
        discard <| instanceFor `_passed (← Core.betaReduce ((← unfoldDefinition? through).getD through)) (params.push bits) (insts ++ passed)
  -- A computed field can have a type with a name of its own, like the `Expr.Data` that an `Expr` has.
  for c in info.ctors do for f in ← hiddenIn c do
    let type := (← getConstInfo f).type.getForallBody
    unless type.hasLooseBVars do discard <| numberReady type (← whnf type)
  if info.ctors.length > 243 then throwError "'{name}' has too many constructors for me."
  forType info us fun params insts _ => do
    -- A tree can have an array of trees in it. Then what's made of the list inside that array isn't a chain of cells, but the row of things. The list could also be there by itself, so this is about both.
    let madeAndRow := mkApp2 (mkConst ``Prod [0, 0]) madeType (mkApp (mkConst ``List [0]) madeType)
    let asMade (type m : Expr) : Expr := if type.isAppOf ``Prod then mkApp3 (mkConst ``Prod.fst [0, 0]) madeType madeAndRow.appArg! m else m
    let rowIn (m : Expr) : Expr := mkApp3 (mkConst ``Prod.snd [0, 0]) madeType madeAndRow.appArg! m
    let answer (all : Array Expr) (type : Expr) : MetaM Expr := return if type.isAppOf ``List && all.any fun t => t.isAppOf ``Array && t.appArg! == type.appArg! then madeAndRow else madeType
    let all ← byCases info us params answer fun c fields same' types type => do
      if c == ``Array.mk then if let some m := same' fields[0]! then return mkApp (mkConst ``Made.array) (rowIn m)
      let known ← fields.mapM fun x => return (x, ← answer types (← inferType x))
      let same (x : Expr) := (same' x).map fun m => asMade (((known.find? (·.1 == x)).map (·.2)).getD madeType) m
      let made ← madeWith working c fields type same
      unless (← answer types type).isAppOf ``Prod do return made
      let row ← if c == ``List.nil then pure (mkApp (mkConst ``List.nil [0]) madeType) else do
        let some more := same' fields[1]! | throwError "no list"
        let some first := same fields[0]! | throwError "nothing in the list"
        pure (mkApp3 (mkConst ``List.cons [0]) madeType first (rowIn more))
      return mkApp4 (mkConst ``Prod.mk [0, 0]) madeType madeAndRow.appArg! made row
    let mut names := #[]
    let mut libs := #[]
    for ((type, made), j) in all.zipIdx do
      let made ← lambdaTelescope made fun xs b => do mkLambdaFVars xs (asMade (← answer (all.map (·.1)) type) b)
      libs := libs.push (← libFor made)
      let value := mkApp2 (mkConst ``MadeOf.mk [0]) type made
      -- For an array there's a proof about this below, and that names all of them.
      let (params, insts) := if all.size == 1 then (params, insts) else (params ++ insts, #[])
      names := names.push (← instanceFor (if j == 0 then `_made else .mkSimple s!"_made_{j}") value params insts)
    for ((type, _), name, lib) in all.zip (names.zip libs) do if type.isAppOf ``Array then
      let some (_, list) := all.find? fun (t, _) => t.isAppOf ``List && t.appArg! == type.appArg! | throwError "no list"
      let α := type.appArg!
      let some inst ← synthInstance? (← mkAppM ``MadeOf #[α]) | throwError "I can't describe what's in this array:{indentExpr type}"
      let made (x : Expr) := mkApp3 (mkConst ``MadeOf.made [0]) α inst x
      let listType := mkApp (mkConst ``List [0]) α
      let made' ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (made x)
      let row (l : Expr) := rowIn (list.beta #[l])
      let map (l : Expr) := mkApp4 (mkConst ``List.map [0, 0]) α madeType made' l
      let madeList := madeAndRow.appArg!
      let motive ← withLocalDeclD `l listType fun l => do mkLambdaFVars #[l] (mkApp3 (mkConst ``Eq [1]) madeList (row l) (map l))
      let next ← withLocalDeclD `a α fun a => withLocalDeclD `l listType fun l => withLocalDeclD `h (motive.beta #[l]) fun h => do
        mkLambdaFVars #[a, l, h] (← mkCongrArg (mkApp2 (mkConst ``List.cons [0]) madeType (made a)) h)
      let proof ← withLocalDeclD `xs type fun xs => do
        let l := mkApp2 (mkConst ``Array.toList [0]) α xs
        let same := mkApp5 (mkConst ``List.rec [0, 0]) α motive (mkApp2 (mkConst ``rfl [1]) madeList (mkApp (mkConst ``List.nil [0]) madeType)) next l
        let says := mkApp3 (mkConst ``Eq [1]) madeType (mkApp3 (mkConst ``MadeOf.made [0]) type (mkAppN (mkConst name) (lib ++ params ++ insts)) xs) (mkApp (mkConst ``Made.array) (map l))
        mkLambdaFVars (lib ++ params ++ insts ++ #[xs]) (mkApp2 (mkConst ``id [0]) says (← mkCongrArg (mkConst ``Made.array) same))
      addDecl <| .thmDecl { name := name ++ sameItems, levelParams := [], type := ← inferType proof, value := proof }

end

/-- Is this `x.hash`, for a computed field? Then this is `x`. In a type that's only a choice between names there's no cell to keep it in, so there it's a function like any other. -/
def asksHidden? (e : Expr) : MetaM (Option Expr) := do
  let .const f _ := e.getAppFn | return none
  unless Elab.ComputedFields.computedFieldAttr.hasTag (← getEnv) f && e.isApp do return none
  let x := e.appArg!
  let some c := (← whnf (← inferType x)).getAppFn.constName? | return none
  let .inductInfo info ← getConstInfo c | return none
  unless e.getAppNumArgs == info.numParams + info.numIndices + 1 do return none
  let all ← info.ctors.anyM fun ctor => return (← hiddenIn ctor).contains f
  return if all then some x else none

/-- What `x.hash` is, for a constructor `x`: the line of its definition for that one. A constructor without fields has no cell, so there it gets worked out each time. For any other one that happens when it's made. -/
def workedOut (e : Expr) : MetaM Expr := do
  let some e' ← unfoldDefinition? e | throwError "I can't look into this function:{indentExpr e}"
  whnfCore e'

/-- Get ready for all the types in here that are only a choice between names, or only one thing: those can go in a register. -/
partial def getReady (type : Expr) : MetaM Unit := do
  let name := type
  let type ← whnf name
  let some c := type.getAppFn.constName? | return
  if ← numberReady name type then return
  for a in type.getAppArgs do if (← inferType a) == .sort 1 then getReady a
  unless (← isChoice c) || (← onlyField? c).isSome do return
  if (← synthInstance? (← mkAppM ``MadeOf #[type])).isNone then discard <| madeOf? type
  -- If a name in it hides from Lean what it is, as in the iterators that `map` makes, this type gets a line of its own.
  let plain ← withoutNames type
  if plain == type then return
  withLocalDecl `bits .implicit (mkConst ``Nat) fun bits => do
    let goal := mkApp2 (mkConst ``Passed) type bits
    if (← synthInstance? goal).isSome then return
    let some i ← synthInstance? (mkApp2 (mkConst ``Passed) plain bits) | return
    let mut names := collectFVars {} type
    for i in [0:100] do
      let some x := names.fvarIds[i]? | break
      names := collectFVars names (← instantiateMVars (← x.getType))
    let xs := ((← sortFVarIds names.fvarIds).map .fvar).push bits
    let goal ← instantiateMVars (← mkForallFVars xs goal)
    if goal.hasFVar || goal.hasMVar then return
    addInstance (← define (.mkSimple s!"_passed_{hash goal}") goal (← mkLambdaFVars xs i)) .global (eval_prio default)

/-- How deep a value is, if the parts of it that are built the same way are this deep. -/
def deepWith (parts : Array Expr) : MetaM Expr := do
  if parts.isEmpty then return mkNatLit 0
  let max := (← mkAppM ``Max.max #[mkNatLit 0, mkNatLit 0]).appFn!.appFn!
  return mkNatAdd (parts.pop.foldr (init := parts.back!) (mkApp2 max)) (mkNatLit 1)

/-- How deep the values of a type are. If there's no `Deep` for it yet, this makes one. -/
def deepOf? (type : Expr) : MetaM (Option Expr) := do
  unless ← isDefEq (← inferType type) (.sort 1) do return none
  let goal ← mkAppM ``Deep #[type]
  -- A type can have a name that hides from Lean what it is, like the `DHashMap` inside a `HashMap`.
  let find : MetaM (Option Expr) := do if let some i ← synthInstance? goal then return some i else synthInstance? (← mkAppM ``Deep #[← whnf type])
  if let some i ← find then return some i
  let some c := (← whnf type).getAppFn.constName? | return none
  let .inductInfo info ← getConstInfo c | return none
  if info.numIndices > 0 || info.isUnsafe then return none
  let nat := mkConst ``Nat
  let us := (← whnf type).getAppFn.constLevels!
  let t := info.type.instantiateLevelParams info.levelParams us
  forallBoundedTelescope t (some info.numParams) fun params _ => do
    for ((type, deep), j) in (← byCases info us params (fun _ _ => return nat) fun _ fields same _ _ => deepWith (fields.filterMap same)).zipIdx do
      let value ← mkLambdaFVars params (mkApp2 (mkConst ``Deep.mk) type deep)
      addInstance (← define (c ++ if j == 0 then `_deep else .mkSimple s!"_deep_{j}") (← inferType value) value) .global (eval_prio default)
  find

/-- How deep a value is that one constructor makes, from how deep these fields of it are. `d` is the `Deep` of its type. Types can have each other in them, like a tree with a list of trees in it, and then the parts of the other
types count too. -/
def deepNow (d : Expr) (fields : Array Expr) : MetaM Expr := do
  let some (.str c _) := d.getAppFn.constName? | throwError "I don't know how deep this is:{indentExpr d}"
  let parts ← fields.filterMapM fun x => do
    let type ← inferType x
    unless ← isDefEq (← inferType type) (.sort 1) do return none
    -- In a loop that's written for any monad, the rest of a list can have the type `Id (List α)`.
    let some i ← do if let some i ← synthInstance? (← mkAppM ``Deep #[type]) then pure (some i) else synthInstance? (← mkAppM ``Deep #[← whnf type]) | return none
    let some (.str c' _) := i.getAppFn.constName? | return none
    return if c == c' then some (mkApp3 (mkConst ``Deep.deep) type i x) else none
  deepWith parts

end LeanLean.Compile.Command
