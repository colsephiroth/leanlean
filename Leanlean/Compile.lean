import Leanlean.Arm.Code
import Leanlean.X86.Code
import Lean

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions with one argument, that
only add, load and store bytes in memory they own, load bytes from memory they were lent, and never have to choose between two ways to go on.

There are three parts: a small language for the middle (`Middle.lean`), a way from there to bytes for each kind of computer, with a proof
(`X86/Code.lean` and `Arm/Code.lean`), and the command here, which reads a Lean function. Only the proofs matter for trust. If the command
reads a function wrongly, the theorem doesn't check, and there's no code.

It doesn't know what a `Buf` is. It opens up `Buf.get` and `Buf.set` like any other function, down to the steps with a permission in
`Permission.lean`. So a piece that you build yourself out of permissions works the same way.
-/

namespace Leanlean.Compile

/-! ## The command

It goes through the function the way a machine would: arguments first, then what's done with them. Every permission it meets
gets a line in the account, and every step with a permission is one rule of `Account`. A byte is loaded at the moment when the function
looks at it, so a later store can't change it. Nothing here has to be trusted. -/

open Lean Meta Elab Command

/-- A kind of computer that the compiler can make code for. -/
structure Backend where
  /-- What to call it in a message. -/
  name   : String
  /-- What comes between the function's name and `code`. -/
  names  : Name := .anonymous
  target : Name
  limits : Limits
  /-- From the middle to bytes, and the name of that. -/
  bytes  : Program → List Byte
  /-- The proof that it's right. -/
  right  : Name

def x86 : Backend where
  name := "x86-64"
  target := ``X86.linux
  limits := X86.limits
  bytes := X86.bytes
  right := ``X86.right

def arm : Backend where
  name := "Arm"
  names := `arm
  target := ``Arm.bare
  limits := Arm.limits
  bytes := Arm.bytes
  right := ``Arm.right

/-- A permission that the reader has met. -/
structure Token where
  /-- What the reader writes for it until it's done. -/
  hole : Lean.Expr
  /-- What it is. -/
  term : Lean.Expr
  piece : Lean.Expr
  live : Bool := true
  deriving Inhabited

/-- A byte that was loaded, or one that gets stored. -/
structure Moved where
  /-- What the reader writes for a loaded byte until it's done. -/
  hole? : Option Lean.Expr
  place : Lean.Expr
  byte  : Lean.Expr
  deriving Inhabited

structure Reading where
  backend : Backend
  start   : Lean.Expr
  lent    : Lean.Expr
  tokens  : Array Token := #[]
  /-- The permission that's only lent to the function, if there is one: what the reader writes for it. It's not a line in the account. -/
  loan?   : Option Lean.Expr := none
  /-- What happened to memory so far. -/
  moved   : Array Moved := #[]
  /-- Everything that the reader has written something else for, oldest first. -/
  holes   : Array (Lean.Expr × Lean.Expr) := #[]
  /-- The proof that the account is as it is: its type is `Account start lent moved tokens`. -/
  account : Lean.Expr
  /-- The function's argument, and the same with placeholders in it. -/
  arg     : Lean.Expr
  opened  : Lean.Expr := arg

abbrev ReadM := StateRefT Reading MetaM

/-- Put back what the placeholders stand for. -/
def known (e : Lean.Expr) : ReadM Lean.Expr := do
  let s ← get
  let e := e.replace fun x => if x == s.opened then some s.arg else none
  return s.holes.foldr (fun (hole, term) e => e.replace fun x => if x == hole then some term else none) e

def oops {α : Type} (e : Lean.Expr) (why : MessageData) : ReadM α := do
  throwError "I can't turn this into {(← get).backend.name} code yet:{indentExpr (← known (← instantiateMVars e))}\n{why}"

def pieceType : Lean.Expr := mkApp (mkConst ``Erased [1]) (mkConst ``Piece)
def lineType : Lean.Expr := mkApp (mkConst ``Option [0]) pieceType
def someLine (piece : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``some [0]) pieceType piece

/-- `held[i]? = some (some piece)`: both sides are the same once they're worked out. -/
def isThere (piece : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``Option [0]) lineType) (mkApp2 (mkConst ``some [0]) lineType (someLine piece))

/-- One step of the account: `rule`, with the arguments that come after the account so far. -/
def step (rule : Name) (args : Array Lean.Expr) : ReadM Unit := do
  let s ← get
  let ws ← mkListLit (mkConst ``Act) (s.moved.map fun m =>
    mkApp2 (mkConst (if m.hole?.isSome then ``Act.got else ``Act.put)) m.place m.byte).toList
  let held ← mkListLit lineType (← s.tokens.mapM fun t => pure <|
    if t.live then someLine t.piece else mkApp (mkConst ``none [0]) pieceType).toList
  set { s with account := mkAppN (mkConst rule) (#[s.start, s.lent, ws, held, s.account] ++ args) }

def addToken (term piece : Lean.Expr) : ReadM Lean.Expr := do
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Permission) piece)
  modify fun s => { s with tokens := s.tokens.push { hole, term, piece }, holes := s.holes.push (hole, term) }
  return hole

/-- Which line of the account a permission is on. It has to be there still. -/
def line (own : Lean.Expr) : ReadM Nat := do
  if (← get).loan? == some own then
    throwError "This is only lent to the function:{indentExpr (whole (← known own))}\n\
      It may look at it, but not change it or keep it."
  let some i := (← get).tokens.findIdx? (·.hole == own) | oops own "I can't tell where this permission comes from."
  let t := (← get).tokens[i]!
  unless t.live do
    throwError "This was already used up, permission and all:{indentExpr (whole (← known t.term))}\n\
      There's only one, because a permission may not be copied."
  return i
where whole : Lean.Expr → Lean.Expr
  | .proj _ _ e => whole e
  | e => e

def crossOff (i : Nat) : ReadM Unit := modify fun s => { s with tokens := s.tokens.modify i ({ · with live := false }) }

/-- Load a byte. `term` is how Lean says it. -/
def load (own p x piece part term : Lean.Expr) : ReadM Lean.Expr := do
  let s ← get
  if s.loan? == some own then
    step ``Account.lookLent #[piece, ← mkAppM ``Erased.out_mk #[s.lent], p, x, part]
  else
    let i ← line own
    step ``Account.look #[toExpr i, piece, isThere piece, p, x, part]
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkConst ``UInt8)
  let byte := mkApp (mkConst ``UInt8.toBitVec) (← mkAppM ``Erased.out #[x])
  modify fun s => { s with
    moved := s.moved.push { hole? := hole, place := mkApp2 (mkConst ``Ptr.addr) (mkConst ``UInt8) p, byte }
    holes := s.holes.push (hole, term) }
  return hole

/-- Is this a number that a machine works out, with something in it that the reader has met? Then there may be a byte to load. -/
def mayLoad (e : Lean.Expr) : MetaM Bool := do
  unless e.hasExprMVar do return false
  let type ← whnfR (← inferType e)
  return type.isConstOf ``UInt8 || type.isConstOf ``UInt64 || type.isAppOf ``BitVec

/-- Is there a permission somewhere in a value of this type? -/
def carries (e : Lean.Expr) : ReadM Bool := do
  if ← Once.isGone e then return false
  return !(← Once.atoms .copy (← known (← inferType e))).isEmpty

/-- Work `e` out as far as it has to do with permissions and with loading. What comes back has the reader's placeholders for them, and no
steps left to do. -/
partial def goThrough (e : Lean.Expr) : ReadM Lean.Expr := do
  let e := (← instantiateMVars e).consumeMData
  if e.isMVar || !((← carries e) || (← mayLoad e)) then return e
  match e with
  | .letE _ _ v b _ => goThrough (b.instantiate1 (← goThrough v))
  | .proj _ i s => part e (← goThrough s) i
  | .app .. | .const .. =>
    let args := e.getAppArgs
    match e.getAppFn.consumeMData with
    | .lam _ _ b _ => goThrough (mkAppN (b.instantiate1 (← goThrough args[0]!)) args[1:])
    | .letE n t v b d => goThrough (.letE n t v (mkAppN b args) d)
    | .const f _ =>
      match f, args with
      | ``Permission.cut, #[c, own, a, h] =>
        let own ← goThrough own
        let i ← line own
        step ``Account.cut #[toExpr i, c, isThere c, a, h]
        crossOff i
        let both := mkAppN e.getAppFn #[c, own, a, h]
        let rest ← mkAppM ``Erased.mk #[← mkAppM ``Piece.without #[← mkAppM ``Erased.out #[c], ← mkAppM ``Erased.out #[a]]]
        mkAppM ``Prod.mk #[← addToken (.proj ``Prod 0 both) a, ← addToken (.proj ``Prod 1 both) rest]
      | ``Permission.join, #[a, b, own, own', h] =>
        let own ← goThrough own
        let own' ← goThrough own'
        let i ← line own
        crossOff i
        let j ← line own'
        modify fun s => { s with tokens := s.tokens.modify i ({ · with live := true }) }
        let ne ← mkDecideProof (← mkAppM ``Ne #[toExpr i, toExpr j])
        step ``Account.join #[toExpr i, toExpr j, ne, a, b, isThere a, isThere b]
        crossOff i; crossOff j
        addToken (mkAppN e.getAppFn #[a, b, own, own', h])
          (← mkAppM ``Erased.mk #[← mkAppM ``Piece.join #[← mkAppM ``Erased.out #[a], ← mkAppM ``Erased.out #[b]]])
      | ``Permission.as, #[c, own, d, h] =>
        let own ← goThrough own
        let i ← line own
        step ``Account.as #[toExpr i, c, isThere c, d, h]
        crossOff i
        addToken (mkAppN e.getAppFn #[c, own, d, h]) d
      | ``Ptr.readIn, #[α, inst, p, x, c, own, h] =>
        unless ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) do
          oops e "So far I can only load single bytes."
        let own ← goThrough own
        load own p x c h (mkAppN e.getAppFn #[α, inst, p, x, c, own, h])
      -- Arithmetic: only the parts can have something to load in them.
      | ``HAdd.hAdd, _ | ``UInt64.toBitVec, _ | ``UInt8.toBitVec, _ | ``UInt8.toUInt64, _ | ``BitVec.setWidth, _ =>
        return mkAppN e.getAppFn (← args.mapM goThrough)
      | ``OfNat.ofNat, _ | ``BitVec.ofNat, _ | ``UInt64.ofNat, _ => return e
      | ``Ptr.write, #[α, inst, p, x, own, y] =>
        unless ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) do
          oops e "So far I can only store single bytes."
        let own ← goThrough own
        let y ← goThrough y
        let i ← line own
        let holds (v : Lean.Expr) := do mkAppM ``Erased.mk #[mkAppN (mkConst ``Ptr.holds) #[α, inst, p, ← mkAppM ``Erased.out #[v]]]
        step ``Account.write #[toExpr i, p, ← mkAppM ``Erased.out #[x], isThere (← holds x), y]
        crossOff i
        let m : Moved := { hole? := none, place := mkApp2 (mkConst ``Ptr.addr) α p, byte := mkApp (mkConst ``UInt8.toBitVec) y }
        modify fun s => { s with moved := s.moved.push m }
        addToken (mkAppN e.getAppFn #[α, inst, p, x, own, y]) (← holds (← mkAppM ``Erased.mk #[y]))
      | _, _ =>
        if privateToUserName f == `Leanlean.Permission.mk then oops e "This makes up a permission out of nothing."
        if let some (.ctorInfo _) := (← getEnv).find? f then return mkAppN e.getAppFn (← args.mapM goThrough)
        if let some info ← getProjectionFnInfo? f then
          if !info.fromClass && args.size > info.numParams then
            let field ← part (mkAppN e.getAppFn args[:info.numParams + 1]) (← goThrough args[info.numParams]!) info.i
            let rest := args[info.numParams + 1:]
            return ← if rest.size = 0 then pure field else goThrough (mkAppN field rest)
        if let some e ← unfoldProjInst? e then return ← goThrough e
        if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
          let e' := { m with discrs := ← m.discrs.mapM goThrough }.toExpr
          -- One of the branches, if it's clear which.
          let e'' ← if (← getMatcherInfo? f).isSome then
              match ← reduceMatcher? e' with | .reduced e'' => pure e'' | _ => pure e'
            else pure ((← reduceRecMatcher? e').getD e')
          if e'' == e' then oops e "So far I can't choose between two ways to go on."
          return ← goThrough e''
        if f == ``ite || f == ``dite || f == ``cond then oops e "So far I can't choose between two ways to go on."
        -- Any other function: first its arguments, then what it does with them.
        let e' := mkAppN e.getAppFn (← args.mapM goThrough)
        let some e'' ← unfoldDefinition? e' | oops e "I can't look into this function."
        goThrough e''
    | _ => oops e "I can't tell which function this is."
  | _ => oops e "I don't know what this does with its permissions."
where
  /-- `field`, which is field `i` of something that has been worked out. A plain number like an address can stay as it is. -/
  part (field s : Lean.Expr) (i : Nat) : ReadM Lean.Expr := do
    let s ← whnfCore s
    unless (← carries field) || (← isConstructorApp s) do return field
    let some e ← projectCore? s i | oops s "I can't tell what's in here."
    goThrough e

/-- The argument, taken apart as far as there are permissions in it. If it's the function's own, the first line of the account is for the
one that's in there. -/
partial def openUp (x : Lean.Expr) (lent : Bool) : ReadM Lean.Expr := do
  unless ← carries x do return x
  let type ← whnf (← inferType x)
  if type.isAppOf ``Permission then
    let s ← get
    unless s.holes.isEmpty do oops x "So far an argument can only have one permission in it."
    unless ← isDefEq type.appArg! (← mkAppM ``Erased.mk #[if lent then s.lent else s.start]) do
      oops x "This permission isn't for the memory that comes with the argument."
    let hole ← mkFreshExprSyntheticOpaqueMVar type
    modify fun s => { s with holes := #[(hole, x)] }
    if lent then modify ({ · with loan? := some hole })
    else modify fun s => { s with tokens := s.tokens.modify 0 ({ · with hole, term := x }) }
    return hole
  let .const c us := type.getAppFn | oops x "I can't look into a value of this type yet."
  let some info := getStructureInfo? (← getEnv) c | oops x "I can't look into a value of this type yet."
  let fields ← (Array.range info.fieldNames.size).mapM fun i => openUp (.proj c i x) lent
  let ctor := getStructureCtor (← getEnv) c
  return mkAppN (mkConst ctor.name us) (type.getAppArgs ++ fields)

/-- The permissions that are still in something that has been worked out. -/
partial def permissions (e : Lean.Expr) : ReadM (Array Nat) := do
  unless ← carries e do return #[]
  if e.isMVar then return #[← line e]
  let e ← whnfCore e
  unless ← isConstructorApp e do oops e "I can't tell what's in here."
  e.getAppArgs.flatMapM permissions

/-- A plain number, if that's what it is. -/
def literal? (n : Lean.Expr) : MetaM (Option Nat) := do
  if n.hasFVar || n.hasMVar then return none
  let .lit (.natVal n) ← whnf n | return none
  return some n

/-- Is this the argument's number `x`? -/
def sameNumber (x e : Lean.Expr) : MetaM Bool := do
  if x == e then return true
  match x.getAppFnArgs, e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, m]), (``BitVec.ofNat, #[_, n]) => return (← whnf m) == (← whnf n)
  | _, _ => return false

/-- One of the loaded bytes, if that's what these 8 bits are. -/
def gotByte (e : Lean.Expr) : ReadM (Option Num) := do
  let (``UInt8.toBitVec, #[b]) := e.consumeMData.getAppFnArgs | return none
  let b ← whnfCore b.consumeMData
  return ((← get).moved.filterMap (·.hole?)).findIdx? (· == b) |>.map .got

/-- Read how a 64-bit number is worked out. `args` are the numbers of the argument. -/
partial def number (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Num := do
  let e ← whnfCore (← instantiateMVars e).consumeMData
  if let some i ← args.findIdxM? (sameNumber · e) then return .arg i
  let other := "So far I only know the function's own argument, numbers, bytes that it loads, and +."
  -- A field of something: look inside, if there's anything to see.
  let inside? ← match e with
    | .proj _ i s => pure (some (i, s))
    | _ => match e.getAppFn.constName? with
      | some ``UInt64.toBitVec | some ``UInt8.toBitVec => pure none   -- those come below
      | some f => pure <| (← Once.fieldOf? f).bind fun (_, params, i) => if e.getAppNumArgs = params + 1 then some (i, e.appArg!) else none
      | none => pure none
  if let some (i, s) := inside? then
    if let some e ← projectCore? (← whnf s) i then return ← number args e
    -- There's nothing to see, so it's a field of the argument itself, like `b.ptr.addr`. That could be one of its numbers, like `b.address`.
    if let some i ← args.findIdxM? fun x => return !x.isAppOf ``BitVec.ofNat && (← isDefEq (← whnf x) (← whnf e)) then return .arg i
  let small (n : Lean.Expr) : ReadM (Option Num) := do
    let some n ← literal? n | return none
    let most := (← get).backend.limits.number
    unless n < most do oops e m!"So far I only know numbers below {most}."
    return some (.lit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``BitVec.add, #[_, a, b]) => return .add (← number args a) (← number args b)
  | (``BitVec.ofNat, #[_, n]) => if let some n ← small n then return n
  | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
  -- A loaded byte, as a 64-bit number.
  | (``BitVec.setWidth, #[_, _, b]) => if let some n ← gotByte b then return n
  | (``UInt64.toBitVec, #[u]) =>
    -- The same again, one layer in.
    let u ← whnfCore u.consumeMData
    let bits (u : Lean.Expr) := mkApp (mkConst ``UInt64.toBitVec) u
    match u.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``UInt64.add, #[a, b]) => return .add (← number args (bits a)) (← number args (bits b))
    | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
    | (``UInt64.ofBitVec, #[b]) => return ← number args b
    | (``UInt8.toUInt64, #[b]) => if let some n ← gotByte (mkApp (mkConst ``UInt8.toBitVec) b) then return n
    | _ => pure ()
    if let .const f _ := u.getAppFn then
      unless ← isProjectionFn f do
        if let some u ← unfoldDefinition? u then return ← number args (bits u)
    oops u other
  | _ => pure ()
  if let some e ← unfoldDefinition? e then return ← number args e
  oops e other

/-- Read a place in memory: `base + number` fits in one instruction. -/
def place (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Place := do
  match ← number args e with
  | .add base (.lit i) => return if i < (← get).backend.limits.offset then { base, offset := some i } else { base := .add base (.lit i), offset := none }
  | base => return { base, offset := none }

/-- Read how a byte that gets stored is worked out. -/
partial def lowByte (e : Lean.Expr) : ReadM Num := do
  if let some n ← gotByte e then return n
  if let some n ← literal? (mkApp2 (mkConst ``BitVec.toNat) (toExpr 8) e) then return .lit n
  if let (``UInt8.toBitVec, #[y]) := e.getAppFnArgs then
    if let (``HAdd.hAdd, #[_, _, _, _, a, b]) := (← whnfCore y.consumeMData).getAppFnArgs then
      let bits (u : Lean.Expr) := mkApp (mkConst ``UInt8.toBitVec) u
      return .add (← lowByte (bits a)) (← lowByte (bits b))
  oops e "So far I can only store a byte that's known beforehand, one that was loaded, or a sum of those."

/-- The numbers that a value is made of. -/
partial def numbers (v : Lean.Expr) : ReadM (Array Lean.Expr) := do
  let some inst ← synthInstance? (← mkAppM ``Passed #[← inferType v])
    | throwError "I don't know yet how a function gets or gives back something of type{indentExpr (← inferType v)}"
  let rec go (e : Lean.Expr) (out : Array Lean.Expr) : ReadM (Array Lean.Expr) := do
    match (← whnf e).getAppFnArgs with
    | (``List.nil, _) => return out
    | (``List.cons, #[_, x, xs]) => go xs <| out.push <| x.replace fun
      | mkApp2 (.const ``Lent.value _) _ (mkApp2 (.const ``Lent.mk _) _ b) => some b
      | _ => none
    | _ => oops e "I can't tell which numbers these are."
  go (mkApp3 (mkConst ``Passed.words) (← inferType v) inst v) #[]

/-- The type of argument `i`, with Lean's mark for a loan still on it. -/
def argument : Lean.Expr → Nat → Lean.Expr
  | .forallE _ d _ _, 0 => d
  | .forallE _ _ b _, i + 1 => argument b i
  | e, _ => e

/-- What `compile_def` does. -/
def compile (backend : Backend) (f : Ident) : TermElabM Unit := do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  forallTelescope info.type fun xs _ => do
    -- One argument, and maybe proofs about it. Those are gone when the program runs.
    let #[x] ← xs.filterM fun x => return !(← isProp (← inferType x))
      | throwError "So far I can only compile functions with one argument, and '{name}' has type{indentExpr info.type}"
    let y := mkAppN (mkConst name) xs
    -- What came in: the argument, or a loan of it if it's marked `@&`.
    let lent := isMarkedBorrowed (argument info.type (xs.idxOf x))
    let came ← if lent then mkAppM ``Lent.mk #[x] else pure x
    let start ← mkAppM ``Passed.memory #[came]
    let onLoan ← mkAppM ``Passed.lent #[came]
    let first : Token := { hole := x, term := x, piece := ← mkAppM ``Erased.mk #[start] }
    let ((p, i, count), s) ← (do
        let args ← numbers came
        let opened ← openUp x lent
        modify ({ · with opened })
        let answer ← goThrough (mkAppN (mkConst name) (xs.map fun z => if z == x then opened else z))
        let kept ← permissions answer
        let s ← get
        if s.tokens.zipIdx.any fun (t, i) => t.live && t.hole.isMVar && !kept.contains i then
          throwError "'{name}' forgets memory that it owns, and so far I can't give memory back.\n\
            If it only looks at that, mark the argument with @&. Then it's only lent."
        unless kept.size ≤ 1 do throwError "'{name}' gives back more than one piece of memory, and so far I can only give back one."
        -- The loaded bytes stay as placeholders here, so that `number` can see which one is which.
        let free (e : Lean.Expr) : ReadM Lean.Expr := do
          let loads := (← get).moved.filterMap (·.hole?)
          let holes := (← get).holes
          modify fun s => { s with holes := holes.filter fun h => !loads.contains h.1 }
          let e ← known e
          modify fun s => { s with holes }
          return e
        let steps : Array Step ← s.moved.mapM fun m => do
          let at_ ← place args (← free m.place)
          if m.hole?.isSome then return .load at_ else return .store at_ (← lowByte (← free m.byte))
        let answers ← (← numbers (← free answer)).mapM (number args)
        unless 0 < answers.size && answers.size ≤ args.size && (answers.zipIdx.all fun (n, i) => i == 0 || n == .arg i) do
          throwError "So far I can only give back something as big as the argument or smaller, and only its first number may be new."
        return ({ steps := steps.toList, answer := answers[0]!, more := answers.size - 1 }, kept[0]?.getD 0, args.size) : ReadM (Program × Nat × Nat)).run
      { backend, start, lent := onLoan, account := mkApp2 (mkConst ``Account.begin) start onLoan, tokens := #[first], arg := x }
    unless p.ok backend.limits count do throwError "'{name}' has too much to remember on the way: there are only 7 registers for that, and each byte it loads takes one."
    let code := name ++ backend.names ++ `code
    if (← getEnv).contains code then throwError "'{name}' is compiled already."
    let compiled := name ++ backend.names ++ `compiled
    let env ← getEnv
    try
      addAndCompile <| .defnDecl
        { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := toExpr (backend.bytes p)
          hints := .abbrev, safety := .safe }
      let piece := s.tokens[i]!.piece
      let memory ← mkEqSymm (← mkAppM ``Erased.out_mk #[← mkAppM ``Passed.memory #[y]])
      let words := mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Word)) (← mkAppM ``Passed.words #[y])
      let ok := mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)
      let instOf (v : Lean.Expr) := do synthInstance (← mkAppM ``Passed #[← inferType v])
      let held ← mkListLit lineType (s.tokens.map fun t =>
        if t.live then someLine t.piece else mkApp (mkConst ``none [0]) pieceType).toList
      let gs ← mkListLit (mkConst ``Byte) (s.moved.filterMap fun m => m.hole?.map fun _ => m.byte).toList
      let over := mkApp2 (mkConst ``rfl [1]) (mkConst ``Piece) (mkConst ``Piece.empty)
      for (hole, term) in s.holes do hole.mvarId!.assign term
      let proof ← instantiateMVars <| mkAppN (mkConst backend.right) #[toExpr p, ← inferType came, ← inferType y, ← instOf came, ← instOf y,
        came, y, gs, ok, words, held, s.account, toExpr i, piece, isThere piece, memory, over]
      let claim ← mkAppM ``Returns #[mkConst backend.target, mkConst code, came, y]
      -- Lean likes to check proofs in the background. Here we wait for it, because without the proof there should be no code either.
      withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
        { name := compiled, levelParams := [], type := ← mkForallFVars xs claim, value := ← mkLambdaFVars xs proof }
    catch e =>
      setEnv env
      throwError "The proof for '{name}' doesn't check, so there's no code for it. That's a mistake in the compiler.\n{e.toMessageData}"
    addDocStringCore code s!"The {backend.name} machine code of `{name}`."
    addDocStringCore compiled s!"The {backend.name} machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."

/-- `compile_def f` turns the Lean function `f` into machine code for a 64-bit PC or server with Linux. It makes two things:

- `f.code`: the bytes.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, changes no memory apart from what came with
  `x`, and is Safe. If the argument is marked `@&`, it's only lent, so then it changes no memory at all.

`compile_def f for arm` does the same for a 64-bit Arm, and calls them `f.arm.code` and `f.arm.compiled`. -/
elab "compile_def " f:ident : command => liftTermElabM <| compile x86 f

@[inherit_doc commandCompile_def_]
elab "compile_def " f:ident " for " &"arm" : command => liftTermElabM <| compile arm f

end Leanlean.Compile
