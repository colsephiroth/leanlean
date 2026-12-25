import Leanlean.Arm.Code
import Leanlean.X86.Code
import Leanlean.X86.C
import Lean

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions with one argument, that
only add, load and store bytes in memory they own, load bytes from memory they were lent, call other functions, and never have to choose between two
ways to go on.

There are three parts: a small language for the middle (`Middle.lean`), a way from there to bytes for each kind of computer, with a proof
(`X86/Code.lean` and `Arm/Code.lean`), and the command here, which reads a Lean function. Only the proofs matter for trust. If the command
reads a function wrongly, the theorem doesn't check, and there's no code.

It doesn't know what a `Buf` is. It opens up `Buf.get` and `Buf.set` like any other function, down to the steps with a permission in
`Permission.lean`. So a piece that you build yourself out of permissions works the same way.

It opens up any other function too, and puts what that does right where it's used. It makes a call instead if the function is marked with Lean's own
`@[noinline]`, or if it's C. Then all that it uses is the promise that comes with the other function's code.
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
  limits : Limits
  /-- From the middle to bytes, and the name of that. -/
  bytes  : Program → List Byte
  /-- How much of the stack that needs. -/
  stack  : Program → Nat
  /-- Does all of it fit? -/
  fits   : Program → Bool

def x86 : Backend where
  name := "x86-64"
  limits := X86.limits
  bytes := X86.bytes
  stack := X86.stack
  fits := X86.fits

def arm : Backend where
  name := "Arm"
  names := `arm
  limits := Arm.limits
  bytes := Arm.bytes
  stack _ := 0
  fits _ := true

/-- A permission that the reader has met. -/
structure Token where
  /-- What the reader writes for it until it's done. -/
  hole : Lean.Expr
  /-- What it is. -/
  term : Lean.Expr
  piece : Lean.Expr
  live : Bool := true
  deriving Inhabited

/-- What the middle needs to know about something that happened. -/
inductive What where
  | load (place : Lean.Expr)
  | store (place byte : Lean.Expr)
  /-- Function number `fn` was called with these numbers. The last part is the proof that it answers. -/
  | call (fn : Nat) (words : Array Lean.Expr) (answers : Lean.Expr)
  deriving Inhabited

/-- Something that happened to memory: a byte was loaded or stored, or another function was called. -/
structure Moved where
  what  : What
  /-- For the account. -/
  act   : Lean.Expr
  /-- What the function got from it. -/
  got?  : Option Lean.Expr := none
  /-- What the reader writes for that until it's done. -/
  hole? : Option Lean.Expr := none
  deriving Inhabited

/-- What the claim takes for granted: a real chip, and for each C function that it does what it should. -/
structure Trust where
  real : Lean.Expr
  that : Array (Name × Lean.Expr)

structure Reading where
  backend : Backend
  /-- The function that's being compiled. -/
  self    : Name
  target  : Lean.Expr
  trust?  : Option Trust
  start   : Lean.Expr
  lent    : Lean.Expr
  tokens  : Array Token := #[]
  /-- The permission that's only lent to the function, if there is one: what the reader writes for it. It's not a line in the account. -/
  loan?   : Option Lean.Expr := none
  /-- What happened to memory so far. -/
  moved   : Array Moved := #[]
  /-- The functions that it calls. -/
  fns     : Array (Name × Fn) := #[]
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
  let ws ← mkListLit (mkConst ``Act) (s.moved.map (·.act)).toList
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

/-- Something that the function got: a byte or a number, and the memory that went back and forth for it. -/
def gotExpr (value : Lean.Expr) (gave look back : Lean.Expr := mkConst ``Piece.empty) : Lean.Expr := mkApp4 (mkConst ``Got.mk) value gave look back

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
  let place := mkApp2 (mkConst ``Ptr.addr) (mkConst ``UInt8) p
  modify fun s => { s with
    moved := s.moved.push { what := .load place, act := mkApp2 (mkConst ``Act.got) place byte, got? := gotExpr (mkApp (mkConst ``Value.byte) byte), hole? := hole }
    holes := s.holes.push (hole, term) }
  return hole

/-- Is this a number that a machine works out? -/
def isNumber (e : Lean.Expr) : MetaM Bool := do
  let type ← whnfR (← inferType e)
  return type.isConstOf ``UInt8 || type.isConstOf ``UInt64 || type.isAppOf ``BitVec

/-- Does the compiler make a call here, instead of opening the function up? -/
def isCalled (f : Name) : ReadM Bool := do
  let env ← getEnv
  return (← get).backend.limits.calls && (Lean.Compiler.hasNoInlineAttribute env f || (X86.callee? env f).any (·.isC))

/-- Is there a call somewhere in there, or in a function that this uses? Lean's own functions have none. -/
partial def mayCall (e : Lean.Expr) : ReadM Bool := do
  unless ← isNumber e do return false
  let env ← getEnv
  let rec go (cs : List Name) (seen : NameSet) : ReadM Bool := do
    let c :: cs := cs | return false
    if seen.contains c then return ← go cs seen
    let seen := seen.insert c
    if (env.getModuleIdxFor? c).any fun i => [`Init, `Std, `Lean, `Leanlean].contains env.header.moduleNames[i.toNat]!.getRoot then return ← go cs seen
    if ← isCalled c then return true
    match env.find? c with
    | some (.defnInfo d) => go (d.value.getUsedConstants.toList ++ cs) seen
    | _ => go cs seen
  go e.getUsedConstants.toList {}

/-- Is this a number that a machine works out, with something in it that the reader has met? Then there may be a byte to load. -/
def mayLoad (e : Lean.Expr) : MetaM Bool := do
  if e.hasExprMVar then isNumber e else return false

/-- Is there a permission somewhere in a value of this type? -/
def carries (e : Lean.Expr) : ReadM Bool := do
  if ← Once.isGone e then return false
  return !(← Once.atoms .copy (← known (← inferType e))).isEmpty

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

/-- The placeholders for permissions in something that has been worked out. -/
partial def holesIn (e : Lean.Expr) : ReadM (Array Lean.Expr) := do
  unless ← carries e do return #[]
  if e.isMVar then return #[e]
  let e ← whnfCore e
  unless ← isConstructorApp e do oops e "I can't tell what's in here."
  e.getAppArgs.flatMapM holesIn

/-- The number of the function `f` in the list of what gets called, and the proof of what it promises for these arguments. -/
def promiseOf (f : Name) (args : Array Lean.Expr) : ReadM (Nat × Lean.Expr) := do
  let s ← get
  if f == s.self then throwError "'{f}' calls itself. So far I can only call a function that has machine code already."
  let some callee := X86.callee? (← getEnv) f |
    throwError "'{f}' is marked @[noinline], so I have to call it, and it has no machine code yet. Compile it first, with compile_def."
  for c in callee.trusts do
    unless s.trust?.any (·.that.any (·.1 == c)) do
      let why := if callee.isC then m!"'{c}' is C, and nobody has proved what it does." else m!"'{f}' calls '{c}'. That's C, and nobody has proved what it does."
      throwError "{why}\nTo use it anyway, say so: compile_def {s.self} trusting {c}. Then the claim gets a condition that everyone can see."
  let that (c : Name) : Lean.Expr := ((s.trust?.map (·.that)).getD #[]).find? (·.1 == c) |>.map (·.2) |>.getD (mkConst c)
  let proof ← match callee.isC, s.trust? with
    | true, _ => pure (mkAppN (that f) args)
    | false, none => pure (mkAppN (mkConst (f ++ `compiled)) args)
    | false, some t =>
      if callee.trusts.isEmpty then mkAppM ``X86.on_real #[t.real, mkAppN (mkConst (f ++ `compiled)) args]
      else pure (mkAppN (mkConst (f ++ `compiled)) (#[t.real] ++ callee.trusts.map that ++ args))
  if let some i := s.fns.findIdx? (·.1 == f) then return (i, proof)
  let code ← X86.bytesOf (f ++ `code)
  set { s with fns := s.fns.push (f, { code, stack := callee.stack }) }
  return (s.fns.size, proof)

/-- Work `e` out as far as it has to do with permissions and with loading. What comes back has the reader's placeholders for them, and no
steps left to do. -/
partial def goThrough (e : Lean.Expr) : ReadM Lean.Expr := do
  let e := (← instantiateMVars e).consumeMData
  if e.isMVar || !((← carries e) || (← mayLoad e) || (← mayCall e)) then return e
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
        let place := mkApp2 (mkConst ``Ptr.addr) α p
        let byte := mkApp (mkConst ``UInt8.toBitVec) y
        let m : Moved := { what := .store place byte, act := mkApp2 (mkConst ``Act.put) place byte }
        modify fun s => { s with moved := s.moved.push m }
        addToken (mkAppN e.getAppFn #[α, inst, p, x, own, y]) (← holds (← mkAppM ``Erased.mk #[y]))
      | _, _ =>
        if ← isCalled f then return ← call e f (← args.mapM goThrough)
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

  /-- Call `f` with these arguments. They've been worked out already. -/
  call (e : Lean.Expr) (f : Name) (args : Array Lean.Expr) : ReadM Lean.Expr := do
    let fType := (← getConstInfo f).type
    let rest ← args.zipIdx.filterM fun (x, _) => return !(← isProp (← inferType x))
    let #[(x, i)] := rest | oops e "So far I can only call functions with one argument."
    let lent := isMarkedBorrowed (argument fType i)
    let came ← if lent then mkAppM ``Lent.mk #[x] else pure x
    let y := mkAppN e.getAppFn args
    let (fn, promise) ← promiseOf f args
    let words ← numbers came
    let answers ← numbers y
    let some first := answers[0]? | oops e "This gives nothing back."
    let empty := mkConst ``Piece.empty
    -- What goes back and forth, and the rule of the account for it.
    let (gave, look, back) ← match ← holesIn x with
      | #[] =>
        step ``Account.callPlain #[]
        pure (empty, empty, empty)
      | #[own] =>
        if lent && (← get).loan? == some own then
          step ``Account.callLendingOn #[]
          pure (empty, (← get).lent, empty)
        else
          let i ← line own
          let piece := (← get).tokens[i]!.piece
          let same (v : Lean.Expr) := do mkEqSymm (← mkAppM ``Erased.out_mk #[v])
          if lent then
            let look ← mkAppM ``Passed.lent #[came]
            step ``Account.callLending #[toExpr i, piece, isThere piece, look, ← same look]
            pure (empty, look, empty)
          else
            let gave ← mkAppM ``Passed.memory #[came]
            let back ← mkAppM ``Passed.memory #[y]
            step ``Account.give #[toExpr i, piece, isThere piece, gave, back, ← same gave, ← mkAppM ``Returns.yours #[promise]]
            crossOff i
            unless ← carries y do oops e "This function takes a piece of memory and doesn't give it back. So far I can't call one like that."
            pure (gave, empty, back)
      | _ => oops e "So far I can only hand one piece of memory to another function."
    let s ← get
    let type ← inferType y
    let isByte := (← whnfR type).isConstOf ``UInt8
    let value := if isByte then mkApp (mkConst ``Value.byte) (mkApp (mkConst ``UInt8.toBitVec) y) else mkApp (mkConst ``Value.word) first
    let got := gotExpr value gave look back
    let rfl_ (type v : Lean.Expr) := mkApp2 (mkConst ``rfl [1]) type v
    let isPiece (v : Lean.Expr) := rfl_ (mkConst ``Piece) v
    let answered := mkAppN (mkConst ``Answers.of_returns) #[s.target, toExpr s.fns[fn]!.2, got, ← inferType came, type,
      ← synthInstance (← mkAppM ``Passed #[← inferType came]), ← synthInstance (← mkAppM ``Passed #[type]), came, y, promise,
      rfl_ (mkApp (mkConst ``Option [0]) (mkConst ``Word)) (mkApp2 (mkConst ``some [0]) (mkConst ``Word) first), isPiece gave, isPiece look, isPiece back]
    let push (hole? : Option Lean.Expr) := modify fun s => { s with
      moved := s.moved.push { what := .call fn words answered, act := mkApp3 (mkConst ``Act.called) gave look back, got? := got, hole? } }
    if ← carries y then
      push none
      result y back
    else
      unless answers.size = 1 && (← isNumber y) do oops e "So far I can only use an answer that's a single number, or a piece of memory that was handed over."
      let hole ← mkFreshExprSyntheticOpaqueMVar type
      push hole
      modify fun s => { s with holes := s.holes.push (hole, y) }
      return hole
  /-- What another function gave back, taken apart as far as there are permissions in it. -/
  result (y back : Lean.Expr) : ReadM Lean.Expr := do
    unless ← carries y do return y
    let type ← whnf (← inferType y)
    if type.isAppOf ``Permission then
      let piece ← mkAppM ``Erased.mk #[back]
      unless ← isDefEq type.appArg! piece do oops y "This permission isn't for the memory that comes with the answer."
      return ← addToken y piece
    let .const c us := type.getAppFn | oops y "I can't look into a value of this type yet."
    let some info := getStructureInfo? (← getEnv) c | oops y "I can't look into a value of this type yet."
    let fields ← (Array.range info.fieldNames.size).mapM fun i => result (.proj c i y) back
    return mkAppN (mkConst (getStructureCtor (← getEnv) c).name us) (type.getAppArgs ++ fields)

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

/-- Something that the function got on the way, if this is a placeholder for that. -/
def gotIt (e : Lean.Expr) : ReadM (Option Num) := do
  let e ← whnfCore e.consumeMData
  return ((← get).moved.filter (·.got?.isSome)).findIdx? (·.hole? == some e) |>.map .got

/-- The same, for the 8 bits of a byte. -/
def gotByte (e : Lean.Expr) : ReadM (Option Num) := do
  let (``UInt8.toBitVec, #[b]) := e.consumeMData.getAppFnArgs | return none
  gotIt b

/-- Read how a 64-bit number is worked out. `args` are the numbers of the argument. -/
partial def number (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Num := do
  let e ← whnfCore (← instantiateMVars e).consumeMData
  if let some i ← args.findIdxM? (sameNumber · e) then return .arg i
  let other := "So far I only know the function's own argument, numbers, bytes that it loads, what other functions answer, and +."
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
    if let some n ← gotIt u then return n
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

/-- Which computer it's for, as Lean says it, and the proof that the compiler is right there. -/
def Backend.proof (b : Backend) (trust? : Option Trust) : Lean.Expr × Lean.Expr :=
  if b.limits.calls then
    match trust? with
    | none => (mkConst ``X86.linux, mkConst ``X86.onLinux)
    | some t => (mkApp (mkConst ``X86.linuxOn) t.real, mkApp (mkConst ``X86.onReal) t.real)
  else (mkConst ``Arm.bare, default)

/-- What the claim takes for granted about a C function: it does what the Lean function of that name says. -/
def conditionFor (real : Lean.Expr) (f : Name) (stack : Nat) : MetaM Lean.Expr := do
  let info ← getConstInfo f
  forallTelescope info.type fun xs _ => do
    let #[x] ← xs.filterM fun x => return !(← isProp (← inferType x)) | throwError "So far I can only call functions with one argument, and '{f}' has another number of them."
    let came ← if isMarkedBorrowed (argument info.type (xs.idxOf x)) then mkAppM ``Lent.mk #[x] else pure x
    mkForallFVars xs (← mkAppM ``Returns #[mkApp (mkConst ``X86.linuxOn) real, mkConst (f ++ `code), came, mkAppN (mkConst f) xs, toExpr stack])

/-- What `compile_def` does. -/
def compile (backend : Backend) (f : Ident) (trusting : Array Ident := #[]) : TermElabM Unit := do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  if (X86.callee? (← getEnv) name).any (·.isC) then throwError "'{name}' is C. It has code already."
  let trusted ← trusting.mapM fun c => do
    let c' ← realizeGlobalConstNoOverloadWithInfo c
    let some { isC := true, stack, .. } := X86.callee? (← getEnv) c' | throwErrorAt c "'{c'}' isn't C, so there's nothing to trust."
    return (c', stack)
  if trusted.isEmpty then compileWith name info none
  else
    withLocalDeclD `real (mkConst ``X86.RealChip) fun real => do
      let conditions ← trusted.mapM fun (c, stack) => return (Name.mkSimple s!"trust_{c.getString!}", ← conditionFor real c stack)
      withLocalDeclsDND conditions fun that => compileWith name info (some { real, that := (trusted.map (·.1)).zip that })
where
  compileWith (name : Name) (info : ConstantInfo) (trust? : Option Trust) : TermElabM Unit := do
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
    let (target, speaks) := backend.proof trust?
    let first : Token := { hole := x, term := x, piece := ← mkAppM ``Erased.mk #[start] }
    let ((p, i, count), s) ← (do
        let args ← numbers came
        let opened ← openUp x lent
        modify ({ · with opened })
        let opened := xs.map fun z => if z == x then opened else z
        -- The function itself always gets opened up, whatever its mark says.
        let answer ← goThrough (((info.value?.map (·.beta opened)).getD (mkAppN (mkConst name) opened)))
        let kept ← permissions answer
        let s ← get
        if s.tokens.zipIdx.any fun (t, i) => t.live && t.hole.isMVar && !kept.contains i then
          throwError "'{name}' forgets memory that it owns, and so far I can't give memory back.\n\
            If it only looks at that, mark the argument with @&. Then it's only lent."
        unless kept.size ≤ 1 do throwError "'{name}' gives back more than one piece of memory, and so far I can only give back one."
        -- What it got on the way stays as placeholders here, so that `number` can see which one is which.
        let free (e : Lean.Expr) : ReadM Lean.Expr := do
          let loads := (← get).moved.filterMap (·.hole?)
          let holes := (← get).holes
          modify fun s => { s with holes := holes.filter fun h => !loads.contains h.1 }
          let e ← known e
          modify fun s => { s with holes }
          return e
        let steps : Array Step ← s.moved.mapM fun m => do
          match m.what with
          | .load at_ => return .load (← place args (← free at_))
          | .store at_ byte => return .store (← place args (← free at_)) (← lowByte (← free byte))
          | .call fn words _ => return .call fn (← words.mapM fun w => do number args (← free w)).toList
        let answers ← (← numbers (← free answer)).mapM (number args)
        unless 0 < answers.size && answers.size ≤ args.size && (answers.zipIdx.all fun (n, i) => i == 0 || n == .arg i) do
          throwError "So far I can only give back something as big as the argument or smaller, and only its first number may be new."
        return ({ fns := s.fns.toList.map (·.2), steps := steps.toList, answer := answers[0]!, more := answers.size - 1 }, kept[0]?.getD 0, args.size) : ReadM (Program × Nat × Nat)).run
      { backend, self := name, target, trust?, start, lent := onLoan, account := mkApp2 (mkConst ``Account.begin) start onLoan, tokens := #[first], arg := x }
    let env ← getEnv
    if let some t := trust? then
      for (c, _) in t.that do
        unless s.fns.any fun (f, _) => f == c || (X86.callee? env f).any (·.trusts.contains c) do throwError "'{name}' doesn't call '{c}', so there's nothing to trust."
    unless p.ok backend.limits count do throwError "'{name}' has too much to remember on the way: there are only 7 registers for that, and each thing that it loads or gets back takes one."
    unless backend.fits p do throwError "'{name}' is too big, with everything that it calls."
    let code := name ++ backend.names ++ `code
    if (← getEnv).contains code then throwError "'{name}' is compiled already."
    let compiled := name ++ backend.names ++ `compiled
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
      let gs ← mkListLit (mkConst ``Got) (s.moved.filterMap (·.got?)).toList
      let over := mkApp2 (mkConst ``rfl [1]) (mkConst ``Piece) (mkConst ``Piece.empty)
      -- Everything that it got on the way is what the middle says.
      let numbersOf ← mkAppM ``Passed.words #[came]
      let gets := (s.moved.zip p.steps.toArray).zipIdx.foldr (init := (mkConst ``True.intro)) fun ((m, step), k) rest =>
        let g := toExpr (loaded 0 (p.steps.take k))
        let common := #[target, toExpr p.fns, numbersOf, gs, g]
        let later := toExpr (p.steps.drop (k + 1))
        match m.what, step with
        | .load _, .load at_ =>
          let byte := m.got?.get!.getArg! 0 |>.appArg!
          let is := mkApp2 (mkConst ``rfl [1]) (mkConst ``Value) (mkApp (mkConst ``Value.byte) byte)
          mkAppN (mkConst ``Gets.load) (common ++ #[toExpr at_, later, byte, is, rest])
        | .call _ _ answers, .call fn args => mkAppN (mkConst ``Gets.call) (common ++ #[toExpr fn, toExpr args, later, answers, rest])
        | _, _ => rest
      for (hole, term) in s.holes do hole.mvarId!.assign term
      let common := #[← inferType came, ← instOf came]
      let answer := #[← inferType y, ← instOf y]
      let rest := #[words, gets, held, s.account, toExpr i, piece, isThere piece, memory, over]
      let proof := if backend.limits.calls then mkAppN (mkConst ``X86.right) (#[target] ++ common ++ #[speaks, toExpr p] ++ answer ++ #[came, y, gs, ok, ok] ++ rest)
        else mkAppN (mkConst ``Arm.right) (#[toExpr p, common[0]!, answer[0]!, common[1]!, answer[1]!, came, y, gs, ok] ++ rest)
      let stack := backend.stack p
      let claim ← mkAppM ``Returns #[target, mkConst code, came, y, toExpr stack]
      let conditions := (trust?.map fun t => #[t.real] ++ t.that.map (·.2)).getD #[]
      -- Lean likes to check proofs in the background. Here we wait for it, because without the proof there should be no code either.
      withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
        { name := compiled, levelParams := [], type := ← mkForallFVars (conditions ++ xs) claim
          value := ← instantiateMVars (← mkLambdaFVars (conditions ++ xs) (← instantiateMVars proof)) }
      if backend.limits.calls then
        modifyEnv (X86.callees.addEntry · (name, { stack, isC := false, trusts := (trust?.map (·.that.map (·.1))).getD #[] }))
    catch e =>
      setEnv env
      throwError "The proof for '{name}' doesn't check, so there's no code for it. That's a mistake in the compiler.\n{e.toMessageData}"
    addDocStringCore code s!"The {backend.name} machine code of `{name}`."
    let trusts := (trust?.map (·.that.toList.map fun (c, _) => s!"`{c}`")).getD []
    addDocStringCore compiled <| if trusts.isEmpty then
        s!"The {backend.name} machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."
      else s!"IF the C code of {", ".intercalate trusts} does what it should, then the {backend.name} machine code of `{name}` always gives the same \
        answer as `{name}`, and it's Safe. Nobody has proved that condition."

/-- `compile_def f` turns the Lean function `f` into machine code for a 64-bit PC or server with Linux. It makes two things:

- `f.code`: the bytes.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, changes no memory apart from what came with
  `x`, and is Safe. If the argument is marked `@&`, it's only lent, so then it changes no memory at all. If `f` calls other functions, the claim also
  says how much of the stack it needs.

A function that `f` uses becomes part of `f.code`. If it's marked with Lean's own `@[noinline]`, it becomes a call, and the other function has to be compiled
first.

`compile_def f trusting g` is for a function that calls the C function `g`. Then `f.compiled` has a condition: `g`'s C code does what `g` says.

`compile_def f for arm` makes code for a 64-bit Arm, and calls it `f.arm.code` and `f.arm.compiled`. It can't call other functions yet. -/
elab (name := compileDef) "compile_def " f:ident : command => liftTermElabM <| compile x86 f

@[inherit_doc compileDef]
elab "compile_def " f:ident &" trusting" cs:(ppSpace ident)+ : command => liftTermElabM <| compile x86 f (cs.map fun c => ⟨c.raw⟩)

@[inherit_doc compileDef]
elab "compile_def " f:ident " for " &"arm" : command => liftTermElabM <| compile arm f

end Leanlean.Compile
