import LeanLean.Compiler.PoolCode
import LeanLean.Compiler.LeansC
import LeanLean.Compiler.RowMade
import LeanLean.Runtime.Alloc.RowFill
import LeanLean.Runtime.Alloc.BigText
import LeanLean.Runtime.Alloc.BigSteps
import LeanLean.Runtime.Alloc.Whole
import LeanLean.Runtime.Alloc.Maps
import LeanLean.Compiler.Does

/-! # Layer 5: functions that make values

A function like `xs.map (· + 1)` says nothing about cells. This file writes a second function next to it that does the same with a pool: it looks at cells, takes them apart, fills new ones, and lets go of what
nobody needs any more. That one is ordinary Lean too, with a proof in its type, and the rest of the compiler turns it into machine code.

It goes through the function in the order in which it would run. At each point it knows what's still to do, as a Lean term, and who holds what. Every value that's there already has a name in that term. So a name that's
gone from the term is a value that nobody needs, and a name that's there twice has to be shared before the first use.

Nothing here has to be trusted. If it does something wrong, the function that it writes doesn't check. -/

namespace LeanLean.Compile.Command
open Lean Meta Elab

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false


theorem word_of {x : UInt64} {n : Word} (h : n = x.toBitVec) : x = .ofBitVec n := h ▸ rfl
theorem of_word {x n : UInt64} (h : n = x) : n.toBitVec = x.toBitVec := h ▸ rfl

/-- What `f.compiled` needs to know about the second function of `f`. -/
structure Low where
  name  : Name
  /-- The kind of computer that it's for. The function is the same for all of them. But there can be a file for each, and then a third file can import them all. -/
  chip  : Name
  /-- `fun x₁ … xₙ => f …`, for the arguments that are there when the program runs. -/
  what  : Expr
  /-- `f.room`: how many boxes it can take, as a function of the same arguments. -/
  need? : Option Expr := none
  /-- The other ones of this kind that it calls. -/
  uses  : Array Name := #[]
  /-- Does its claim speak of a text? Then that's its first argument. -/
  lib   : Bool := false
  /-- Does it call functions that somebody handed over? Then the note on the desk says how much of the stack they may use, and there's an argument for that number. It's only there for the proofs. -/
  spare : Bool := false
  /-- Is it a call of such a function, and nothing else? -/
  handed : Bool := false
  /-- Does it, or something that it calls, call itself in the middle, with nobody looking how much of the stack is left? Then it can need any amount. -/
  deep   : Bool := false
  /-- Is this the version that looks each time? That's the one for new functions, and for everything that they call. -/
  careful : Bool := false
  /-- Does it make new functions, or call something that does? Then it gets the address where the code of those ends, after all the others. The code of a new function finds that in its own cell. -/
  home  : Bool := false
  /-- The code of all the functions that it makes, one after the other, as a constant, and how long that is. -/
  block? : Option (Name × Nat) := none
  /-- What has to be true about that code, as a function of the address. -/
  kept? : Option Name := none
  /-- How many values it holds at once, with everything that it calls, as a function of the same arguments as `need?`. -/
  most  : Expr := default
  deriving Inhabited

/-- The code for new functions that get made while the program runs: the function with everything that it remembers as an argument, and its name. -/
initialize lifts : SimplePersistentEnvExtension (Expr × Name) (Array (Expr × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (fun m e => m ++ e) #[] }
def isLift (env : Environment) (f : Name) : Bool := (lifts.getState env).any (·.2 == f)
/-- One that works with references has a second name, for what comes of it. This is the first one, which says what it does. -/
def actingOf? (env : Environment) (ran : Name) : Option Name := ((ranFor.getState env).toList.find? (·.2.1 == ran)).map (·.1)
/-- The new function that `low` is for: `fun c x => …`. -/
def Low.new (low : Low) : MetaM Expr := do
  let f := low.what.getLambdaBody.getAppFn
  return (f.constName?.bind (actingOf? (← getEnv))).elim f (mkConst ·)

/-- Something whose code has to be in the text: a new function, or everything that another function needs there. -/
structure Placed where
  low  : Low
  /-- How far before the end that is. -/
  before : Nat := 0
  deriving Inhabited

/-- While a function gets written, it can turn out that it calls one that somebody handed over. Then it all starts again, with the note that says how much of the stack is left for that. -/
initialize needsSpare : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsSpare
/-- And it can turn out that it calls itself, and also calls one that can need any amount of the stack. Nobody can say how much that is together. So it starts again, and then all of them look how much is left. -/
initialize needsCare : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsCare
/-- Or that it has to remember more at once than there are registers. Then it starts again, and opens the cells as late as it can. -/
initialize needsFewer : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsFewer
/-- Or that a new cell needs more numbers at once than there are registers. None of the other ways helps with that, so it goes on with a part of the stack right away. -/
initialize needsStack : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsStack
/-- Or that it goes by a function that Lean leaves to C, and that has a stand-in in Lean. Then it starts again, and gets the proof that the two are the same as an argument. That's only there for the proofs. -/
initialize needsSame : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsSame
/-- Which one that is. -/
initialize nowSame : IO.Ref Name ← IO.mkRef .anonymous
/-- It goes through too much in one piece. Then it starts again, and comes in parts. -/
initialize needsParts : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsParts
/-- The parts don't take enough of the work away. Then it starts again in one piece. -/
initialize needsWhole : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsWhole
/-- What came out is very long. -/
initialize needsShorter : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsShorter


/-- With only that around. -/
def onlyLib {α : Type} (way : Way) (k : MetaM α) : MetaM α := do
  let type := mkAppN (mkConst ``Lib) #[way.target, way.layout, way.C]
  withLCtx (({} : LocalContext).mkLocalDecl libVar.fvarId! `lib type) #[{ className := ``Lib, fvar := libVar }] k

/-- The second function itself. -/
def Low.fn (low : Low) : Expr := if low.lib then mkApp (mkConst low.name) libVar else mkConst low.name

/-- The parts of functions that are too long for one piece: what each of them does, as a function of everything that it needs, and its name. -/
initialize partsMade : SimplePersistentEnvExtension (Expr × Name) (Array (Expr × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (fun m e => m ++ e) #[] }
def isPart (env : Environment) (f : Name) : Bool := (partsMade.getState env).any (·.2 == f)

initialize lows : SimplePersistentEnvExtension Low (Array Low) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun es => es.foldl (fun m e => m ++ e) #[] }

/-! Some functions get a proof that's in no Lean program: the one that says `∀ x, x.toString = Point.text x`. It comes before all the other arguments, and everybody who calls such a function gets it too. -/

/-- If this says that a function which Lean leaves to C is the same as its stand-in: which function that is. -/
def sameOf? (env : Environment) (type : Expr) : Option Name := do
  guard type.isForall
  let (``Eq, #[_, a, b]) := type.getForallBody.getAppFnArgs | none
  let f ← a.getAppFn.constName?
  let g ← inLean? env f
  guard (b.getAppFn.isConstOf g)
  return f

/-- The function without those proofs, and which ones it gets. -/
def unmarked (env : Environment) (what : Expr) (cs : Array Name := #[]) : Expr × Array Name := match what with
  | .lam _ t b _ => if let (some c, false) := (sameOf? env t, b.hasLooseBVars) then unmarked env b (cs.push c) else (what, cs)
  | _ => (what, cs)

/-- Which functions need such a proof, as far as that has turned out. -/
initialize marks : IO.Ref (List (Expr × Name)) ← IO.mkRef []
def mark (what : Expr) (c : Name) : MetaM Unit := do
  if what.getLambdaBody.getAppFn.constName?.any (isLift (← getEnv)) then
    throwError "So far a new function can't go by '{c}', because Lean leaves that to C. Call it before you make the new function, and let that one use what came out."
  let (what, _) := unmarked (← getEnv) what
  marks.modify fun l => if l.any (fun (w, c') => c' == c && w == what) then l else l ++ [(what, c)]

/-- The proofs that this function gets. One that's compiled already says so itself. -/
def marksOf (what : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let found := ((← marks.get).filter (·.1 == what)).map (·.2)
  let there := (lows.getState env).foldl (init := []) fun l low => if !low.what.isLambda || !low.what.bindingDomain!.isForall then l else
    let (w, cs) := unmarked env low.what
    if !cs.isEmpty && w == what then l ++ cs.toList else l
  return (found ++ there).eraseDups.toArray

/-- Put those proofs in front. -/
def withMarks (what : Expr) (cs : Array Name) : MetaM Expr := do
  let env ← getEnv
  cs.foldrM (init := what) fun c what => do
    let some g := inLean? env c | throwError "I lost '{c}'."
    return .lam (conditionName env c) (← sameInLean c g) what .default

/-- The proof that this function of Lean's is the same as its stand-in. If the function that's being written doesn't have it, everything starts again. -/
def sameProof (c : Name) : MetaM Expr := do
  let some g := inLean? (← getEnv) c | throwError "I lost '{c}'."
  let p ← sameInLean c g
  for d in ← getLCtx do if d.type == p then return d.toExpr
  nowSame.set c
  throw (.internal needsSame)

/-- Does this function have code that works in a pool? -/
def makesValues (env : Environment) (c : Name) : Bool := (lows.getState env).any (·.what.getLambdaBody.getAppFn.isConstOf c)
/-- Does this function need a pool? It does if it has code that works in one, or if it calls something that only has such code. -/
def needsMemory (env : Environment) (f : Name) : Bool :=
  makesValues env f || (env.find? f).any fun info => info.value?.any (·.getUsedConstants.any fun c => c != f && makesValues env c)
/-- Does the stand-in for this function need a pool? That's clear once it's compiled. -/
def standsInMemory (env : Environment) (c : Name) : Bool := (inLean? env c).any (needsMemory env)

/-- Somebody who has something, at this point of the function. -/
inductive Has where
  /-- The value `v` that the word `w` stands for. If it's `free`, then the word isn't an address, and nobody has to clean up. The proofs say `said` for it, which is `v` or what `v` turned out to be. -/
  | value (v w said : Expr) (free : Bool)
  /-- An empty cell. -/
  | room (a : Expr) (n : Nat) (there : Expr)
  /-- What's in the references. In a function that works with those there's always one of these. -/
  | store (S : Expr)
  deriving Inhabited

/-- A part of a value that's been looked at. -/
structure Piece' where
  /-- Its name in the term. -/
  v      : Expr
  role   : Role
  offset : Nat
  /-- The number of the part, among the ones that are there when the program runs. -/
  place  : Nat
  /-- It's a number, and it has been loaded. -/
  got    : Bool := false
  /-- For a computed field: `x.hash`, and `v` is only a name for it. -/
  hidden? : Option Expr := none
  deriving Inhabited

/-- A value that has a name. -/
structure Known where
  v    : Expr
  word : Expr
  type : Expr
  free : Bool
  /-- The proof that the word is an address, if it is. -/
  real? : Option Expr := none
  /-- Which constructor it is, with its fields, and the proof. -/
  now? : Option (Expr × Expr × Array Piece') := none
  /-- The same as it was before any number came out of the cell. -/
  first? : Option (Expr × Expr × Array Piece') := none
  deriving Inhabited

/-- What's true at one point of the function. -/
structure Now where
  /-- The pool, and the proof that it's fine with these holders. -/
  P     : Expr
  fine  : Expr
  has   : List Has
  known : List Known
  /-- What's still to do, and the proof that `y` is that. -/
  cur   : Expr
  same  : Expr
  /-- How many boxes the rest can need, and a name for that. What's known about the name is among the notes. -/
  needs : Expr
  atom  : Expr
  /-- What the function said before, what it says now, and the proof that they're the same: for numbers that are in a register now. -/
  said  : List (Expr × Expr × Expr) := []
  /-- Each `withKept x f z` in what's still to do, and the proof that `f x = z`. -/
  owed  : List (Expr × Expr) := []
  /-- The same for an item of an array, like `xs[i]`. Only an answer about it needs to know. -/
  items : List (Expr × Expr × Expr) := []
  /-- Every step on the way to what the machine asks, for something in a question. Whoever gets the answer as a proof knows the question as somebody wrote it, and this leads from there to here. -/
  onTheWay : List (Expr × Expr × Expr) := []
  /-- What came apart everywhere at once. The count never says it as a whole, but a proof that the function was given can still be about that. -/
  whole : List (Expr × Expr × Expr) := []
  /-- With references: the proof that what's in them now may be in them if the function stops here. -/
  passed : Expr := default
  /-- There was no room for something, and somebody caught that. From here on, nobody counts any more. -/
  short : Bool := false
  /-- The proof that there's enough of the stack left to call a function that somebody handed over, if that's been asked. -/
  paid? : Option Expr := none
  /-- New functions that are being put together: the name for the address, the function, the name of its code, and the proof that the code is there. -/
  lifted : List (Expr × Expr × Name × Expr) := []
  /-- Arrays that everybody knows to be short enough to count their items in a register. -/
  sized : List Expr := []
  /-- How many bits a `Nat` in a word can have. -/
  bits  : Nat := 63
  /-- Is this for a function where registers ran out? Then there are cells in cells, and what's in there keeps its names. -/
  packs : Bool := false
  /-- And an `Int`. -/
  intBits : Nat := 32
  /-- Is the room for the next cell there already, and counted? -/
  ahead : Bool := false
  /-- How many steps it took to get here. Only the ones that the count takes too. -/
  steps : Nat := 0
  deriving Inhabited

def storeType : Expr := mkConst ``LeanLean.Store
/-- What has to come of a function that works with references: an answer, what's in them then, and what may be in them on the way. -/
def aimFor (type : Expr) : Expr := mkApp (mkConst ``Doing.Aim) type
def storeHolder (S : Expr) : Expr := mkApp (mkConst ``Holder.store) (mkApp (mkConst ``Store.made) S)

/-- Why a place in the function doesn't hold too many values. `c` is how many this function holds there itself. -/
inductive Site where
  /-- It's always this many. -/
  | fixed (n : Nat)
  /-- The function calls itself. -/
  | again (c : Nat)
  /-- It calls a function with what's left of the stack for others. -/
  | spent (c : Nat)
  /-- It calls a function for which it depends on the arguments. This is the whole sum, as a function of the same arguments as `Low.most`. -/
  | other (all : Expr)
  deriving Inhabited

/-- How many values a function holds at most, out of all the places where it says so: `each` for each step down, and `least` for everything else. The others are for calls where that depends on what goes in. -/
def Site.sums (sites : Array Site) : (Nat × Nat) × Array Expr :=
  let least := sites.foldl (fun n s => match s with | .fixed k => max n k | _ => n) 0
  let each := sites.foldl (fun n s => match s with | .again c => max n c | _ => n) 0
  let others := sites.filterMap fun | .other all => some all | _ => none
  ((each, least), others.foldl (fun l e => if l.contains e then l else l.push e) #[])

/-- What an argument is: a value, with a word for it, the world, which is only there for the proofs, or something plain. -/
inductive Takes_ where
  | value | world | plain
  deriving Inhabited

/-- A function that calls this one back, or this one itself: all that somebody has to know to call it before it's written. -/
structure Mate where
  /-- What it's written for, and what stands for it in the meantime. -/
  what : Expr
  self : Expr
  /-- What gets smaller, as a function of the arguments of `what`, and the name of the same for everything that it gets. -/
  measure? : Option Expr := none
  size?  : Option Expr := none
  need?  : Option Expr := none
  /-- A name for how many values it holds at once. -/
  most   : Expr := default
  takes  : Array Takes_ := #[]
  deriving Inhabited

/-- What's the same all the way through one function. -/
structure Maker where
  way    : Way
  desk   : Expr
  /-- `y`, `R`, `b` and `n` of the function that's being written. -/
  y      : Expr
  R      : Expr
  b      : Expr
  n      : Expr
  /-- The type of the answer that it makes, and the function that says what that's made of. -/
  answer : Expr
  made   : Expr
  /-- Is this a function in `New`? Then `y` is all that it wants to do, and not only what comes of it. -/
  isNew  : Bool := false
  /-- Does this function work with references? Then `y` is what comes of it: the answer, and what's in the references afterwards. -/
  onRefs : Bool := false
  /-- What it's written for, and itself. -/
  what   : Expr
  self   : Expr
  /-- What it gets: everything, the arguments of `what`, and which of those are values. -/
  params : Array Expr := #[]
  args   : Array Expr := #[]
  values : Array Expr := #[]
  takes  : Array Takes_ := #[]
  /-- What gets smaller if it calls itself, as a function of `args`, and the name of the same for `params`. -/
  measure? : Option Expr := none
  size?  : Option Expr := none
  need?  : Option Expr := none
  /-- How much of the stack is left for functions that somebody handed over, and the proof that it's below 2³¹. -/
  spare? : Option Expr := none
  small? : Option Expr := none
  /-- Where the code of the new functions ends, what has to be there, and the proof of that. -/
  home?  : Option Expr := none
  placed : Array Placed := #[]
  kept?  : Option Expr := none
  /-- Is this the code of a new function? -/
  lifted : Bool := false
  /-- How much work all the ways are together that the count has gone so far: for each step, that's as much as there is to keep in mind then. -/
  work? : Option (IO.Ref Nat) := none
  /-- And how much it may be in one piece, if there's a limit. -/
  most? : Option Nat := none
  /-- While it counts, it also finds out which code has to be there. -/
  place  : Low → MetaM Unit := fun _ => pure ()
  /-- And it says when the function calls itself in the middle. -/
  sinks  : MetaM Unit := pure ()
  /-- What new functions are called. -/
  root   : Name := .anonymous
  /-- The functions that this one calls and that call it back. -/
  mates  : Array Mate := #[]
  /-- Make the second function for another one. -/
  lowFor : Expr → Array Expr → MetaM Low
  /-- What the count knows, and can't prove: arrays and strings are never that long, but only because of the pool that they're in. -/
  assumed : Array Expr := #[]
  /-- How to go on from another point, for a function that catches an error. -/
  goOn? : Option (Now → MetaM Expr) := none
  /-- `few` is the proof that `most` more values are no problem, and `most` is a name for how many this function holds at once, as a function of `args`. That's only clear once it's written. Until then, `mark i l c p h` stands
  for the proof of `l + c ≤ most`, where `h` proves `p`, and `sites` says why each of them is true. -/
  few    : Expr := default
  most   : Expr := default
  mark   : Expr := default
  sites? : Option (IO.Ref (Array Site)) := none
  /-- For a function that only looks, and gives back a number: the type of that, with what it says about the number. -/
  gives? : Option Expr := none

/-- What's known about `what`, if that's this function or one that calls it back. -/
def Maker.mate? (m : Maker) (what : Expr) : Option Mate :=
  if what == m.what then some { what, self := m.self, measure? := m.measure?, size? := m.size?, need? := m.need?, most := m.most, takes := m.takes }
  else m.mates.find? (·.what == what)
/-- Is this how many values such a function holds? -/
def Maker.isMost (m : Maker) (n : Expr) : Bool := n.getAppFn == m.most || m.mates.any (·.most == n.getAppFn)

/-- What `y` is made for: the bytes of a value, or a function in `New`. -/
def Maker.yType (m : Maker) : Expr :=
  if m.isNew then mkApp2 (mkConst ``Asks) (mkNatLit 64) m.answer else if m.onRefs then aimFor m.answer else mkConst ``Made


abbrev MakeM := ReaderT Maker MetaM

/-! ## Small things -/

def natType : Expr := mkConst ``Nat
/-- Is this a type that's only a choice between names? `Bool` is one too, but Lean has its own ways to work with that. -/
def isNameType (type : Expr) : MetaM Bool := do
  let some c := (← whnf type).getAppFn.constName? | return false
  return c != ``Bool && (← isChoice c)
def nativeTypes : List Name := [``UInt8, ``UInt16, ``UInt32, ``Char, ``UInt64, ``Bool, ``Nat]
/-- What a plain `Id.run do` gives is that thing itself. -/
partial def withoutId (type : Expr) : MetaM Expr := do
  let t ← whnfR type
  if t.isAppOfArity ``Id 1 then withoutId t.appArg! else return t
/-- Is this a type of numbers that a register can hold? -/
def isNative (type : Expr) : MetaM Bool := do
  let native (t : Expr) : MetaM Bool := do return nativeTypes.any (t.isConstOf ·) || isAlongType t || (← isNameType t)
  if ← native (← withoutId type) then return true
  -- A name for one of those is one too, like `Expr.Data` for `UInt64`.
  unless type.isConst do return false
  let t ← whnf type
  return isAlongType t || sizeOfNumber.any fun (c, _) => t.isConstOf c

/-- The number of a name that's written in the program. -/
def nameNumber? (e : Expr) : MetaM (Option Nat) := do
  let some (.ctorInfo c) := e.getAppFn.constName?.bind (← getEnv).find? | return none
  return if ← isChoice c.induct then some c.cidx else none

def mkEqRhs (is : Expr) : MetaM Expr := do
  let some (_, _, b) := (← inferType is).eq? | throwError "no equation"
  return b

/-- What a value is made of. -/
def madeOfValue (type v : Expr) : MetaM Expr := do
  let some i ← madeOf? type | throwError "I can't describe yet what a value of this type is made of:{indentExpr type}"

  return mkApp3 (mkConst ``MadeOf.made (madeLevel type)) type i v

def Has.say : Has → MetaM Expr
  | .value _ w said _ => return valueHolder w (← madeOfValue (← inferType said) said)
  | .room a n _ => return roomHolder a n
  | .store S => return storeHolder S
def consHolder (h t : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) holderType h t
def noteHolder (s : Expr) : Expr := mkApp (mkConst ``Holder.note) s
/-- Everybody else who holds something. If functions get called that somebody handed over, then first there's the note that says how much of the stack they may use. -/
def Maker.tail (m : Maker) : Expr :=
  let R := ghostOut holdersType m.R
  m.spare?.elim R fun s => consHolder (noteHolder s) R
def sayAll (has : List Has) (rest : Expr) : MetaM Expr := do return (← has.mapM (·.say)).foldr consHolder rest

def andOf (p q hp hq : Expr) : Expr := mkApp4 (mkConst ``And.intro) p q hp hq
/-- `h : p`, said this way. -/
def saying (p h : Expr) : Expr := mkApp2 (mkConst ``id [0]) p h
def eqOf (type a b : Expr) (u : Level := 1) : Expr := mkApp3 (mkConst ``Eq [u]) type a b

/-- Something like `(Erased.mk a).out` in a claim. What a function gave back can have that in its type, and there it stays. -/
partial def ghostIn? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Erased.out 2 && e.appArg!.isAppOfArity ``Erased.mk 2 && !e.hasLooseBVars then some e else
  if e.isAppOf ``Subtype.val then none else
  match e with
  | .app f a => (ghostIn? f).orElse fun _ => ghostIn? a
  | .lam _ t b _ | .forallE _ t b _ => (ghostIn? t).orElse fun _ => ghostIn? b
  | .letE _ t v b _ => ((ghostIn? t).orElse fun _ => ghostIn? v).orElse fun _ => ghostIn? b
  | .mdata _ b | .proj _ _ b => ghostIn? b
  | _ => none

/-- Every one of those. -/
partial def ghostsIn (e : Expr) : Array Expr := (go e).run (#[], {}) |>.run.2.1
where go (e : Expr) : StateM (Array Expr × ExprSet) Unit := do
  if (← get).2.contains e || e.isAtomic then return
  modify fun (out, seen) => (out, seen.insert e)
  if e.isAppOfArity ``Erased.out 2 && e.appArg!.isAppOfArity ``Erased.mk 2 && !e.hasLooseBVars then modify fun (out, seen) => (out.push e, seen)
  if e.isAppOf ``Subtype.val then return
  match e with
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; go b
  | .letE _ t v b _ => go t; go v; go b
  | .mdata _ b | .proj _ _ b => go b
  | _ => return
/-- The one to say in another way first: no other one's type speaks of it. -/
def firstGhost? (p : Expr) : Option Expr := do
  let first ← ghostIn? p
  if (first.getArg! 0).isConst then
    let all := ghostsIn p
    let mut g := first
    for _ in [0:all.size] do
      let some later := all.find? (fun x => x != g && ((x.getArg! 0).find? (· == g)).isSome) | break
      g := later
    return g
  return first

/-- `x`, for someone who wants to hear about `(Erased.mk a).out` in its type, and not about `a`. -/
partial def alongTo (type x : Expr) : MetaM Expr := do
  let some g := firstGhost? type | return x
  let T := Expr.lam `z (g.getArg! 0) ((type.replace fun x => if x == g then some (.fvar ⟨`ghost⟩) else none).abstract #[.fvar ⟨`ghost⟩]) .default
  let a := g.appArg!.appArg!
  return mkApp4 (mkConst ``Erased.along) (g.getArg! 0) T a (← alongTo (T.beta #[a]) x)
/-- What that was at first, and the proof that it's still the same. -/
partial def alongFrom (x : Expr) : MetaM (Expr × Expr) := do
  if x.isAppOfArity ``Erased.along 4 then
    let (root, is) ← alongFrom x.appArg!
    return (root, ← mkHEqTrans (mkApp4 (mkConst ``Erased.along_same) (x.getArg! 0) (x.getArg! 1) (x.getArg! 2) x.appArg!) is)
  return (x, ← mkHEqRefl x)

/-- The proofs in `p` that are about `g`, and what they prove. In front of those come the values whose type speaks of `g`. -/
partial def thingsAbout (g p : Expr) : MetaM (Array (Expr × Expr) × Array (Expr × Expr)) := do return (← (visit p).run ({}, #[], #[])).2.2
where visit (e : Expr) : StateT (ExprSet × Array (Expr × Expr) × Array (Expr × Expr)) MetaM Unit := do
  if (← get).1.contains e || e.isAtomic || e.isAppOf ``Subtype.val then return
  modify fun (seen, found) => (seen.insert e, found)
  match e with
  | .app .. =>
    visit e.getAppFn
    for a in e.getAppArgs do
      if a.isAppOfArity ``Erased.along 4 && !a.hasLooseBVars then
        let t := (a.getArg! 1).beta #[ghostOut (a.getArg! 0) (ghost (a.getArg! 0) (a.getArg! 2))]
        if (t.find? (· == g)).isSome && !(← get).2.1.any (·.1 == a) then modify fun (seen, values, proofs) => (seen, values.push (a, t), proofs)
      else if ← pure (!a.hasLooseBVars && !a.isSort) <&&> isProof a then
        let t ← instantiateMVars (← inferType a)
        visit t
        if (t.find? (· == g)).isSome && !(← get).2.2.any (·.1 == a) then modify fun (seen, values, proofs) => (seen, values, proofs.push (a, t))
      else visit a
  | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
  | .letE _ t v b _ => visit t; visit v; visit b
  | .mdata _ b | .proj _ _ b => visit b
  | _ => return

/-- `z ↦ p` with `z` in the place of `g`. A proof in `p` that's about `g` has to be about `z` then, so `p` gets said for every such proof. The same goes for a value whose type speaks of `g`: it's said for each one that's the same value. The other two are those values and those proofs.

**Math:** z ↦ ∀ x′ = x, ∀ h : q(z, x′), p(z, x′, h)

**English:** The same thing about any z, whichever proof there is that z is one of those that `p` speaks of. -/
def motiveOf (p g : Expr) : MetaM (Expr × Array (Expr × Expr) × Array (Expr × Expr)) := do
  let abstractGhost (e : Expr) : Expr :=
    (e.replace fun x => if x == g then some (.fvar ⟨`ghost⟩) else if x.isAppOf ``Subtype.val then some x else none).abstract #[.fvar ⟨`ghost⟩]
  let (values, proofs) ← thingsAbout g p
  let α := g.getArg! 0
  let rec say (i : Nat) (xs : Array Expr) (all : Array Expr) : Nat → MetaM Expr
    | 0 => do
      let other (e : Expr) : Expr := e.replace fun x => values.findIdx? (·.1 == x) |>.bind (xs[·]?)
      withLocalDeclsDND (proofs.map fun (_, t) => (`h, other t)) fun hs => do
        mkForallFVars (all ++ hs) (p.replace fun x => (proofs.findIdx? (·.1 == x) |>.map (hs[·]!)).orElse fun _ => values.findIdx? (·.1 == x) |>.bind (xs[·]?))
    | n + 1 => do
      let (x, t) := values[i]!
      withLocalDeclD `x t fun x' => do withLocalDeclD `same (← mkHEq x' (← alongFrom x).1) fun same => say (i + 1) (xs.push x') (all ++ #[x', same]) n
  return (.lam `z α (abstractGhost (← say 0 #[] #[] values.size)) .default, values, proofs)

/-- `p` is what such a claim says for one z. This proves it from a proof of what comes behind, for the values that `other` gives and for any proofs. -/
partial def forThings (p : Expr) (values proofs : Nat) (other : Nat → Expr → Expr → MetaM Expr) (k : Expr → MetaM Expr) : MetaM Expr := go p values #[] #[]
where
  go (p : Expr) (n : Nat) (xs hs : Array Expr) : MetaM Expr := do
    if n > 0 then
      let .forallE m t b _ := p | throwError "I didn't expect this:{indentExpr p}"
      return ← withLocalDeclD m t fun x => do
        let .forallE m t b _ := b.instantiate1 x | throwError "I didn't expect this:{indentExpr p}"
        withLocalDeclD m t fun h => do mkLambdaFVars #[x, h] (← go (b.instantiate1 h) (n - 1) (xs.push x) (hs.push h))
    -- All of them at once first, and then one after the other.
    let there ← (xs.zip hs).mapIdxM fun i (x, h) => do other i (← inferType x) ((← inferType h).appArg!)
    let mut out ← plain (p.replaceFVars xs there) proofs
    for i in [0:xs.size] do
      let q ← mkLambdaFVars #[xs[i]!] (p.replaceFVars xs[i + 1:].toArray there[i + 1:].toArray)
      let same ← mkHEqTrans hs[i]! (← mkHEqSymm (← alongFrom there[i]!).2)
      out := mkAppN (mkConst ``LeanLean.of_heq) #[← inferType xs[i]!, q, there[i]!, xs[i]!, out, same]
    return out
  -- Two proofs of the same are the same, so it doesn't matter which one it was.
  plain (p : Expr) : Nat → MetaM Expr
    | 0 => k p
    | i + 1 => do
      let .forallE n t b _ := p | throwError "I didn't expect this:{indentExpr p}"
      withLocalDeclD n t fun x => do mkLambdaFVars #[x] (← plain (b.instantiate1 x) i)

/-- `p`, from a proof of the same with `a` in the place of every `(Erased.mk a).out`. -/
partial def intoGhosts (p : Expr) (h : Expr) : MetaM Expr := do
  match p with
  | .app (.app (.const ``And _) a) b =>
    if let .app (.app (.app (.app (.const ``And.intro _) _) _) ha) hb := h then return andOf a b (← intoGhosts a ha) (← intoGhosts b hb)
  | _ => pure ()
  let some g := firstGhost? p | return h
  let (α, a) := (g.getArg! 0, g.appArg!.appArg!)
  let (q, values, proofs) ← motiveOf p g
  let h ← forThings (q.beta #[a]) values.size proofs.size (fun _ => alongTo) fun p => intoGhosts p h
  let given ← values.flatMapM fun (x, _) => return #[x, (← alongFrom x).2]
  return mkAppN (mkApp4 (mkConst ``Erased.into (ghostLevel α)) α q a h) (given ++ proofs.map (·.1))

/-- The same the other way, for one of them. -/
partial def outOfGhost (p h g : Expr) : MetaM (Expr × Expr) := do
  let (α, a) := (g.getArg! 0, g.appArg!.appArg!)
  let (q, values, proofs) ← motiveOf p g
  let mut h := h
  if values.size + proofs.size > 0 then
    let h' := h
    h ← forThings (q.beta #[g]) values.size proofs.size (fun i _ _ => return values[i]!.1) fun _ => return h'
  let mut now := q.beta #[a]
  h := mkApp4 (mkConst ``Erased.outOf (ghostLevel α)) α q a h
  for (x, _) in values do
    let .forallE _ t b _ := now | throwError "I didn't expect this:{indentExpr now}"
    let x' ← alongTo t (← alongFrom x).1
    let same := (← alongFrom x').2
    now := (b.instantiate1 x').bindingBody!.instantiate1 same
    h := mkApp2 h x' same
  for (x, t) in proofs do
    let x' := (← outOfGhost t x g).2
    now := now.bindingBody!.instantiate1 x'
    h := mkApp h x'
  return (now, h)
/-- `h` is a proof of `p`, and this gives back what's left without ghosts, with a proof of that. -/
partial def outOfGhosts (p h : Expr) : MetaM (Expr × Expr) := do
  let some g := firstGhost? p | return (p, h)
  let (p, h) ← outOfGhost p h g
  outOfGhosts p h

/-- Give something a name, and go on. -/
def naming (n : Name) (type v : Expr) (k : Expr → MakeM Expr) : MakeM Expr := do
  withLetDecl (← mkFreshUserName n) type v fun x => onlyOurs do mkLetFVars #[x] (usedLetOnly := false) (← k x)
/-- The same for something that's only there for the proofs. The machine never sees it, so the name isn't in the function that comes out. -/
def imagining (n : Name) (type v : Expr) (k : Expr → MakeM Expr) : MakeM Expr := do
  withLetDecl (← mkFreshUserName n) type v fun x => onlyOurs do return (← instantiateMVars (← k x)).replaceFVar x v
/-- The world after a step in `ST`, still as a part of what that step gave back. -/
def worldIn? (e : Expr) : Option Expr := e.find? fun
  | .proj ``ST.Out 1 b => !b.hasLooseBVars
  | e => e.isAppOfArity ``ST.Out.state 3 && !e.hasLooseBVars
/-- That gets a name of its own, because nobody needs the value for it. -/
def worldApart (cur : Expr) (k : Option Expr → MakeM Expr) : MakeM Expr := do
  let some w := worldIn? cur | k none
  imagining `world (← inferType w) w fun x => k (some (cur.replace fun e => if e == w then some x else none))
/-- The same for a proof. -/
def noting (p h : Expr) (k : Expr → MakeM Expr) : MakeM Expr := naming `h p h k

/-- The same for a number that's only there for the proofs, and `is` says something about it. While it's being written, nobody can look into it, and that saves `omega` a lot of work. -/
def unseen (v : Expr) (is : Expr → MakeM (Expr × Expr)) (k : Expr → MakeM Expr) : MakeM Expr := do
  withLocalDeclD (← mkFreshUserName `n) natType fun x => do
    let (p, h) ← is x
    withLocalDeclD (← mkFreshUserName `h) p fun hx => do
      return (← instantiateMVars (← k x)).replaceFVars #[x, hx] #[v, h]

/-- A note about such a number. -/
def knowing (p h : Expr) (k : MakeM Expr) : MakeM Expr := do
  withLocalDeclD (← mkFreshUserName `h) p fun x => do return (← instantiateMVars (← k)).replaceFVar x h

/-- Two numbers that get multiplied in `p`, and neither of them is clear. -/
partial def multiplied (p : Expr) : List (Expr × Expr) := go p []
where
  clear (e : Expr) : Bool := (e.nat? <|> e.rawNatLit?).isSome || e.isAppOf ``HPow.hPow || e.hasLooseBVars
  go (e : Expr) (out : List (Expr × Expr)) : List (Expr × Expr) := match e with
    | .app .. =>
      let out := e.getAppArgs.foldl (fun out x => go x out) out
      match e.getAppFnArgs with
      | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) => if clear a || clear b || out.contains (a, b) then out else (a, b) :: out
      | _ => out
    | .mdata _ e | .proj _ _ e => go e out
    | _ => out

/-- What gets divided by a number that isn't clear, in `p`, and what to know about that. -/
partial def divided (p : Expr) : List (Expr × Expr × Name) := (go p).run [] |>.2
where
  go (e : Expr) : StateM (List (Expr × Expr × Name)) Unit := do
    match e with
    | .app .. =>
      match e.getAppFnArgs with
      | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, a, b]) => note a b ``Nat.div_le_self
      | (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) => note a b ``mod_most
      | _ => pure ()
      e.getAppArgs.forM go
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()
  note (a b : Expr) (thm : Name) : StateM (List (Expr × Expr × Name)) Unit := do
    unless a.hasLooseBVars || b.hasLooseBVars || (b.nat? <|> b.rawNatLit?).isSome || (← get).any (fun (a', b', t) => a' == a && b' == b && t == thm) do modify ((a, b, thm) :: ·)

/-- How big the letters and the smaller numbers in `e` can get, with the proofs. -/
def plainSizes (e : Expr) : List (Expr × Expr) := (plainNumbers #[] e).toList.map fun n =>
  let c := n.appFn!.constName!.getPrefix
  let most := if c == ``UInt16 then 65536 else 4294967296
  (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) n (mkNatLit most), mkApp (mkConst (if c == ``Char then ``char_small else c ++ `toNat_lt)) n.appArg!)

/-- Do this without looking at what those are, or at where a word came from. -/
def withTypesOnly {α : Type} (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  for d in lctx do
    if (← onlyItsType d) || d.value?.any (fun v => [``Pool.get, ``Bits.get, ``Choice.named, ``Along.named, ``boolBy].any (v.isAppOf ·)) then
      lctx := lctx.modifyLocalDecl d.fvarId fun d => .cdecl d.index d.fvarId d.userName d.type .default d.kind
  withLCtx lctx (← getLocalInstances) k

/-- The numbers that `e` speaks of. In `f x + 2 * y < 5` that's `f x` and `y`. -/
partial def numbersIn (e : Expr) : StateT (Std.HashSet Expr) MetaM Unit := do
  match e with
  | .mdata _ e => numbersIn e
  | .forallE _ p q _ => unless q.hasLooseBVars do numbersIn p; numbersIn q
  | .lit _ => return
  | .fvar x =>
    if (← get).contains e then return
    modify (·.insert e)
    if let some v := (← x.getDecl).value? then numbersIn v
  | _ =>
    if (e.nat? <|> e.rawNatLit?).isSome then return
    let .const f _ := e.getAppFn | modify (·.insert e)
    if through.contains f then for a in e.getAppArgs do unless ← (isType a <&&> return !(← isProp a)) <||> isInstance a do numbersIn a
    else modify (·.insert e)
where
  isInstance (a : Expr) : MetaM Bool := do return a.getAppFn.constName?.any fun c => c.isStr && c.getString!.startsWith "inst"
  through : NameSet := .ofList [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Not, ``And, ``Or, ``Iff, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``HAnd.hAnd, ``HShiftRight.hShiftRight,
    ``HShiftLeft.hShiftLeft, ``Nat.succ, ``Nat.cast, ``NatCast.natCast, ``Int.toNat, ``Int.natAbs, ``Max.max, ``Min.min, ``BitVec.toNat, ``BitVec.ofNat, ``UInt64.toNat, ``UInt64.toBitVec, ``UInt64.ofBitVec, ``UInt8.toNat,
    ``UInt16.toNat, ``UInt32.toNat, ``Fin.val, ``noted, ``Decidable.decide, ``ite, ``Neg.neg, ``Int.ofNat, ``IntCast.intCast]

/-- Has somebody given C for this function, for any kind of computer? -/
def isC (env : Environment) (c : Name) : Bool := [x86, arm].any fun b => (b.callee? env c).any (·.isC)

/-- Functions that could go right where they're used, but there aren't enough registers for that. So they get called. -/
initialize setApart : IO.Ref NameSet ← IO.mkRef {}
/-- The names of the functions that are being written right now. What they call can't have those. -/
initialize inWork : IO.Ref NameSet ← IO.mkRef {}
/-- Does this function get called, and not written out where it's used? -/
def getsCalled (c : Name) : CoreM Bool := return (← callsItself c) || Lean.Compiler.hasNoInlineAttribute (← getEnv) c || (← setApart.get).contains c

/-- The functions in `f` that don't have to be written out where they're used: the ones that call at least two others, or with `often` the ones that call at least one and are there more than once. -/
partial def callers (f : Name) (often : Bool := false) : MetaM NameSet := do
  let env ← getEnv
  -- What it says, before Lean worked out why it stops.
  let some v := ((Elab.Structural.eqnInfoExt.find? env f).map (·.value) <|> (Elab.WF.eqnInfoExt.find? env f).map (·.value) <|> (← getConstInfo f).value?) | return {}
  let mut out : NameSet := {}
  if often then
    let times ← IO.mkRef ({} : NameMap Nat)
    discard <| Meta.transform v (pre := fun e => do
      if e.isApp then if let .const c _ := (← unfolded e).getAppFn then times.modify fun t => t.insert c ((t.find? c).getD 0 + 1)
      return .continue)
    for (c, n) in ← times.get do if n ≥ 2 && c != f then if ← (loops c).run' {} then if ← plain c then out := out.insert c
    return out
  for c in v.getUsedConstants do if c != f then if (← calls c) ≥ 2 then if ← plain c then out := out.insert c
  return out
where
  /-- `n ^ k` is `Int.pow n k`, for example. -/
  unfolded (e : Expr) : MetaM Expr := do
    let some e' ← withReducibleAndInstances <| unfoldProjInst? e | return e
    unfolded e'.headBeta
  /-- Does it get to a function that calls itself, also through the likes of `n ^ k`? -/
  loops (c : Name) : StateT NameSet MetaM Bool := do
    if (← get).contains c then return false
    modify (·.insert c)
    if ← callsItself c then return true
    let some (.defnInfo d) := (← getEnv).find? c | return false
    if (← getProjectionFnInfo? c).isSome then return false
    d.value.getUsedConstants.anyM loops
  /-- How many functions that call themselves does it get to, without going into those? -/
  calls (c : Name) : MetaM Nat := do
    let env ← getEnv
    if ← callsItself c then return 1
    let some (.defnInfo d) := env.find? c | return 0
    if (← isInstance c) || (← getProjectionFnInfo? c).isSome then return 0
    let mut n := 0
    for c' in d.value.getUsedConstants do if c' != c then n := n + min 1 (← calls c')
    return n
  /-- Does it go from values to a value? -/
  plain (c : Name) : MetaM Bool := do
    let info ← getConstInfo c
    -- That's only another way to look at what's in the register.
    if c == ``USize.toNat then return false
    if (← getsCalled c) || !info.levelParams.isEmpty || !(info matches .defnInfo _) || (← isReducible c) || (← isInstance c) then return false
    forallTelescope info.type fun xs r => do
      let isData (t : Expr) : MetaM Bool := do
        let t ← whnfR t
        return !t.isForall && !t.isSort && !(← isProp t) && (← isClass? t).isNone
      return !xs.isEmpty && (← isData r) && (← xs.allM fun x => do isData (← inferType x))

/-- What's been asked about numbers and has no answer that anybody could see. -/
initialize unclear : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}
/-- What couldn't be proved from these notes. -/
initialize unproved : IO.Ref (Std.HashSet (Expr × List Expr)) ← IO.mkRef {}

/-- Prove something about numbers from the facts about the same numbers. In a long function there are a hundred others, and `omega` would go through all of them, for every question. -/
def fromNear? (p : Expr) (facts : List (Expr × Expr)) (without : Array Expr) (all : Bool := false) : MetaM (Option Expr) := do
  let numbers (e : Expr) : MetaM (Std.HashSet Expr) := return (← (numbersIn e).run {}).2
  let yesOrNo (q : Expr) : Bool := let q := if q.isAppOfArity ``Not 1 then q.appArg! else q; q.isAppOfArity ``Eq 3 && (q.getArg! 0).isConstOf ``Bool
  let mut left := #[]
  -- What was left of the pool before it was last written down that there's enough doesn't matter any more.
  let since := (← getLCtx).foldl (init := 0) fun i d => if d.userName.eraseMacroScopes == `enough then d.index else i
  for d in ← getLCtx do
    if d.isImplementationDetail || without.contains d.toExpr then continue
    unless ← isProp d.type do continue
    let type ← instantiateMVars d.type
    if type == p then return d.toExpr
    -- Or the answer to it has a name by now.
    if yesOrNo p && yesOrNo type && type.getAppFn == p.getAppFn then if ← withReducible (isDefEq type p) then return some (saying p d.toExpr)
    if d.index < since && (type.find? (·.isConstOf ``Piece.left)).isSome then continue
    left := left.push (d.toExpr, ← numbers type)
  let mut known ← numbers p
  for (q, _) in facts do known := known.insertMany (← numbers q)
  let mut near := #[]
  if all then (near, left) := (left.map (·.1), #[])
  repeat
    let (more, others) := left.partition fun (_, l) => l.any known.contains
    if more.isEmpty then break
    near := near ++ more.map (·.1)
    left := others
    for (_, l) in more do known := known.insertMany l
  let asked := (p, facts.map (·.1) ++ (← near.toList.mapM fun h => do instantiateMVars (← inferType h)))
  if (← unproved.get).contains asked then return none
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let mut goal := g.mvarId!
  for (q, h) in facts do goal := (← (← goal.assert `h q h).intro1).2
  let old := (← getLCtx)
  if let some last ← goal.falseOrByContra then last.withContext do
    let type ← last.getType
    let g' ← mkFreshExprSyntheticOpaqueMVar type
    let new := (← getLocalHyps).filter fun h => !old.contains h.fvarId!
    try Elab.Tactic.Omega.omega (near ++ new).toList g'.mvarId! {}
    catch e =>
      unless e.isInterrupt do unproved.modify (·.insert asked)
      throw e
    let proof ← instantiateMVars g'
    -- `omega` looks up what a number with a name is.
    let mut parts : Std.HashMap FVarId Expr := {}
    for d in ← getLCtx do
      if let some v := d.value? then if d.type.isConstOf ``Nat || d.type.isConstOf ``Int then parts := parts.insert d.fvarId (instead parts v)
    let some h ← namedAs (← IO.mkRef { parts }) (← mkAuxDeclName `_proof) (← instantiateMVars type) proof | last.assign (← mkAuxTheorem type proof (zetaDelta := true))
    last.assign h
  return some (← instantiateMVars g)

/-- A function that nobody proved to end calls itself with a limit that's one less. In numbers, `(Limit.mk k).calls` is `k`. -/
partial def plainLimit (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity `LeanLean.Limit.calls 1 && e.appArg!.isAppOfArity `LeanLean.Limit.mk 1 then some (plainLimit e.appArg!.appArg!) else none

/-- Prove something about numbers from what's been noted. -/
partial def byNumbers? (p : Expr) (without : Array Expr := #[]) : MetaM (Option Expr) := do
  let p := plainLimit (← instantiateMVars p).headBeta
  if let some h := usizeFits? p then return some h
  -- A part of a structure that's written out is that part.
  let env ← getEnv
  let part? (e : Expr) : Option Expr := match e with
    | .proj _ i b => match b.getAppFn.constName?.bind env.find? with | some (.ctorInfo c) => b.getAppArgs[c.numParams + i]? | _ => none
    | _ => none
  if (p.find? fun e => (part? e).isSome).isSome then
    let p' ← Core.transform p (pre := fun e => return match part? e with | some e' => .visit e' | none => .continue)
    return (← byNumbers? p' without).map (saying p)
  -- Where every number is written out, the answer doesn't depend on what's been noted.
  if !p.hasFVar && !p.hasMVar then if let (c, #[.const ``Nat _, _, _, _]) := p.getAppFnArgs then if c == ``LT.lt || c == ``LE.le then
    if (← whnf (← mkDecide p)).isConstOf ``true then return some (← mkDecideProof p)
  let go (facts : List (Expr × Expr)) : MetaM (Option Expr) := withTypesOnly do
    if let some h ← tryCatchRuntimeEx (fromNear? p facts without) fun e => if e.isInterrupt then throw e else return none then return some h
    -- Maybe it never gets here, and then two others can say so. But don't look at all of them again for the same question.
    let key := facts.foldl (fun p (q, _) => mkApp p q) p
    if (← unclear.get).contains key then return none
    -- If it does work out, the same question gets the same answer the next time. Otherwise a number could go into a box because nobody knows how large it is, and out again because somebody does, for ever.
    unclear.modify (·.insert key)
    let h ← fromNear? p facts without (all := true)
    if h.isSome then unclear.modify (·.erase key)
    return h
  -- With large numbers around, Lean can also get lost.
  let try_ (facts : List (Expr × Expr)) : MetaM (Option Expr) := tryCatchRuntimeEx (go facts) fun e => if e.isInterrupt then throw e else return none
  -- `omega` doesn't know much about dividing by a number that isn't clear.
  let facts ← (divided p).mapM fun (a, b, thm) => do let h := mkApp2 (mkConst thm) a b; return (← inferType h, h)
  -- Nor how big the number of a letter can get.
  let facts := plainSizes p ++ facts
  if let some h ← try_ facts then return some h
  -- And nothing about multiplying two of those. Two numbers that are up to 2³¹ still fit in a word together, and that's what comes up in an `Int`.
  let mut more := []
  for (a, b) in multiplied p do
    let most := mkNatLit (2 ^ 31)
    if let some ha ← byNumbers? (← mkAppM ``LE.le #[a, most]) without then if let some hb ← byNumbers? (← mkAppM ``LE.le #[b, most]) without then
      let h ← mkAppM ``mul_most #[ha, hb]
      more := (← inferType h, h) :: more
  if more.isEmpty then return none
  try_ (facts ++ more)
/-- Does it get smaller? That can be about a `UInt64` too, like in `m / 10`, and then it's what its `toNat` says. -/
def smaller? (p : Expr) (without : Array Expr := #[]) : MetaM (Option Expr) := do
  if let some h ← byNumbers? p without then return some h
  -- Only what's been asked about such numbers can help. The rest, about a whole pool, would be in the way.
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || without.contains d.toExpr || (d.type.find? (·.isConstOf ``UInt64)).isNone then continue
    if (← (collectFVars {} d.type).fvarIds.anyM (·.isLetVar)) then continue
    if (← isProp d.type) && (← d.type.numObjs) ≤ 60 then facts := facts.push d.toExpr
  let goal ← facts.foldrM (fun h p => do mkArrow (← inferType h) p) p
  let xs := (collectFVars {} goal).fvarIds.map mkFVar
  if ← xs.anyM (·.fvarId!.isLetVar) then return none
  let all ← mkForallFVars xs goal
  if all.hasFVar then return none
  let go : MetaM (Option Expr) := withLCtx {} {} do
    let g ← mkFreshExprMVar all
    let (rest, _) ← Elab.runTactic g.mvarId!
      (← `(tactic| (intros; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat] at *; omega)))
    if rest.isEmpty then return some (← instantiateMVars g) else return none
  return (← tryCatchRuntimeEx go fun e => if e.isInterrupt then throw e else return none).map (mkAppN · (xs ++ facts))
def byNumbers (p : Expr) : MetaM Expr := do
  let some h ← byNumbers? p | throwError "I can't see that this holds:{indentExpr p}"
  return h

def ltOf (a b : Expr) : MetaM Expr := do
  if (← inferType a).isAppOfArity ``Id 1 then if (← withoutId (← inferType a)).isConstOf ``Nat then return mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b
  mkAppM ``LT.lt #[a, b]
def leOf (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def addOf (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

/-! ## Numbers of any size

A `Nat` that's below 2⁶³ goes in a word, and a bigger one has a block of its own. So a `Nat` is a value like any other. But if it's clear that a number is small, it can be worked out in a register, and that's a lot faster. -/

/-- A number that's written in the program. -/
def numeral? (e : Expr) : Option Nat := if e.isConstOf ``Nat.zero then some 0 else e.nat? <|> e.rawNatLit?

/-- A number of a few bytes that's clear already, like `'A'.val - 'a'.val`. It's worked out one step at a time, because Lean itself can lose its way in there. -/
partial def closedNumber? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let bits := fun (t : Expr) => [(``UInt8, 8), (``UInt16, 16), (``UInt32, 32), (``UInt64, 64)].find? (t.isConstOf ·.1) |>.map (·.2)
  match e.getAppFnArgs with
  | (``Char.val, #[c]) => return (← getCharValue? c).map (·.toNat)
  | (``OfNat.ofNat, #[t, n, _]) => return do let k ← n.rawNatLit?; let b ← bits t; pure (k % 2 ^ b)
  | (op, #[t, _, _, _, a, b]) =>
    unless [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].contains op do return none
    let some w := bits t | return none
    let some x ← closedNumber? a | return none
    let some y ← closedNumber? b | return none
    return some ((if op == ``HAdd.hAdd then x + y else if op == ``HMul.hMul then x * y else 2 ^ w + x - y) % 2 ^ w)
  | _ => return none

/-- `e`, with every such number written out. -/
def withNumbers (e : Expr) : MetaM Expr := Meta.transform e fun x => do
  unless x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``HSub.hSub 6 || x.isAppOfArity ``HMul.hMul 6 do return .continue
  let some n ← closedNumber? x | return .continue
  return .done (← mkNumeral (x.getArg! 0) n)

/-- `a + b`, `a - b`, `a * b`, `a / b`, `a % b`, `a &&& b`, `a ||| b` or `a ^^^ b`, and the pool's function for that. -/
def natOp? (e : Expr) : Option (Name × Expr × Expr) := match e.getAppFnArgs with
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) => some (``addNat, a, b)
  | (``HSub.hSub, #[.const ``Nat _, _, _, _, a, b]) => some (``subNat, a, b)
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) => some (``mulNat, a, b)
  | (``HDiv.hDiv, #[.const ``Nat _, _, _, _, a, b]) => some (``divNat, a, b)
  | (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) => some (``modNat, a, b)
  | (``HAnd.hAnd, #[.const ``Nat _, _, _, _, a, b]) => some (``andNat, a, b)
  | (``HOr.hOr, #[.const ``Nat _, _, _, _, a, b]) => some (``orNat, a, b)
  | (``HXor.hXor, #[.const ``Nat _, _, _, _, a, b]) => some (``xorNat, a, b)
  | _ => none

/-- What's been found out about numbers, for each point of a function. The last thing that's known there says which point it is. -/
initialize lowSeen : IO.Ref (Std.HashMap (Expr × Nat × Option FVarId) Bool) ← IO.mkRef {}

/-- `e < 2 ^ bits` -/
def below (e : Expr) (bits : Nat) : MetaM Expr := do ltOf e (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit bits])

/-- `omega` takes long to see that nothing is known about how large a number can get, and that's the usual answer when a width is an argument. So this looks first whether there's any limit at all. It says yes if it isn't sure.

**Math:** the smallest set B of numbers with: if a note says s ≤ t, s < t or s = t, and everything in t is in B, then so is everything in s -/
partial def mayHaveLimit (e : Expr) : MetaM Bool := do
  -- What's known: for each note, what gets a limit from it, and what has to have one for that.
  let mut rules : Array (Array Expr × Array Expr) := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← isProp d.type then rules := rules ++ (← notes (← instantiateMVars d.type))
  let mut limited : Std.HashSet Expr := {}
  let mut more := true
  while more do
    more := false
    let mut rest := #[]
    for (these, those) in rules do
      if ← those.allM (has limited) then
        limited := these.foldl (·.insert ·) limited
        more := true
      else rest := rest.push (these, those)
    rules := rest
  has limited e
where
  num (e : Expr) : Option (Name × Expr × Expr) := match e.getAppFnArgs with
    | (c, #[_, _, _, _, a, b]) => if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].contains c then some (c, a, b) else none
    | _ => none
  /-- `x`, for `⟨⟨x, h⟩⟩.toNat`. -/
  inside (e : Expr) : Expr := match e.getAppFnArgs with
    | (``BitVec.toNat, #[_, x]) | (``Fin.val, #[_, x]) | (``BitVec.toFin, #[_, x]) => made x e
    | _ => match e with
      | .proj ``BitVec _ x | .proj ``Fin _ x => made x e
      | _ => e
  made (x e : Expr) : Expr :=
    let x := if x.isAppOf ``BitVec.toFin || x.isProj then inside x else x
    if x.isAppOfArity ``BitVec.ofFin 2 || x.isAppOfArity ``BitVec.ofNatLT 3 then (if x.isAppOfArity ``BitVec.ofFin 2 then made x.appArg! x.appArg! else x.appFn!.appArg!) else if x.isAppOfArity ``Fin.mk 3 then x.appFn!.appArg! else e
  has (limited : Std.HashSet Expr) (e : Expr) : MetaM Bool := do
    let e := (inside e.consumeMData).consumeMData
    if limited.contains e || (numeral? e).isSome then return true
    match num e with
    | some (``HAdd.hAdd, a, b) | some (``HMul.hMul, a, b) => has limited a <&&> has limited b
    | some (``HMod.hMod, a, b) => has limited a <||> has limited b
    | some (_, a, _) => has limited a
    | none => match e with
      | .fvar x => match ← x.getValue? with | some v => has limited v | none => return false
      -- A power of a number that isn't written there, or something of a width that isn't.
      | _ => match e.getAppFnArgs with
        | (``HPow.hPow, #[_, _, _, _, _, k]) => return (numeral? k).isSome
        | (``BitVec.toNat, #[w, _]) => return (numeral? w).isSome
        | (c, _) => return c != ``powOver
  /-- Every number that's a part of it. -/
  parts (e : Expr) (out : Array Expr := #[]) : Array Expr :=
    let e := (inside e.consumeMData).consumeMData
    match num e with
    | some (_, a, b) => parts b (parts a (out.push e))
    | none => out.push e
  notes (p : Expr) : MetaM (Array (Array Expr × Array Expr)) := do
    let p := p.consumeMData.headBeta
    let below (a b : Expr) := #[(parts a, #[b])]
    match p.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) | (``GE.ge, #[_, _, b, a]) => return below a b
    | (``Eq, #[_, a, b]) => return below a b ++ below b a
    -- What isn't so says it the other way around. Then all of it counts.
    | (``Not, #[a]) => match a.getAppFnArgs with
      | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) => return below b a
      | (``Eq, #[_, a, b]) => return below a b ++ below b a
      | _ => return (← notes a) ++ (← both a)
    | (``Ne, #[_, a, b]) => return below a b ++ below b a
    | (``And, #[a, b]) | (``Or, #[a, b]) => return (← notes a) ++ (← notes b)
    | (``Iff, #[a, b]) => return (← notes a) ++ (← both a) ++ (← notes b) ++ (← both b)
    | _ => match p with
      | .forallE _ a b _ => if a.hasLooseBVars || b.hasLooseBVars then return #[] else return (← notes a) ++ (← both a) ++ (← notes b)
      | _ => return #[]
  both (p : Expr) : MetaM (Array (Array Expr × Array Expr)) := do
    let p := p.consumeMData.headBeta
    match p.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) | (``GE.ge, #[_, _, b, a]) => return #[(parts b, #[a])]
    | (``Not, #[a]) => notes a
    | (``And, #[a, b]) | (``Or, #[a, b]) => return (← both a) ++ (← both b)
    | _ => notes p

/-- Is `e` below 2 ^ `bits` for sure? -/
def isBelow (e : Expr) (bits : Nat) : MetaM Bool := do
  if let some k := numeral? e then return k < 2 ^ bits
  let ctx ← getLCtx
  let key := (e, bits, if ctx.isEmpty then none else ctx.lastDecl.map (·.fvarId))
  if let some b := (← lowSeen.get)[key]? then return b
  let b ← mayHaveLimit e <&&> return (← byNumbers? (← below e bits)).isSome
  lowSeen.modify (·.insert key b)
  return b

/-- Can a register hold this number, and everything on the way to it? -/
partial def goesRaw (e : Expr) (bits : Nat) : MetaM Bool := do
  unless ← isBelow e bits do return false
  let some (_, a, b) := natOp? e | return true
  return (← goesRaw a bits) && (← goesRaw b bits)

/-- Does this number come from ones with a fixed width, like in `x.toNat + 1`, or is it how long something in memory is? Then it's in a register. -/
partial def fromRegisters (e : Expr) : Bool :=
  (numeral? e).isSome || match natOp? e, e.getAppFnArgs with
    | some (_, a, b), _ => fromRegisters a && fromRegisters b
    | _, (``BitVec.toNat, #[w, _]) => (numeral? w).any (· ≤ 64)
    | _, (c, _) => [``UInt64.toNat, ``UInt32.toNat, ``UInt16.toNat, ``UInt8.toNat, ``USize.toNat, ``Char.toNat, ``String.length, ``String.utf8ByteSize, ``Array.size, ``ByteArray.size].contains c

/-- For each function: which of its arguments are only there for the types of others, like the width of a `BitVec`? -/
initialize idleSeen : IO.Ref (Std.HashMap Name (Array Bool)) ← IO.mkRef {}

/-- Does this function use its argument number `i` just once, and not in another function that it makes? -/
def usesOnce (c : Name) (i : Nat) : CoreM Bool := do
  let some (.defnInfo d) := (← getEnv).find? c | return false
  let mut b := d.value
  let mut n := 0
  while b.isLambda do (b, n) := (b.bindingBody!, n + 1)
  return i < n && times b (n - 1 - i) == 1
where
  /-- More than 1 counts as 2. -/
  times (b : Expr) (x : Nat) : Nat := if !b.hasLooseBVar x then 0 else match b with
    | .bvar _ => 1
    | .app f a => min 2 (times f x + times a x)
    | .mdata _ b | .proj _ _ b => times b x
    | _ => 2

/-- Does the code of this function get put in where it's used, instead of a call? -/
def opensUp (c : Name) : CoreM Bool := return ((← getEnv).find? c matches some (.defnInfo _)) && !(← getsCalled c)

mutual

/-- Does the program look at `v` in `e`? If `v` is only in a proof or in a type, it isn't there any more when the program runs. -/
partial def runsWith (v e : Expr) : MetaM Bool := do
  unless mentions v e do return false
  if e == v then return true
  match e with
  | .mdata _ b | .proj _ _ b => runsWith v b
  | .forallE .. => return false
  | .lam n t b _ => withLocalDeclD n t fun x => runsWith v (b.instantiate1 x)
  | .letE n t w b _ => (pure !(← isProp t) <&&> runsWith v w) <||> withLetDecl n t w fun x => runsWith v (b.instantiate1 x)
  | .app .. =>
    -- There can be a hole in it, where the next step was.
    let type? ← observing? (do whnfR (← inferType e))
    if let some type := type? then
      if type.isSort && !type.isProp then return false
      if ← (do try isProp type catch _ => return false) then return false
    let f := e.getAppFn
    let args := e.getAppArgs
    let some c := f.constName? | runsWith v f <||> args.anyM (runsWith v)
    -- What a constructor is for is only in the type.
    if let some (.ctorInfo i) := (← getEnv).find? c then return ← args[i.numParams:].toArray.anyM (runsWith v)
    let idle ← idleIn c
    -- A function that gets called is made for this one type. If `v` is in that type, it gets `v` too.
    let called ← pure ((← getEnv).find? c matches some (.defnInfo _)) <&&> return !(← opensUp c)
    args.zipIdx.anyM fun (a, i) => (pure !(idle[i]?.getD false) <&&> runsWith v a) <||> (pure (called && mentions v a) <&&> do return (← observing? (do whnfR (← inferType a))).any (·.isSort))
  | _ => return false

/-- Which arguments of `c` does nobody look at, once its code is put in? This is only about numbers that are in the type of another argument or of the answer. -/
partial def idleIn (c : Name) : MetaM (Array Bool) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? c | return #[]
  unless ← opensUp c do return #[]
  if let some known := (← idleSeen.get)[c]? then return known
  let idle ← lambdaTelescope d.value fun xs body => do
      let types := (← xs.mapM fun x => inferType x).push (← inferType body)
      xs.zipIdx.mapM fun (x, i) => do
        unless types[i]!.isConstOf ``Nat && types[i + 1:].toArray.any (mentions x) do return false
        return !(← runsWith x body)
  -- What isn't in another file could still get another meaning.
  if (env.getModuleIdxFor? c).isSome then idleSeen.modify (·.insert c idle)
  return idle

end

/-! ## The holders -/

/-- The arguments that something is about when the program runs. Where a question gets decided, there are proofs that speak of everything that was compared, and they aren't there then. -/
def argsThere (e : Expr) : Array Expr :=
  -- Of two values it's a function that says if they're the same, and it speaks of them too. For numbers, the machine goes by the question.
  let rec asked (p : Expr) : Nat → Array Expr
    | 0 => #[p]
    | n + 1 => match p.getAppFnArgs with
      | (``And, #[a, b]) | (``Or, #[a, b]) => asked a n ++ asked b n
      | (``Not, #[a]) => asked a n
      | (``Eq, #[α, _, _]) => if [``Nat, ``Int, ``String, ``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``BitVec].any α.isAppOf then #[p] else #[]
      | _ => #[p]
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Decidable.isTrue | some ``Decidable.isFalse => #[]
  | some ``Decidable.decide => asked (args[0]?.getD e) 20 ++ args[1:].toArray
  | some ``ite | some ``dite => args[1:].toArray
  -- What was asked at first is only there for the proof.
  | some ``askFor => args[3:].toArray
  | some ``Eq.ndrec | some ``Eq.ndrec_symm | some ``Eq.rec => args[3:4].toArray ++ args[6:].toArray
  | _ => args

/-- Does the program still need `v` for `e`? -/
partial def needsIn (v e : Expr) : Bool :=
  mentions v e && (!(e.find? fun x => [``Decidable.isTrue, ``Decidable.isFalse, ``Decidable.decide].any x.isConstOf).isSome || go e)
where go (e : Expr) : Bool := mentions v e && match e with
  | .lam _ _ b _ => go b
  | .letE _ _ x b _ => go x || go b
  | .mdata _ b | .proj _ _ b => go b
  | .app .. => go e.getAppFn || (argsThere e).any go
  | _ => true

namespace Now

def bytes (s : Now) : Expr := poolBytes s.P

/-- `Fine C desk P (these :: … :: R)` -/
def fineFor (s : Now) (has : List Has) : MakeM Expr := do
  let m ← read
  return m.way.fine m.desk s.P (← sayAll has (m.tail))

/-- Put holder number `i` in front. -/
def front (s : Now) (i : Nat) : MakeM Now := do
  if i == 0 then return s
  let m ← read
  let l := s.has.take i
  let a := s.has[i]!
  let r := s.has.drop (i + 1)
  let rest ← sayAll r (m.tail)
  let lE := listOf holderType (← l.mapM (·.say))
  let aE ← a.say
  let has := a :: (l ++ r)
  let perm := mkApp4 (mkConst ``List.perm_middle [0]) holderType aE lE rest
  let old ← sayAll s.has (m.tail)
  let new ← sayAll has (m.tail)
  let fine := mkAppN (mkConst ``Fine.perm) #[mkNatLit 64, m.way.layout, m.way.C, m.desk, s.bytes, old, new, perm, s.fine]
  return { s with has, fine := saying (← s.fineFor has) fine }

/-- Put these in front, in this order. -/
def fronts (s : Now) (is : List Nat) : MakeM Now := do
  let mut s := s
  -- The last one goes first. What was in front of the next one moves one place back each time.
  let mut done : List Nat := []
  for i in is.reverse do
    s ← s.front (i + (done.filter (· > i)).length)
    done := i :: done
  return s

/-- `Erased.mk` of all holders from number `i` on. -/
def rest (s : Now) (i : Nat) : MakeM Expr := do return ghost holdersType (← sayAll (s.has.drop i) ((← read).tail))

def left (s : Now) : MakeM Expr := do return leftOf (← read).desk s.P
def le_refl (e : Expr) : Expr := mkApp (mkConst ``Nat.le_refl) e

def knownFor (s : Now) (v : Expr) : Option Known := s.known.find? (·.v == v)

/-- The proof that somebody holds `v`. -/
def holding (s : Now) (v : Expr) : MakeM Expr := do
  let some i := s.has.findIdx? (fun | .value v' .. => v' == v | _ => false) | throwError "I lost this value:{indentExpr v}"
  let R := (← read).tail
  let mut h := mkApp3 (mkConst ``List.Mem.head [0]) holderType (← s.has[i]!.say) (← sayAll (s.has.drop (i + 1)) R)
  for j in (List.range i).reverse do
    h := mkApp5 (mkConst ``List.Mem.tail [0]) holderType (← s.has[i]!.say) (← s.has[j]!.say) (← sayAll (s.has.drop (j + 1)) R) h
  return h

/-- What's still in a cell: a part of a value that somebody has looked at, and that nobody has got out yet. -/
def closed (s : Now) : List (Known × Piece') :=
  s.known.flatMap fun k => match k.now? with
    | some (_, _, parts) =>
      if s.has.any (fun | .value v .. => v == k.v | _ => false) then parts.toList.filterMap fun p => if p.got || s.has.any (fun | .value v .. => v == p.v | _ => false) then none else some (k, p) else []
    | none => []
/-- `e`, and it says only what's in `args`: everything that got a name on the way is written out. -/
partial def unlet (e : Expr) (args : Array Expr) : MetaM Expr := do
  for x in (collectFVars {} e).fvarIds do
    if args.contains (.fvar x) || .fvar x == libVar then continue
    if let some v ← x.getValue? then return ← unlet (e.replaceFVar (.fvar x) v) args
  return e

/-- What's in the cell of `v`, and in the cells in there. -/
def partsInside (s : Now) (v : Expr) : Array Piece' := Id.run do
  let mut out := #[]
  let mut open_ := #[v]
  while !open_.isEmpty do
    let x := open_.back!
    open_ := open_.pop
    let some { now? := some (_, _, parts), .. } := s.known.find? (·.v == x) | continue
    let new := parts.filter fun p => !p.got && !out.any (·.v == p.v)
    out := out ++ new
    open_ := open_ ++ new.map (·.v)
  return out
def inside (s : Now) (v : Expr) : Array Expr := (s.partsInside v).map (·.v)

/-- Is `v` still in a cell, and is there a word for it in there? Where registers ran out, that cell can be in another one. -/
def isIn (s : Now) (v : Expr) : Bool :=
  s.closed.any fun (_, p) => p.role == .linked && (p.v == v || s.packs && (s.partsInside p.v).any fun p => p.role == .linked && p.v == v)

/-- Is `v` in `e`, or something that's in a cell in the cell of `v`, and nowhere else? This is only for when registers ran out. With `values`, the small numbers in there don't count. -/
def leadsTo (s : Now) (v e : Expr) (values : Bool := false) : Bool :=
  mentions v e || (s.partsInside v).any fun p => !(values && p.role != .linked) && mentions p.v e && !s.has.any (fun | .value v .. => v == p.v | _ => false)

/-- Does the program look at `v` in `e`? Where registers ran out, it's everything that `e` speaks of. A few more values stay then, but it's always clear which cell each of them is in. -/
def looks (s : Now) (v e : Expr) : MetaM Bool := if s.packs then return mentions v e else runsWith v e

/-- The same for something that can still be in a cell in the cell of `v`. -/
def reaches (s : Now) (v e : Expr) : MetaM Bool := if s.packs then return s.leadsTo v e else runsWith v e

/-- When something comes out of the cell of `k`, for a step that's about `e`: which of the others are in the cell of yet another one too? They don't have to be in a register now, because they can come out of there again. -/
def spare (s : Now) (k e : Expr) (args : Array Expr) (h : Has) : Bool := s.packs && match h with
  | .value v _ _ false => v != k && !args.contains v && !mentions v e && s.has.any fun | .value u .. => u != v && (s.partsInside u).any (fun p => p.role == .linked && p.v == v) | _ => false
  | _ => false

/-- What's known about the others. -/
def knownBut (s : Now) (v : Expr) : List Known := if s.packs then s.known.filter (·.v != v) else s.known

/-- Which of the values that are in a register does `e` need, if as few as possible stay? Something that it needs can be in two cells at once, and then one of those is enough: the one with the most in it that's needed. But what came in as an argument stays in its register anyway, so that comes first. -/
def keepers (s : Now) (args : Array Expr) (e : Expr) : Array Expr := Id.run do
  let held := (s.has.filterMap fun | .value v .. => some v | _ => none).toArray
  let mut out := held.filter (mentions · e)
  let mut cells := s.known.toArray.filterMap fun k => if held.contains k.v && !out.contains k.v then some (k.v, s.inside k.v) else none
  let mut needed := cells.flatMap (·.2.filter fun x => mentions x e && !held.contains x)
  for v in out do
    let inside := s.inside v
    needed := needed.filter (!inside.contains ·)
  for (v, inside) in cells do if args.contains v && inside.any needed.contains then
    out := out.push v
    needed := needed.filter (!inside.contains ·)
  while !needed.isEmpty do
    let count (c : Expr × Array Expr) : Nat := (c.2.filter needed.contains).size
    let best := cells.foldl (init := cells[0]!) fun best c => if count c > count best || count c == count best && c.2.size < best.2.size then c else best
    if count best == 0 then break
    out := out.push best.1
    needed := needed.filter (!best.2.contains ·)
  return out

/-- Does the program look at `v` in `e`, or at something that's still in the cell of `v`? It doesn't if `v` is only in a proof or a type, or only in what was asked when a question gets decided. -/
def wants (s : Now) (v e : Expr) : MetaM Bool :=
  if s.packs then return mentions v e || s.closed.any fun (k, p) => k.v == v && s.leadsTo p.v e
  else asks v e <||> s.closed.anyM fun (k, p) => pure (k.v == v) <&&> asks p.v e
where asks (v e : Expr) : MetaM Bool := pure (needsIn v e) <&&> runsWith v e

/-- May this go now? While something is on its way out of a cell in a cell, everything stays that it can still come from. `ready` says that it's all there. -/
def unwanted (s : Now) (args : Array Expr) (ready : Bool) (h : Has) : MetaM Bool := match h with
  | .value v .. => if s.packs && ready then return !(s.keepers args s.cur).contains v else return !(← s.wants v s.cur)
  | _ => return false

/-- Something that has to come out of a cell for `e`. -/
def inCell? (s : Now) (e : Expr) : MetaM (Option (Known × Piece')) :=
  if s.packs then return s.closed.find? (fun (_, p) => mentions p.v e) <|> s.closed.find? fun (_, p) => s.leadsTo p.v e
  else s.closed.findM? fun (_, p) => runsWith p.v e

end Now

/-- `Few C (has ++ rest) n`: with these holders, `n` more values are no problem. If the function calls itself, `less?` is why that ends. -/
def fewWith (has : List Has) (rest : Expr) (n : Expr) (less? : Option (Expr × Expr) := none) : MakeM Expr := do
  let m ← read
  let some sites := m.sites? | throwError "nobody counts here"
  let c := (has.filter fun | .value .. => true | _ => false).length
  let spent := (n.find? (·.isAppOf ``spend)).isSome
  let fixed? ← if m.isMost n then pure none else if let some n ← depth? n then pure (some n) else if spent then pure none else depth? (← Now.unlet n m.args)
  let site ← if m.isMost n then pure (.again c) else if let some n := fixed? then pure (.fixed (n + c)) else
    if spent then pure (.spent c) else do
      let all ← Now.unlet (← addOf n (mkNatLit c)) m.args
      pure (.other (← lambdaTelescope m.what fun xs _ => do
        withLocalDeclsDND (if m.spare?.isSome then #[(`spare, wordType)] else #[]) fun spare => do
          let all := all.replaceFVars m.args xs
          let all := match m.spare?, spare[0]? with | some a, some b => all.replace fun e => if e == a then some b else none | _, _ => all
          let all' ← mkLambdaFVars (xs ++ spare) all
          if all'.hasFVar && (collectFVars {} all').fvarIds.any (· != libVar.fvarId!) then throwError "How much of the stack this needs depends on something that the function only finds out on the way:{indentExpr n}"
          return all'))
  let i := (← sites.get).size
  sites.modify (·.push site)
  let (p, h) := less?.getD (mkConst ``True, mkConst ``True.intro)
  -- The function's own holders come off one by one.
  let sum (c : Nat) : MetaM Expr := match fixed? with | some n => pure (mkNatLit (n + c)) | none => if c == 0 then pure n else addOf n (mkNatLit c)
  let marked := match fixed? with | some n => mkAppN m.mark #[mkNatLit i, mkNatLit (n + c), mkNatLit 0, p, h] | none => mkAppN m.mark #[mkNatLit i, n, mkNatLit c, p, h]
  let common := #[m.way.layout, m.way.C]
  let mut R := ghostOut holdersType m.R
  let mut out := mkAppN (mkConst ``Few.less) (common ++ #[R, ← sum c, m.most.beta (m.args ++ m.spare?.toArray), m.few, marked])
  let mut left := c
  if rest != R then
    let some s := m.spare? | throwError "Who's that?"
    out := mkAppN (mkConst ``Few.note) (common ++ #[R, ← sum c, s, out])
    R := rest
  for h in has.reverse do
    match h with
    | .value .. => do
      let said ← h.say
      out := mkAppN (mkConst ``Few.value) (common ++ #[R, ← sum (left - 1), said.appFn!.appArg!, said.appArg!, out])
      left := left - 1
    | .room a b _ => out := mkAppN (mkConst ``Few.room) (common ++ #[R, ← sum left, mkNatLit b, a, out])
    | .store _ => out := mkAppN (mkConst ``Few.store) (common ++ #[R, ← sum left, (← h.say).appArg!, out])
    R := consHolder (← h.say) R
  return saying (m.way.few R n) out

/-- The code for `f` starts here, and the proof that it's there. For a function that needs code in the text, it's where that ends. -/
def placedAt (f : Name) : MakeM (Expr × Expr) := do
  let m ← read
  let (some home, some kept) := (m.home?, m.kept?) | throwError "I don't know where the code of '{f}' is."
  let some i := m.placed.findIdx? (·.low.name == f) | throwError "I lost the code of '{f}'."
  let before := m.placed[i]!.before
  let mut h := kept
  for _ in [0:i] do h ← mkAppM ``And.right #[h]
  if i + 1 < m.placed.size then h ← mkAppM ``And.left #[h]
  return (← mkAppM ``HSub.hSub #[home, wordIs before], h)

/-- Call one of the pool's functions, or another one of this kind. `h` proves what it wants, with nothing hidden in it. -/
def calling (f : Name) (args : Array Expr) (h : Expr) (k : Expr → Expr → Expr → MakeM Expr) : MakeM Expr := do
  let g := mkAppN (mkConst f) args
  let .forallE _ pre _ _ ← whnfR (← inferType g) | throwError "'{f}' wants something else."
  let call := mkApp g (← intoGhosts pre h)
  let type ← whnfR (← inferType call)
  let .app (.app (.const ``Subtype us) α) p := type | throwError "'{f}' gives back something else."
  naming `r type call fun r => do
    let v := mkApp3 (mkConst ``Subtype.val us) α p r
    let h := mkApp3 (mkConst ``Subtype.property us) α p r
    let (q, h) ← outOfGhosts (p.beta #[v]) h
    k v q h

def poolFn (f : Name) : MakeM Name := return poolName (← read).way.counts f

/-- How this layout puts a number in a word: how far it's moved, and what's added. For Lean's own that's 1 and 1. -/
def inWord (i : Expr) : MetaM (Nat × Nat) := do
  let some shift ← number? (mkApp (mkConst ``InWord.shift) i) | throwError "I can't work out how a number goes in a word."
  let some plus ← number? (mkApp (mkConst ``InWord.plus) i) | throwError "I can't work out how a number goes in a word."
  let num (e : Expr) := e.nat?.getD (e.rawNatLit?.getD 0)
  return (num shift, num plus)
/-- How many bits a `Nat` in a word can have. For Lean's own layout it's 63. -/
def Way.natBits (way : Way) : MetaM Nat := return 64 - (← inWord (mkApp (mkConst ``Layout.nat) way.layout)).1
/-- How many bits an `Int` in a word can have. For Lean's own layout it's 32. -/
def Way.intBits (way : Way) : MetaM Nat := do
  let some b ← number? (mkApp (mkConst ``Layout.intBits) way.layout) | throwError "I can't work out how an Int goes in a word."
  return b.nat?.getD (b.rawNatLit?.getD 0)
/-- What goes into `Int.ofNat` and `Int.negSucc` has to be below this, or the `Int` needs a block. For Lean's own layout it's 2³¹. -/
def Way.intMost (way : Way) : MetaM Nat := return 2 ^ (← way.intBits) / 2
/-- `n < 2 ^ 63`, or whatever else goes in a word. -/
def goesInWord (n : Expr) : MakeM Expr := do below n (← (← read).way.natBits)

/-- What it says about a function that nobody can look into. -/
def cantLook {α : Type} (c : Name) : MetaM α := do
  if (`ST.Prim.Ref).isPrefixOf c then
    throwError "So far something to do with references can only be done, or handed to another function. It can't be in an answer, a list or any other value."
  throwError "I can't look into '{c}'."

/-- The word for the small number `n` is below 2⁶⁴. -/
def wordFits (way : Way) (n : Expr) : MetaM Expr := do
  let i := mkApp (mkConst ``Layout.nat) way.layout
  let (shift, plus) ← inWord i
  let two64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
  return saying (← ltOf (mkApp2 (mkConst ``InWord.of) i n) two64) (← byNumbers (← ltOf (← addOf (← mkAppM ``HMul.hMul #[mkNatLit (2 ^ shift), n]) (mkNatLit plus)) two64))

/-- Is this a number, or a structure with nothing in it but a number? -/
partial def onlyNumber (type : Expr) : MetaM Bool := do
  let t ← whnfR type
  if t.isConstOf ``Nat || t.isConstOf ``Int || sizeOfNumber.any fun (c, _) => t.isConstOf c then return true
  let some c := t.getAppFn.constName? | return false
  let some i ← onlyField? c | return false
  withLocalDeclD `x t fun x => do onlyNumber (← inferType (.proj c i x))

/-- Let go of the holder in front. -/
partial def dropFirst (s : Now) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let L := m.way.layout
  let some h := s.has.head? | throwError "nobody's there"
  let has := s.has.tail
  let rest := (← s.rest 1)
  let restE := rest.appArg!
  match h with
  | .store _ => throwError "Nobody can let go of what's in the references."
  | .value _ w v true =>
    -- It's no address. The proof of that depends on what it is.
    let type ← inferType v
    let mv ← madeOfValue type v
    let no ← notAddress s v w type mv restE
    let fine := mkAppN (mkConst ``Fine.forget) #[L, m.way.C, m.desk, restE, w, mv, s.bytes, s.fine, no]
    k { s with has, fine := saying (← s.fineFor has) fine }
  | .value _ w v false =>
    let mv ← madeOfValue (← inferType v) v
    let l ← s.left
    let pre := andOf (m.way.fine m.desk s.P (consHolder (← h.say) restE)) (← leOf l l) s.fine (Now.le_refl l)
    calling (← poolFn ``letGo) #[m.desk, w, ghost madeType mv, ghost natType l, rest, s.P] pre fun P _ h => do
      went P l restE h has
  | .room a n _ =>
    let even ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit n, mkNatLit 8]) (mkNatLit 0))
    let small ← mkDecideProof (← leOf (mkNatLit 16) (mkNatLit n))
    let big ← mkDecideProof (← ltOf (mkNatLit n) (mkConst ``cellTop))
    let f := m.way.fine m.desk s.P (consHolder (← h.say) restE)
    let sizes ← mkAppM ``And.intro #[even, ← mkAppM ``And.intro #[small, big]]
    let pre := andOf f (← inferType sizes) s.fine sizes
    let l ← s.left
    calling (← poolFn ``back) #[m.desk, a, mkNatLit n, rest, s.P] pre fun P _ h => do
      let h := mkAppN (mkConst ``Same.went) #[L, m.way.C, m.desk, restE, s.P, P, h]
      went P l restE h has
where
  went (P l restE h : Expr) (has : List Has) : MakeM Expr := do
    let m ← read
    let L := m.way.layout
    naming `P poolType P fun P' => do
      let at_ (f : Name) := mkAppN (mkConst f) #[mkNatLit 64, L, m.way.C, m.desk, l, restE, P', h]
      noting (m.way.fine m.desk P' restE) (at_ ``Went.fine) fun fine => do
        noting (← leOf l (leftOf m.desk P')) (at_ ``Went.left) fun _ => do
          k { s with P := P', fine, has }
  notAddress (s : Now) (v w type mv restE : Expr) : MakeM Expr := do
    let m ← read
    let L := m.way.layout
    -- Something that's on its way to a function that somebody handed over is what's in it.
    if type.isAppOfArity ``Held 1 then if ← onlyNumber type.appArg! then
      let part := if v.isAppOfArity ``Held.mk 2 then v.appArg! else .proj ``Held 0 v
      -- What's known is about the name that it had before, like that it's a small number.
      let before? := (s.said.find? fun (old, new, _) => new == v && old.isAppOfArity ``Held.mk 2).map (·.1.appArg!)
      return ← notAddress s (← match before? with | some x => do pure (if ← isDefEq part x then x else part) | none => pure part) w type.appArg! mv restE
    let type ← withoutId type
    -- A structure with one thing in it is that thing.
    if let some c := type.getAppFn.constName? then if let some i ← onlyField? c then
      let t := type
      -- Once it's in another structure, nobody needs to know any more what's in it. But it's still said how it was made.
      let env ← getEnv
      let made? := s.said.find? fun (old, new, _) => new == v && (old.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _)
      let part := Expr.proj c i v
      let x := match ((s.knownFor v).bind (·.now?)).map (·.1) <|> made?.map (·.1) with
        | some now => now.getAppArgs[(t.getAppNumArgs) + i]!
        | none => part
      -- If it came in as an argument and somebody looked into it, there's only a proof that the two are the same. Here they have to be the same by definition.
      let x ← if x == part then pure x else do pure (if ← isDefEq part x then x else part)
      let inner ← inferType x
      if ← onlyNumber inner then return ← notAddress s x w inner mv restE
    if type.isConstOf ``Nat then return mkAppN (mkConst ``Fine.nat_free) #[L, m.way.C, m.desk, restE, w, s.bytes, v, s.fine, ← wordFits m.way v]
    if let some (_, size) := if ← isNameType type then some (`_, 1) else sizeOfNumber.find? (type.isConstOf ·.1) then
      return mkAppN (mkConst ``Fine.number_free) #[L, m.way.C, m.desk, restE, w, s.bytes, mkNatLit size, ← numberIn type v, s.fine, ← mkEqRefl (mkConst ``true)]
    -- A constructor without parts.
    let bareIs ← if v.isFVar then do
        let (now, is) ← match s.knownFor v, s.said.find? (·.2.1 == v) with
          | some { now? := some (now, is, _), .. }, _ => pure (now, is)
          -- A name that it got a moment ago.
          | _, some (old, _, is) => pure (old, saying (← mkEq v old) is)
          | _, none => throwError "I don't know why this isn't an address:{indentExpr v}"
        let (now, is) ← onlyIn s now is
        bareOf type v mv now is
      else do
        let (now, is) ← onlyIn s v (← mkEqRefl v)
        if now == v then pure rflTrue else mkExpectedTypeHint (← mkCongrArg (← withLocalDeclD `x type fun x => do mkLambdaFVars #[x] (mkApp (mkConst ``Made.bare) (← madeOfValue type x))) is) (← mkEq (mkApp (mkConst ``Made.bare) mv) (mkConst ``true))
    return mkAppN (mkConst ``Fine.bare_free) #[L, m.way.C, m.desk, restE, w, mv, s.bytes, s.fine, bareIs]
  /-- A structure with one thing in it is that thing, so what counts is which constructor that one is. -/
  onlyIn (s : Now) (now is : Expr) : MetaM (Expr × Expr) := do
    let some (.ctorInfo info) := now.getAppFn.constName?.bind (← getEnv).find? | return (now, is)
    let some i ← onlyField? info.induct | return (now, is)
    let j := info.numParams + i
    let x := now.getAppArgs[j]!
    let some { now? := some (now', is', _), .. } := s.knownFor x | return (now, is)
    let (now', is') ← onlyIn s now' is'
    let put (z : Expr) := mkAppN now.getAppFn (now.getAppArgs.set! j z)
    let f ← withLocalDeclD `z (← inferType x) fun z => do mkLambdaFVars #[z] (put z)
    return (put now', ← mkEqTrans is (← mkCongrArg f is'))
  /-- `mv.bare = true`, because `v` is a constructor without parts. -/
  bareOf (type v mv now is : Expr) : MakeM Expr := do
    let f ← withLocalDeclD `x type fun x => do mkLambdaFVars #[x] (mkApp (mkConst ``Made.bare) (mv.replaceFVar v x))
    let c ← mkCongrArg f is
    mkExpectedTypeHint c (← mkEq (mkApp (mkConst ``Made.bare) mv) (mkApp f now |>.headBeta))

/-- Let go of these, by their numbers. -/
partial def dropAll (s : Now) (which : Has → Bool) (k : Now → MakeM Expr) : MakeM Expr := do
  match s.has.findIdx? which with
  | none => k s
  | some i => dropFirst (← s.front i) fun s => dropAll s which k

/-- What's said about `y` and what's left to do: they're the same, or one leads to the other. -/
def sameFor (cur : Expr) : MakeM Expr := do
  let m ← read
  let y := ghostOut m.yType m.y
  if m.isNew then return mkApp5 (mkConst ``Asks.Toward) (mkNatLit 64) m.answer (← leOf (ghostOut natType m.n) (ghostOut natType m.b)) y cur
  if m.onRefs then return mkApp3 (mkConst ``Doing.Leads) m.answer y cur
  return eqOf madeType y (mkApp m.made cur)

/-- For a function that works with references: what the answer is made of, what's in the references then, and what may be in them if it stops on the way. -/
def Maker.madeY (m : Maker) : Expr × Expr × Expr :=
  let y := ghostOut m.yType m.y
  (mkApp m.made (.proj ``Doing.Aim 0 y), mkApp (mkConst ``Store.made) (.proj ``Doing.Aim 1 y), .proj ``Doing.Aim 2 y)
/-- These may be in the references if it stops here. -/
def Maker.may (m : Maker) (S : Expr) : Expr := mkApp m.madeY.2.2 S

/-- The `make` that comes next: what type it's for, the whole of it, and what's around it. -/
partial def makeIn? (e : Expr) : Option (Expr × Expr × (Expr → Expr)) := match e.getAppFnArgs with
  | (``LeanLean.make, #[_, α, _]) => some (α, e, id)
  | (``Asks.bind, #[b, α, β, x, f]) => (makeIn? x).map fun (γ, m, fill) => (γ, m, fun z => mkApp5 (mkConst ``Asks.bind) b α β (fill z) f)
  | (``Asks.orElse, #[b, β, x, f]) => (makeIn? x).map fun (γ, m, fill) => (γ, m, fun z => mkApp4 (mkConst ``Asks.orElse) b β (fill z) f)
  | _ => none

/-- The proof of `same`, where the `make` that's next stands in front of everything. -/
def Now.makes (s : Now) (make : Expr) (fill : Expr → Expr) : MakeM Expr := do
  let some m ← unfoldDefinition? make | throwError "'make' has no definition"
  let k ← withLocalDeclD `ok (mkConst ``Bool) fun ok => do mkLambdaFVars #[ok] (fill (m.appArg!.beta #[ok]))
  let m ← read
  return saying (← sameFor (mkApp3 (mkConst ``Asks.make) (mkNatLit 64) m.answer k)) s.same

/-- There isn't enough room, or a number is too big. Clean up everything, and say so. In a function in `New`, the error goes to whoever catches it. -/
def giveUp (s : Now) : MakeM Expr := do
  let m ← read
  if m.isNew then
    let some (α, make, fill) := makeIn? s.cur |
      throwError "This may need new memory, and in a function in `New` that has to be inside of a `make`, so that everybody can see where it can go wrong:{indentExpr (if s.cur.isAppOf ``Asks.done then s.cur.appArg! else s.cur)}\nWrite `make (…)` around the value, and use what comes of it, like `let ys ← make (…)`."
    let some goOn := m.goOn? | throwError "I lost my place."
    let few ← byNumbers (← ltOf (ghostOut natType m.b) (ghostOut natType m.n))
    noting (← ltOf (ghostOut natType m.b) (ghostOut natType m.n)) few fun few => do
      let cur := fill (mkApp3 (mkConst ``Asks.fail) (mkNatLit 64) α (mkConst ``OutOfMemory.outOfMemory))
      let same ← mkAppM ``Asks.Toward.no #[← s.makes make fill, ← mkAppM ``Nat.not_le_of_lt #[few]]
      goOn { s with cur, same := saying (← sameFor cur) same, short := true }
  else if m.onRefs then
    dropAll s (fun h => !h matches .store _) fun s => do
      let r := mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, wordIs 0, s.P]
      let [.store S] := s.has | throwError "I lost what's in the references."
      let few ← byNumbers (← ltOf (ghostOut natType m.b) (ghostOut natType m.n))
      let (y, S', may) := m.madeY
      return mkApp4 (mkConst ``Subtype.mk [1]) (mkApp2 (mkConst ``Prod [0, 0]) wordType poolType) (← givesFor) r
        (mkAppN (mkConst ``GivesOn.fail) #[m.way.layout, m.way.C, m.desk, m.tail, y, S', may, S, ghostOut natType m.b, ghostOut natType m.n, s.P, s.fine, s.passed, few])
  else
  dropAll s (fun _ => true) fun s => do
    let few ← byNumbers (← ltOf (ghostOut natType m.b) (ghostOut natType m.n))
    let y := ghostOut madeType m.y
    let R := m.tail
    let r := mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, wordIs 0, s.P]
    let h := mkAppN (mkConst ``Gives.fail) #[m.way.layout, m.way.C, m.desk, R, y, ghostOut natType m.b, ghostOut natType m.n, s.P, s.fine, few]
    let p ← givesFor
    return mkApp4 (mkConst ``Subtype.mk [1]) (mkApp2 (mkConst ``Prod [0, 0]) wordType poolType) p r h
where givesFor : MakeM Expr := do
  let m ← read
  let r := mkApp2 (mkConst ``Prod [0, 0]) wordType poolType
  if m.isNew then
    return .lam `r r (mkAppN (mkConst ``GivesNew) #[m.way.layout, m.way.C, m.desk, m.answer, m.made, ghostOut m.yType m.y, m.tail, ghostOut natType m.b, ghostOut natType m.n, .bvar 0]) .default
  if m.onRefs then
    let (y, S', may) := m.madeY
    return .lam `r r (mkAppN (mkConst ``GivesOn) #[m.way.layout, m.way.C, m.desk, y, S', may, m.tail, ghostOut natType m.b, ghostOut natType m.n, .bvar 0]) .default
  return .lam `r r (mkAppN (mkConst ``Gives) #[m.way.layout, m.way.C, m.desk, ghostOut madeType m.y, m.tail, ghostOut natType m.b, ghostOut natType m.n, .bvar 0]) .default

/-- The type of the answer. -/
def resultType : MakeM Expr := do
  if let some type := (← read).gives? then return type
  return mkApp2 (mkConst ``Subtype [1]) (mkApp2 (mkConst ``Prod [0, 0]) wordType poolType) (← giveUp.givesFor)

/-! ## What to do next -/

inductive Todo where
  /-- It's there already. -/
  | done
  /-- It's the same as this. Without a proof, it's the same by definition. And if that's because a question is asked in another way now, then `means?` has the old one, the new one, and the proof. -/
  | again (e : Expr) (same? : Option Expr) (opened? : Option Expr := none) (means? : Option (Expr × Expr × Expr) := none)
  /-- A constructor whose fields are all there. -/
  | alloc
  /-- Another function, and all its arguments are there. -/
  | call
  /-- A number that gets a function of its own. -/
  | aside
  /-- Lean itself stops here, so there's no answer. -/
  | limit
  /-- A number that somebody links to. -/
  | box
  /-- Get the number `v` out of its box. -/
  | unbox (v : Expr)
  /-- `bitFor v`: a yes or no that's in a word already is a number, and nobody has to ask which one it is. -/
  | bit (v : Expr)
  /-- Work out a number, and give it a name. -/
  | bind
  /-- The world, for a function that somebody handed over. -/
  | world
  /-- What `make` wanted is there. -/
  | made
  /-- A step with a reference: read it, write it or make one. What goes in is there. -/
  | step
  /-- Look which constructor `v` is. -/
  | look (v : Expr)
  /-- How long the array `v` is. -/
  | size (v : Expr)
  /-- Note that the array `v` can't be too long to count its items. -/
  | short (v : Expr)
  /-- Something about strings that are there, and the answer goes in a register. -/
  | text
  /-- One step with an array, a string or a number of any size, and everything that it needs is there. -/
  | row
  /-- A new function. -/
  | close
  /-- The cell for a new function is there. -/
  | closed (v : Expr)
  /-- `h` proves `p`, so note that. With the name of that note, `go` says what this is the same as. -/
  | first (p h : Expr) (go : Expr → MetaM (Expr × Expr))
  /-- The program never gets here, because `h` proves `False`. -/
  | never (h : Expr)
  /-- Ask whether `p` is true. What it comes to for either answer is there, given the proof. -/
  | ask (p inst : Expr) (yes no : Expr → MetaM (Expr × Option Expr))

/-- The part of the term that comes next, and how to put something else in its place. -/
structure Spot where
  todo  : Todo
  e     : Expr
  fill  : Expr → Expr := id
  /-- There's nothing around it. -/
  whole : Bool := true
  /-- This is about a part of the number `op`, and `op` is the rest of it: something like `n - 1`. -/
  op?   : Option (Expr × (Expr → Expr)) := none
  /-- This is a structure that comes apart, and it does so everywhere at once. -/
  everywhere : Bool := false

/-- Everything that the proofs in `e` say. -/
partial def factsIn (e : Expr) : MetaM (Array (Expr × Expr)) := do return (← (visit e).run #[]).2
where visit (e : Expr) : StateT (Array (Expr × Expr)) MetaM Unit := do
  for a in e.getAppArgs do
    if a.hasLooseBVars || a.isSort then continue
    if ← isProof a then
      let t ← instantiateMVars (← inferType a)
      unless (← get).any (·.1 == t) do modify (·.push (t, a))
    else if a.isApp then visit a

/-- A proof that the program never gets to `e`, if what `e` knows can't all be true: like that a list isn't empty, for the empty one. -/
def never? (e : Expr) : MetaM (Option Expr) := do
  let facts ← factsIn e
  if let some (_, h) := facts.find? (·.1.isConstOf ``False) then return some h
  -- What's been noted about memory would only be in the way.
  let mut others := #[]
  for d in ← getLCtx do if !d.isLet then if ← isProp d.type then others := others.push d.fvarId
  let types ← facts.foldrM (init := mkConst ``False) fun (t, _) p => mkArrow t p
  let alone ← tryCatchRuntimeEx (some <$> withErasedFVars others do
    let g ← mkFreshExprMVar types
    let (rest, _) ← Elab.runTactic g.mvarId! (← `(tactic| (intros; first | contradiction | (simp_all; done))))
    if rest.isEmpty then instantiateMVars g else throwError "no") fun e => if e.isInterrupt then throw e else return none
  if let some h := alone then return some (mkAppN h (facts.map (·.2)))
  return (← byNumbers? types).map (mkAppN · (facts.map (·.2)))

/-- `new` has `z` in it, where `e` was. If there's a limit in there, like in a `BitVec`, its proof has to be about `z` then. Lean could take forever to see that a proof about `e` isn't one about `z`, so this comes first. -/
def limitsFollow (e z new : Expr) : MetaM (Option Expr) := do
  if (new.find? fun x => x.isAppOf ``Fin.mk || x.isAppOf ``BitVec.ofNatLT).isNone then return none
  withLocalDeclD `is (← mkEq e z) fun is => do
    let new' ← forEvery e z is new (names := true)
    if new' == new then return none
    -- If Lean gets lost in there, it's the check of the whole proof that finds out.
    if ← tryCatchRuntimeEx (isTypeCorrect new') fun e => if e.isInterrupt then throw e else return true then some <$> mkLambdaFVars #[z, is] new' else return none

/-- Does this make sense to Lean? If it doesn't, Lean can look for a way to see it for minutes, one step at a time. So this gives up after a while. -/
def makesSense (e : Expr) : MetaM Bool :=
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) (isTypeCorrect e))
    fun e => if e.isInterrupt then throw e else return false

/-- Does a function or a constructor in `e` get `v` without anybody writing it, because the type of something else speaks of it? -/
def inTypes (v e : Expr) : MetaM Bool := do
  let env ← getEnv
  let rec any (type : Expr) (args : List Expr) : Bool := match type, args with
    | .forallE _ _ b bi, a :: args => (a == v && !bi.isExplicit) || any b args
    | _, _ => false
  return (e.find? fun x => x.isApp && x.getAppArgs.contains v && (x.getAppFn.constName?.bind env.find?).any fun info => any info.type x.getAppArgs.toList).isSome

/-- Can anything that's the same as `e` go there? If a structure has a proof about `e` in it, like that a place is inside of a text, then that one gets to know why it's the same, in `Now.swap`.
The type of all of it can't change with that. -/
def canSwap (e : Expr) (fill : Expr → Expr) : MetaM Bool := do
  withLocalDeclD `z (← inferType e) fun z => do
    let same (new : Expr) : MetaM Bool := do if ← makesSense new then return !mentions z (← inferType new) else return false
    let new := fill z
    if ← same new then return true
    withLocalDeclD `is (← mkEq e z) fun is => do same (← forEveryNamed e z is new)

/-- A number that takes some work is worked out once, also if it's there more than once. And if the type of something around it speaks of it, like for the width of a `BitVec`, then it changes everywhere. -/
def Spot.once (s : Spot) : MetaM Spot := do
  if let .again e' none .. := s.todo then if e' == s.e then throwError "I don't know how to go on with this:{indentExpr s.e}"
  let some (op, f) := s.op? | do
    unless s.todo matches .again _ (some _) .. do return s
    let whole := s.fill s.e
    let type ← inferType s.e
    -- For a text that comes apart, a place in it is in the type of what's left: `s.str`, next to a `Pos s`. Then it comes apart there too.
    if let .again e' (some _) (some _) .. := s.todo then if s.e.isFVar && (← inTypes s.e (s.fill e')) then
      let fill (z : Expr) : Expr := whole.replace fun x => if x == s.e then some z else none
      return if !(← canSwap s.e s.fill) && (← canSwap s.e fill) then { s with fill, everywhere := true } else s
    -- A width is a `Nat`. For anything else there's no need to go through all of it.
    unless type.isConstOf ``Nat do return s
    let speaks ← withLocalDeclD `z type fun z => do
      let new := s.fill z
      -- If it isn't anywhere else, there's nothing to change with it.
      unless s.e.hasFVar && (new.find? (· == s.e)).isSome do return false
      if (← limitsFollow s.e z new).isSome then return false
      return !(← makesSense new) && !(← withLocalDeclD `is (← mkEq s.e z) fun is => do makesSense (← forEveryNamed s.e z is new))
    return if speaks then { s with fill := fun z => whole.replace fun x => if x == s.e then some z else none } else s
  let whole := s.fill s.e
  let fill (z : Expr) : Expr := whole.replace fun x => if x == op then some (f z) else none
  -- What another function says may be in a proof too. Then that one gets to know why it's the same, in `Now.swap`.
  let ok ← pure !s.everywhere <&&> withLocalDeclD `z (← inferType s.e) fun z => makesSense (fill z)
  let ok ← pure ok <||> canSwap s.e fill
  return if ok then { s with fill } else { s with everywhere := false }

/-- What to remember about a structure that comes apart everywhere: it's `e'`, and why. -/
def Spot.apart (s : Spot) (e' : Expr) (same? : Option Expr) : List (Expr × Expr × Expr) := if s.everywhere then same?.toList.map (s.e, e', ·) else []

def Spot.inside (s : Spot) (f : Expr → Expr) : Spot := { s with fill := f ∘ s.fill, whole := false }

/-- How an argument matters. -/
inductive Matters where
  | gone | native | linked
  deriving BEq, Inhabited

def mattersFor (type : Expr) : MetaM Matters := do
  if ← isGoneType type then return .gone
  let t ← whnf type
  -- A function that somebody hands over is a part of the one that gets it, and the program never sees it. But one that works with references only gets handed over if nobody knows yet which one it is, so that's a value.
  if t.isForall then return if isOnRefsType t then .linked else .gone
  if let some c := t.getAppFn.constName? then if isClass (← getEnv) c then return .gone
  if t.isConstOf ``Nat then return .linked
  return if ← isNative t then .native else .linked

/-- Is it just a name or a small number? -/
partial def isSmall (e : Expr) : Bool :=
  e.isFVar || e.isLit || e.isAppOfArity ``OfNat.ofNat 3 || e.isConst || (e.isAppOfArity ``UInt64.ofBitVec 1 && isSmall e.appArg!) ||
    ((e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``UInt64.toNat 1 || e.isAppOfArity ``UInt8.toNat 1 || e.isAppOfArity ``USize.toNat 1 || e.isAppOfArity ``Char.val 1 || shortTypes.any fun c => e.isAppOfArity (c ++ `toNat) 1) && isSmall e.appArg!)

/-- Where is the thing that a `casesOn` or a recursor looks at? -/
def majorOf? (f : Name) : MetaM (Option Nat) := do
  let env ← getEnv
  if isCasesOnRecursor env f then
    let some (.inductInfo i) := env.find? f.getPrefix | return none
    return some (i.numParams + 1 + i.numIndices)
  match env.find? f with
  | some (.recInfo r) => return some r.getMajorIdx
  | _ => return none

/-- What the fields of a constructor are, and if there's only one, which one it is. For most of them that's clear from how the type was written down. In `Trans r s t` it depends on the relations:
if those are true or false, the one field is a proof, and then nothing is left. -/
def rolesHere (c : ConstructorVal) (args : Array Expr) : MetaM (Array Role × Option Nat) := do
  let roles ← rolesOf c.name
  let some i ← onlyField? c.induct | return (roles, none)
  if let some x := args[c.numParams + i]? then if ← isGoneType (← inferType x) then return (roles.map fun _ => .gone, none)
  return (roles, some i)

/-- The number that a structure like `⟨true⟩` is, and how to make the structure from it. In a cell, Lean keeps only that number. There's nothing if it isn't such a structure, or if it has a proof in it that's about the number.

**Math:** x = put(y) -/
partial def numberOf? (x : Expr) : MetaM (Option (Expr × (Expr → Expr))) := do
  let type ← withoutId (← inferType x)
  if ← isNative type then return none
  let .const c us := type.getAppFn | return none
  let some i ← onlyField? c | return none
  unless (← roleOf type).isInside do return none
  let .inductInfo info ← getConstInfo c | return none
  let ctor := mkAppN (mkConst info.ctors.head! us) type.getAppArgs[:info.numParams]
  let (count, free) ← forallTelescopeReducing (← inferType ctor) fun ys _ => do
    return (ys.size, ← ys.allM fun y => do return !(← inferType y).containsFVar ys[i]!.fvarId!)
  unless free do return none
  let fields := if x.isAppOfArity info.ctors.head! (info.numParams + count) then x.getAppArgs[info.numParams:].toArray else (Array.range count).map fun j => .proj c j x
  let put (z : Expr) := mkAppN ctor (fields.set! i z)
  match ← numberOf? fields[i]! with
  | some (y, put') => return some (y, put ∘ put')
  | none => return some (fields[i]!, put)

/-- What's in a cell for the field `x`: the number, if it's a structure around one. In a list or a pair, every field is a link, so there it stays the way it is. -/
def inCell (role : Role) (x : Expr) : MetaM Expr := do if role.isInside then return (← numberOf? x).elim x (·.1) else return x

/-- With `is : v = now`, give each number that's in a structure of its own a name. The cell of `now` has only those numbers, so from here on they're its fields, and the structures are written out around them. -/
def withInner (v now is : Expr) (c : Name) (fields : Array Expr) (k : Expr → Expr → Array Expr → MakeM Expr) : MakeM Expr := do
  let some (.ctorInfo info) := (← getEnv).find? c | throwError "'{c}' isn't a constructor"
  if (← onlyField? info.induct).isSome then return ← k now is fields
  let params := now.getAppArgs[:now.getAppNumArgs - fields.size].toArray
  let rec go (l : List (Role × Expr)) (args done : Array Expr) (changed : Bool) : MakeM Expr := do
    match l with
    | (r, x) :: l => match ← if r.isInside then numberOf? x else pure none with
      | some (y, put) => imagining `x (← inferType y) y fun y => go l (args.push (put y)) (done.push y) true
      | none => go l (args.push x) (done.push x) changed
    | [] =>
      unless changed do return ← k now is fields
      let now := mkAppN now.getAppFn (params ++ args)
      noting (← mkEq v now) is fun is => k now is done
  go ((← rolesOf c).zip fields).toList #[] #[] false

/-- Give the computed fields in the cell of `now` a name, and go on with all its parts. -/
def withParts (now : Expr) (roles : Array Role) (fields : Array Expr) (k : Array Piece' → MakeM Expr) : MakeM Expr := do
  let first ← hiddenOf now
  let rec go (l : List Expr) (done : Array Expr) : MakeM Expr := do
    match l with
    | x :: l => imagining (.mkSimple x.getAppFn.constName!.getString!) (← whnf (← inferType x)) x fun v => go l (done.push v)
    | [] =>
      let there := (roles.zip (done ++ fields)).zipIdx.filter (·.1.1 != .gone)
      k (there.zipIdx.map fun (((r, v), i), j) => { v, role := r, offset := 0, place := j, hidden? := first[i]? })
  go first.toList #[]

/-- Say `v.hash` with its name wherever it's about a value that's in a cell. After a `match` on `v`, that's `(pre.str s).hash`, and it would look as if somebody made a new value and asked for its hash. -/
def Now.byName (s : Now) : Now :=
  let names := s.known.flatMap fun k => match k.now? with | some (_, _, parts) => parts.toList.filterMap fun p => p.hidden?.map (·, p.v) | none => []
  let byName (e : Expr) := e.replace fun e => if e.isApp then names.lookup e else none
  if names.isEmpty then s else { s with cur := byName s.cur, owed := s.owed.map fun (e, h) => (byName e, h) }

/-- Is `v` a value that has a name, or a link in a cell? -/
def Now.isValue (s : Now) (v : Expr) : Bool := v.isFVar && ((s.knownFor v).isSome || s.isIn v)

/-- `e`, with nothing left of the proofs in it. -/
def withoutProofs (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do if (← isProof e) then return .done (mkConst ``True.intro) else return .continue)

/-- Is there something in here that hasn't got a number yet? A small number in a cell is one, also if that cell is in another one. -/
def isPure (s : Now) (e : Expr) : Bool :=
  let linked := s.closed.filterMap fun (_, p) => if p.role == .linked then some p.v else none
  !mentionsAny ((s.known.map (·.v) ++ linked).toArray) e && !(s.packs && linked.any fun v => s.leadsTo v e (values := true))

/-- Lean's compiler knows faster ways to do some things, with a proof that they're the same. -/
def faster? (f : Name) : MetaM (Option Name) := do
  if let some (_, thm) := [(``Int.add, ``int_add), (``Int.sub, ``int_sub), (``Int.mul, ``int_mul), (``Int.neg, ``int_minus), (``Int.ediv, ``int_div), (``Int.emod, ``int_mod),
    (``Std.DHashMap.Internal.AssocList.erase, ``Maps.erase_eq), (``Std.DHashMap.Internal.AssocList.replace, ``Maps.replace_eq), (``Std.DHashMap.Internal.Raw₀.expandIfNecessary, ``Maps.expandIfNecessary_eq), 
    (``Std.DHashMap.insert, ``Maps.insert_eq), (``Std.DHashMap.insertIfNew, ``Maps.insertIfNew_eq), (``Std.DHashMap.erase, ``Maps.remove_eq), (``Nat.nextPowerOfTwo, ``Maps.power_eq)].find? (·.1 == f) then return some thm
  -- The faster ones for these two come back to where they started: `pmap` by way of `attachWith`, and the next place in a piece of a string by way of the one in the whole string.
  if f == ``List.pmap || f == ``String.Slice.Pos.next then return none
  let env ← getEnv
  let some entry := (Lean.Compiler.CSimp.ext.getState env).map.find? f | return none
  -- Some of them go by way of an array, and we don't have those yet.
  let uses ← arrays entry.toDeclName 3
  return if uses then none else some entry.thmName
where arrays (f : Name) : Nat → MetaM Bool
  | 0 => return false
  | n + 1 => do
    let info ← getConstInfo f
    if info.type.getUsedConstants.contains ``Array then return true
    let some v := info.value? | return false
    v.getUsedConstants.anyM fun c => do
      if c == ``Array || (`Array).isPrefixOf c then return true
      if c == f || c.isInternal || !(f.getPrefix.isPrefixOf c || c.getPrefix == f.getPrefix) then return false
      arrays c n

/-- `whnfCore`, but a name stays a name: what a variable stands for is only there for the proofs. -/
def headFirst (e : Expr) : MetaM Expr := withConfig (fun c => { c with zetaDelta := false }) (whnfCore e)

/-- This function calls itself, and another one in there gives it a value back. Then it needs the pool, even if it gets and gives only numbers: a loop, for example, with another loop in it that has a `return`. -/
def valuesInside (f : Name) : MetaM Bool := do
  let env ← getEnv
  let some (_, turn) := forLoop? env f | return false
  let some info := env.find? turn | return false
  info.type.getUsedConstants.anyM fun c => do
    unless c != f && (← callsItself c) do return false
    forallTelescopeReducing (← getConstInfo c).type fun _ type => return (← mattersFor type) == .linked && !(← whnfR type).isConstOf ``Nat

/-- Is this worked out in one go, with nothing to ask on the way? -/
partial def isQuiet (e : Expr) : MetaM Bool := do
  if e.isLit || e.isConst then return true
  let type ← inferType e
  if (← mattersFor type) == .gone then
    -- A function that goes in can still call one that needs the pool, like the rest of a `do` with a loop in it.
    unless (← whnf type).isForall && !(← isProof e) do return true
    let env ← getEnv
    return (e.find? fun | .const c _ => env.find? c matches some (.defnInfo _) && !isInstanceCore env c && !((env.getModuleIdxFor? c).any fun i => [`Init, `Std].contains env.header.moduleNames[i.toNat]!.getRoot) | _ => false).isNone
  -- A `Bool` that's there already is a number too: 1 or 0. For any other one, the machine asks a question.
  if e.isFVar then return true
  if (← whnfR type).isConstOf ``Bool then return false
  let e := e.consumeMData
  let .const c _ := e.getAppFn | return false
  let args := e.getAppArgs
  if [``noted, ``twoBytes, ``fourBytes, ``OfNat.ofNat].contains c then return true
  if [``ite, ``dite, ``cond, ``Min.min, ``Max.max, ``min, ``max].contains c then return false
  -- The number of lists for a hash map can get too big for a register, so it comes back as a value.
  if [``Nat.nextPowerOfTwo, ``Maps.power, ``Maps.powerFrom].contains c then return false
  if let (``HSub.hSub, #[_, _, _, _, a, b]) := e.getAppFnArgs then if (← whnfR type).isConstOf ``Nat then
    unless (← byNumbers? (← mkAppM ``LE.le #[b, a])).isSome do return false
  let env ← getEnv
  if (← getMatcherInfo? c).isSome || (← majorOf? c).isSome || standsInMemory env c then return false
  if (env.getModuleIdxFor? c).any fun i => [`Init, `Std].contains env.header.moduleNames[i.toNat]!.getRoot then
    -- Some of these start with a question too, like `Char.toUpper`.
    if e.hasFVar then if let some (.defnInfo d) := env.find? c then if (← startsWithChoice d.value) && !(← callsItself c) then return false
  else unless (← getsCalled c) || isC env c || (env.find? c matches some (.ctorInfo _)) || (← getProjectionFnInfo? c).isSome do return false
  -- A function that makes a value needs the pool, also if everything that it gets is written there, like in `(upTo 5).length`.
  if (← mattersFor type) == .linked && !(← whnfR type).isConstOf ``Nat then if ← callsItself c then return false
  if ← valuesInside c then return false
  -- A function gets a yes or no the way it is, so nobody has to ask for it.
  if ← getsCalled c then
    -- One that gets only numbers can still work with larger ones, and then it needs the pool.
    if makesValues env c && [x86, arm].all fun b => (b.callee? env c).isNone then return false
    return ← args.allM fun a => do if a.isFVar then return true else isQuiet a
  args.allM isQuiet
where
  startsWithChoice : Expr → MetaM Bool
    | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => startsWithChoice b
    | e => do
      let .const f _ := e.getAppFn | return false
      return [``ite, ``dite, ``cond].contains f || (← getMatcherInfo? f).isSome

/-- Lean's own functions can have a small one that only they know, and Lean writes that out right there. `Std.HashMap` has one that says how many lists there should be: `capacity * 4 / 3`. What it says is clear only once it's written out. -/
def withoutPrivate (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let small (c : Name) : Bool := isPrivateName c && Lean.Compiler.hasInlineAttribute env c && (env.find? c).any fun i => i matches .defnInfo _ && i.type.getForallBody.isConstOf ``Nat
  unless (e.find? fun | .const c _ => small c | _ => false).isSome do return e
  Core.transform e (pre := fun x => do
    let .const c _ := x.getAppFn | return .continue
    if small c then if let some x' ← delta? x then return .visit x'.headBeta
    return .continue)

/-- What `e` is, once the structure that it's a field of is there. -/
def opened (e : Expr) : MetaM Expr := do
  let e ← withoutPrivate (← withDefaults e.headBeta)
  match e.getAppFn with
  | .proj .. =>
    let f ← headFirst e.getAppFn
    if f.isProj then
      let .proj _ i b := f | return e
      let b ← whnf b
      if let some v ← projectCore? b i then return (v.beta e.getAppArgs)
      return e
    return f.beta e.getAppArgs
  | _ => return e

/-- A question about numbers, said plainly. The type of a number can have a name of its own, like `Var` for `Nat`. And whether one place in a string comes before another is a question about the numbers in there. -/
partial def plainly (p : Expr) : MetaM Expr := do
  match p.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => return mkApp2 p.getAppFn (← plainly a) (← plainly b)
  | (``Not, #[a]) => return mkApp p.getAppFn (← plainly a)
  | (c, args) =>
    let order := [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains c && args.size == 4
    unless order || ([``Eq, ``Ne].contains c && args.size == 3) || (c == ``BEq.beq && args.size == 4) do return p
    let type := args[0]!
    if type.isConstOf ``Nat then
      -- A number that has a name in Lean, like `UInt64.size`.
      let mut p := p
      for a in args[1:] do
        if a.isConst && (numeral? a).isNone then if let .lit (.natVal n) ← whnf a then p := p.replace fun e => if e == a then some (mkNatLit n) else none
      return p
    if type.hasLooseBVars then return p
    let t ← whnfR type
    if t.isConstOf ``Nat then return mkAppN p.getAppFn (args.set! 0 t)
    if !order || (← isNative t) || t.isConstOf ``Int then return p
    if c == ``GT.gt then return ← plainly (mkApp4 (mkConst ``LT.lt p.getAppFn.constLevels!) type args[1]! args[3]! args[2]!)
    if c == ``GE.ge then return ← plainly (mkApp4 (mkConst ``LE.le p.getAppFn.constLevels!) type args[1]! args[3]! args[2]!)
    let some p' ← unfoldProjInst? p | return p
    let p' ← sides p'.headBeta
    -- What it unfolds to can have a name too.
    if [``LT.lt, ``LE.le].contains p'.getAppFn.constName! then plainly p' else
      let some p'' ← unfoldDefinition? p' | return p
      plainly (← sides p''.headBeta)
where
  /-- A field of something that's written out is that field. -/
  sides (p : Expr) : MetaM Expr := do
    unless p.getAppFn.isConst do return p
    let field? (a : Expr) : MetaM (Option Expr) := do
      let some x ← unfoldDefinition? a | return none
      let .proj _ i b := x.headBeta | return none
      projectCore? b i
    return mkAppN p.getAppFn (← p.getAppArgs.mapM fun a => do return (← field? a).getD a)

/-- A question that compares two numbers. The theorem says how to ask a function instead, and whether that one gets them the other way around. -/
def natAsk? (p : Expr) : Option ((Name × Bool) × Expr × Expr) := match p.getAppFnArgs with
  | (``LT.lt, #[.const ``Nat _, _, a, b]) => some ((``natLess_lt, false), a, b)
  | (``GT.gt, #[.const ``Nat _, _, a, b]) => some ((``natLess_lt, true), a, b)
  | (``LE.le, #[.const ``Nat _, _, a, b]) => some ((``natLess_le, false), a, b)
  | (``GE.ge, #[.const ``Nat _, _, a, b]) => some ((``natLess_le, true), a, b)
  | (``Eq, #[.const ``Nat _, a, b]) | (``Ne, #[.const ``Nat _, a, b]) => some ((``natSame_eq, false), a, b)
  | _ => none

/-- A question that compares two `Int`s, and the proof that it's the same to ask a function. -/
def intAsk? (p : Expr) : Option Expr := match p.getAppFnArgs with
  | (``LT.lt, #[.const ``Int _, _, a, b]) => some (mkApp2 (mkConst ``intLess_lt) a b)
  | (``GT.gt, #[.const ``Int _, _, a, b]) => some (mkApp2 (mkConst ``intLess_lt) b a)
  | (``LE.le, #[.const ``Int _, _, a, b]) => some (mkApp2 (mkConst ``intLess_le) a b)
  | (``GE.ge, #[.const ``Int _, _, a, b]) => some (mkApp2 (mkConst ``intLess_le) b a)
  | (``Eq, #[.const ``Int _, a, b]) | (``Ne, #[.const ``Int _, a, b]) => some (mkApp2 (mkConst ``intSame_eq) a b)
  | _ => none

/-- One step that makes an `Int` from a number, or takes its size: the pool's function for it, and what goes in. -/
def intStep? (e : Expr) : Option (Name × Expr) := match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => some (``plainInt, n)
  | (``intBelow, #[n]) => some (``belowInt, n)
  | (``intSigned, #[x]) => some (``signedInt, x)
  | (``Int.natAbs, #[i]) => some (``sizeInt, i)
  | _ => none

/-- A number that has to be below a limit starts again at 0 there. Lean says that as `BitVec.ofNat w a`, and here it's written out as `a % 2 ^ w` with its proof. Otherwise the limit would only be in the type, and
nothing can be put in its place there. -/
def limited? (e : Expr) : MetaM (Option Expr) := do
  let fin (n pos a : Expr) : MetaM Expr := do
    let a := (a.rawNatLit?.map mkNatLit).getD a
    return mkApp3 (mkConst ``Fin.mk) n (← mkAppM ``HMod.hMod #[a, n]) (← mkAppM ``Nat.mod_lt #[a, pos])
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[w, a]) => return some (mkApp2 (mkConst ``BitVec.ofFin) w (← fin (← mkAppM ``HPow.hPow #[mkNatLit 2, w]) (mkApp (mkConst ``Nat.two_pow_pos) w) a))
  | (``Fin.Internal.ofNat, #[n, pos, a]) => some <$> fin n pos a
  | (``Fin.ofNat, #[n, inst, a]) => some <$> fin n (mkApp2 (mkConst ``Nat.pos_of_neZero) n inst) a
  | _ => return none

/-- `e` with `z` in the place of `a`. -/
def _root_.Lean.Expr.swapIn (z a e : Expr) : Expr := e.replace fun x => if x == a then some z else none

/-- A constructor with things that are there. It isn't one that has to be made. -/
partial def settled (s : Now) (a : Expr) : MetaM Bool := do
  if a.isFVar then return true
  -- `()` is another name for a constructor.
  if a.isConst then if let some a' ← unfoldDefinition? a then return ← settled s a'
  let some (.ctorInfo info) := a.getAppFn.constName?.bind (← getEnv).find? | return isPure s a && (← isNative (← inferType a))
  a.getAppArgs[info.numParams:].toArray.allM fun x => do
    if (← mattersFor (← inferType x)) == .gone then return true
    settled s x

/-- Is this a step with an array or a string that needs a proof? -/
def isRowStep (f : Name) (args : Array Expr) : MetaM Bool := do
  if f == ``GetElem.getElem then return (← whnfR args[0]!).isAppOf ``Array
  return [``Array.getInternal, ``Array.set, ``Array.swap, ``String.Pos.Raw.get', ``String.Pos.Raw.next', ``String.decodeChar].contains f

/-- One side of `if h : p then … else …`, without the `h`. Often only a function that asks for a rule needs that proof, and it's gone once that function is opened up. There's nothing if something
else needs it. -/
def forgetsProof? (side : Expr) : MetaM (Option Expr) := do
  unless side.isLambda do return none
  lambdaBoundedTelescope side 1 fun hs body => do
    let some h := hs[0]? | return none
    let env ← getEnv
    let body ← Meta.transform body fun e => do
      if !e.hasFVar || !e.getAppArgs.contains h then return .continue
      let .const f _ := e.getAppFn | return .continue
      if ← isRowStep f e.getAppArgs then return .continue
      if (← getsCalled f) || !(env.find? f matches some (.defnInfo _)) then return .continue
      let some e' ← unfoldDefinition? e | return .continue
      return .visit e'.headBeta
    return if body.containsFVar h.fvarId! then none else some body

theorem dite_forgets.{u} {α : Sort u} {p : Prop} {inst : Decidable p} {a : p → α} {b : ¬ p → α} {a' b' : α} (ha : ∀ h, a h = a') (hb : ∀ h, b h = b') : dite p a b = ite p a' b' := by
  split <;> simp [*]

/-- Lean puts one of these around something when it knows more about it than before, like that a number is a 1. Nothing changes for the program, so this gives what's in there, with the proof that it's the same.
What's in there can ask for proofs that speak of the number, and it gets those about the other way to say it. There's nothing if the type of what comes out depends on it. -/
def withoutCast? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c [_, u] := e.getAppFn | return none
  let args := e.getAppArgs
  unless [``Eq.ndrec_symm, ``Eq.ndrec, ``Eq.rec].contains c && args.size ≥ 6 do return none
  let (α, a, C, m, b, h) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!)
  let there (x hx : Expr) : Expr := (C.beta (if c == ``Eq.rec then #[x, hx] else #[x])).headBeta
  -- The proofs that come first, as functions of the number.
  let some asks ← (withLocalDeclD `x α fun x => do withLocalDeclD `h (← mkEq a x) fun hx => do
    let mut t := there x hx
    let mut asks := #[]
    for i in [0:args.size - 5] do
      if !mentions x t && !mentions hx t then return some asks
      let .forallE _ d r _ := t | return none
      unless i < args.size - 6 && !d.hasLooseBVars && !mentions hx d && (← isProp d) do return none
      asks := asks.push (← mkLambdaFVars #[x] d)
      t := r
    return none : MetaM (Option (Array Expr))) | return none
  let n := asks.size
  let given := args[6:6 + n].toArray
  let u' ← getLevel α
  -- `m`, with those proofs about `a`, for some proofs about `x`.
  let inner (x hx : Expr) (qs : Array Expr) : MetaM Expr := do
    let back ← mkEqSymm hx
    return mkAppN m <| (asks.zip qs).map fun (p, q) =>
      mkApp4 (mkConst ``Eq.mp [0]) (p.beta #[x]) (p.beta #[a]) (mkApp6 (mkConst ``congrArg [u', 1]) α (.sort .zero) x a p back) q
  let h' ← if c == ``Eq.ndrec_symm then mkEqSymm h else pure h
  let body ← inner b h' given
  let motive ← withLocalDeclD `x α fun x => do withLocalDeclD `h (← mkEq a x) fun hx => do
    let back ← if c == ``Eq.ndrec_symm then mkEqSymm hx else pure hx
    forallBoundedTelescope (there x hx) n fun qs _ => do
      mkLambdaFVars #[x, hx] (← mkForallFVars qs (← mkEq (mkAppN e.getAppFn (#[α, a, C, m, x, back] ++ qs)) (← inner x hx qs)))
  let refl ← mkEqRefl a
  let base ← forallBoundedTelescope (there a refl) n fun qs _ => do mkLambdaFVars qs (← mkEqRefl (mkAppN m qs))
  let same := mkAppN (mkConst ``Eq.rec [.zero, u]) (#[α, a, motive, saying (motive.beta #[a, refl]) base, b, h'] ++ given)
  let same ← args[6 + n:].foldlM (fun h a => mkCongrFun h a) same
  let body := (mkAppN body args[6 + n:]).headBeta
  return some (body, saying (← mkEq e body) same)

/-- One side of `if h : p then … else …`, for a `match` on something that's written in it, like `| 'z' => …`. Lean puts the proof that it's a `'z'` around what comes next, and what comes next is the same without it.
This gives that, with the proof. -/
def plainSide? (side p : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some body ← forgetsProof? side then return some (body, .lam `h p (← mkEqRefl body) .default)
  withLocalDeclD `h p fun h => do
    let some (body, same) ← withoutCast? (mkApp side h).headBeta | return none
    if mentions h body then return none
    return some (body, ← mkLambdaFVars #[h] same)

/-- `F` is the same for `a` and `b`, also when `F` is something that also has to know that `b` is `a`. -/
theorem same_through.{u, v} {α : Sort u} {β : Sort v} (a : α) (F : (z : α) → a = z → β) (b : α) (h : a = b) : F a rfl = F b h := by cases h; rfl

/-- What this said before, when the numbers in registers were still parts of values, and the proof that it's the same. -/
def Now.before (s : Now) (e : Expr) : MetaM (Expr × Expr) := do
  let type ← inferType e
  let u ← getLevel type
  let mut cur := e
  let mut h := mkApp2 (mkConst ``rfl [u]) type e
  for (old, new, is) in s.said do
    unless (cur.find? (· == new)).isSome do continue
    let α ← inferType old
    let f ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (cur.replace fun x => if x == new then some z else none)
    -- What decides a question can depend on how it's asked, and a proof in a structure on its other fields.
    unless ← makesSense f do
      if α.isProp then continue
      let F ← withLocalDeclD `z α fun z => do withLocalDeclD `is (← mkEq new z) fun is => do mkLambdaFVars #[z, is] (← forEveryNamed new z is (f.beta #[z]))
      unless ← makesSense F do continue
      let cur' := F.beta #[old, ← mkEqSymm is]
      h := mkApp6 (mkConst ``Eq.trans [u]) type cur' cur e (← mkEqSymm (mkAppN (mkConst ``same_through [← getLevel α, u]) #[α, type, new, F, old, ← mkEqSymm is])) h
      cur := cur'
      continue
    let cur' := f.beta #[old]
    h := mkApp6 (mkConst ``Eq.trans [u]) type cur' cur e (mkApp6 (mkConst ``congrArg [← getLevel α, u]) α type old new f is) h
    cur := cur'
  return (cur, h)

/-- The other way around: what this says by now. -/
def Now.after (s : Now) (e : Expr) : MetaM (Expr × Expr) := do
  Now.before { s with said := ← s.said.reverse.mapM fun (old, new, is) => return (new, old, ← mkEqSymm is) } e

/-- The same without the names that things have by now and without registers, and the proof that it's the same. -/
def Now.unnamed (s : Now) (e : Expr) : MetaM (Expr × Expr) := do
  -- What's in a register has a name too, but what that stands for is how the machine got it.
  let plain (e : Expr) : MetaM Expr := Meta.transform e (pre := fun x => do
    let .fvar f := x | return .continue
    let some v ← f.getValue? | return .continue
    return if v.isAppOf ``itemIn || v.isFVar || !v.hasFVar then .visit v else .continue)
  let mut cur ← plain e
  let mut h ← mkEqRefl e
  for _ in [0:8] do
    let (was, is) ← s.before cur
    let was ← plain was
    if was == cur then break
    h ← mkEqTrans is h
    cur := was
  return (cur, h)

/-- The question `p` as somebody wrote it, and `q`, which is what the machine asks by now. This goes along all the steps from one to the other, and gives the proof that they're the same. -/
def Now.along? (s : Now) (p q : Expr) : MetaM (Option Expr) := do
  let (cur, is) ← s.unnamed p
  let mut cur := cur
  let mut h ← mkEqSymm is
  for (old, new, same) in s.onTheWay.reverse do
    let (old', isOld) ← s.unnamed old
    let f ← kabstract cur old'
    unless f.hasLooseBVars do continue
    let (new', isNew) ← s.unnamed new
    let f := .lam `z (← inferType old) f .default
    unless ← makesSense f do continue
    h ← mkEqTrans h (← mkCongrArg f (← mkEqTrans isOld (← mkEqTrans same (← mkEqSymm isNew))))
    cur := f.beta #[new']
  let (q', isq) ← s.unnamed q
  unless ← isDefEq cur q' do return none
  return some (← mkEqTrans h isq)

/-- What this says once every structure in it has come apart, as far as that has happened, and the proof that it's the same. -/
def Now.apart (s : Now) (p : Expr) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let mut cur := p
  let mut h ← mkEqRefl p
  -- What was in a structure may have come apart later, and that's in front.
  for (old, new, is) in s.said.reverse ++ (s.known.reverse.filterMap fun k => k.now?.map fun (now, is, _) => (k.v, now, is)) ++ s.whole.reverse do
    unless (cur.find? (· == old)).isSome && (new.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _) do continue
    let f ← withLocalDeclD `z (← inferType old) fun z => do mkLambdaFVars #[z] (cur.replace fun x => if x == old then some z else none)
    unless ← makesSense f do continue
    let fields ← Meta.transform (f.beta #[new]) fun e => do
      let some c := e.getAppFn.constName? | return .continue
      let some info ← getProjectionFnInfo? c | return .continue
      unless e.getAppNumArgs == info.numParams + 1 && e.appArg!.isAppOfArity info.ctorName (e.appArg!.getAppNumArgs) do return .continue
      return .visit (e.appArg!.getArg! (info.numParams + info.i))
    h ← mkEqTrans h (← mkExpectedTypeHint (← mkCongrArg f is) (← mkEq cur fields))
    cur := fields
  return (cur, h)

theorem same_width {w : Nat} (a b : BitVec w) : (a = b) = (a.toNat = b.toNat) := propext BitVec.toNat_inj.symm

theorem not_true_is (a : Bool) : ((!a) = true) = ¬ (a = true) := by cases a <;> simp
theorem beq_true_is {α : Type} [BEq α] [LawfulBEq α] (a b : α) : ((a == b) = true) = (a = b) := propext beq_iff_eq
theorem bne_true_is {α : Type} [BEq α] [LawfulBEq α] (a b : α) : ((a != b) = true) = ¬ (a = b) := propext bne_iff_ne
theorem dite_of_same.{u} {α : Type u} {p q : Prop} (is : p = q) (i : Decidable p) (j : Decidable q) (a : p → α) (b : ¬ p → α) :
    dite p a b = dite q (fun h => a (is.mpr h)) (fun h => b (fun k => h (is.mp k))) := by subst is; cases Subsingleton.elim i j; rfl

/-- Prove something about a `Bool` from what's been answered about it. -/
def byAnswers? (p : Expr) : MetaM (Option Expr) := do
  let xs ← (collectFVars {} p).fvarIds.filterM fun x => do return (← whnfR (← x.getType)).isConstOf ``Bool
  if xs.isEmpty then return none
  let mut facts := #[]
  for d in ← getLCtx do
    let q := if d.type.isAppOfArity ``Not 1 then d.type.appArg! else d.type
    if let (``Eq, #[.const ``Bool _, .fvar x, b]) := q.getAppFnArgs then if xs.contains x && (b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then facts := facts.push d.toExpr
  let all ← facts.foldrM (init := p) fun h p => do mkArrow (← inferType h) p
  let alone ← tryCatchRuntimeEx (some <$> do
    let g ← mkFreshExprMVar all
    let (rest, _) ← Elab.runTactic g.mvarId! (← `(tactic| (intros; simp_all; done)))
    if rest.isEmpty then instantiateMVars g else throwError "no") fun e => if e.isInterrupt then throw e else return none
  return alone.map (mkAppN · facts)

/-- `x == y && z` as a `Bool` asks two things about `x`, `y` and `z`. Here's that question, and the proof that it's the same one. -/
partial def askedByBool? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let is (b : Expr) : Expr := eqOf (mkConst ``Bool) b (mkConst ``true)
  let part (b : Expr) : MetaM (Expr × Expr) := do match ← askedByBool? (is b) with | some r => return r | none => return (is b, ← mkEqRefl (is b))
  let (``Eq, #[.const ``Bool _, b, .const ``Bool.true _]) := p.getAppFnArgs | return none
  match b.getAppFnArgs with
  | (``Bool.and, #[x, y]) => two ``And ``Bool.and_eq_true x y (← part x) (← part y)
  | (``Bool.or, #[x, y]) => two ``Or ``Bool.or_eq_true x y (← part x) (← part y)
  | (``Bool.not, #[x]) =>
    let (x', isx) ← part x
    return some (mkNot x', ← mkEqTrans (mkApp (mkConst ``not_true_is) x) (← mkCongrArg (mkConst ``Not) isx))
  | (``Decidable.decide, #[q, inst]) => return some (q, mkApp2 (mkConst ``decide_eq_true_eq) q inst)
  | (``BEq.beq, #[α, inst, x, y]) => lawful α inst ``beq_true_is x y (eqOf α x y)
  | (``bne, #[α, inst, x, y]) => lawful α inst ``bne_true_is x y (mkNot (eqOf α x y))
  | _ => return none
where
  two (op same : Name) (x y : Expr) (x' y' : Expr × Expr) : MetaM (Option (Expr × Expr)) :=
    return some (mkApp2 (mkConst op) x'.1 y'.1, ← mkEqTrans (mkApp2 (mkConst same) x y) (← mkCongr (← mkCongrArg (mkConst op) x'.2) y'.2))
  lawful (α inst : Expr) (same : Name) (x y q : Expr) : MetaM (Option (Expr × Expr)) := do
    unless (← inferType α) == .sort 1 do return none
    let some law ← synthInstance? (mkApp2 (mkConst ``LawfulBEq [0]) α inst) | return none
    return some (q, mkApp5 (mkConst same) α inst law x y)

/-- Two structures with only one thing in them are the same if that's the same: `a = b` as a question about that, and the proof. And an array is `#[]` if its size is 0. -/
def inOneThing? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``Eq, #[α, a, b]) := p.getAppFnArgs | return none
  if let some r ← bySize? p then return some r
  if let (``BitVec, #[w]) := α.getAppFnArgs then
    let new := eqOf natType (mkApp2 (mkConst ``BitVec.toNat) w a) (mkApp2 (mkConst ``BitVec.toNat) w b)
    return some (new, saying (eqOf (.sort .zero) p new) (mkApp3 (mkConst ``same_width) w a b))
  let some (c, i) ← onlyIn? α | return none
  let some field := (getStructureFields (← getEnv) c)[i]? | return none
  let get ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← mkProjection z field)
  let new ← mkEq (get.beta #[a]) (get.beta #[b])
  let there ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← mkExpectedTypeHint (← mkCongrArg get h) new)
  let same ← mkAppM ``propext #[← mkAppM ``Iff.intro #[there, mkApp2 (← onceBy α get) a b]]
  return some (new, saying (eqOf (.sort .zero) p new) same)

/-- Is there a question like that in `p`, on its own or as a part that's put together with "and", "or" and "not"? One that's inside of a number has a decision of its own, and that has to go with it. -/
def asked? (p : Expr) (ok : Expr → Bool) : Option Expr := p.findExt? fun x =>
  if ok x then .found else if x.isForall || [``And, ``Or, ``Not, ``Iff].any x.isAppOf then .visit else if x.isConst then .done else if x.isApp && !x.getAppFn.isConst then .visit else .done

/-- The same, all the way down to numbers that `omega` can read. -/
partial def inNumbers (p : Expr) : MetaM (Expr × Expr) := do
  if let some (new, is) ← inOneThing? p then
    let (new', is') ← inNumbers new
    return (new', ← mkEqTrans is is')
  if let some q := (match p.getAppFnArgs with | (``Not, #[q]) => some q | (``Ne, #[_, a, b]) => some (mkApp3 (mkConst ``Eq p.getAppFn.constLevels!) (p.getArg! 0) a b) | _ => none) then
    let (new, is) ← inNumbers q
    return (mkNot new, saying (eqOf (.sort .zero) p (mkNot new)) (← mkCongrArg (mkConst ``Not) is))
  -- A question can also come as a `Bool`.
  if let (``Eq, #[.const ``Bool _, b, .const ``Bool.true _]) := p.getAppFnArgs then
    let same? := match b.getAppFnArgs with
      | (``String.Pos.Raw.atEnd, #[s, q]) => some (mkApp2 (mkConst ``at_end) s q)
      | (``Decidable.decide, #[q, inst]) => some (mkApp2 (mkConst ``decide_eq_true_eq) q inst)
      | _ => none
    let same? ← if b.isAppOfArity ``Decidable.decide 2 then if ← asksOwn (b.getArg! 0) then pure none else pure same? else pure same?
    if let some same := same? then
      let some (_, _, new) := (← inferType same).eq? | throwError "no equation"
      let (new', is) ← inNumbers new
      return (new', ← mkEqTrans same is)
  if let (rel, #[.const ``Nat _, inst, a, b]) := p.getAppFnArgs then if rel == ``LE.le || rel == ``LT.lt then
    let new := mkApp4 p.getAppFn (mkConst ``Nat) inst (← plain a) (← plain b)
    return (new, saying (eqOf (.sort .zero) p new) (← mkEqRefl p))
  let (``Eq, #[.const ``Nat _, a, b]) := p.getAppFnArgs | return (p, ← mkEqRefl p)
  let new := eqOf natType (← plain a) (← plain b)
  return (new, saying (eqOf (.sort .zero) p new) (← mkEqRefl p))
where
  /-- With the structures that were made here in place of their names. -/
  made (e : Expr) : MetaM Expr := do
    let mut e := e
    for x in (collectFVars {} e).fvarIds do
      if let some v ← x.getValue? then if (v.getAppFn.constName?.bind (← getEnv).find?) matches some (.ctorInfo _) then e := e.replaceFVar (mkFVar x) (← made v)
    return e
  plain (e : Expr) : MetaM Expr := do
    -- What has a name keeps it, because that's what's known about. Only a structure that was made here is opened.
    let e ← headFirst (← if ← isMatcherApp e then made e else pure e)
    if let .fvar x := e then if let some v ← x.getValue? then if (v.getAppFn.constName?.bind (← getEnv).find?) matches some (.ctorInfo _) then return v
    if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].any e.isAppOf then return mkAppN e.getAppFn (← e.getAppArgs.mapIdxM fun i a => if i ≥ 4 then plain a else pure a)
    if e.isAppOf ``OfNat.ofNat || e.isAppOf ``BitVec.toNat || e.isAppOf ``String.utf8ByteSize then return e
    -- What's known about how long an array is says it this way.
    if e.isAppOfArity ``Array.size 2 && !(e.appArg!.isAppOf ``Array.mk) then return e
    if let .proj c i b := e then
      let b ← plain b
      match ← projectCore? b i with
      | some v => return ← plain v
      | none => return .proj c i b
    -- How many there are in an array has its own name too, unless it was made here.
    if let (``Array.size, #[_, xs]) := e.getAppFnArgs then if !(← headFirst xs).isAppOf ``Array.mk then return e
    -- What's a call when the program runs stays one here too.
    if e.getAppFn.constName?.any (Lean.Compiler.hasNoInlineAttribute (← getEnv)) then return e
    match ← unfoldDefinition? e with
    | some e' => plain e'
    | none => return e

/-- A question about numbers, once every structure in it has come apart, and the proof that it's the same. -/
def Now.inNumbers (s : Now) (p : Expr) : MetaM (Expr × Expr) := do
  let mut (cur, h) ← s.apart p
  -- That says it with fewer proofs in it, and then more of it can come apart.
  for _ in [0:3] do
    let (n, is) ← Command.inNumbers cur
    let (n', is') ← s.apart n
    h ← mkEqTrans h (← mkEqTrans is is')
    if n' == cur then break
    cur := n'
  return (cur, h)
/-- A power is a loop of multiplications from the moment that it's worked out, a shift to the left goes by a power, and one to the right by a power too, if that isn't far too large. This says a question that way, with the proof that it's the same. -/
partial def withoutPowers (p : Expr) : MetaM (Expr × Expr) := do
  let some x := p.find? fun x => !x.hasLooseBVars && match x.getAppFnArgs with
      | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, _, k]) => (numeral? k).isNone
      | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, .const ``Nat _, _, _, _, _]) | (``HShiftRight.hShiftRight, #[.const ``Nat _, .const ``Nat _, _, _, _, _]) => true
      | _ => false
    | return (p, ← mkEqRefl p)
  let thm := match x.getAppFn.constName! with | ``HPow.hPow => ``nat_pow | ``HShiftLeft.hShiftLeft => ``nat_shl | _ => if (numeral? (x.getArg! 5)).isSome then ``nat_shr else ``nat_shr_far
  let is := mkApp2 (mkConst thm) (x.getArg! 4) (x.getArg! 5)
  let some (_, _, new) := (← inferType is).eq? | throwError "no equation"
  let f ← withLocalDeclD `z natType fun z => do mkLambdaFVars #[z] (p.replace fun y => if y == x then some z else none)
  unless ← makesSense f do return (p, ← mkEqRefl p)
  let p' := f.beta #[new]
  let (last, is') ← withoutPowers p'
  return (last, ← mkEqTrans (← mkExpectedTypeHint (← mkCongrArg f is) (← mkEq p p')) is')

/-- A structure that came apart twice has two names for each of its parts. This says a question with only one of them, the one that came apart later if there is one, and why it's the same.
After that come the numbers that have two names, each with a proof that they're the same. -/
def oneName (p : Expr) : MetaM (Expr × Expr × Array (Expr × Expr)) := do
  let mut twice := #[]
  let mut cur := p
  let mut h ← mkEqRefl p
  let env ← getEnv
  let mut apart := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, v, now) := (← instantiateMVars d.type).eq? | continue
    if let some (.ctorInfo c) := now.getAppFn.constName?.bind env.find? then if v.isFVar then apart := apart.push (v, now, d.toExpr, c)
  let mut seen : List (Expr × Expr × Expr) := []
  for (v, now, h', c) in apart do
    unless isStructure env c.induct && now.getAppNumArgs == c.numParams + c.numFields do continue
    let some (_, old, is) := seen.find? (·.1 == v) | seen := (v, now, h') :: seen
    for i in [0:c.numFields] do
      let (a, b) := (old.getArg! (c.numParams + i), now.getArg! (c.numParams + i))
      let back := a.isFVar && apart.any (·.1 == b) && !apart.any (·.1 == a)
      let (a, b) := if back then (b, a) else (a, b)
      unless b.isFVar && a != b do continue
      let number := (← whnfR (← inferType b)).isConstOf ``Nat
      unless number || mentions b cur do continue
      let part ← withLocalDeclD `z (← inferType v) fun z => do mkLambdaFVars #[z] (.proj c.induct i z)
      let f ← withLocalDeclD `z (← inferType b) fun z => do mkLambdaFVars #[z] (cur.replaceFVar b z)
      unless (← isDefEq (← inferType a) (← inferType b)) && (← isTypeCorrect f) do continue
      let same ← mkExpectedTypeHint (← mkCongrArg part (← if back then mkEqTrans (← mkEqSymm is) h' else mkEqTrans (← mkEqSymm h') is)) (← mkEq b a)
      if number then twice := twice.push (← mkEq b a, same)
      unless mentions b cur do continue
      let new := cur.replaceFVar b a
      h ← mkEqTrans h (← mkExpectedTypeHint (← mkCongrArg f same) (← mkEq cur new))
      cur := new
  return (cur, h, twice)

/-- Does it get smaller, once everything is said in numbers? -/
def Now.smaller? (s : Now) (p : Expr) (without : Array Expr := #[]) : MetaM (Option Expr) := do
  if let some h ← Command.smaller? p without then return some h
  let (p', is) ← s.inNumbers p
  if p' != p then if let some h ← byNumbers? p' without then return some (mkApp4 (mkConst ``Eq.mpr [0]) p p' is h)
  let (p'', is', twice) ← oneName p'
  if p'' == p' && twice.isEmpty then return none
  let found ← withLocalDeclsDND (twice.map fun (q, _) => (`same, q)) fun hs => do (← byNumbers? p'' without).mapM fun h => return mkAppN (← mkLambdaFVars hs h) (twice.map (·.2))
  return found.map fun h => mkApp4 (mkConst ``Eq.mpr [0]) p p' is (mkApp4 (mkConst ``Eq.mpr [0]) p' p'' is' h)

/-- `#[x, y, …]` as one `push` after the other. -/
partial def pushes? (α l done : Expr) : Option Expr := match l.getAppFnArgs with
  | (``List.nil, _) => some done
  | (``List.cons, #[_, x, l]) => pushes? α l (mkApp3 (mkConst ``Array.push [0]) α done x)
  | _ => none

/-- Does this put `x`, just as it is, into an array or another value? It's the body of a `let`, so `x` has no name in there. -/
partial def stored (b : Expr) (x : Nat := 0) : MetaM Bool := do
  match b with
  | .app .. =>
    let env ← getEnv
    let into := b.getAppFn.constName?.any fun c => [``Array.push, ``Array.set, ``putAt].contains c || (env.find? c matches some (.ctorInfo _))
    if into && b.getAppArgs.contains (.bvar x) then return true
    if ← stored b.getAppFn x then return true
    b.getAppArgs.anyM (stored · x)
  | .lam _ _ b _ => stored b (x + 1)
  | .letE _ _ v b _ => return (← stored v x) || (← stored b (x + 1))
  | .mdata _ b | .proj _ _ b => stored b x
  | _ => return false

/-- A `fun`, or a function that hasn't got all of its arguments yet. -/
def isNewFunction (e : Expr) : MetaM Bool := do
  if e.isLambda then return true
  let .const c _ := e.getAppFn | return false
  match (← getEnv).find? c with
  | some (.defnInfo d) => return d.value.getNumHeadLambdas > e.getAppNumArgs
  | some (.ctorInfo i) => return i.numParams + i.numFields > e.getAppNumArgs
  | _ => return false

/-- `x.val` is a call of a function too, and here it's better to see that it's a field. -/
def fieldOf (e : Expr) : MetaM Expr := do
  let .const f _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? f | return e
  if info.fromClass || e.getAppNumArgs != info.numParams + 1 then return e
  return .proj info.ctorName.getPrefix info.i e.appArg!

/-- `e`, with every number that's written in the program in the place of its name. -/
def literalsIn (e : Expr) : MetaM Expr := do
  let mut e := e
  for x in (collectFVars {} e).fvarIds do
    let some v ← x.getValue? | continue
    if v.hasFVar then continue
    e := e.replaceFVar (.fvar x) v
  -- `omega` wants an `Int` the way somebody would write it.
  return e.replace fun
    | .app (.const ``Int.ofNat _) n => (numeral? n).map fun n => mkIntLit n
    | .app (.const ``Int.negSucc _) n => (numeral? n).map fun n => mkIntLit (.negSucc n)
    | _ => none

/-- `x`, for `x.1.2`. -/
partial def rootOf? (env : Environment) (e : Expr) : Option Expr := match e with
  | .fvar _ => some e
  | .proj _ _ b => rootOf? env b
  | .app .. => do
    let info ← env.getProjectionFnInfo? (← e.getAppFn.constName?)
    if info.fromClass || e.getAppNumArgs != info.numParams + 1 then none else rootOf? env e.appArg!
  | _ => none

/-- A part of a value, like `x.1.2`, that's somewhere in `e`. -/
def fieldIn? (s : Now) (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let found ← IO.mkRef #[]
  e.forEach fun e => do if !e.hasLooseBVars && !e.isFVar then if let some x := rootOf? env e then if (s.knownFor x).isSome || s.isIn x || s.closed.any (·.2.v == x) then found.modify (·.push e)
  for e in ← found.get do
    unless (← mattersFor (← inferType e)) == .gone do return some e
  return none

/-- Is this the name of a number, or of the register where it is? -/
def isName (n : Expr) : Bool := n.isFVar || n.isAppOfArity ``BitVec.toNat 2 && n.appArg!.isFVar

/-- With each proof that got a name on the way written out again, except for the ones in `but`. -/
partial def written (e : Expr) (but : Array Expr := #[]) : MetaM Expr := do
  let mut e := e
  for x in (collectFVars {} e).fvarIds do
    if but.contains (mkFVar x) then continue
    let some v ← x.getValue? | continue
    -- `ownNames?` needs the ones that say what a number is.
    if let some (_, _, n) := (← instantiateMVars (← x.getType)).eq? then if isName n then continue
    if ← isProof (mkFVar x) then e := e.replaceFVar (mkFVar x) (← written v but)
  return e

/-- A function that goes in as an argument can hold a proof that says how long an array is with the name that this number has here. The other function doesn't know that name. So this puts the length itself back,
and says why it's the same. -/
def ownNames? (f : Expr) (args : Array Expr) (ms : Array Matters) : MetaM (Option (Expr × Expr)) := do
  let args ← (args.zip ms).mapM fun (a, m) => do if m == .gone then written a args else return a
  for a in args, m in ms do
    unless m == .gone do continue
    if (← isProof a) then continue
    for x in (collectFVars {} a).fvarIds do
      let h := mkFVar x
      let some (α, v, n) := (← instantiateMVars (← inferType h)).eq? | continue
      unless isName n && (v.find? (· == n)).isNone && (← isProof h) do continue
      -- In every argument that's only a function, and nowhere else.
      let put (n' h' : Expr) : Expr := mkAppN f ((args.zip ms).map fun (a, m) => if m == .gone then a.replace fun x => if x == n then some n' else if x == h then some h' else none else a)
      let u ← getLevel α
      -- Something that only turned a proof around isn't needed any more then. Otherwise the same function would look like a new one each time.
      let new ← Core.transform (put v (mkApp2 (mkConst ``Eq.refl [u]) α v)) (post := fun e => return match e.getAppFnArgs with
        | (``Eq.rec, xs) | (``Eq.ndrec, xs) => if xs.size ≥ 6 && xs[1]! == xs[4]! then .visit (mkAppN xs[3]! xs[6:]) else .done e
        | (``Eq.mpr, xs) | (``Eq.mp, xs) => if xs.size ≥ 4 && xs[0]! == xs[1]! then .visit (mkAppN xs[3]! xs[4:]) else .done e
        | _ => .done e)
      unless ← isTypeCorrect new do continue
      let same ← withLocalDeclD `n α fun n' => do withLocalDeclD `h (← mkEq v n') fun h' => do
        let p ← mkEq (put n' h') new
        if !(← isTypeCorrect p) then return none
        some <$> mkLambdaFVars #[n', h'] p
      let some motive := same | continue
      return some (new, ← mkAppOptM ``Eq.rec #[none, none, motive, ← mkEqRefl new, none, h])
  return none

/-- Is this only another name for a function, like `Slice.toString s := s.copy`? -/
def onlyCalls (env : Environment) (c : Name) : Bool := match env.find? c with
  | some (.defnInfo d) => let b := d.value.getLambdaBody; b.isApp && b.getAppFn.isConst && b.getAppArgs.all (·.isAtomic)
  | _ => false

/-- Does this function only say where to begin at the end of a string? It asks for the parts of a piece, and if somebody made that piece first, they'd have to come out of it again. -/
def fromTheEnd (c : Name) : Bool := [``String.Slice.revPositions, ``String.Slice.revPositionsFrom].contains c

/-- The number that the 64 bits of a `USize` say. -/
def bitsSay (x : Expr) : Expr := mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``USize.toUInt64) x)
/-- It's the same number. -/
def bitsSay_is (x : Expr) : MetaM Expr := mkExpectedTypeHint (mkApp (mkConst ``Along.usize_nat) x) (eqOf natType (mkApp (mkConst ``USize.toNat) x) (bitsSay x))

mutual

/-- Find the first thing that isn't worked out yet. `linked` says that somebody links to it, so a number has to go in a word that isn't an address, or in a box. -/
partial def find (s : Now) (e : Expr) (linked : Bool) : MetaM Spot := do
  let ready (todo : Todo) : MetaM Spot := return { todo, e }
  match e with
  | .mdata _ b => return { todo := .again b none, e }
  | .letE n t v b nd =>
    match ← (if isOnRefsType t then pure Matters.gone else mattersFor t) with
    | .gone =>
      -- `have h : a < b := …` stays known. That a function that calls itself comes to an end can need it, and then nothing in the call itself says so.
      if t.isAppOfArity ``LT.lt 4 && t.appFn!.appFn!.appFn!.appArg!.isConstOf ``Nat then
        return ← ready (.first t v fun fact => return (b.instantiate1 fact, ← mkEqRefl (b.instantiate1 fact)))
      ready (.again (b.instantiate1 v) none)
    | m =>
      if !b.hasLooseBVars then return ← ready (.again b none)
      -- A structure with only one thing in it is that thing, so there's nothing to make.
      if let some (.ctorInfo c) := v.getAppFn.constName?.bind (← getEnv).find? then
        -- And whether a loop goes on is something to do, and not something to keep.
        if (← onlyField? c.induct).isSome || c.induct == ``ForInStep then if ← settled s v then return ← ready (.again (b.instantiate1 v) none)
      -- A number that's in an array has a box around it. If the same number goes into something else, then so does the box.
      let boxed ← if m == .linked then pure false else stored b
      if boxed && v.isFVar && (s.knownFor v).isSome then return ← ready (.again (b.instantiate1 v) none)
      let item ← if !boxed then pure false else if v.isAppOf ``itemIn then pure true else if v.isAppOf ``GetElem.getElem then pure ((← whnfR (v.getArg! 0)).isAppOf ``Array) else pure false
      let spot ← find s v (m == .linked || item)
      match spot.todo with
      | .done => if m == .linked || isSmall v then ready (.again (b.instantiate1 v) none) else return { todo := .bind, e := v, fill := fun z => .letE n t z b nd, whole := false }
      | _ => return spot.inside fun z => .letE n t z b nd
  | _ =>
  -- A number that Lean worked out when the value was made. It's in the cell.
  if let some x ← asksHidden? e then return ← hidden s e x
  -- The rest of what Lean keeps in its own values comes from its own C.
  match e.getAppFnArgs with
  | (``String.hash, #[x]) | (``Literal.natHash, #[x]) =>
    let spot ← find s x true
    return ← if spot.todo matches .done then ready .text else return spot.inside (mkApp e.appFn!)
  -- What's in a new literal is clear already, and so is which hash it gets.
  | (``Literal.hash, #[x]) => if x.getAppFn.constName?.bind (← getEnv).find? matches some (.ctorInfo _) then return ← ready (.again (← whnfCore (← unfoldDefinition e)) none)
  | (``Expr.mkData, _) | (``Level.mkData, _) =>
    let (e', same) ← fromC e
    return ← ready (.again e' (some same))
  | (``Expr.mkDataForBinder, _) | (``Expr.mkDataForLet, _) => return ← ready (.again (← unfoldDefinition e) none)
  | (``byItself, #[_, x]) =>
    if let some (part, spot) ← outOf s x true then return spot.inside fun z => mkApp e.appFn! (x.replace fun y => if y == part then some z else none)
    return ← ready (if (collectFVars {} x).fvarIds.size ≤ 1 && (← isQuiet x) then .again x none else .aside)
  | (``cannot, _) => return ← ready .limit
  | (``bitFor, #[b]) => if b.isFVar && ((s.knownFor b).isSome || s.isIn b) then return ← ready (.bit b)
  | _ => pure ()
  let native ← isNative (← inferType e)
  if e.isFVar then
    if (s.knownFor e).isSome || s.isIn e then return ← if linked || !native then ready .done else ready (.unbox e)
    unless native do return ← ready .done
  if let some e' ← limited? e then return ← ready (.again e' none)
  if let some e' ← default? e then return ← ready (.again e' none)
  -- The first of two answers can settle it. Then nobody has to work out the second one.
  match e.getAppFnArgs with
  -- In a plain `Id.run do`, a step is only what it gives.
  | (``Pure.pure, #[m, _, _, x]) => if (← whnfR m).isAppOf ``Id then return ← ready (.again x none)
  | (``Bind.bind, #[m, _, α, _, x, .lam n _ b _]) => if (← whnfR m).isAppOf ``Id then
      -- With a state, each step gives a pair, and a `match` right after it takes that apart. Nobody has to make it.
      let taken := b.getAppFn.isConst && !(← isNative α) && b.getAppArgs.any (· == .bvar 0) && (b.getAppArgs.filter (·.hasLooseBVar 0)).size == 1
      let there ← if (x.getAppFn.constName?.bind (← getEnv).find?) matches some (.ctorInfo _) then settled s x else pure false
      if (taken && (← isMatcherApp b)) || there then return ← ready (.again (b.instantiate1 x) none)
      return ← ready (.again (.letE n α x b false) none)
  | (``Id.run, #[_, x]) => return ← ready (.again x none)
  | (``Bool.toNat, #[.const ``Bool.true _]) => return ← ready (.again (mkNatLit 1) none)
  | (``Bool.toNat, #[.const ``Bool.false _]) => return ← ready (.again (mkNatLit 0) none)
  | (``and, #[.const ``Bool.true _, x]) => return ← ready (.again x (some (mkApp (mkConst ``Bool.true_and) x)))
  | (``and, #[no@(.const ``Bool.false _), x]) => return ← ready (.again no (some (mkApp (mkConst ``Bool.false_and) x)))
  | (``or, #[.const ``Bool.false _, x]) => return ← ready (.again x (some (mkApp (mkConst ``Bool.false_or) x)))
  | (``or, #[yes@(.const ``Bool.true _), x]) => return ← ready (.again yes (some (mkApp (mkConst ``Bool.true_or) x)))
  -- If there's more to do for the second one, like a call, the first one, once it's in a register, decides if anybody has to do that. Then a function that calls itself there can go around in circles, and needs no more of the stack for each round.
  | (``and, #[x, y]) => if x.isFVar && !s.isValue x && !y.isFVar && !isPure s y then return ← ready (← firstAsk x fun b => mkApp2 (mkConst ``and) b y)
  | (``or, #[x, y]) => if x.isFVar && !s.isValue x && !y.isFVar && !isPure s y then return ← ready (← firstAsk x fun b => mkApp2 (mkConst ``or) b y)
  | _ => pure ()
  -- A proof says that the program never gets here.
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``absurd, args => if args.size ≥ 4 then return ← ready (.never (mkApp args[3]! args[2]!))
  | some ``False.elim, args | some ``False.rec, args | some ``False.casesOn, args => if args.size ≥ 2 then return ← ready (.never args[1]!)
  | _, _ => pure ()
  -- A part of something that's written out.
  if native && isPure s e then if let .proj _ i b := e then
    let made ← whnfR b
    if let some (.ctorInfo c) := made.getAppFn.constName?.bind (← getEnv).find? then if made.getAppNumArgs == c.numParams + c.numFields then return ← ready (.again (made.getArg! (c.numParams + i)) none)
  if native && isPure s e then if let .const c _ := e.getAppFn then if let some i := (← getEnv).getProjectionFnInfo? c then if !i.fromClass && e.getAppNumArgs == i.numParams + 1 then
    let made ← whnfR e.appArg!
    if made.isAppOf i.ctorName then return ← ready (.again (made.getArg! (i.numParams + i.i)) none)
  if native && isPure s e then
    -- Which case it is may be clear by now.
    if let .const c _ := e.getAppFn then if (← getMatcherInfo? c).isSome || (← majorOf? c).isSome then
      let e' ← headFirst e
      if e' != e then return ← ready (.again e' none)
  if e.isAppOf ``BEq.beq then
    let e' ← plainly e
    if e' != e then return ← ready (.again e' none)
  if native then if let some spot ← natural s e linked then return spot
  -- A proof in there can still be about a value. That doesn't matter, because it isn't there when the program runs.
  if ← pure native <&&> (pure (isPure s e) <||> return isPure s (← withoutProofs e)) then
    if ← isQuiet e then return ← ready (if linked then .box else .done)
    if let some spot ← quietly e then return spot
  -- Something is done with a number that's still in a box.
  match e with
  | .proj c i b =>
    if ← isNative (← inferType b) then if let some name := (getStructureFields (← getEnv) c)[i]? then return ← ready (.again (← mkProjection b name) none)
    return ← field s e b fun z => .proj c i z
  | _ => pure ()
  let f := e.getAppFn
  let args := e.getAppArgs
  if (f.isConstOf ``closure && args.size == 5) || (f.isConstOf ``closureOn && args.size == 6) then
    let i := args.size - 1
    let spot ← find s args[i]! true
    return ← if spot.todo matches .done then ready (.closed args[i]!) else return spot.inside fun z => mkAppN f (args.set! i z)
  if ← isNewFunction e then
    -- What it remembers is only what it needs, and not all of a value that this is in.
    if let some x ← fieldIn? s e then
      let spot ← find s x true
      unless spot.todo matches .done do return spot.inside fun z => e.replace fun y => if y == x then some z else none
    return ← ready .close
  if f.isLambda then
    let .lam n t b _ := f | unreachable!
    return ← ready (.again (.letE n t args[0]! (mkAppN b (args[1:].toArray.map (·.liftLooseBVars 0 1))) false) none)
  if f.isLet || f.isMData || f.isProj then
    let g ← headFirst f
    if g != f then return ← ready (.again (mkAppN g args) none)
    -- The function that somebody calls is still in a value.
    let spot ← find s f true
    unless spot.todo matches .done do return spot.inside fun z => mkAppN z args
  if e.isStringLit then return ← ready .row
  -- A function that somebody handed over. It gets one argument at a time.
  if f.isFVar && args.size > 0 && ((s.knownFor f).isSome || s.isIn f) then
    let g := mkAppN f args.pop
    let some (α, β) := (← whnf (← inferType g)).arrow? | throwError "I can't call this function yet, because what it answers has another type each time:{indentExpr e}"
    return ← ready (.again (mkApp4 (mkConst ``applied) α β g (mkApp2 (mkConst ``Held.mk [0]) α args.back!)) none)
  let .const c us := f | throwError "I don't know how to work this out:{indentExpr e}"
  let env ← getEnv
  -- Lean puts this one right here, and it only keeps it closed for its own proofs. The type of what comes out can speak of what goes in, like a place that's below the size of a hash map. So it's opened up before any of that gets another name.
  if Lean.Compiler.hasInlineAttribute env c then if let some (e', same) ← unlocked? e then return ← ready (.again e' (some same))
  -- What decides this isn't about numbers, so it goes by what the function for that says.
  if [``ite, ``dite].contains c && args.size ≥ 5 then if ← asksOwn args[1]! then
    let same ← over args[5:] (mkApp5 (mkConst (if c == ``ite then ``ite_by else ``dite_by) us) args[0]! args[1]! args[2]! args[3]! args[4]!)
    let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
    let some d := args[2]!.getAppFn.constName? | return ← ready (.again e' (some same))
    let some d := decidedHere? env d | return ← ready (.again e' (some same))
    -- There's a name for that `Bool`, so it's said that way from the start.
    let old := mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!
    let e' := e'.replace fun x => if x == old then some (mkAppN (mkConst d) args[2]!.getAppArgs) else none
    return ← ready (.again e' (some (saying (← mkEq e e') same)))
  if c == ``Decidable.decide && args.size == 2 then if ← asksOwn args[0]! then return ← yesOrNo s e args[0]! args[1]!
  if c == ``applied && args.size ≥ 4 then
    let (g, x) := (args[2]!, args[3]!)
    -- Do we know by now which one it is?
    if g.isLambda || (g.getAppFn.isConst && !g.isAppOf ``applied) then return ← ready (.again (mkAppN g #[← opened (mkApp2 (mkConst ``Held.get [0]) args[0]! x)] |>.headBeta.beta args[4:]) none)
    let spot ← find s g true
    unless spot.todo matches .done do return spot.inside fun z => mkAppN f (args.set! 2 z)
    if ← isWorld args[0]! then
      unless (s.knownFor x).isSome do return { (← ready .world) with e := x, fill := fun z => mkAppN f (args.set! 3 z), whole := false }
    else
    let spot ← find s x true
    unless spot.todo matches .done do return spot.inside fun z => mkAppN f (args.set! 3 z)
    if args.size > 4 then throwError "I don't know how to work this out:{indentExpr e}"
    return ← ready .call
  -- A letter made of its number, with the proof that there is such a letter: only the number is there when the program runs.
  if native && (env.find? c matches some (.ctorInfo _)) then if let some spot ← boxedIn s e args then return spot
  if let some info ← getMatcherInfo? c then
    if let some e' ← byWriting? e then return ← ready (.again e' none)
    let first := info.getFirstDiscrPos
    return ← choosing s e (List.range info.numDiscrs |>.map (first + ·))
  if let some (e', same) ← withoutCast? e then return ← ready (.again e' (some same))
  if let some i ← majorOf? c then
    if _ : i < args.size then return ← choosing s e [i]
  if let some spot ← rowing s e c args then return spot
  if c == ``ite && args.size ≥ 5 then
    let (p, inst, a, b) := (args[1]!, args[2]!, args[3]!, args[4]!)
    let more (z : Expr) := mkAppN z args[5:]
    return ← asking s e p inst (fun p i => mkAppN f (args.set! 1 p |>.set! 2 i))
      (fun h => return (more a, some (← over args[5:] (mkApp6 (mkConst ``when_ite_yes us) args[0]! p inst h a b))))
      (fun h => return (more b, some (← over args[5:] (mkApp6 (mkConst ``when_ite_no us) args[0]! p inst h a b))))
  if c == ``dite && args.size ≥ 5 then
    let (p, inst, a, b) := (args[1]!, args[2]!, args[3]!, args[4]!)
    if let (some a, some b) := (← forgetsProof? a, ← forgetsProof? b) then return ← ready (.again (mkAppN (mkConst ``ite us) (#[args[0]!, p, inst, a, b] ++ args[5:])) none)
    if let (some (a', ha), some (b', hb)) := (← plainSide? a p, ← plainSide? b (mkNot p)) then
      let e' := mkApp5 (mkConst ``ite us) args[0]! p inst a' b'
      let same := mkAppN (mkConst ``dite_forgets us) #[args[0]!, p, inst, a, b, a', b', ha, hb]
      return ← ready (.again (mkAppN e' args[5:]) (some (← over args[5:] (saying (← mkEq (mkAppN f args[:5]) e') same))))
    if !isPure s p && (← whnf (← inferType args[0]!)).isSort then if (← inferType args[0]!) matches .sort (.succ _) then
      -- The answer is a proof, so what's asked should be what the proof is about.
      -- But `decide q` by itself is how some questions get asked in the first place.
      let decides := match p.getAppFnArgs with | (``Eq, #[_, b, _]) => b.isAppOf ``Decidable.decide | _ => false
      if let some (q, is) ← if decides then pure none else askedByBool? p then if let some inst' ← synthInstance? (mkApp (mkConst ``Decidable) q) then
        let same := mkAppN (mkConst ``dite_of_same [(← inferType args[0]!).sortLevel!.dec.getD 0]) #[args[0]!, p, q, is, inst, inst', a, b]
        let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
        return ← ready (.again (mkAppN e' args[5:]) (some (← over args[5:] same)))
      let same ← mkAppM ``askFor_eq #[p, inst, a, b]
      let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
      return ← ready (.again (mkAppN e' args[5:]) (some (← over args[5:] same)))
    return ← asking s e p inst (fun p i => mkAppN f (args.set! 1 p |>.set! 2 i))
      (fun h => return ((mkApp a h).headBeta.beta args[5:], some (← over args[5:] (mkApp6 (mkConst ``when_dite_yes us) args[0]! p inst h a b))))
      (fun h => return ((mkApp b h).headBeta.beta args[5:], some (← over args[5:] (mkApp6 (mkConst ``when_dite_no us) args[0]! p inst h a b))))
  if c == ``askFor && args.size ≥ 7 then
    -- What it asked before, when the numbers in registers were still parts of values.
    let proofOf (p : Expr) (yes : Bool) (q h : Expr) : MetaM Expr := do
      let (q', is) ← s.before q
      let (q', is) ← if s.items.isEmpty then pure (q', is) else do
        -- What was read has a name by now.
        let read ← Meta.transform q' (pre := fun x => do
          let .fvar f := x | return .continue
          let some v ← f.getValue? | return .continue
          return if v.isAppOf ``itemIn || v.isFVar then .visit v else .continue)
        let (read, isRead) ← s.before read
        let (q'', is') ← { s with said := s.items }.before read
        pure (q'', ← mkEqTrans is' (← mkEqTrans isRead is))
      if let (``Eq, #[_, a, _]) := q'.getAppFnArgs then if let (``textSame, #[x, y]) := a.getAppFnArgs then
        let iff := mkApp2 (mkConst ``textSame_iff) x y
        let h := mkApp4 (mkConst ``Eq.mpr [0]) (if yes then q' else mkNot q') (if yes then q else mkNot q) (← if yes then pure is else mkCongrArg (mkConst ``Not) is) h
        let h ← if yes then mkAppM ``Iff.mp #[iff, h] else mkAppM ``mt #[← mkAppM ``Iff.mpr #[iff], h]
        let now := eqOf (mkConst ``String) x y
        if ← isDefEq now p then return h
        -- By now a structure may have come apart, and then the question is about its field.
        let (p', apart) ← s.apart p
        unless ← isDefEq now p' do throwError "I can't tell what this has to do with the question before:{indentExpr p}"
        let is ← if yes then pure apart else mkCongrArg (mkConst ``Not) apart
        let (p, now) := if yes then (p, now) else (mkNot p, mkNot now)
        return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p now is h)
      if let some x := q'.find? fun x => [``natLess, ``natSame, ``intLess, ``intSame].any (x.isAppOfArity · 2) then
        -- The machine asked a function, and this is what the answer means.
        let h := mkApp4 (mkConst ``Eq.mpr [0]) (if yes then q' else mkNot q') (if yes then q else mkNot q) (← if yes then pure is else mkCongrArg (mkConst ``Not) is) h
        return ← sayMeant q' yes h p x
      -- A number that's too large for a register was worked out on the way. Unfolding that would take forever, but `omega` can tell.
      let large := (← plainly p).find? fun x => (numeral? x).any (· ≥ 2 ^ 63)
      if large.isSome then
        let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
        let h := mkApp4 (mkConst ``Eq.mpr [0]) (if yes then q' else mkNot q') (if yes then q else mkNot q) is h
        let (goal, said) ← if yes then pure (← plainly p, ← zetaReduce q') else pure (mkNot (← plainly p), mkNot (← zetaReduce q'))
        return ← withLocalDeclD `h said fun h' => do return saying (if yes then p else mkNot p) ((← byNumbers goal).replaceFVar h' h)
      unless ← isDefEq q' p do
        -- By now a structure may have come apart, and then the question is about its field.
        let (p', apart) ← s.apart p
        if ← isDefEq q' p' then
          let is ← mkEqTrans (saying (eqOf (.sort .zero) p q') apart) is
          let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
          let (p, q) := if yes then (p, q) else (mkNot p, mkNot q)
          return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p q is h)
        -- Or there's a power in it.
        let (plain, was) ← withoutPowers p'
        if ← pure (plain != p') <&&> isDefEq q' plain then
          let is ← mkEqTrans (← mkEqTrans apart was) (← mkEqTrans (saying (eqOf (.sort .zero) plain q') (← mkEqRefl plain)) is)
          let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
          let (p, q) := if yes then (p, q) else (mkNot p, mkNot q)
          return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p q is h)
        -- Or it's about something that has another way to work it out, like the length of a list.
        let (later, was) ← s.after p
        if ← pure (later != p) <&&> isDefEq q' later then
          let is ← mkEqTrans (← mkEqSymm (saying (eqOf (.sort .zero) q' p) was)) is
          let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
          let (p, q) := if yes then (p, q) else (mkNot p, mkNot q)
          return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p q is h)
        let (p', is') ← s.inNumbers p'
        let apart ← mkEqTrans apart is'
        let is ← if yes then pure apart else mkCongrArg (mkConst ``Not) apart
        let (p, now) := if yes then (p, p') else (mkNot p, mkNot p')
        -- What was asked may also be a `Bool`.
        let (qn, isq) ← inNumbers q
        let isq ← if yes then pure isq else mkCongrArg (mkConst ``Not) isq
        let (q, qn) := if yes then (q, qn) else (mkNot q, mkNot qn)
        return ← withLocalDeclD `h qn fun h' => do
          let fits ← if let some h ← byNumbers? now then pure h else if let some h ← byAnswers? now then pure h else byNumbers now
          return mkApp4 (mkConst ``Eq.mpr [0]) p now is (fits.replaceFVar h' (mkApp4 (mkConst ``Eq.mp [0]) q qn isq h))
      let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
      let (p, q) := if yes then (p, q) else (mkNot p, mkNot q)
      return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p q is h)
    let proof (yes : Bool) (q h : Expr) : MetaM Expr := do
      let p := args[1]!
      if s.onTheWay.isEmpty then return ← proofOf p yes q h
      tryCatchRuntimeEx (proofOf p yes q h) fun e => do
        if e.isInterrupt then throw e
        let some is ← s.along? p q | throw e
        let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
        let (p, q) := if yes then (p, q) else (mkNot p, mkNot q)
        return saying p (mkApp4 (mkConst ``Eq.mpr [0]) p q is h)
    let q := args[3]!
    return ← asking s e q args[4]! (fun q i => mkAppN f (args.set! 3 q |>.set! 4 i))
      (fun h => do let hp ← proof true q h; return ((mkApp args[5]! hp).headBeta.beta args[7:], some (← over args[7:] (← mkAppOptM ``askFor_yes #[none, none, none, args[2]!, args[4]!, args[5]!, args[6]!, h, hp]))))
      (fun h => do let hp ← proof false q h; return ((mkApp args[6]! hp).headBeta.beta args[7:], some (← over args[7:] (← mkAppOptM ``askFor_no #[none, none, none, args[2]!, args[4]!, args[5]!, args[6]!, h, hp]))))
  if c == ``cond && args.size == 4 then
    return ← ready (.again (← mkAppOptM ``Bool.casesOn #[some (.lam `x (mkConst ``Bool) args[0]! .default), args[1]!, args[3]!, args[2]!]) none)
  if c == ``Decidable.decide && args.size == 2 then
    let (p, inst) := (args[0]!, args[1]!)
    return ← asking s e p inst (fun p i => mkApp2 f p i)
      (fun h => return (mkConst ``true, some (mkApp3 (mkConst ``decide_eq_true) p inst h)))
      (fun h => return (mkConst ``false, some (mkApp3 (mkConst ``decide_eq_false) p inst h)))
  -- What a function in `New` wants to do, or one that works with references.
  if let some spot ← doing s e c args then return spot
  if let some spot ← stepping s e c args then return spot
  if let some (.ctorInfo info) := env.find? c then
    if c == ``Nat.succ then return ← ready (.again (← mkAppM ``HAdd.hAdd #[args[0]!, mkNatLit 1]) none)
    if info.induct == ``Int && args.size == 1 then
      let n := args[0]!
      -- A small number from the program has its word right there.
      if let some k := numeral? n then if k < 2 ^ (s.intBits - 1) then return ← ready .box
      -- `omega` only knows a number that's written the usual way.
      if let .lit (.natVal k) := n then return ← ready (.again (mkApp f (mkNatLit k)) none)
      if c == ``Int.negSucc then return ← ready (.again (mkApp (mkConst ``intBelow) (← addOf n (mkNatLit 1))) (some (mkApp (mkConst ``int_succ) n)))
      -- Otherwise the number inside has to be a value, and the `Int` comes from that.
      let spot ← find s n true
      return ← if spot.todo matches .done then ready .row else pure (spot.inside (mkApp f))
    if ownWay.contains info.induct then throwError "So far I can't make this in one go:{indentExpr e}"
    -- It may be the very thing that somebody took apart. Then there's no need for a new one.
    if let some k := s.known.find? fun k => k.now?.any (·.1 == e) && s.has.any (fun | .value v .. => v == k.v | _ => false) then
      if let some (_, is, _) := k.now? then return ← ready (.again k.v (some (← mkEqSymm is)))
    -- What Lean keeps in there too comes first. The new cell has a place for each of those.
    let first ← hiddenOf e
    if first.isEmpty then return ← if let some spot ← fieldsOf s e info then return spot else ready .alloc
    -- If one of the parts is new too, it's clear now which constructor that is. So it stays the way it is until the numbers are there, as long as it doesn't keep any itself.
    let mut later := e
    for a in args[info.numParams:] do
      let some (.ctorInfo info') := a.getAppFn.constName?.bind env.find? | continue
      if a.getAppNumArgs == info'.numParams || !(← hiddenOf a).isEmpty then continue
      if let some spot ← fieldsOf s a info' then return spot.inside fun z => mkAppN f (args.map fun x => if x == a then z else x)
      later := later.replace fun x => if x == a then some (.sort .zero) else none
    if later == e then if let some spot ← fieldsOf s e info then return spot
    let worked (h : Expr) : MetaM Expr := if h.isAppOf ``Expr.data && c == ``Expr.const then pure (mkAppN (mkConst ``constData) args) else workedOut h
    return ← ready (.again (← first.foldlM (init := e) fun x h => do mkAppM ``withKept #[x, h.appFn!, ← worked h]) none)
  if c == ``withKept && args.size == 5 then
    let (x, h) := (args[2]!, args[4]!)
    let role ← roleOf args[1]!
    let put (z : Expr) := mkAppN f (args.set! 4 z)
    -- The numbers that come out of values are first, each of them once.
    if h.isAppOf ``Expr.mkData || h.isAppOf ``Level.mkData then if let some (part, spot) ← outOf s h false then
      return spot.inside fun z => put (h.replace fun y => if y == part then some z else none)
    let spot ← find s h (role == .linked)
    unless spot.todo matches .done do return spot.inside put
    if role != .linked && !isSmall h then return { todo := .bind, e := h, fill := put, whole := false }
    unless x.isAppOf ``withKept do
      let some (.ctorInfo info) := x.getAppFn.constName?.bind env.find? | throwError "not a constructor"
      -- While the number got worked out, a part of the value may have come apart.
      if let some spot ← fieldsOf s x info then return spot.inside fun z => mkAppN f (args.set! 2 z)
      return ← ready .alloc
    let spot ← find s x linked
    return ← if spot.todo matches .alloc then ready .alloc else return spot.inside fun z => mkAppN f (args.set! 2 z)
  -- A field of a structure.
  if let some info ← getProjectionFnInfo? c then
    if _ : info.numParams < args.size then
      if info.fromClass then
        let some e' ← (do if let some e' ← unfoldProjInst? e then return some e' else unfoldDefinition? e) | throwError "I can't look into this:{indentExpr e}"
        -- It's an operation on numbers, and one of them is still in a box. A hash isn't one: that of a large number comes from its lowest word, so nobody has to ask if the number is small.
        if native && c != ``Hashable.hash then if let some spot ← boxedIn s e args then return spot
        return ← ready (.again (← opened e') none)
      -- The number of a letter: that's nothing to take out, because a letter is that number.
      if native then if ← isNative (← inferType args[info.numParams]) then if let some spot ← boxedIn s e args then return spot
      let some e' ← unfoldDefinition? e | throwError "I can't look into this:{indentExpr e}"
      return ← ready (.again e' none)
  -- A function of Lean's own that gets called takes its numbers the way it says below. If they came out of their boxes here, they'd go right back in.
  if native then
    let onNumbers ← if isC env c then pure true else if (env.getModuleIdxFor? c).any fun i => [`Init, `Std].contains env.header.moduleNames[i.toNat]!.getRoot then (! ·) <$> getsCalled c else pure false
    if onNumbers then if let some spot ← boxedIn s e args then return spot
  -- Another function.
  if let some thm ← faster? c then
    let same := mkConst thm us
    if let some (_, a, b) := (← inferType same).eq? then
      if a == f then
        return ← ready (.again (mkAppN b args) (some (← over args same)))
  let types ← fnArgs f args
  let deciding ← args.mapM fun a => return (← whnfR (← inferType a)).isAppOf ``Decidable
  let mut order := List.range args.size
  -- With an array around, there's a lot to remember. The next number to count with, like `i + 1`, is always there to work out, so that comes after everything else.
  if ← args.anyM fun a => return (← whnfR (← inferType a)).isAppOf ``Array then
    let counts (a : Expr) : MetaM Bool := do
      if a.isFVar || (collectFVars {} a).fvarIds.size > 1 then return false
      isNative (← inferType a)
    let last ← order.filterM fun i => return types[i]! != .gone && (← counts args[i]!)
    order := order.filter (!last.contains ·) ++ last
  let opens ← opensUp c
  let idle ← idleIn c
  let inPlace := opens && ((← getReducibilityStatus c) != .semireducible || Lean.Compiler.hasInlineAttribute env c || Lean.Compiler.hasAlwaysInlineAttribute env c || Lean.Compiler.hasMacroInlineAttribute env c || onlyCalls env c || fromTheEnd c)
  for i in order do
    let m := types[i]!
    if m == .gone || idle[i]?.getD false then continue
    -- Lean writes this function out right here, so it only asks for the parts of a structure, and nobody has to make that.
    if inPlace then if ← isParts args[i]! then
      let some spot ← partly s args[i]! | continue
      -- The type of an iterator over a string speaks of that string. Then it changes there too.
      if ← args.anyM fun a => do return mentions spot.e a && a != args[i]! && (← isTypeFormer a) then
        return { spot with fill := fun z => e.replace fun x => if x == spot.e then some z else none, whole := false }
      return spot.inside fun z => mkAppN f (args.set! i z)
    -- A letter that's written out needs no register, and what gets opened up only hands it on.
    if opens then if let (``Char.ofNat, #[n]) := args[i]!.getAppFnArgs then if (numeral? n).isSome then continue
    -- Whether a loop goes on is something to do, and not something to keep.
    if (← whnfR (← inferType args[i]!)).isAppOf ``ForInStep then if ← settled s args[i]! then continue
    -- Neither is there anything to make for a structure with only one thing in it, or for one that somebody just took apart, when this function gets opened up anyway. If it uses a new literal only once, that can wait too: then it's
    -- clear in there which hash it needs.
    if opens then if let some (.ctorInfo k) := args[i]!.getAppFn.constName?.bind env.find? then if s.known.any (·.now?.any (·.1 == args[i]!)) || (← onlyField? k.induct).isSome || (k.induct == ``Literal && (← usesOnce c i)) then if ← settled s args[i]! then continue
    -- A number that's in a register can stay there, because the function doesn't get it: it gets opened up right here.
    if opens && native && m == .linked && isSmall args[i]! && !s.isValue args[i]! && (numeral? args[i]!).isNone then if (← whnfR (← inferType args[i]!)).isConstOf ``Nat then continue
    let spot ← find s args[i]! (m == .linked)
    -- What decides a question about this number has to change with it.
    let put (z : Expr) := mkAppN f (args.mapIdx fun j a => if j == i then z else if deciding[j]! then a.replace fun x => if x == args[i]! then some z else none else a)
    match spot.todo with
    | .done => if m == .native && !isSmall args[i]! then return { todo := .bind, e := args[i]!, fill := put, whole := false }
    | _ => return spot.inside put
  if ← getsCalled c then
    if let some (e', same) ← ownNames? f args types then return ← ready (.again e' (some same))
    return ← ready .call
  let some e' ← unfoldDefinition? e |
    let some (e', same) ← unlocked? e | cantLook c
    return ← ready (.again (← opened e') (some same))
  ready (.again (← opened e') none)
where
  /-- Is the `Bool` `x` true or false? From there on, `put x` is `put true` or `put false`. -/
  firstAsk (x : Expr) (put : Expr → Expr) : MetaM Todo := do
    let bool := mkConst ``Bool
    let f ← withLocalDeclD `b bool fun b => do mkLambdaFVars #[b] (put b)
    let on (b h : Expr) : MetaM (Expr × Option Expr) := return (put b, some (saying (← mkEq (put x) (put b)) (← mkCongrArg f h)))
    let yes := mkConst ``true
    return .ask (eqOf bool x yes) (mkApp2 (mkConst ``instDecidableEqBool) x yes) (on yes) fun h => on (mkConst ``false) (mkApp2 (mkConst ``not_true) x h)
  /-- `p` or `¬ p`, from an answer about `natLess`, `natSame` or one of the two for `Int`. -/
  sayMeant (q : Expr) (yes : Bool) (h p x : Expr) : MetaM Expr := do
    let xs := x.getAppArgs
    let thm := match x.getAppFn.constName? with | some ``natLess => ``natLess_lt | some ``intLess => ``intLess_lt | some ``intSame => ``intSame_eq | _ => ``natSame_eq
    let means := mkApp2 (mkConst thm) xs[0]! xs[1]!
    let some (_, m, y) := (← inferType means).eq? | throwError "no equation"
    let around ← withLocalDeclD `z (.sort .zero) fun z => do mkLambdaFVars #[z] (q.replace fun e => if e == y then some z else none)
    let old := around.beta #[m]
    let (old, now) := if yes then (old, q) else (mkNot old, mkNot q)
    let is ← mkCongrArg around means
    let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
    let goal := if yes then p else mkNot p
    let h := mkApp4 (mkConst ``Eq.mpr [0]) old now is h
    -- A number that's written in the program can have a name by now, and one that's too large for a register was worked out on the way. `omega` doesn't look at what a name stands for.
    let (old, h) ← do let old' ← literalsIn (← zetaReduce old); pure (old', saying old' h)
    let p ← plainly p
    withLocalDeclD `h old fun h' => do return saying goal ((← byNumbers (if yes then p else mkNot p)).replaceFVar h' h)
  /-- `f args = g args`, from `f = g`. -/
  over (args : Array Expr) (h : Expr) : MetaM Expr := args.foldlM (fun h a => mkCongrFun h a) h
  fnArgs (f : Expr) (args : Array Expr) : MetaM (Array Matters) := do
    let mut t ← inferType f
    let mut out := #[]
    for a in args do
      unless t.isForall do t ← whnf t
      let .forallE _ d b _ := t | throwError "not a function"
      out := out.push (← mattersFor d)
      t := b.instantiate1 a
    return out

/-- Is this a structure, and not one that somebody has already? -/
partial def isParts (a : Expr) : MetaM Bool := do
  if a.isFVar then return false
  let .const c _ := (← whnfR (← inferType a)).getAppFn | return false
  return isStructure (← getEnv) c && !isClass (← getEnv) c && !ownWay.contains c

/-- The next thing to do for the parts of the structure `a`, without making it. There's nothing if they're all there. -/
partial def partly (s : Now) (a : Expr) : MetaM (Option Spot) := do
  if ← settled s a then return none
  -- A range keeps its next number as `some i`, and that comes apart just the same.
  if let some (.ctorInfo info) := a.getAppFn.constName?.bind (← getEnv).find? then if isStructure (← getEnv) info.induct || info.name == ``Option.some then
    let args := a.getAppArgs
    for j in [info.numParams:args.size] do
      if (← mattersFor (← inferType args[j]!)) == .gone then continue
      if let some spot ← partly s args[j]! then return some (spot.inside fun z => mkAppN a.getAppFn (args.set! j z))
    return none
  let native ← isNative (← inferType a)
  let spot ← find s a !native
  if spot.todo matches .done then return if native && !isSmall a then some { todo := .bind, e := a, fill := id, whole := false } else none
  return some spot

/-- `p.byteIdx`. Which place that is may be written there, like in `⟨i⟩` or `0`. -/
partial def numberOfPlace (p : Expr) : MetaM Expr := do
  let v ← if p.hasFVar then headFirst p else whnf p
  let v ← if v.isAppOfArity ``String.Pos.Raw.mk 1 then pure v else if let some v ← unfoldDefinition? p then headFirst v else pure v
  return if v.isAppOfArity ``String.Pos.Raw.mk 1 then v.appArg! else mkApp (mkConst ``String.Pos.Raw.byteIdx) p

/-- Could the place `i` in the text `t` be too large for a register? Then somebody has to ask first if it's behind the end. If that's been asked already, or if it's small for sure, there's nothing to ask. -/
partial def mayBeFar (s : Now) (t i : Expr) (bits : Nat) : MetaM Bool := do
  if isSmall i && !s.isValue i then return false
  if ← isBelow i bits then return false
  return (← byNumbers? (← ltOf i (← mkAppM ``String.utf8ByteSize #[t]))).isNone

/-- Something with a `Nat` that may be too big for a register. There's nothing if it's small for sure, or if it's something else. -/
partial def natural (s : Now) (e : Expr) (linked : Bool) : MetaM (Option Spot) := do
  let ready (todo : Todo) : MetaM (Option Spot) := return some { todo, e }
  let asks (p : Expr) (h : Expr) : MetaM (Option Spot) := do
    if isPure s e then return none
    ready (.again (← mkAppOptM ``Decidable.decide #[p, none]) (some h))
  if let some (e', h) ← letterWay? e then
    let plain ← Meta.transform e' fun x => do
      let some p := x.app1? ``String.Pos.Raw.byteIdx | return .continue
      return .done (← numberOfPlace p)
    if let (``letterAt, #[t, i]) := plain.getAppFnArgs then if [``String.Pos.Raw.get, ``String.Pos.Raw.get!].any e.isAppOf then if ← mayBeFar s t i 64 then
      let near := mkApp2 (mkConst ``letterAt_near) t i
      let some (_, _, plain) := (← inferType near).eq? | throwError "no equation"
      return ← ready (.again plain (some (← mkEqTrans h near)))
    return ← ready (.again plain (some h))
  if isPure s e then
    let plain ← withNumbers e
    if plain != e then return ← ready (.again plain none)
  match e.getAppFnArgs with
  | (``BEq.beq, #[.const ``Nat _, _, a, b]) => return ← asks (eqOf natType a b) (mkApp2 (mkConst ``nat_beq) a b)
  | (``bne, #[.const ``Nat _, _, a, b]) => return ← asks (mkNot (eqOf natType a b)) (mkApp2 (mkConst ``nat_bne) a b)
  | (``Char.ofNat, #[n]) => if (numeral? n).isNone then return ← ready (.again (mkApp (mkConst ``letterOf) n) (some (mkApp (mkConst ``letterOf_is) n)))
  | (``UInt32.ofBitVec, #[b]) => if let some (_, n, h) := b.app3? ``BitVec.ofNatLT then return ← ready (.again (mkApp2 (mkConst ``UInt32.ofNatLT) n h) none)
  | (c@``UInt32.ofNatLT, #[n, h]) | (c@``UInt16.ofNatLT, #[n, h]) | (c@``UInt8.ofNatLT, #[n, h]) | (c@``UInt64.ofNatLT, #[n, h]) =>
    -- A `Nat` from 2⁶³ on has a block, also if it fits in 64 bits. Then its lowest word is all of it.
    if c == ``UInt64.ofNatLT && !((numeral? n).isSome || (← isBelow n s.bits) || (isPure s n && (← goesRaw n 64))) then
      return ← ready (.again (mkApp (mkConst ``lowOf) n) (some (← mkEqTrans (← mkAppOptM ``UInt64.ofNatLT_eq_ofNat #[n, h]) (mkApp (mkConst ``low_of) n))))
    -- The proof says that it fits, so all that's needed is the number itself.
    let spot ← find s n false
    unless spot.todo matches .done do return some (spot.inside fun z => mkApp2 (mkConst c) z h)
  | (``letterBelow, #[n]) =>
    let spot ← find s n false
    match spot.todo with
    | .done =>
      if isSmall n then return ← ready (.again (← unfoldDefinition e) none)
      return some { todo := .bind, e := n, fill := mkApp e.appFn!, whole := false }
    | _ => return some (spot.inside (mkApp e.appFn!))
  | (``Nat.beq, #[a, b]) => return ← asks (eqOf natType a b) (mkApp2 (mkConst ``nat_beq') a b)
  | (``Nat.ble, #[a, b]) => return ← asks (← leOf a b) (mkApp2 (mkConst ``nat_ble) a b)
  -- A register is enough for a number below 2⁶⁴, and the chip turns that into one with a decimal point by itself. Any other one may be in memory.
  | (``Float.ofNat, #[n]) | (``Nat.toFloat, #[n]) | (``OfScientific.ofScientific, #[.const ``Float _, _, n, .const ``Bool.false _, .lit (.natVal 0)]) =>
    let inMemory ← (collectFVars {} n).fvarIds.anyM fun v => return s.isValue (.fvar v) && (← whnfR (← inferType (.fvar v))).isConstOf ``Nat
    if fromRegisters n || (← isBelow n s.bits) || (!inMemory && (← goesRaw n 64)) then return none
    return ← ready (.again (mkApp (mkConst ``Point.whole) n) (some (mkApp (mkConst ``Point.whole_way) n)))
  | (``Float.ofScientific, #[m, b, k]) | (``OfScientific.ofScientific, #[.const ``Float _, _, m, b, k]) =>
    if (numeral? m).isSome && (numeral? k).isSome then return none
    return ← ready (.again (mkApp3 (mkConst ``Point.decimal) m b k) (some (mkApp3 (mkConst ``Point.scientific_way) m b k)))
  -- One bit of a number that's too large for a register. The step before that makes it a small one.
  | (``Nat.testBit, #[n, i]) =>
    if isPure s e || (← isBelow n s.bits) then return none
    let near := (numeral? i).isSome
    let two ← mkAppM ``HMod.hMod #[← if near then mkAppM ``HDiv.hDiv #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, i]] else mkAppM ``HShiftRight.hShiftRight #[n, i], mkNatLit 2]
    return ← asks (eqOf natType two (mkNatLit 1)) (mkAppN (mkConst (if near then ``nat_bit else ``nat_bit_far)) #[n, i])
  | (``Nat.blt, #[a, b]) => return ← asks (← ltOf a b) (mkApp2 (mkConst ``nat_blt) a b)
  -- What a register gets from a large number is its lowest word.
  | (``UInt64.ofNat, #[n]) | (``Nat.toUInt64, #[n]) =>
    if (numeral? n).isSome || (← isBelow n s.bits) || (isPure s n && (← goesRaw n 64)) then return none
    return ← ready (.again (mkApp (mkConst ``lowOf) n) (some (mkApp (mkConst ``low_of) n)))
  | (``lowOf, #[n]) =>
    let spot ← find s n true
    unless spot.todo matches .done do return some (spot.inside (mkApp (mkConst ``lowOf)))
    return ← ready .text
  | (c@``UInt32.ofNat, #[n]) | (c@``UInt16.ofNat, #[n]) | (c@``UInt8.ofNat, #[n]) =>
    if (numeral? n).isSome || (← isBelow n s.bits) || (isPure s n && (← goesRaw n 64)) then return none
    let same := mkApp (mkConst (if c == ``UInt32.ofNat then ``low_u32 else if c == ``UInt16.ofNat then ``low_u16 else ``low_u8)) n
    let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
    return ← ready (.again e' (some same))
  | _ => pure ()
  unless (← withoutId (← inferType e)).isConstOf ``Nat do return none
  -- A `match` that counts down says it this way, and `omega` and the count only know the other one.
  if e.isConstOf ``Nat.zero then return ← ready (.again (mkNatLit 0) none)
  -- What's known about a letter that's written there.
  if e.isAppOf ``Char.utf8Size || e.isAppOf ``Char.toNat then if let some k ← literal? e then return ← ready (.again (mkNatLit k) none)
  if let some k := numeral? e then
    unless linked && k ≥ 2 ^ s.bits do return none
    -- It's too big for a word, so it's worked out from two smaller ones.
    let n := 2 ^ 62
    let parts ← addOf (← mkAppM ``HMul.hMul #[mkNatLit (k / n), mkNatLit n]) (mkNatLit (k % n))
    return ← ready (.again parts (some (mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) e parts rflTrue)))
  -- As a value, a `USize` is the number that its 64 bits say. Those can be too many for a word.
  if linked then if let (``USize.toNat, #[x]) := e.getAppFnArgs then unless ← isBelow e s.bits do return ← ready (.again (bitsSay x) (some (← bitsSay_is x)))
  let pure_ := isPure s e
  let bits := if linked || !pure_ then s.bits else 64
  if let some e' ← (match e.getAppFnArgs with
      | (``Nat.succ, #[a]) => some <$> addOf a (mkNatLit 1)
      | (``Nat.pred, #[a]) => some <$> mkAppM ``HSub.hSub #[a, mkNatLit 1]
      | (``Nat.add, #[a, b]) => some <$> addOf a b
      | (``Nat.sub, #[a, b]) => some <$> mkAppM ``HSub.hSub #[a, b]
      | (``Nat.mul, #[a, b]) => some <$> mkAppM ``HMul.hMul #[a, b]
      | (``Nat.div, #[a, b]) => some <$> mkAppM ``HDiv.hDiv #[a, b]
      | (``Nat.mod, #[a, b]) => some <$> mkAppM ``HMod.hMod #[a, b]
      | (``Nat.land, #[a, b]) => some <$> mkAppM ``HAnd.hAnd #[a, b]
      | (``Nat.lor, #[a, b]) => some <$> mkAppM ``HOr.hOr #[a, b]
      | (``Nat.xor, #[a, b]) => some <$> mkAppM ``HXor.hXor #[a, b]
      | _ => pure none : MetaM (Option Expr)) then
    if pure_ && (← goesRaw e' bits) then return none
    return ← ready (.again e' none)
  let f := e.getAppFn
  let args := e.getAppArgs
  let put (i : Nat) (z : Expr) := mkAppN f (args.set! i z)
  if (natOp? e).isSome then
    if ← goesRaw e bits then return none
    for i in [4, 5] do
      let spot ← find s args[i]! true
      unless spot.todo matches .done do return some { spot.inside (put i) with op? := some (e, put i ∘ spot.fill) }
    return some { todo := .row, e, op? := some (e, id) }
  if let (``Int.natAbs, #[i]) := e.getAppFnArgs then
    let spot ← find s i true
    return ← if spot.todo matches .done then ready .row else return some (spot.inside (mkApp f))
  if let some thm := (match e.getAppFnArgs with
      | (``HPow.hPow, #[.const ``Nat _, .const ``Nat _, _, _, _, _]) => some ``nat_pow | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, .const ``Nat _, _, _, _, _]) => some ``nat_shl
      | (``HShiftRight.hShiftRight, #[.const ``Nat _, .const ``Nat _, _, _, _, k]) => some (if (numeral? k).isSome then ``nat_shr else ``nat_shr_far) | _ => none) then
    let (a, b) := (args[4]!, args[5]!)
    if thm == ``nat_pow then if let (some n, some k) := (numeral? a, numeral? b) then if n.log2 * k ≤ 4096 then
      let e' := mkNatLit (n ^ k)
      return ← ready (.again e' (some (mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) e e' rflTrue)))
    -- A register that's small for sure stays one.
    if pure_ && (← goesRaw a 64) && (← isBelow e bits) then return none
    let same := mkApp2 (mkConst thm) a b
    let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
    return ← ready (.again e' (some same))
  if let some thm := (match e.getAppFnArgs with | (``Min.min, #[_, _, _, _]) => some ``nat_min | (``Max.max, #[_, _, _, _]) => some ``nat_max | _ => none) then
    if pure_ then return none
    for i in [2, 3] do
      if isSmall args[i]! then continue
      let spot ← find s args[i]! true
      unless spot.todo matches .done do return some (spot.inside (put i))
    let same := mkApp2 (mkConst thm) args[2]! args[3]!
    let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
    return ← ready (.again e' (some same))
  -- If it still has to be worked out, like for a `USize`, then it gets a register first.
  if linked && pure_ then if let (``UInt64.toNat, #[x]) := e.getAppFnArgs then unless isSmall x || (← isBelow e s.bits) do return some { todo := .bind, e := x, fill := put 0, whole := false }
  -- Any number that's in a register, and it may be too big for a word.
  if linked && pure_ && isSmall e then unless ← isBelow e s.bits do return ← ready .row
  return none

/-- What to do with a number in a question, before anybody can ask. It can stay a value, if a register may not be enough. There's nothing if it's ready. -/
partial def sideOf (s : Now) (a : Expr) : MetaM (Option Spot) := do
  if s.isValue a then
    if ← isBelow a s.bits then return some (← find s a false)
    return none
  if isPure s a then
    if isSmall a then return none
    let spot ← find s a false
    return some (if spot.todo matches .done then { todo := .bind, e := a, whole := false } else spot)
  let spot ← find s a true
  return if spot.todo matches .done then none else some spot

/-- `decide q`, where a function says what comes out. It goes through that function, and the proofs in there aren't there when the program runs. -/
partial def yesOrNo (s : Now) (e q inst : Expr) : MetaM Spot := do
  let get (q d : Expr) := mkApp2 (mkConst ``Decidable.decide) q d
  let again (e' : Expr) (same? : Option Expr) : MetaM Spot := return { todo := .again e' same?, e }
  let inst' := inst.consumeMData.headBeta
  if inst' != inst then return ← again (get q inst') none
  if let .letE _ _ v b _ := inst then return ← again (get q (b.instantiate1 v)) none
  let .const c _ := inst.getAppFn | throwError "I can't tell what this decides:{indentExpr inst}"
  let args := inst.getAppArgs
  match c, args with
  | ``Decidable.isTrue, #[_, _] => return ← again (mkConst ``true) none
  | ``Decidable.isFalse, #[_, _] => return ← again (mkConst ``false) none
  | ``Decidable.intro, #[_, b, _] => return ← again b none
  -- For two lists there are two ways to say it. One looks at both of them first, and that's good for `xs = []`. The other one is only a call.
  | ``instDecidableEqList, #[α, d, xs, ys] =>
    let isMade (e : Expr) : Bool := e.isAppOf ``List.nil || e.isAppOf ``List.cons
    unless isMade xs || isMade ys do
      let d' := mkApp4 (mkConst ``List.hasDecEq inst.getAppFn.constLevels!) α d xs ys
      return ← again (get q d') (some (mkAppN (mkConst ``decide_back) #[q, q, ← mkEqRefl q, d', inst]))
  | ``ite, #[_, p, d, a, b] => return ← again (mkApp5 (mkConst ``ite [1]) (mkConst ``Bool) p d (get q a) (get q b)) (some (mkApp5 (mkConst ``decide_ite) q p d a b))
  | ``dite, #[_, p, d, a, b] =>
    let under (t : Expr) (z : Expr) : Expr := .lam `h t (get (q.liftLooseBVars 0 1) (.headBeta (.app (z.liftLooseBVars 0 1) (.bvar 0)))) .default
    return ← again (mkApp5 (mkConst ``dite [1]) (mkConst ``Bool) p d (under p a) (under (mkNot p) b)) (some (mkApp5 (mkConst ``decide_dite) q p d a b))
  | _, _ => pure ()
  -- For two arrays there are two ways too. One goes through the lists of all that's in there, and Lean's compiler takes the other one, which goes from place to place.
  if c == ``Array.instDecidableEq then
    let some (_, _, d) := (← inferType (mkConst ``Array.instDecidableEq_csimp inst.getAppFn.constLevels!)).eq? | throwError "no equation"
    let d' := mkAppN d args
    return ← again (get q d') (some (mkAppN (mkConst ``decide_back) #[q, q, ← mkEqRefl q, d', inst]))
  if [``Eq.ndrec, ``Eq.ndrec_symm, ``Eq.rec].contains c && args.size == 6 then
    -- Both are about the same thing, and only the proof is another one.
    let some p ← decides? (← inferType args[3]!) | throwError "I can't look into this:{indentExpr inst}"
    let (α, a, b) := (args[0]!, args[1]!, args[4]!)
    let h ← if c == ``Eq.ndrec_symm then mkEqSymm args[5]! else pure args[5]!
    let same ← withLocalDeclD `x α fun x => do withLocalDeclD `h (← mkEq a x) fun h' => do
      let h'' ← if c == ``Eq.ndrec_symm then mkEqSymm h' else pure h'
      let some there ← decides? (args[2]!.beta (if c == ``Eq.rec then #[x, h''] else #[x])) | throwError "I can't look into this:{indentExpr inst}"
      let motive ← mkLambdaFVars #[x, h'] (← mkEq p there)
      return mkAppN (mkConst ``Eq.rec [.zero, ← getLevel α]) #[α, a, motive, ← mkEqRefl p, b, h]
    let same ← mkExpectedTypeHint same (← mkEq p q)
    return ← again (get p args[3]!) (some (mkAppN (mkConst ``decide_back) #[p, q, same, args[3]!, inst]))
  if let some d := decidedHere? (← getEnv) c then return ← again (mkAppN (mkConst d) args) none
  if let some info ← getMatcherInfo? c then
    return ← choosing s inst (List.range info.numDiscrs |>.map (info.getFirstDiscrPos + ·)) (some q)
  if let some i ← majorOf? c then if i < args.size then return ← choosing s inst [i] (some q)
  if (← callsItself c) || Lean.Compiler.hasNoInlineAttribute (← getEnv) c then
    throwError "'{c}' decides something with a function that calls itself. I have to call that, and it has no machine code yet. Compile it first, with compile_def."
  let some inst' ← unfoldDefinition? inst | cantLook c
  again (get q (← opened inst')) none

/-- Something with an array. -/
partial def rowing (s : Now) (e : Expr) (c : Name) (args : Array Expr) : MetaM (Option Spot) := do
  let f := e.getAppFn
  let ready (todo : Todo) : MetaM (Option Spot) := return some { todo, e }
  -- The proof that a number is in range speaks of that number, so it has to go first.
  let noted (p h e' : Expr) (same : Name) (hs : Array Expr) : MetaM (Option Spot) := do ready (.first p h fun _ => return (e', ← mkAppM same hs))
  let less (i xs : Expr) : MetaM Expr := do mkAppM ``LT.lt #[i, ← mkAppM ``Array.size #[xs]]
  match c, args with
  | ``Array.size, #[α, xs] =>
    let spot ← find s xs true
    if spot.todo matches .done then ready (.size xs) else return some (spot.inside fun z => mkApp2 f α z)
  | ``Array.getInternal, #[α, xs, i, h] =>
    let less ← less i xs
    let some_ := mkApp (mkConst ``Nonempty [1]) α
    ready (.first (mkAnd less some_) (andOf less some_ h (mkApp2 (mkConst ``Nonempty.intro [1]) α e)) fun fact => do
      return (mkAppN (mkConst ``itemIn) #[α, .proj ``And 1 fact, xs, i], ← mkAppM ``itemIn_eq #[h]))
  | ``Array.set, #[α, xs, i, x, h] => noted (← less i xs) h (mkAppN (mkConst ``putAt) #[α, xs, i, x]) ``putAt_eq #[x, h]
  | ``Array.swap, #[α, xs, i, j, hi, hj] =>
    let (p, q) := (← less i xs, ← less j xs)
    noted (mkAnd p q) (andOf p q hi hj) (mkAppN (mkConst ``swapAt) #[α, xs, i, j]) ``swapAt_eq #[hi, hj]
  | ``BEq.beq, #[.const ``String _, _, a, b] => ready (.again (mkApp2 (mkConst ``textSame) a b) none)
  | ``String.length, _ | ``String.utf8ByteSize, _ | ``textSame, _ | ``natLess, _ | ``natSame, _ | ``intNeg, _ | ``intSmall, _ | ``intLow, _ | ``intLess, _ | ``intSame, _ =>
    for i in [0:args.size] do
      let spot ← find s args[i]! true
      unless spot.todo matches .done do return some (spot.inside fun z => mkAppN f (args.set! i z))
    ready .text
  | ``String.Pos.Raw.next, #[t, p] =>
    let i ← numberOfPlace p
    if ← mayBeFar s t i 63 then
      let near := mkApp2 (mkConst ``afterAt_near) t i
      let some (_, _, e') := (← inferType near).eq? | throwError "no equation"
      return ← ready (.again (mkApp (mkConst ``String.Pos.Raw.mk) e') (some (← mkEqTrans (mkApp2 (mkConst ``next_after) t p) (← mkCongrArg (mkConst ``String.Pos.Raw.mk) near))))
    ready (.again (mkApp (mkConst ``String.Pos.Raw.mk) (mkApp2 (mkConst ``afterAt) t i)) (some (mkApp2 (mkConst ``next_after) t p)))
  | ``String.Pos.Raw.get?, #[t, p] =>
    let is := mkApp2 (mkConst ``letterIn_is?) t p
    ready (.again (← opened (← inferType is).appArg!) (some is))
  | ``String.front?, _ =>
    let some (e', h) ← letterWay? e | return none
    ready (.again (← opened e') (some h))
  | ``String.Pos.Raw.next', #[t, p, h] => ready (.again (mkApp (mkConst ``String.Pos.Raw.mk) (mkApp2 (mkConst ``afterAt) t (← opened (mkApp (mkConst ``String.Pos.Raw.byteIdx) p)))) (some (mkApp3 (mkConst ``next_after') t p h)))
  | ``letterAt, #[t, i] | ``isLetterAt, #[t, i] | ``afterAt, #[t, i] =>
    let spot ← find s t true
    unless spot.todo matches .done do return some (spot.inside fun z => mkApp2 f z i)
    let put (z : Expr) := mkApp2 f t z
    let spot ← find s i false
    match spot.todo with
    | .done => if isSmall i then ready .text else return some { todo := .bind, e := i, fill := put, whole := false }
    | _ => return some (spot.inside put)
  | ``intBelow, #[n] =>
    let spot ← find s n true
    if spot.todo matches .done then ready .row else return some (spot.inside (mkApp f))
  | ``intSigned, #[x] =>
    let spot ← find s x false
    match spot.todo with
    | .done => if isSmall x then ready .row else return some { todo := .bind, e := x, fill := mkApp f, whole := false }
    | _ => return some (spot.inside (mkApp f))
  | ``Nat.repr, #[.app n@(.const ``UInt64.toNat _) x] =>
    -- Any number in a register will do, also one that's too big for a `Nat` that somebody links to.
    let spot ← find s x false
    let put (z : Expr) := mkApp f (mkApp n z)
    match spot.todo with
    | .done => if isSmall x then ready .row else return some { todo := .bind, e := x, fill := put, whole := false }
    | _ => return some (spot.inside put)
  | ``Nat.repr, #[.app (.const ``USize.toNat _) x] => ready (.again (mkApp f (bitsSay x)) (some (← mkCongrArg f (← bitsSay_is x))))
  | ``Nat.repr, #[n] =>
    if (← isBelow n s.bits) || (isPure s n && (← goesRaw n 64)) then return ← generic
    ready (.again (mkApp (mkConst ``bigText) n) (some (mkApp (mkConst ``nat_repr) n)))
  | ``String.push, #[t, x] =>
    if let some x' ← getCharValue? x then return ← ready (.again (mkApp2 (mkConst ``String.append) t (mkStrLit x'.toString)) (some (mkApp2 (mkConst ``push_text) t x)))
    ready (.again (mkApp2 (mkConst ``String.append) t (mkApp (mkConst ``String.singleton) x)) (some (mkApp2 (mkConst ``push_letter) t x)))
  | ``Char.toString, #[x] => ready (.again (mkApp (mkConst ``String.singleton) x) none)
  | ``String.singleton, #[x] =>
    if let some x' ← getCharValue? x then return ← ready (.again (mkStrLit x'.toString) (some (mkApp (mkConst ``singleton_text) x)))
    generic
  | ``Array.emptyWithCapacity, #[α, _] | ``Array.mkEmpty, #[α, _] => ready (.again (mkApp (mkConst ``Array.empty [0]) α) none)
  | ``Array.mk, #[α, l] | ``List.toArray, #[α, l] =>
    -- `#[x, y, …]` is one `push` after the other.
    match pushes? α l (mkApp (mkConst ``Array.empty [0]) α) with
    | some e' => ready (.again e' none)
    | none => another
  | _, _ => generic
where
  another : MetaM (Option Spot) := do
    if let some g := inLean? (← getEnv) c then
      return some { todo := .again (mkAppN (mkConst g) args) (some (mkAppN (← sameProof c) args)), e }
    let some (e', h) ← otherWay? e | return none
    return some { todo := .first (mkConst ``True) (mkConst ``True.intro) fun _ => return (e', h), e }
  generic : MetaM (Option Spot) := do
    let f := e.getAppFn
    let ready (todo : Todo) : MetaM (Option Spot) := return some { todo, e }
    let some places := places? c | another
    for (i, linked) in places do
      let some a := args[i]? | return none
      -- It's the place of an item. So it's small, because nothing is that long.
      if !linked && c != ``Nat.repr && c != ``String.singleton && s.isValue a && !s.sized.contains args[1 + if c == ``itemIn then 1 else 0]! then
        unless ← isBelow a s.bits do return ← ready (.short args[1 + if c == ``itemIn then 1 else 0]!)
      let spot ← find s a linked
      let put (z : Expr) := mkAppN f (args.set! i z)
      match spot.todo with
      | .done => if !linked && !isSmall a then return some { todo := .bind, e := a, fill := put, whole := false }
      | _ => return some (spot.inside put)
    ready .row
  /-- Which arguments are there when the program runs, and whether they're values. The other ones are numbers. -/
  places? : Name → Option (List (Nat × Bool))
    | ``Array.empty => some []
    | ``Array.push => some [(1, true), (2, true)]
    | ``Array.pop => some [(1, true)]
    | ``itemIn => some [(2, true), (3, false)]
    | ``putAt => some [(1, true), (3, true), (2, false)]
    | ``swapAt => some [(1, true), (2, false), (3, false)]
    | ``String.append => some [(0, true), (1, true)]
    | ``Nat.repr | ``String.singleton => some [(0, false)]
    | _ => none

/-- The next thing that a function in `New` does. -/
partial def doing (s : Now) (e : Expr) (c : Name) (args : Array Expr) : MetaM (Option Spot) := do
  let ready (todo : Todo) : MetaM (Option Spot) := return some { todo, e }
  let inside (x : Expr) (put : Expr → Expr) : MetaM (Option Spot) := return some ((← find s x true).inside put)
  match c, args with
  | ``Asks.done, #[b, α, a] =>
    let spot ← find s a true
    if spot.todo matches .done then ready .done else return some (spot.inside fun z => mkApp3 (mkConst ``Asks.done) b α z)
  | ``Asks.fail, _ => ready .done
  | ``Asks.bind, #[b, α, β, x, f] =>
    match x.getAppFnArgs with
    | (``Asks.done, #[_, _, a]) =>
      -- `return` in the middle of a `do` block goes through an `Except`, and nobody has to make a cell for that.
      if (a.getAppFn.constName?.bind (← getEnv).find?) matches some (.ctorInfo _) then if ← settled s a then return ← ready (.again (mkApp f a).headBeta none)
      ready (.again (.letE `x α a (mkApp (f.liftLooseBVars 0 1) (.bvar 0)).headBeta false) none)
    | (``Asks.fail, #[_, _, a]) => ready (.again (mkApp3 (mkConst ``Asks.fail) b β a) none)
    | _ => inside x fun z => mkApp5 (mkConst ``Asks.bind) b α β z f
  | ``Asks.orElse, #[b, β, x, f] =>
    match x.getAppFnArgs with
    | (``Asks.done, _) => ready (.again x none)
    | (``Asks.fail, #[_, _, a]) => ready (.again (mkApp f a).headBeta none)
    | _ => inside x fun z => mkApp4 (mkConst ``Asks.orElse) b β z f
  | ``LeanLean.make, #[b, α, v] =>
    let m ← mattersFor α
    let spot ← find s v (m == .linked)
    let put (z : Expr) := mkApp3 (mkConst ``LeanLean.make) b α z
    match spot.todo with
    | .done => if m == .native && !isSmall v then return some { todo := .bind, e := v, fill := put, whole := false } else ready .made
    | _ => return some (spot.inside put)
  | ``Asks.ask, _ | ``Asks.back, _ => throwError "So far a function in `New` can work with blocks or with values like lists, and not with both."
  | ``Asks.make, _ => return none
  | _, _ =>
    if (← getProjectionFnInfo? c).isSome || !(← whnf (← inferType e)).isAppOf ``Asks then return none
    if (← callsItself c) then throwError "So far a function in `New` that works with values can't call itself, or another one that does:{indentExpr e}\nPut the part that calls itself in an ordinary function, and `make` around the call."
    let some e' ← unfoldDefinition? e | cantLook c
    ready (.again (← opened e') none)

/-- The next thing that a function does with references. -/
partial def stepping (s : Now) (e : Expr) (c : Name) (args : Array Expr) : MetaM (Option Spot) := do
  let ready (todo : Todo) : MetaM (Option Spot) := return some { todo, e }
  let f := e.getAppFn
  let put (i : Nat) (z : Expr) := mkAppN f (args.set! i z)
  let env ← getEnv
  match c, args with
  | ``Doing.now, #[_, x, _] =>
    let spot ← find s x true
    if spot.todo matches .done then ready .done else return some (spot.inside (put 1))
  | ``Doing.next, #[α, _, x, F] =>
    if let (``Doing.now, #[_, a, S]) := x.getAppFnArgs then
      -- Nobody has to make a cell for an answer that somebody looks into right away.
      if ← settled s a then return ← ready (.again (F.beta #[a, S]) none)
      let _ := α
      return some ((← find s a true).inside fun z => put 2 (mkApp3 x.appFn!.appFn!.appFn! x.appFn!.appFn!.appArg! z S))
    return some ((← find s x true).inside (put 2))
  | ``Doing.outE, #[_, _, _, _, y] =>
    if y.isFVar || (y.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _) then
      let some e' ← delta? e | throwError "I can't look into this:{indentExpr e}"
      return ← ready (.again (← headFirst e'.headBeta) none)
    return some ((← find s y true).inside (put 4))
  | ``Store.read?, #[_, _, _, _, r] =>
    let spot ← find s r true
    if spot.todo matches .done then ready .step else return some (spot.inside (put 4))
  | ``Store.new?, #[_, _, _, _, x] =>
    let spot ← find s x true
    if spot.todo matches .done then ready .step else return some (spot.inside (put 4))
  | ``Store.swap?, #[_, _, _, _, r, x] =>
    for (i, a) in [(4, r), (5, x)] do
      let spot ← find s a true
      unless spot.todo matches .done do return some (spot.inside (put i))
    ready .step
  | ``Doing.ran, _ | ``Doing.ranE, _ =>
    let i := args.size - 3
    let some t := args[i]? | return none
    if let .letE n α v b nd := t then return ← ready (.again (.letE n α v (mkAppN f ((args.map (·.liftLooseBVars 0 1)).set! i b)) nd) none)
    if t.isMData then return ← ready (.again (put i t.consumeMData) none)
    let .const g _ := t.getAppFn | do
      let t' ← headFirst t
      if t' != t then return ← ready (.again (put i t') none)
      let F := t.getAppFn
      if F.isProj then return some ((← find s F true).inside fun z => put i (mkAppN z t.getAppArgs))
      -- A function that somebody handed over. An error is a part of its answer.
      if let (true, #[x]) := (F.isFVar && ((s.knownFor F).isSome || s.isIn F), t.getAppArgs) then
        let α ← inferType x
        let (S, w) := (args[i + 1]!, args[i + 2]!)
        let does ← mkAppM ``acted #[F, mkApp2 (mkConst ``Held.mk (madeLevel α)) α x, S, w]
        if c == ``Doing.ran then return ← ready (.again does none)
        let answer ← withLocalDeclD `o (← whnfR (← inferType does)).appArg! fun o => withLocalDeclD `S storeType fun S => do
          mkLambdaFVars #[o, S] (← mkAppM ``Doing.now #[← mkAppM ``Doing.outE #[w, ← mkAppM ``ST.Out.val #[o]], S])
        return ← ready (.again (← mkAppM ``Doing.next #[does, answer]) none)
      throwError "I can't say what this does with references:{indentExpr t}"
    -- A `match` with one line for all other constructors.
    if (← getSparseCasesOnInfo g).isSome then if let some t' ← delta? t then return ← ready (.again (put i t'.headBeta) none)
    if let some (ran, _) := (ranFor.getState env).find? g then
      -- With something certain handed over, a function that calls itself can become one that doesn't. Then it's a part of this one.
      if !(← getsCalled ran) then if let some t' ← delta? t then return ← ready (.again (put i t'.headBeta) none)
      return ← ready (.again (mkAppN (mkConst ran) (t.getAppArgs ++ args[i + 1:])) none)
    let error := c == ``Doing.ranE
    let some thm := [(``Doing.done, ``Doing.ran_done', ``Doing.ranE_done'), (``Doing.read, ``Doing.ran_read', ``Doing.ranE_read'), (``Doing.write, ``Doing.ran_write', ``Doing.ranE_write'), (``Doing.new, ``Doing.ran_new', ``Doing.ranE_new'),
        (``Doing.bind, ``Doing.ran_bind', ``Doing.ranE_bind'), (``Doing.lift, .anonymous, ``Doing.ranE_lift'), (``Doing.andThen, .anonymous, ``Doing.ranE_andThen'), (``Doing.orElse, .anonymous, ``Doing.ranE_orElse'), (``Doing.either, ``Doing.ran_either', ``Doing.ranE_either')].findSome?
          fun (d, a, b) => if d == g then some (if error then b else a) else none |
      return some ((← find s t true).inside (put i))
    let h ← mkConstWithFreshMVarLevels thm
    let (xs, _, type) ← forallMetaTelescope (← inferType h)
    let some (_, a, b) := type.eq? | throwError "no equation"
    unless ← isDefEq a e do throwError "I can't look into this step:{indentExpr e}"
    let h ← instantiateMVars (mkAppN h xs)
    ready (.again (← Core.betaReduce (← instantiateMVars b)) (some h))
  | _, _ => return none

/-- `e` is worked out from numbers alone, but there's a question in it. The question has to come first, on its own: whatever is said about the number afterwards then speaks of one of the two answers. -/
partial def quietly (e : Expr) : MetaM (Option Spot) := do
  let type ← withoutId (← inferType e)
  if type.isConstOf ``Bool then
    if !e.hasFVar then
      -- Lean doesn't open up every loop. Then the program has to do that itself.
      let now ← whnf e
      return if now.isConstOf ``true || now.isConstOf ``false then some { e, todo := .again now none } else none
    let yes (h : Expr) : MetaM (Expr × Option Expr) := return (mkConst ``true, some h)
    let no (h : Expr) : MetaM (Expr × Option Expr) := return (mkConst ``false, some (mkApp2 (mkConst ``not_true) e h))
    return some { e, todo := .ask (eqOf type e (mkConst ``true)) (mkApp2 (mkConst ``instDecidableEqBool) e (mkConst ``true)) yes no }
  match e.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    unless type.isConstOf ``Nat && (← isQuiet a) && (← isQuiet b) do return none
    -- In Lean, a `Nat` never goes below 0.
    let le ← mkAppM ``LE.le #[b, a]
    let yes (_ : Expr) : MetaM (Expr × Option Expr) := return (e, none)
    let no (h : Expr) : MetaM (Expr × Option Expr) := return (mkNatLit 0, some (mkApp3 (mkConst ``no_less) a b h))
    return some { e, todo := .ask le (← synthInstance (mkApp (mkConst ``Decidable) le)) yes no }
  | (``Min.min, #[_, _, _, _]) | (``Max.max, #[_, _, _, _]) =>
    let some e' ← unfoldProjInst? e | return none
    return some { e, todo := .again e'.headBeta none }
  | _ => return none

/-- Look for a number in a box, in something that's worked out from numbers alone. -/
partial def boxedIn (s : Now) (e : Expr) (args : Array Expr) : MetaM (Option Spot) := do
  let f := e.getAppFn
  for h : i in [0:args.size] do
    let a := args[i]
    let t ← inferType a
    if (← mattersFor t) == .gone then continue
    unless ← isNative t do return none
  for h : i in [0:args.size] do
    let a := args[i]
    let t ← inferType a
    if (← mattersFor t) == .gone then continue
    let put (z : Expr) := mkAppN f (args.set! i z)
    let spot ← find s a false
    match spot.todo with
    | .done => if (← withoutId t).isConstOf ``Nat && !isSmall a then return some { todo := .bind, e := a, fill := put, whole := false }
    | _ => return some (spot.inside put)
  return none

/-- What the new value `e` is made of has to be there first. -/
partial def fieldsOf (s : Now) (e : Expr) (info : ConstructorVal) : MetaM (Option Spot) := do
  let (f, args) := (e.getAppFn, e.getAppArgs)
  let (roles, only?) ← rolesHere info args
  for i in [0:info.numFields] do
    let j := info.numParams + i
    unless j < args.size do throwError "This constructor doesn't have all its fields:{indentExpr e}"
    -- A structure with only one thing in it is that thing, so that has to be a value already.
    let linked? := match roles[i]! with | .gone => none | .inside _ | .special _ => some (only? == some i) | .linked => some true
    if let some linked := linked? then
      -- In the cell there's only the number.
      if only?.isNone && roles[i]!.isInside then if let some (x, put) ← numberOf? args[j]! then
        let spot ← find s x false
        unless spot.todo matches .done do return some <| spot.inside fun z => mkAppN f (args.set! j (put z))
        if put x != args[j]! then return some { todo := .again (mkAppN f (args.set! j (put x))) none, e }
        continue
      let spot ← find s args[j]! linked
      unless spot.todo matches .done do return some <| spot.inside fun z => mkAppN f (args.set! j z)
  return none

/-- What has to be there before the number `e` is only about numbers: a part of it, and what to do for that. A `Nat` in a value can be too large for a register, so with `nats := false` nobody asks for those yet. What's in a cell already only has to be loaded, so that comes last:
otherwise it would be in the way while other functions do their part. -/
partial def outOf (s : Now) (e : Expr) (nats : Bool) : MetaM (Option (Expr × Spot)) := do
  if let some found ← outOfPart s e nats false then return some found
  outOfPart s e nats true

partial def outOfPart (s : Now) (e : Expr) (nats loads : Bool) : MetaM (Option (Expr × Spot)) := do
  let ofValue (e : Expr) : Bool := e.isAppOfArity ``String.hash 1 || e.isAppOfArity ``Literal.natHash 1 || e.isAppOfArity ``bitFor 1
  if isPure s e && (e.find? fun e => ofValue e && !e.isAppOf ``bitFor).isNone then return none
  -- Yes or no is a number too, and nobody has to ask for it here.
  if e.isFVar then if (← whnfR (← inferType e)).isConstOf ``Bool then return none
  let value : MetaM (Option (Expr × Spot)) := do
    let spot ← find s e false
    if spot.todo matches .done then return if isSmall e then none else some (e, { todo := .bind, e, whole := false })
    return some (e, spot)
  unless e.isApp do return ← if !nats && (← whnfR (← inferType e)).isConstOf ``Nat then pure none else value
  if (← asksHidden? e).isSome then return ← if loads then value else pure none
  if ofValue e then return ← value
  let args := e.getAppArgs
  if ← args.anyM fun a => do let t ← inferType a; return (← mattersFor t) == .linked && !(← isNative t) then return ← value
  args.findSomeM? fun a => do if (← mattersFor (← inferType a)) == .gone then return none else outOfPart s a nats loads

/-- The computed field `e`, of the value `x`. Once it's clear which constructor that is, there's a name for it. -/
partial def hidden (s : Now) (e x : Expr) : MetaM Spot := do
  let put (z : Expr) := mkApp e.appFn! z
  if x.getAppFn.constName?.bind (← getEnv).find? matches some (.ctorInfo _) then
    if e.isAppOf ``Expr.data then if let (``Expr.const, args) := x.getAppFnArgs then return { todo := .again (mkAppN (mkConst ``constSteps) args) (some (mkAppN (mkConst ``data_const) args)), e }
    return { todo := .again (← workedOut e) none, e }
  let spot ← find s x true
  unless spot.todo matches .done do return spot.inside put
  let some { now? := some (now, is, parts), .. } := s.knownFor x | return { todo := if ← hasOwn x then .text else .look x, e }
  let there (new h : Expr) : MetaM Spot := do
    let f ← withLocalDeclD `z (← inferType x) fun z => do mkLambdaFVars #[z] (put z)
    return { todo := .again new (some (saying (← mkEq e new) (← mkCongrArg f h))), e }
  let some p := parts.find? fun p => p.hidden?.any (·.getAppFn == e.getAppFn) | there (put now) is
  there p.v is

/-- Asking for a computed field of `x` has code of its own, if there are more than two constructors where it's in the cell. Otherwise the rest of the function would be there once for each constructor. -/
partial def hasOwn (x : Expr) : MetaM Bool := do
  let some c := (← whnf (← inferType x)).getAppFn.constName? | return false
  let .inductInfo info ← getConstInfo c | return false
  return (← info.ctors.filterM fun c => return !(← hiddenIn c).isEmpty).length > 2

/-- Field `i` of the structure `b`. -/
partial def field (s : Now) (e b : Expr) (put : Expr → Expr) : MetaM Spot := do
  let e' ← withConfig (fun c => { c with zetaDelta := false, proj := .yes }) (whnfCore e)
  if e' != e then return { todo := .again e' none, e }
  -- Lean would also run what `b` calls. For an instance that's what it takes, but anything else is work for the program, like a loop, and `find` knows that better as it stands.
  -- An iterator, a piece of a string and a place in one only say where something is. Nobody has to make them just to ask for a part.
  -- A hash map isn't like that: it has things in it, and what makes one is work.
  let says := (← whnfR (← inferType b)).getAppFn.constName?.any fun c => [`Std, `String].contains c.getRoot && ![`Std.DHashMap, `Std.HashMap, `Std.HashSet].any (·.isPrefixOf c)
  if says || (← mattersFor (← inferType b)) == .gone then
    let e' ← headFirst e
    if e' != e then return { todo := .again e' none, e }
  if (← whnfR (← inferType b)).isConstOf ``String then throwError "So far I can't look at the bytes of a string one by one, only at its letters:{indentExpr e}"
  let spot ← find s b true
  match spot.todo with
  | .done =>
    -- It may still be in a cell.
    let some k := s.knownFor b | return { todo := .look b, e }
    match k.now? with
    | none => return { todo := .look b, e }
    | some (now, is, _) =>
      -- If that's the only field, then the structure is nothing but that, and it comes apart everywhere. Otherwise nobody would know that the field is still needed.
      let only ← (← whnfR (← inferType b)).getAppFn.constName?.bindM fun c => onlyField? c
      return { todo := .again now (some is) (some b), e := b, fill := put, whole := false, op? := only.map fun _ => (b, id), everywhere := only.isSome }
  | _ => return spot.inside put

/-- Does this `match` go by letters, numbers of a fixed size, or strings that are written in it? Then it's one question after the other. A `match` on a `Nat` counts down, so there it's only for larger ones. -/
partial def byWriting? (e : Expr) : MetaM (Option Expr) := do
  let some e' ← delta? e | return none
  let mut e' ← headFirst e'.headBeta
  while (← getSparseCasesOnInfo (e'.getAppFn.constName?.getD .anonymous)).isSome do
    let some e'' ← delta? e' | return none
    e' ← headFirst e''.headBeta
  unless e'.isAppOf ``dite do return none
  let some (α, _, _) := (e'.getArg! 1).eq? | return none
  if [``Char, ``String, ``UInt8, ``UInt16, ``UInt32, ``UInt64].any α.isConstOf then return some e'
  let large (x : Expr) : Bool := match x.eq? with | some (.const ``Nat _, _, n) => (numeral? n).any (8 < ·) | _ => false
  return if (e'.find? large).isSome then some e' else none

/-- The same as `find`, for something that a `match` takes apart again. An `n + 1` in there is enough to go on, just like on its own, and so is `Int.ofNat n`. Worked out, nobody could see any more which one it is. -/
partial def findIn (s : Now) (a : Expr) (linked : Bool) : MetaM Spot := do
  let args := a.getAppArgs
  let some (.ctorInfo info) := a.getAppFn.constName?.bind (← getEnv).find? | find s a linked
  unless args.size == info.numParams + info.numFields && (a.find? fun x => [``Nat.succ, ``Int.ofNat, ``Int.negSucc].any (x.isAppOfArity · 1)).isSome do return ← find s a linked
  for i in [info.numParams:args.size] do
    let x := args[i]!
    let m ← mattersFor (← inferType x)
    if m == .gone || (← settled s x) then continue
    let spot ← findIn s x (m == .linked)
    unless spot.todo matches .done do return spot.inside fun z => mkAppN a.getAppFn (args.set! i z)
  return { todo := .done, e := a }

/-- Something that depends on which constructors these arguments are. -/
partial def choosing (s : Now) (inner : Expr) (places : List Nat) (q? : Option Expr := none) : MetaM Spot := do
  let f := inner.getAppFn
  let args := inner.getAppArgs
  -- If this decides the question `q`, only the `Bool` matters.
  let out (x : Expr) : Expr := match q? with | some q => mkApp2 (mkConst ``Decidable.decide) q x | none => x
  let e := out inner
  for i in places do
    -- A `match` on what a function decided: that's an `if`.
    if let some p ← decides? (← inferType args[i]!) then
      if isDecided args[i]! then continue
      let F ← withLocalDeclD `d (mkApp (mkConst ``Decidable) p) fun d => do mkLambdaFVars #[d] (out (mkAppN f (args.set! i d)))
      let same ← mkAppM ``by_deciding #[args[i]!, F]
      let some (_, _, e') := (← inferType same).eq? | throwError "no equation"
      return { todo := .again (← Core.betaReduce e') (some (saying (← mkEq e (← Core.betaReduce e')) same)), e }
    -- A structure with only one thing in it is that thing.
    let (a, whole) ← onlyIn args[i]!
    let put (i : Nat) (z : Expr) := mkAppN f (args.set! i (whole z))
    -- The question speaks of it too, so it changes everywhere.
    let there (i : Nat) (z : Expr) := if q?.isSome then e.replace fun x => if x == a then some z else none else put i z
    match ← mattersFor (← inferType a) with
    | .gone => continue
    | m =>
      -- A number in a word of a value isn't there yet.
      let waits := s.isValue a
      if (← withoutId (← inferType a)).isConstOf ``Nat && !isPure s a then
        -- `n + 1` is enough to go on, whatever `n` is.
        if a.isAppOfArity ``Nat.succ 1 then continue
        if let some spot ← sideOfNat s a then return spot.inside (there i)
        continue
      if ← pure !(waits && (← isNative (← inferType a))) <&&> settled s a then continue
      -- `Int.ofNat n` is enough to go on too. If what comes next needs that number more than once, it's worked out first.
      if a.isAppOfArity ``Int.ofNat 1 || a.isAppOfArity ``Int.negSucc 1 then
        if isSmall a.appArg! then continue
        let twice ← withLocalDeclD `n natType fun n => do
          let e' := put i (mkApp a.appFn! n)
          let e' ← match ← withConfig (fun c => { c with zetaDelta := false }) (reduceMatcher? e') with | .reduced e' => pure e' | _ => headFirst e'
          let uses ← IO.mkRef 0
          discard <| Meta.transform e' (pre := fun x => do
            if x == n then uses.modify (· + 1)
            return if ← (do try isProof x catch _ => return false) then .done x else .continue)
          return if (← uses.get) > 1 then some (Expr.letE `n natType a.appArg! (e'.abstract #[n]) false) else none
        if let some e' := twice then return { todo := .again (out e') none, e }
        continue
      let spot ← findIn s a (m == .linked && !(← isNative (← inferType a)))
      unless spot.todo matches .done do return spot.inside (there i)
      -- A place in a hash map comes with a proof that it's in there. It's worked out once, before it's used for looking and for putting something back.
      if a != args[i]! && !isSmall a then if (← whnfR (← inferType a)).isConstOf ``USize then return { todo := .bind, e := a, fill := there i, whole := false }
  -- Now Lean can say where it gets stuck.
  let stuck ← match ← withConfig (fun c => { c with zetaDelta := false }) (reduceMatcher? inner) with
    | .reduced e' => return { todo := .again (out e') none, e }
    | .stuck e' => pure e'
    | _ =>
      let e' ← headFirst inner
      if e' != inner then return { todo := .again (out e') none, e }
      pure inner
  let some c := stuck.getAppFn.constName? | throwError "I can't tell what this depends on:{indentExpr e}"
  let some i ← majorOf? c | return { todo := .again (out stuck) none, e }
  let major := stuck.getAppArgs[i]!
  -- Put `z` in the place of `v`, in the arguments that count here.
  let swap (v z : Expr) : Expr :=
    let there (a : Expr) : Expr := a.replace fun x => if x == v then some z else none
    if q?.isSome then there e else
    mkAppN f <| args.zipIdx.map fun (a, i) => if places.contains i then there a else a
  -- A structure that's there as a whole, said with its fields. That's the same by definition.
  let apart (b : Expr) : MetaM (Option Spot) := do
    let type ← withoutId (← inferType b)
    let .const c us := type.getAppFn | return none
    unless isStructure (← getEnv) c do return none
    let e' := swap b (mkAppN (mkConst (getStructureCtor (← getEnv) c).name us) (type.getAppArgs ++ (Array.range (getStructureFields (← getEnv) c).size).map (.proj c · b)))
    return if e' == e then none else some { todo := .again e' none, e }
  -- What it depends on can be a field of one.
  unless places.any fun i => mentions major args[i]! do
    if let .proj _ _ b ← fieldOf major then if let some spot ← apart b then return spot
    -- Or it's a question of the `match` itself. With the cases `0`, `1` and `n + 2`, that's whether `n` is 0. Then the `match` opens up, so that the question is there for everybody to see.
    -- If it waits for a proof of `False`, it never gets here, and that comes below.
    if !(← isProof major) then if let .const c _ := f then if (← getMatcherInfo? c).isSome then if let some e' ← delta? e (· == c) then return { todo := .again (← headFirst e'.headBeta) none, e }
  -- Or the type of another one speaks of it, because there's a proof in there, like in a `Fin xs.length`.
  for i in places do
    if args[i]!.isFVar && args[i]! != major then if mentions major (← inferType args[i]!) then
      if let some c := (← whnfR (← inferType args[i]!)).getAppFn.constName? then if (← onlyField? c).isSome then
        if let some spot ← apart args[i]! then return spot
  /- The same with a proof of it, for `h : v = z`. If there's a proof about `v` among the arguments, like that a number is in range, it has to be about `z` from there on. So it gets to know that they're the same. -/
  let turned (v z h : Expr) : MetaM (Expr × Option Expr) := do
    -- What comes after them can ask for a proof about it too, like that it's none of the constructors that have a way of their own.
    -- Where a question gets decided, `swap` puts it everywhere, also in there.
    let asked ← if q?.isSome then pure false else do
      let mut (t, any) := (← inferType f, false)
      for a in args, i in [0:args.size] do
        unless t.isForall do t ← whnf t
        let .forallE _ d b _ := t | throwError "not a function"
        if places.all (· < i) && mentions v d then any := true
        t := b.instantiate1 a
      pure any
    let (α, β) := (← inferType v, ← inferType e)
    let facts ← factsIn e
    if !asked && !facts.any (mentions v ·.1) then
      -- If `v` is a name for something, a proof can also speak of what it stands for.
      let named ← if facts.isEmpty || !v.isFVar then pure false else pure (← v.fvarId!.getValue?).isSome
      if ← pure !named <||> withLocalDeclD `z α fun x => isTypeCorrect (swap v x) then return (swap v z, some (← swapping v z h swap))
    let F ← withLocalDeclD `z α fun x => do withLocalDeclD `is (← mkEq v x) fun is => do mkLambdaFVars #[x, is] (← forEveryNamed v x is (swap v x))
    let h ← mkExpectedTypeHint h (← mkEq v z)
    let e' := F.beta #[z, h]
    return (e', some (saying (← mkEq e e') (mkAppN (mkConst ``same_through [← getLevel α, ← getLevel β]) #[α, β, v, F, z, h])))
  -- An `Int` is one of its two constructors, and there's a function that says which.
  if (← whnfR (← inferType major)).isConstOf ``Int && major.isFVar then
    let same := mkApp (mkConst ``int_which) major
    let some (_, _, which) := (← inferType same).eq? | throwError "no equation"
    let (e', is) ← turned major which same
    return { e, todo := .again e' is }
  if s.isIn major then unless ← isNative (← inferType major) do return { todo := .look major, e }
  if let some k := s.knownFor major then
    unless ← isNative k.type do
      match k.now? with
      | none => return { todo := .look major, e }
      | some (now, is, _) =>
        let (e', is) ← turned major now is
        return { todo := .again e' is (some major), e }
  let type ← whnfR (← inferType major)
  if ← isProp type then
    let some h ← never? stuck | throwError "I can't tell yet which one this is:{indentExpr major}\nin{indentExpr e}"
    return { e, todo := .never h }
  if type.isConstOf ``Bool then
    let (t, f) := (mkConst ``true, mkConst ``false)
    let yes (h : Expr) : MetaM (Expr × Option Expr) := turned major t h
    let no (h : Expr) : MetaM (Expr × Option Expr) := turned major f (mkApp2 (mkConst ``not_true) major h)
    return { e, todo := .ask (eqOf type major t) (mkApp2 (mkConst ``instDecidableEqBool) major t) yes no }
  if ← isNameType type then
    -- One question after the other: is it the first name? The second one?
    let .const c us := type.getAppFn | throwError "I can't look into this type:{indentExpr type}"
    let params := type.getAppArgs
    let .inductInfo info ← getConstInfo c | throwError "I can't look into this type:{indentExpr type}"
    let names ← info.ctors.toArray.mapM fun n => do
      let name := mkAppN (mkConst n us) params
      if (← whnfR (← inferType name)).isForall then throwError "So far I can't look at a constructor with a proof in it, like '{n}'."
      return name
    let u ← getLevel (← inferType e)
    let asked (x : Expr) : MetaM Expr := do
      let mut out := swap major names.back!
      for (n, i) in names.zipIdx.pop.reverse do
        let p := eqOf natType (mkApp (mkAppN (mkConst (c ++ `ctorIdx) us) params) x) (mkNatLit i)
        out := mkAppN (mkConst ``ite [u]) #[← inferType e, p, ← synthInstance (mkApp (mkConst ``Decidable) p), swap major n, out]
      return out
    let all ← withLocalDeclD `x type fun x => do
      let motive ← mkLambdaFVars #[x] (eqOf (← inferType e) (swap major x) (← asked x) u)
      let minors ← names.mapM fun n => do mkExpectedTypeHint (← mkEqRefl (swap major n)) (motive.beta #[n])
      mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName c) (.zero :: us)) (params ++ #[motive, x] ++ minors))
    return { e, todo := .again (← asked major) (some (mkApp all major)) }
  if type.isConstOf ``Nat then
    unless isPure s major do if let some spot ← sideOfNat s major then return spot.inside (swap major)
    let zero := mkConst ``Nat.zero
    let less ← mkAppM ``HSub.hSub #[major, mkNatLit 1]
    let more := mkApp (mkConst ``Nat.succ) less
    let yes (h : Expr) : MetaM (Expr × Option Expr) := turned major zero h
    let no (h : Expr) : MetaM (Expr × Option Expr) := turned major more (mkApp2 (mkConst ``one_less) major h)
    return { e, todo := .ask (eqOf type major (mkNatLit 0)) (mkApp2 (mkConst ``instDecidableEqNat) major (mkNatLit 0)) yes no }
  throwError "I can't tell yet which one this is:{indentExpr major}\nin{indentExpr e}"
where
  onlyIn (a : Expr) : MetaM (Expr × (Expr → Expr)) := do
    let some (.ctorInfo c) := a.getAppFn.constName?.bind (← getEnv).find? | return (a, id)
    if a.getAppNumArgs != c.numParams + c.numFields then return (a, id)
    let some j ← onlyField? c.induct | return (a, id)
    let (x, inside) ← onlyIn (a.getArg! (c.numParams + j))
    return (x, fun z => mkAppN a.getAppFn (a.getAppArgs.set! (c.numParams + j) (inside z)))
  /-- A value can stay one: its word says if it's 0. -/
  sideOfNat (s : Now) (a : Expr) : MetaM (Option Spot) := do if s.isValue a then return none else sideOf s a
  swapping (a b h : Expr) (put : Expr → Expr → Expr) : MetaM Expr := do
    let α ← inferType a
    withLocalDeclD `z α fun z => do
      let to := put a z
      -- After a `match` was opened up, the type may still say how to work it out for each `z`.
      let β ← Core.betaReduce (← inferType to)
      if mentions z β then throwError "So far I can't look at something when the type of the rest depends on it:{indentExpr a}"
      return mkAppN (mkConst ``congrArg [← getLevel α, ← getLevel β]) #[α, β, a, b, ← mkLambdaFVars #[z] to, ← mkExpectedTypeHint h (← mkEq a b)]

/-- Is there an answer to such a question already, about one of the same numbers? -/
partial def askedBefore (p : Expr) : MetaM Bool := do
  let numbers (p : Expr) : Array Expr := if p.isAppOfArity ``Eq 3 then #[p.getArg! 1, p.getArg! 2] else if p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4 then #[p.getArg! 2, p.getArg! 3] else #[]
  let mine := (numbers p).filter (·.isFVar)
  if mine.isEmpty then return false
  (← getLCtx).anyM fun d => do
    if d.isImplementationDetail then return false
    let q := (← instantiateMVars d.type).cleanupAnnotations
    return q.getAppFn == p.getAppFn && (numbers q).any mine.contains || (q.not?.any fun q => q.getAppFn == p.getAppFn && (numbers q).any mine.contains)

/-- A question about numbers. -/
partial def asking (s : Now) (e p inst : Expr) (put : Expr → Expr → Expr) (yes no : Expr → MetaM (Expr × Option Expr)) : MetaM Spot := do
  if p.getAppFn.isLambda then return ← asking s e p.headBeta inst put yes no
  let plain ← plainly p
  if plain != p then
    -- What decides it has to speak of the same numbers. For a `BitVec` it still speaks of the `BitVec`s.
    if let some type := p.getAppArgs[0]? then if type.isAppOf ``BitVec || type.isAppOf ``Fin then
      let f ← withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `i (mkApp (mkConst ``Decidable) p) fun i => do mkLambdaFVars #[p, i] (put p i)
      let inst' ← synthInstance (mkApp (mkConst ``Decidable) plain)
      let type ← inferType e
      let is := saying (eqOf (.sort .zero) p plain) (mkApp2 (mkConst ``rfl [1]) (.sort .zero) p)
      return { e, todo := .again (f.beta #[plain, inst']) (some (mkAppN (mkConst ``same_question [← getLevel type]) #[type, f, p, plain, is, inst, inst'])) }
    -- For a number that has a name, like `UInt64.size`, that's the same one with the number in it.
    let inst ← if p.getAppArgs[0]?.any (·.isConstOf ``Nat) then synthInstance (mkApp (mkConst ``Decidable) plain) else pure inst
    return { e, todo := .again (put plain inst) none }
  -- For two strings there's a loop that finds out, and what comes back is a `Bool`.
  let p' := p.replace fun x => if x.isAppOfArity ``Ne 3 && (x.getArg! 0).isConstOf ``String then some (mkNot (mkAppN (mkConst ``Eq [1]) x.getAppArgs)) else none
  if let some x := asked? p' fun x => x.isAppOfArity ``Eq 3 && (x.getArg! 0).isConstOf ``String && !x.hasLooseBVars then
    let f ← withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `i (mkApp (mkConst ``Decidable) p) fun i => do mkLambdaFVars #[p, i] (put p i)
    let around ← withLocalDeclD `q (.sort .zero) fun q => do mkLambdaFVars #[q] (p'.replace fun y => if y == x then some q else none)
    let is ← mkCongrArg around (mkApp2 (mkConst ``textSame_eq) (x.getArg! 1) (x.getArg! 2))
    let some (_, _, q) := (← inferType is).eq? | throwError "no equation"
    let q := q.headBeta
    let is := saying (eqOf (.sort .zero) p q) is
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q)
    let type ← inferType e
    return { e, todo := .again (f.beta #[q, inst']) (some (mkAppN (mkConst ``same_question [← getLevel type]) #[type, f, p, q, is, inst, inst'])) }
  -- For two `Int`s, it's a function that finds out.
  let p' := p.replace fun x => if x.isAppOfArity ``Ne 3 && (x.getArg! 0).isConstOf ``Int then some (mkNot (mkAppN (mkConst ``Eq [1]) x.getAppArgs)) else none
  let instead (x new same : Expr) (means? : Option (Expr × Expr × Expr)) (p' := p') : MetaM Spot := do
    let f ← withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `i (mkApp (mkConst ``Decidable) p) fun i => do mkLambdaFVars #[p, i] (put p i)
    let around ← withLocalDeclD `q (.sort .zero) fun q => do mkLambdaFVars #[q] (p'.replace fun y => if y == x then some q else none)
    let q := around.beta #[new]
    let is := saying (eqOf (.sort .zero) p q) (← mkCongrArg around same)
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q)
    let type ← inferType e
    return { e, todo := .again (f.beta #[q, inst']) (some (mkAppN (mkConst ``same_question [← getLevel type]) #[type, f, p, q, is, inst, inst'])) none means? }
  -- `x == y` is a `Bool`, and it asks the same.
  if let some x := asked? p' fun x => match x.eq? with
      | some (_, a, .const ``Bool.true _) => a.isAppOfArity ``Decidable.decide 2 && !x.hasLooseBVars && ((a.getArg! 0).find? fun y => (intAsk? y).isSome).isSome
      | _ => false then
    let q := x.appFn!.appArg!
    return ← instead x (q.getArg! 0) (mkApp2 (mkConst ``decide_eq_true_eq) (q.getArg! 0) q.appArg!) none
  if let some x := asked? p' fun x => (intAsk? x).isSome && !x.hasLooseBVars then if let some same := intAsk? x then
    let some (_, _, new) := (← inferType same).eq? | throwError "no equation"
    let same := saying (eqOf (.sort .zero) x new) same
    return ← instead x new same (some (x, new, same))
  -- Two structures with only one thing in them are the same if that's the same.
  let p' := p.replace fun x => if x.isAppOfArity ``Ne 3 && ![``Nat, ``Int, ``String, ``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64].any (x.getArg! 0).isConstOf then some (mkNot (mkAppN (mkConst ``Eq x.getAppFn.constLevels!) x.getAppArgs)) else none
  let mut only? : Option (Expr × Expr × Expr) := none
  for x in questions p' do
    if only?.isNone then only? := (← inOneThing? x).map (x, ·)
  if let some (x, new, same) := only? then
    -- The size of an array is a number like any other, so nobody has to know later on what it was asked for.
    return ← instead x new same (if new.isAppOf ``Eq && (new.getArg! 1).isAppOf ``Array.size then none else some (x, new, same)) p'
  -- If a number is a letter, that's a few comparisons, and they can be about one that's too big for a register.
  if !isPure s p then
    let p' ← deltaExpand p (· == ``Nat.isValidChar)
    if p' != p then return { e, todo := .again (put p' inst) none }
  let f := p.getAppFn
  let args := p.getAppArgs
  -- It may have been asked before about the same number, like whether a width is 0. Then only one answer is left.
  if ← askedBefore p then
    for is in [true, false] do
      if let some h ← byNumbers? (if is then p else mkNot p) then
        let (e', same?) ← if is then yes h else no h
        return { e, todo := .again e' same? }
  if isPure s p then
    -- The answer may be clear by now.
    for a in args, i in [0:args.size] do
      let some c := a.getAppFn.constName? | continue
      unless (← getMatcherInfo? c).isSome || (← majorOf? c).isSome do continue
      let a' ← headFirst a
      if a' != a then
        let put (z : Expr) : Expr := put (mkAppN f (args.set! i z)) (inst.replace fun x => if x == a then some z else none)
        return { e := a, todo := .again a' none, fill := put, whole := false }
    if !p.hasFVar then
      let answer := mkApp2 (mkConst ``Decidable.decide) p inst
      let is (thm : Name) (b : Expr) : Expr := mkApp3 (mkConst thm) p inst (rflOf (mkConst ``Bool) b)
      let (yes?, h) := match ← whnf answer with
        | .const ``Bool.true _ => (some true, is ``of_decide_eq_true (mkConst ``true))
        | .const ``Bool.false _ => (some false, is ``of_decide_eq_false (mkConst ``false))
        | _ => (none, inst)
      if let some is := yes? then
        let (e', same?) ← if is then yes h else no h
        return { e, todo := .again e' same? }
    return { e, todo := .ask p inst yes no }
  if let some spot ← within s p inst p put then return spot
  unless (s.known.map (·.v) ++ s.closed.map (·.2.v)).all fun v => !mentions v p || natSides p v do throwError "I can't ask this yet:{indentExpr p}"
  if let some spot ← values s e p inst p put then return spot
  return { e, todo := .ask p inst yes no }
where
  /-- Every `a = b` in a question that's made of smaller ones. -/
  questions (p : Expr) : List Expr := match p.getAppFnArgs with
    | (``And, #[a, b]) | (``Or, #[a, b]) => questions a ++ questions b
    | (``Not, #[a]) => questions a
    | (``Eq, #[_, _, _]) => if p.hasLooseBVars then [] else [p]
    | _ => []
  /-- Is `v` only there as one side of a question about numbers? -/
  natSides (p v : Expr) : Bool := match natAsk? p with
    | some (_, a, b) => (a == v || !mentions v a) && (b == v || !mentions v b)
    | none => match p.getAppFnArgs with
      | (``And, #[a, b]) | (``Or, #[a, b]) => natSides a v && natSides b v
      | (``Not, #[a]) => natSides a v
      | _ => !mentions v p

/-- A look at one word can answer a question, if one side is small for sure. Otherwise there's a function that finds out. -/
partial def values (s : Now) (e p inst q : Expr) (put : Expr → Expr → Expr) : MetaM (Option Spot) := do
  match q.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) =>
    if let some spot ← values s e p inst a put then return some spot
    return ← values s e p inst b put
  | (``Not, #[a]) => return ← values s e p inst a put
  | _ => pure ()
  let some (thm, a, b) := natAsk? q | return none
  match s.isValue a, s.isValue b with
  | false, false => return none
  | true, true =>
    let f ← withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `i (mkApp (mkConst ``Decidable) p) fun i => do mkLambdaFVars #[p, i] (put p i)
    let around ← withLocalDeclD `q (.sort .zero) fun z => do mkLambdaFVars #[z] (p.replace fun y => if y == q then some z else none)
    let same := thm.1
    let same ← if thm.2 then mkAppM same #[b, a] else mkAppM same #[a, b]
    let some (_, _, is_) := (← inferType same).eq? | throwError "no equation"
    let same := saying (eqOf (.sort .zero) q is_) same
    let same ← if q.isAppOf ``Ne then do
        let same := mkApp2 (mkConst ``natSame_eq) a b
        pure (saying (eqOf (.sort .zero) q (mkNot (eqOf (mkConst ``Bool) (mkApp2 (mkConst ``natSame) a b) (mkConst ``true)))) (← mkCongrArg (mkConst ``Not) same))
      else pure same
    let is ← mkCongrArg around same
    let some (_, _, q') := (← inferType same).eq? | throwError "no equation"
    let new := around.beta #[q']
    let is := saying (eqOf (.sort .zero) p new) is
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) new)
    let type ← inferType e
    return some { e, todo := .again (f.beta #[new, inst']) (some (mkAppN (mkConst ``same_question [← getLevel type]) #[type, f, p, new, is, inst, inst'])) none (some (q, q', same)) }
  | true, false => wide b
  | false, true => wide a
where
  /-- A number in a register, next to one that's a value. If it's too big for a word, it has to be a value too. -/
  wide (a : Expr) : MetaM (Option Spot) := do
    if ← isBelow a s.bits then return none
    let swap (z : Expr) (e : Expr) : Expr := e.replace fun x => if x == a then some z else none
    return some ((← find s a true).inside fun z => put (swap z p) (swap z inst))

/-- The first number in the question `p` that isn't there yet. `q` is a part of it. If the same number is there twice, it's worked out once: what decides the question has to speak of the same numbers. -/
partial def within (s : Now) (p inst q : Expr) (put : Expr → Expr → Expr) : MetaM (Option Spot) := do
  for a in q.getAppArgs do
    let t ← withoutId (← inferType a)
    if ← isProp t then continue
    if t.isProp then
      -- A question made of smaller ones.
      if isPure s a then continue
      if let some spot ← within s p inst a put then return some spot
      continue
    if (← mattersFor t) == .gone then continue
    unless ← isNative t do throwError "So far I can only compare numbers, and this compares values:{indentExpr p}"
    if (natAsk? q).isSome then
      if let some spot ← sideOf s a then return some (spot.inside fun z => put (z.swapIn a p) (z.swapIn a inst))
      continue
    let spot ← find s a false
    let swap (z : Expr) (e : Expr) : Expr := e.replace fun x => if x == a then some z else none
    let put (z : Expr) : Expr := put (swap z p) (swap z inst)
    match spot.todo with
    | .done => if (← withoutId t).isConstOf ``Nat && !isSmall a then return some { todo := .bind, e := a, fill := put, whole := false }
    | _ => return some (spot.inside put)
  return none

end

/-! ## Doing it -/

/-- `made x`, for the answer. -/
def answerMade (x : Expr) : MakeM Expr := do
  let m ← read
  return if m.isNew || m.onRefs then x else mkApp m.made x

/-- How the whole of it changes, given `z` and a proof that it's the same as the part that's next. There may be a proof about that part in there, like that an array still has as many items as it should, and it gets to
know why it's the same. There's nothing if that isn't needed, or not enough. -/
def Spot.changing (s : Spot) (type : Expr) : MetaM (Option Expr) := do
  withLocalDeclD `z type fun z => do
    let new := s.fill z
    if let some F ← limitsFollow s.e z new then return some F
    if ← makesSense new then return none
    withLocalDeclD `is (← mkEq s.e z) fun is => do
      let new ← forEveryNamed s.e z is new
      if ← makesSense new then some <$> mkLambdaFVars #[z, is] new else return none

/-- Remember this step, if it's a part of a question. -/
def Now.stepping (s : Now) (e e' : Expr) (same? : Option Expr) : MetaM (List (Expr × Expr × Expr)) := do
  if e.isFVar || (← inferType e).isSort then return s.onTheWay
  let asks (x : Expr) : Bool := x.isAppOf ``askFor && ((x.getAppArgs[3]?).bind (·.find? (· == e))).isSome
  unless (s.cur.find? asks).isSome do return s.onTheWay
  return (e, e', ← match same? with | some h => pure h | none => mkEqRefl e) :: s.onTheWay

/-- Remember that a number is said in another way from here on. -/
def Now.renamed (s : Now) (type e e' : Expr) (same? : Option Expr) : MetaM (List (Expr × Expr × Expr)) := do
  -- The count says a computed field with the constructor, once that's clear.
  if (← asksHidden? e).isSome then return s.said
  return match same? with
  | some h =>
    -- Two ways to write a large number are better not mixed: Lean could take forever to see that they're the same.
    -- A power or a shift is a product or a division from here on, for the count too, and so is one bit of a number.
    -- And `true` is only `true`.
    if (numeral? e).isSome || e'.isConstOf ``Bool.true || e'.isConstOf ``Bool.false || [``HPow.hPow, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Nat.testBit].any e.isAppOf then s.said else if e.isFVar || type.isConstOf ``Nat || type.isConstOf ``UInt64 || type.isConstOf ``UInt8 || type.isConstOf ``Bool || ((e'.isFVar || e'.isAppOf ``Char.mk) && (type.isConstOf ``Char || isShortType type)) then (e, e', h) :: s.said else s.said
  | none => s.said

/-- Everything in `e` that waits for something that Lean keeps with it. -/
def keptIn (e : Expr) : Array Expr :=
  let rec go (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
    unless e.isApp || e.isLet || e.isLambda || e.isMData || e.isProj do return
    if (← get).1.contains e then return
    modify fun (seen, out) => (seen.insert e, out)
    match e with
    | .app f a => go f; go a
    | .letE _ t v b _ => go t; go v; go b
    | .lam _ t b _ => go t; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()
    if e.isAppOfArity ``withKept 5 && !e.hasLooseBVars then modify fun (seen, out) => (seen, out.push e)
  if (e.find? (·.isConstOf ``withKept)).isNone then #[] else (go e |>.run ({}, #[])).2.2

/-- `f x = z`, for `withKept x f z`. -/
def keptSame (e : Expr) : MetaM Expr := mkEq (mkApp (e.getArg! 3) (e.getArg! 2)) (e.getArg! 4)

theorem through.{u} {α : Type u} {e e' : α} {M : (z : α) → e = z → Prop} (h : e = e') (p : M e rfl) : M e' h := by subst h; exact p

/-- What `Now.owed` says once `e` is `e'`. `follows?` is what's still to do as a function of `e'` and of the proof, if that proof is in there. -/
def Now.owing (s : Now) (type : Expr) (fill : Expr → Expr) (e e' : Expr) (same? follows? : Option Expr) (cur : Expr) : MetaM (List (Expr × Expr)) := do
  let now := keptIn cur
  if now.isEmpty then return []
  if let (some F, some same) := (follows?, same?) then
    let moved ← withLocalDeclD `z type fun z => do withLocalDeclD `is (← mkEq e z) fun is => do
      (keptIn (F.beta #[z, is])).filterMapM fun k => do
        let some h ← owes (k.replaceFVars #[z, is] #[e, ← mkEqRefl e]) | return none
        let k' := k.replaceFVars #[z, is] #[e', same]
        let M ← mkLambdaFVars #[z, is] (← keptSame k)
        return some (k', saying (← keptSame k') (← mkAppOptM ``through #[none, none, none, some M, some same, some h]))
    return ← now.toList.mapM fun k => do
      if let some h := moved.find? (·.1 == k) then return h
      if let some h ← owes k then return (k, saying (← keptSame k) h)
      return (k, saying (← keptSame k) (← mkEqRefl (k.getArg! 4)))
  let moved ← withLocalDeclD `z type fun z => do
    (keptIn (fill z)).filterMapM fun k => do
      let some h ← owes (k.replaceFVar z e) | return none
      let k' := k.replaceFVar z e'
      let some same := same? | return some (k', saying (← keptSame k') h)
      return some (k', saying (← keptSame k') (← mkAppM ``Eq.mp #[← mkCongrArg (← mkLambdaFVars #[z] (← keptSame k)) same, h]))
  now.toList.mapM fun k => do
    if let some h := moved.find? (·.1 == k) then return h
    if let some h ← owes k then return (k, saying (← keptSame k) h)
    return (k, saying (← keptSame k) (← mkEqRefl (k.getArg! 4)))

where
  /-- By now it may be written in another way. -/
  owes (k : Expr) : MetaM (Option Expr) := do
    if let some (_, h) := s.owed.find? (·.1 == k) then return some h
    let some (_, h) ← s.owed.findM? fun (k', _) => pure (k'.getArg! 2 == k.getArg! 2 && k'.getArg! 3 == k.getArg! 3) <&&> isDefEq (k'.getArg! 4) (k.getArg! 4) | return none
    return some h

/-- Put `e'` in the place of the part that's next. -/
def Now.swap (s : Now) (type : Expr) (fill : Expr → Expr) (e e' : Expr) (same? : Option Expr) : MakeM Now := do
  let (now, follows?) ← swapped
  return { now with owed := ← s.owing type fill e e' same? follows? now.cur }
where swapped : MakeM (Now × Option Expr) := do
  let m ← read
  let y := ghostOut m.yType m.y
  let said ← s.renamed type e e' same?
  let (cur, same) ← match same? with
    | none => pure (fill e', s.same)
    | some h =>
      let u ← getLevel type
      let f ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← answerMade (fill z))
      let known? ← withLocalDeclD `z type fun z => do limitsFollow e z (fill z)
      if ← pure known?.isSome <||> return !(← makesSense f) then
        let β ← inferType (fill e)
        let some F ← (if known?.isSome then pure known? else Spot.changing { todo := .done, e, fill } type) | throwError "I can't put something else in the place of this:{indentExpr e}\nin{indentExpr (fill e)}"
        let cur := F.beta #[e', h]
        let step := mkAppN (mkConst ``same_through [u, ← getLevel β]) #[type, β, e, F, e', h]
        let g ← withLocalDeclD `x β fun x => do mkLambdaFVars #[x] (← answerMade x)
        let step ← mkCongrArg g (← mkExpectedTypeHint step (← mkEq (fill e) cur))
        if m.isNew then return ({ s with cur, said, same := saying (← sameFor cur) (← mkAppM ``Asks.Toward.same #[s.same, step]) }, some F)
        if m.onRefs then return ({ s with cur, said, same := saying (← sameFor cur) (mkApp6 (mkConst ``Doing.Leads.same) m.answer y (fill e) cur s.same step) }, some F)
        return ({ s with cur, said, same := saying (← sameFor cur) (mkApp6 (mkConst ``Eq.trans [1]) madeType y (← answerMade (fill e)) (← answerMade cur) s.same step) }, some F)
      let cur := fill e'
      let step := mkAppN (mkConst ``congrArg [u, if m.onRefs then 2 else 1]) #[type, if m.onRefs then mkApp (mkConst ``Course) m.answer else m.yType, e, e', f, h]
      if m.onRefs then return ({ s with cur, said, same := saying (← sameFor cur) (mkApp6 (mkConst ``Doing.Leads.same) m.answer y (fill e) cur s.same step) }, none)
      pure (cur, ← if m.isNew then mkAppM ``Asks.Toward.same #[s.same, step] else pure <| mkApp6 (mkConst ``Eq.trans [1]) madeType y (← answerMade (fill e)) (← answerMade cur) s.same step)
  return ({ s with cur, said, same := saying (← sameFor cur) same }, none)

/-- What's left of the stack for another function: `spare - 256`. -/
def spending (spare h : Expr) : MetaM Expr := do
  let some e ← unfoldDefinition? (mkApp2 (mkConst ``spend) spare h) | throwError "I can't look into 'spend'."
  return e.headBeta
/-- `1280 ≤ spare.toNat` -/
def affordable (spare : Expr) : MetaM Expr := do leOf (mkNatLit 1280) (← mkAppM ``BitVec.toNat #[spare])

/-! ### How much room the rest can need

There's a function that says how many boxes `f` can need, and it takes the same decisions as `f`. So at each point there's a term that says how much room the rest can need, and whenever the function decides
something or takes a cell, that term takes a step too. -/

/-- The rest needs `needs'`, and `is : needs = needs'`. -/
def Now.goesOn (s : Now) (needs' is : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  if needs'.nat?.isSome || needs'.rawNatLit?.isSome then return ← knowing (eqOf natType s.atom needs') is do k { s with needs := needs', atom := needs' }
  unseen needs' (fun x => return (eqOf natType s.atom x, is)) fun atom => k { s with needs := needs', atom }

/-- Write down that there's enough for all that's still to come. Whoever asks again counts from here, and not from the start of the function. -/
def Now.enough (s : Now) (k : MakeM Expr) : MakeM Expr := do
  if s.short then return ← k
  let m ← read
  let p ← leOf (← addOf (ghostOut natType m.b) s.atom) (← addOf (← s.left) (ghostOut natType m.n))
  let some h ← byNumbers? p | k
  naming `enough p h fun _ => k

/-- It takes `n` boxes now, and then the rest needs what's behind the plus. -/
def Now.spends (s : Now) (n : Nat) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  let some (n', rest) := (if s.needs.nat? == some n then some (s.needs, mkNatLit 0) else plus? s.needs) | throwError "I counted this another way before: {n} and then{indentExpr s.needs}"
  unless n'.nat? == some n || n'.rawNatLit? == some n do throwError "I counted {n'} here before, and now it's {n}."
  s.enough do
  unseen rest (fun x => return (eqOf natType s.atom (← addOf (mkNatLit n) x), mkApp2 (mkConst ``rfl [1]) natType s.needs)) fun atom => k { s with needs := rest, atom }
where
  plus? (e : Expr) : Option (Expr × Expr) := if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getArg! 4, e.getArg! 5) else none

/-- The function asked `p`, and `h` is the answer. -/
def Now.answered (s : Now) (p : Expr) (yes : Bool) (h : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  let f := s.needs.getAppFn
  let args := s.needs.getAppArgs
  unless args.size == 5 && (f.isConstOf ``dite || f.isConstOf ``ite) do throwError "I didn't expect this question:{indentExpr p}\nThe rest needs{indentExpr s.needs}"
  let (q, inst, a, b) := (args[1]!, args[2]!, args[3]!, args[4]!)
  let (p', is) ← s.before p
  -- It may have been about what a value is made of, and not about the value.
  let (p', is) ← s.known.foldlM (init := (p', is)) fun (p', is) kn => do
    let some (now, isNow, _) := kn.now? | return (p', is)
    if !mentions kn.v p' || (← isDefEq p' q) then return (p', is)
    let f ← withLocalDeclD `z kn.type fun z => do mkLambdaFVars #[z] (p'.replaceFVar kn.v z)
    unless ← makesSense f do return (p', is)
    let is ← mkEqTrans (← mkEqSymm (← mkExpectedTypeHint (← mkCongrArg f isNow) (← mkEq p' (f.beta #[now])))) is
    -- Only the names of its parts, or this would be about the value again.
    let (p', same) ← { s with said := ← s.said.filterM fun (old, new, _) => return old.isFVar && (← isNative (← inferType new)) }.before (f.beta #[now])
    return (p', ← mkEqTrans same is)
  unless ← isDefEq p' q do throwError "I expected another question here:{indentExpr q}\nand it's{indentExpr p'}"
  let is ← if yes then pure is else mkCongrArg (mkConst ``Not) is
  let (q, h) := if yes then (q, mkApp4 (mkConst ``Eq.mpr [0]) q p is h) else (mkNot q, mkApp4 (mkConst ``Eq.mpr [0]) (mkNot q) (mkNot p) is h)
  noting q h fun h => do
    if f.isConstOf ``dite then
      s.goesOn ((if yes then a else b).beta #[h]) (mkAppN (mkConst (if yes then ``dite_eq_left else ``dite_eq_right) [1]) (if yes then #[q, inst, h, natType, a, b] else #[args[1]!, inst, h, natType, a, b])) k
    else s.goesOn (if yes then a else b) (mkAppN (mkConst (if yes then ``ite_eq_left else ``ite_eq_right) [1]) (if yes then #[q, inst, h, natType, a, b] else #[args[1]!, inst, h, natType, a, b])) k

/-- `v` turned out to be `now`. -/
def Now.turnedOut (s : Now) (v now is : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  let type ← inferType v
  let f := s.needs.getAppFn
  let some i ← (match f.constName? with | some c => majorOf? c | none => pure none : MetaM (Option Nat)) | throwError "I didn't expect this look at{indentExpr v}\nThe rest needs{indentExpr s.needs}"
  let args := s.needs.getAppArgs
  let (v, is) ← (do
    if args[i]! == v || (← isDefEq args[i]! v) then return (v, is)
    -- When it was counted, this may have had another name.
    let (v', h) ← s.before v
    unless ← isDefEq args[i]! v' do throwError "I expected a look at{indentExpr args[i]!}\nand it's{indentExpr v}"
    return (v', ← mkEqTrans h is) : MetaM (Expr × Expr))
  let g ← withLocalDeclD `z type fun z => do
    withLocalDeclD `h (← mkEq v z) fun h => do mkLambdaFVars #[z, h] (mkAppN f ((args.set! i z).set! (args.size - 1) h))
  let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
  let is' := mkApp5 (mkConst ``turned_out [← getLevel type]) type v now g is
  s.goesOn (args[i + 1 + c.cidx]!.beta (now.getAppArgs[c.numParams:].toArray.push is)) is' k

/-- `n` is small enough, or it isn't, and `h` says so. If the count depends on that, it knows now. -/
def Now.fits (s : Now) (p : Expr) (yes : Bool) (h : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  if yes then
    unless s.needs.isAppOfArity ``dite 5 && s.needs.appArg!.getLambdaBody == mkNatLit tooMuch do return ← k s
    -- The count may be about another number that comes later, if it was clear there too that this one fits.
    unless ← isDefEq (← s.before p).1 (s.needs.getArg! 1) do return ← k s
  s.answered p yes h k

/-- Is it never an address, whatever it is? A `Nat` and an `Int` aren't among those, because a big one has a block of its own. -/
partial def neverAddress (type : Expr) : MetaM Bool := do
  let t ← withoutId type
  if let some c := t.getAppFn.constName? then if let some i ← onlyField? c then return ← withLocalDeclD `x t fun x => do neverAddress (← inferType (.proj c i x))
  return (sizeOfNumber.any fun (c, size) => t.isConstOf c && size != 8) || (← isNameType t)

def Has.isFor (v : Expr) : Has → Bool
  | .value v' .. => v' == v
  | _ => false

/-- Say what's known about the length of a list, and how deep something is. -/
def notingSizes (v now is : Expr) (k : MakeM Expr) : MakeM Expr := do
  let type ← whnfR (← inferType v)
  -- `f v = r`, because `f now` is `r`.
  let along (f : Expr → MetaM Expr) (r : Expr) : MetaM (Expr × Expr) := do
    let g ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← f z)
    let p := eqOf natType (← f v) r
    return (p, saying p (← mkCongrArg g is))
  let length (k : MakeM Expr) : MakeM Expr := do
    if type.isAppOfArity ``Array 1 then
      let sizeOf (e : Expr) : MetaM Expr := mkAppM ``Array.size #[e]
      let e ← sizeOf now
      let (r, h) := (← shorter? e).getD (e, mkApp2 (mkConst ``rfl [1]) natType e)
      let p := eqOf natType (← sizeOf v) r
      return ← noting p (saying p (← mkEqTrans (← mkCongrArg (← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← sizeOf z)) is) h)) fun _ => k
    unless type.isAppOfArity ``List 1 do return ← k
    let lenOf (e : Expr) : MetaM Expr := mkAppM ``List.length #[e]
    let r ← if now.isAppOfArity ``List.cons 3 then mkAppM ``HAdd.hAdd #[← lenOf now.appArg!, mkNatLit 1]
      else if now.isAppOf ``List.nil then pure (mkNatLit 0)
      else
        let some r ← shorter? (← lenOf now) | return ← k
        return ← noting (eqOf natType (← lenOf v) r.1) (← mkExpectedTypeHint r.2 (eqOf natType (← lenOf v) r.1)) fun _ => k
    let (p, h) ← along lenOf r
    noting p h fun _ => k
  if type.isConstOf ``Nat then return ← noting (eqOf natType v now) (saying (eqOf natType v now) is) fun _ => do
    -- `omega` can't divide by something that isn't written right there.
    let some (thm, a, b) := (match now.getAppFnArgs with | (``HDiv.hDiv, #[_, _, _, _, a, b]) => some (``shared_out, a, b) | (``HMod.hMod, #[_, _, _, _, a, b]) => some (``left_over, a, b) | _ => none) | k
    let h := mkApp4 (mkConst thm) v a b is
    noting (← inferType h) h fun _ => do
      -- If it is, then behind a name, and `omega` doesn't look there.
      let .fvar x := b | k
      let some b' ← x.getValue? | k
      if (numeral? b').isNone then return ← k
      let p := eqOf natType v (mkAppN now.getAppFn (now.getAppArgs.set! 5 b'))
      noting p (← mkExpectedTypeHint is p) fun _ => k
  -- What's known about a number in a structure is known about its name from here on.
  let fields (k : MakeM Expr) : MakeM Expr := do
    let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | k
    unless isStructure (← getEnv) c.induct do return ← k
    let names := getStructureFields (← getEnv) c.induct
    let said ← (← getLCtx).foldlM (init := #[]) fun out d => do if mentions v d.type then if ← isProp d.type then return out.push d.type else return out else return out
    let there := (Array.range c.numFields).filter fun i => said.any fun t => (t.find? fun x => x == .proj c.induct i v || x.isAppOf (c.induct ++ names[i]!) && x.getAppArgs.back? == some v).isSome
    let rec go : List Nat → MakeM Expr
      | [] => k
      | i :: l => do
        let x := now.getAppArgs[c.numParams + i]!
        unless (← whnfR (← inferType x)).isConstOf ``Nat do return ← go l
        let get ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← mkProjection z names[i]!)
        let p := eqOf natType (get.beta #[v]) x
        noting p (saying p (← mkCongrArg get is)) fun _ => go l
    go there.toList
  fields do length do
    let some measure := (← read).measure? | k
    unless (measure.find? (·.isConstOf ``Deep.deep)).isSome do return ← k
    let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | k
    let some d ← deepOf? type | k
    let deep (e : Expr) := mkApp3 (mkConst ``Deep.deep) type d e
    let fields := now.getAppArgs[c.numParams:].toArray
    let r ← deepNow d fields
    let (p, h) ← along (fun x => return deep x) r
    noting p h fun _ => k
where
  /-- A simpler way to say how long a list is. -/
  shorter? (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let r ← simp e (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)) <&> (·.1)
    if r.expr == e then return none
    return some (r.expr, ← r.getProof' e)

/-- Where registers ran out, a value can go into a cell and come out again later. Then it's still made of what it was made of. -/
def Now.asBefore (s : Now) (v : Expr) : MakeM (Option (Expr × Expr × Array Piece')) := do
  unless (← read).way.packs do return none
  return (s.knownFor v).bind (·.now?)

/-- Something new that has a name: `v` is `e`, and `w` stands for it. -/
def withNew (s : Now) (e w : Expr) (free : Bool) (k : Now → Expr → MakeM Expr) : MakeM Expr := do
  let type ← inferType e
  imagining `v type e fun v => do
    notingSizes v e (saying (← mkEq v e) (← mkEqRefl e)) do
      k { s with known := { v, word := w, type, free } :: s.known, said := (e, v, ← mkEqRefl e) :: s.said } v

/-- Say what's in front in another way. -/
def Now.saidAs (s : Now) (said : Expr) (h : Expr) : MakeM Now := do
  let .value v w old free :: rest := s.has | throwError "nobody's there"
  let has := .value v w said free :: rest
  let type ← inferType old
  let f ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← madeOfValue type z)
  let fine ← mkAppM ``Fine.now #[s.fine, ← mkCongrArg f h]
  return { s with has, fine := saying (← s.fineFor has) fine }

/-- Everybody who has `v` says so with the name itself. -/
def Now.itself (s : Now) : MakeM Now := do
  let mut s := s
  for i in [0:s.has.length] do
    if let .value v _ said _ := s.has[i]! then
      if said != v then
        let some { now? := some (_, is, _), .. } := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
        s ← s.front i
        s ← s.saidAs v (← mkEqSymm is)
  return s

/-- Make sure that `v` is there `n` times. -/
partial def sharing (s : Now) (v : Expr) (n : Nat) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.has.countP (·.isFor v) ≥ n then return ← k s
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let s ← s.front i
  let m ← read
  let h@(.value _ w said free) := s.has[0]! | throwError "nobody's there"
  let mv ← madeOfValue (← inferType said) said
  if free then
    let no ← dropFirst.notAddress s said w (← inferType said) mv (← s.rest 1).appArg!
    let has := h :: s.has
    let fine := saying (← s.fineFor has) (← mkAppM ``Fine.again #[s.fine, no])
    return ← noting (← s.fineFor has) fine fun fine => sharing { s with has, fine } v n k
  let all ← s.rest 0
  let mem ← mkAppOptM ``List.Mem.head #[holderType, ← h.say, (← s.rest 1).appArg!]
  let seen ← mkAppM ``Seen.of_fine #[s.fine, mem]
  sharedNow s w mv all seen fun s P fine => do
    let has := h :: s.has
    noting (m.way.fine m.desk P (← sayAll has (m.tail))) fine fun fine => sharing { s with P, has, fine } v n k
where
  sharedNow (s : Now) (w mv all seen : Expr) (k : Now → Expr → Expr → MakeM Expr) : MakeM Expr := do
    let m ← read
    let space ← mkAppM ``Few.space #[← fewWith s.has m.tail (mkNatLit 0)]
    calling (← poolFn ``share) #[m.desk, w, ghost madeType mv, all, s.P] (← mkAppM ``And.intro #[seen, space]) fun P _ h => do
      let l ← s.left
      naming `P poolType P fun P' => do
        noting (← leOf l (leftOf m.desk P')) (← mkAppM ``Nat.le_of_eq #[← mkEqSymm (← mkAppM ``Shared.left #[h])]) fun _ => do
          k s P' (← mkAppM ``Shared.fine #[h])

/-- `if p then … else …` -/
def deciding (p inst : Expr) (yes no : Expr → MakeM Expr) : MakeM Expr := do
  let a ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← yes h)
  let b ← withLocalDeclD `h (mkNot p) fun h => do mkLambdaFVars #[h] (← no h)
  return mkAppN (mkConst ``dite [1]) #[← resultType, p, inst, a, b]
def decidingWord (p : Expr) (yes no : Expr → MakeM Expr) : MakeM Expr := do deciding p (← synthInstance (mkApp (mkConst ``Decidable) p)) yes no

/-- Is this word 0? It asks for `0 = w`, because that way around it takes one register less. -/
def decidingZero (w : Expr) (yes no : Expr → MakeM Expr) : MakeM Expr := do
  let zero := wordIs 0
  let is := eqOf wordType w zero
  decidingWord (eqOf wordType zero w) (fun h => do yes (saying is (← mkEqSymm h)))
    (fun h => do no (saying (mkNot is) (← mkAppM ``mt #[.lam `h is (mkApp4 (mkConst ``Eq.symm [1]) wordType w zero (.bvar 0)) .default, h])))

/-- An empty cell with `n` boxes: one that's left over, or a new one. -/
def withRoom (s : Now) (n : Nat) (k : Now → MakeM Expr) : MakeM Expr := do
  if let some i := s.has.findIdx? (fun | .room _ n' _ => n' == n | _ => false) then return ← k (← s.front i)
  let m ← read
  let all ← s.rest 0
  let sizes ← mkAppM ``And.intro #[← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit n, mkNatLit 8]) (mkNatLit 0)), ← mkAppM ``And.intro
    #[← mkDecideProof (← leOf (mkNatLit 16) (mkNatLit n)), ← mkDecideProof (← ltOf (mkNatLit n) (mkConst ``cellTop))]]
  let pre := andOf (← s.fineFor s.has) (← inferType sizes) s.fine sizes
  let l ← s.left
  calling (← poolFn ``take) #[m.desk, mkNatLit n, all, s.P] pre fun r _ h => do
    let (a, P) := (Expr.proj ``Prod 0 r, Expr.proj ``Prod 1 r)
    naming `a wordType a fun a => naming `P poolType P fun P => do
      let fineT := m.way.fine m.desk P (consHolder (roomHolder a n) all.appArg!)
      noting fineT (← mkAppM ``Taken.fine #[h]) fun fine => do
        decidingZero a
          (fun z => do
            noting (← ltOf l (mkNatLit n)) (mkApp (← mkAppM ``Taken.full #[h]) z) fun _ => do
              let fine ← mkAppM ``Fine.nothing_left #[fine, z]
              noting (← { s with P }.fineFor s.has) fine fun fine => giveUp { s with P, fine })
          (fun nz => do
            noting (← leOf l (← addOf (leftOf m.desk P) (mkNatLit n))) (mkApp (← mkAppM ``Taken.left #[h]) nz) fun _ => do
              k { s with P, fine, has := .room a n nz :: s.has })

/-! ### Which constructor is it? -/

/-- `h : ∃ a b …, v = c a b …`: give the fields names. -/
partial def withFields (h : Expr) (done : Array Expr) (k : Array Expr → Expr → MakeM Expr) : MakeM Expr := do
  let t ← whnfR (← inferType h)
  if t.isAppOfArity ``Exists 2 then
    let .const _ us := t.getAppFn | unreachable!
    let (α, p) := (t.appFn!.appArg!, t.appArg!)
    let name := match p with | .lam n .. => n | _ => `x
    imagining name α (mkApp3 (mkConst ``Classical.choose us) α p h) fun x => do
      let q := p.beta #[x]
      noting q (mkApp3 (mkConst ``Classical.choose_spec us) α p h) fun h => withFields h (done.push x) k
  else k done h

/-- Some values with parts go away, but they're still in the cell of another one. When somebody asks for such a value again, it has to come out of there again, and then its parts too. This is only
for values that nobody has to ask a question about first. -/
def Now.forgets (s : Now) : MetaM Now := do
  let env ← getEnv
  let gone := s.closed.map (·.2.v)
  let known := s.known.filter fun k => !(gone.contains k.v && k.now?.any fun (now, _) => match now.getAppFn.constName?.bind env.find? with
    | some (.ctorInfo c) => match env.find? c.induct with | some (.inductInfo i) => i.ctors.length == 1 | _ => false
    | _ => false)
  return { s with known }

/-- A structure with only one thing in it is that thing. -/
def isOnly (type : Expr) : MetaM Bool := do
  let some c := (← whnf type).getAppFn.constName? | return false
  return (← onlyField? c).isSome

/-- Look which constructor `v` is, and go on for each of them. -/
def looking (s : Now) (v : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let s ← s.front i
  let m ← read
  let type ← whnf kn.type
  let .const tname tus := type.getAppFn | throwError "I can't look into this type:{indentExpr type}"
  if ownWay.contains tname then throwError "So far I can't take this apart, only go through it by number:{indentExpr v}"
  let .inductInfo info ← getConstInfo tname | throwError "I can't look into this type:{indentExpr type}"
  let params := type.getAppArgs[:info.numParams].toArray
  if info.numIndices > 0 then throwError "So far I can't look into a type like this:{indentExpr type}"
  let casesOn (motive : Expr) (minors : Array Expr) : Expr := mkAppN (mkConst (mkCasesOnName tname) (.zero :: tus)) (params ++ #[motive, v] ++ minors)
  let ctorOf (c : Name) : Expr := mkAppN (mkConst c tus) params
  /- `∀ x fields, p (c fields)`, for each constructor. -/
  let forAll (motive : Expr) (minor : Name → Expr → Array Expr → MetaM Expr) : MetaM Expr := do
    let minors ← info.ctors.toArray.mapM fun c => do
      forallTelescope (← inferType (ctorOf c)) fun ys _ => onlyOurs do mkLambdaFVars ys (← minor c (mkAppN (ctorOf c) ys) ys)
    return casesOn motive minors
  let motiveOf (p : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `x kn.type fun x => do mkLambdaFVars #[x] (← p x)
  let madeIn (x : Expr) := madeOfValue kn.type x
  let bool := mkConst ``Bool
  let kindsOf (c : Name) : MetaM (Array Role) := return (← rolesInCell c).filter (· != .gone)
  let bares ← info.ctors.filterM fun c => return (← kindsOf c).isEmpty
  let cells := info.ctors.filter (!bares.contains ·)
  let bareIs (x : Expr) (b : Bool) : MetaM Expr := return eqOf bool (mkApp (mkConst ``Made.bare) (← madeIn x)) (toExpr b)
  let tagIs (x : Expr) (i : Nat) : MetaM Expr := return eqOf natType (mkApp (mkConst ``Made.tag) (← madeIn x)) (mkNatLit i)
  let idx (c : Name) : MetaM Nat := do
    let .ctorInfo i ← getConstInfo c | throwError "no constructor"
    return i.cidx
  /- `v = c t.1 t.2.1 …`, for a tuple `t` with all the fields of `c`. -/
  let tuple (c : Name) : MetaM Expr := do
    forallTelescope (← inferType (ctorOf c)) fun ys _ => onlyOurs do
      let some y := ys.back? | throwError "There's nothing in this one."
      ys.pop.foldrM (init := ← inferType y) fun y rest => do mkAppM ``PSigma #[← mkLambdaFVars #[y] rest]
  let fieldsIn (n : Nat) (T t : Expr) : MetaM (Array Expr) := do
    let mut (T, t, out) := (T, t, #[])
    for _ in [1:n] do
      let .app (.app (.const _ us) α) β := T | throwError "That's no tuple."
      let x := mkApp3 (mkConst ``Fields.first us) α β t
      (T, t, out) := (β.beta #[x], mkApp3 (mkConst ``Fields.rest us) α β t, out.push x)
    return out.push t
  let isThere (c : Name) (T x : Expr) : MetaM Expr := do
    let n := (← getConstInfoCtor c).numFields
    if n == 0 then return ← mkEq x (ctorOf c)
    withLocalDeclD `t T fun t => do return mkApp2 (mkConst ``Exists [← getLevel T]) T (← mkLambdaFVars #[t] (← mkEq x (mkAppN (ctorOf c) (← fieldsIn n T t))))
  /- It's this one, and `h : ∃ t, v = c t.1 t.2.1 …`. -/
  let goOn (c : Name) (p h : Expr) (free : Bool) (real? : Option Expr) : MakeM Expr := do
    -- If there's only this one, `v` is made of its own fields: `v = ⟨v.1, v.2, …⟩`. For the others, there's a tuple with all the fields. If each field were one that there is, what's said about the tenth would have the nine before it in it,
    -- each of them a few times.
    let fieldsOf (k : Array Expr → Expr → MakeM Expr) : MakeM Expr := do
      let n := (← getConstInfoCtor c).numFields
      unless info.numCtors == 1 && !info.isRec do return ← noting p h fun h => do
        if n == 0 then return ← k #[] h
        let (``Exists, #[T, is]) := p.getAppFnArgs | throwError "I didn't expect this."
        let us := p.getAppFn.constLevels!
        imagining `t T (mkApp3 (mkConst ``Classical.choose us) T is h) fun t => do
          let rec named (l : List Expr) (type : Expr) (done : Array Expr) : MakeM Expr := do
            let e :: l := l | noting (← mkEq v (mkAppN (ctorOf c) done)) (mkApp3 (mkConst ``Classical.choose_spec us) T is h) (k done)
            let .forallE n t b _ ← whnf type | throwError "I didn't expect this type."
            imagining n.eraseMacroScopes t e fun x => named l (b.instantiate1 x) (done.push x)
          named (← fieldsIn n T t).toList (← inferType (ctorOf c)) #[]
      let rec go (l : List Nat) (type : Expr) (done : Array Expr) : MakeM Expr := do
        let i :: l := l | noting (← mkEq v (mkAppN (ctorOf c) done)) (← mkEqRefl v) (k done)
        let .forallE n t b _ ← whnf type | throwError "I didn't expect this type."
        imagining n.eraseMacroScopes t (.proj tname i v) fun x => go l (b.instantiate1 x) (done.push x)
      go (List.range n) (← inferType (ctorOf c)) #[]
    fieldsOf fun fields is => do
      withInner v (mkAppN (ctorOf c) fields) is c fields fun now is fields => do
      withParts now (← rolesInCell c) fields fun there => do
      let kinds := there.toList.map fun p => p.role.kind?.getD .linked
      let parts ← there.mapM fun p => do
        let some off ← number? (mkApp3 (mkConst ``Layout.partAt) m.way.layout (listOf (mkConst ``LeanLean.Kind) (kinds.map toExpr)) (mkNatLit p.place)) | throwError "I can't work out where the parts of '{c}' are."
        return { p with offset := off.nat?.getD (off.rawNatLit?.getD 0) }
      notingSizes v now is do s.turnedOut v now is fun s => do
        let known := s.known.map fun k => if k.v == v then { k with now? := some (now, is, parts), real?, free } else k
        let has := s.has.map fun | .value v' w said f => .value v' w said (f || (v' == v && free)) | h => h
        k { s with known, has }
  -- A structure with one thing in it has nothing to ask about.
  if (← onlyField? tname).isSome then
    let c := info.ctors[0]!
    let fields := (Array.range (← getConstInfoCtor c).numFields).map fun i => Expr.proj tname i v
    let now := mkAppN (ctorOf c) fields
    let (p, h) ← forallTelescope (← inferType (ctorOf c)) fun ys _ => onlyOurs do
      let mut p ← mkEq v (mkAppN (ctorOf c) ys)
      let mut h := saying (← mkEq v now) (← mkEqRefl v)
      for (y, x) in (ys.zip fields).reverse do
        let f ← mkLambdaFVars #[y] p
        let α ← inferType y
        h := mkApp4 (mkConst ``Exists.intro [← getLevel α]) α f x h
        p ← mkAppM ``Exists #[f]
      return (p.replaceFVars ys fields, h.replaceFVars ys fields)
    return ← goOn c p h kn.free kn.real?
  /- It's this one. The facts say what's known: which side, and which numbers it is or isn't. -/
  let found (c : Name) (bareFact? : Option (Bool × Expr)) (tags : List (Bool × Nat × Expr)) (free : Bool) (real? : Option Expr) : MakeM Expr := do
    let facts (x : Expr) : MetaM (List Expr) := do
      return (← bareFact?.toList.mapM fun b => bareIs x b.1) ++ (← tags.mapM fun (yes, i, _) => do let t ← tagIs x i; return if yes then t else mkNot t)
    let n := (← getConstInfoCtor c).numFields
    let T ← if n == 0 then pure default else tuple c
    let goal (x : Expr) : MetaM Expr := isThere c T x
    let motive ← motiveOf fun x => do (← facts x).foldrM (fun t p => mkArrow t p) (← goal x)
    let i ← idx c
    let h ← forAll motive fun c' x ys => do
      let fs ← facts x
      withLocalDeclsDND (fs.toArray.map fun t => (`h, t)) fun hs => do
        let g ← goal x
        let j ← idx c'
        let body ← if c' == c then do
            -- These very fields.
            if n == 0 then return ← mkLambdaFVars hs (rflOf kn.type x)
            let (all, _) ← ys.pop.foldrM (init := (ys.back!, ← inferType ys.back!)) fun y (rest, type) => do
              let β ← mkLambdaFVars #[y] type
              return (← mkAppOptM ``PSigma.mk #[none, some β, some y, some rest], ← mkAppM ``PSigma #[β])
            pure (mkApp4 (mkConst ``Exists.intro g.getAppFn.constLevels!) T g.appArg! all (rflOf kn.type x))
          else do
            let bare' := bares.contains c'
            let some bareFact := bareFact? | throwError "I can't tell '{c}' from '{c'}'."
            if bare' != bareFact.1 then
              let t := eqOf bool (toExpr bare') (toExpr bareFact.1)
              mkAbsurd g hs[0]! (← mkDecideProof (mkNot t))
            else
              let mut out := none
              for ((yes, n, _), h) in tags.toArray.zip hs[1:].toArray do
                if yes then
                  if n != j then out := some (← mkAbsurd g h (← mkDecideProof (mkNot (eqOf natType (mkNatLit j) (mkNatLit n)))))
                else if n == j then out := some (← mkAbsurd g (← mkExpectedTypeHint (mkApp2 (mkConst ``rfl [1]) natType (mkNatLit j)) (← tagIs x n)) h)
              let some o := out | throwError "I can't tell '{c}' from '{c'}'."
              pure o
        mkLambdaFVars hs body
    let h := mkAppN h ((bareFact?.toList.map (·.2) ++ tags.map (·.2.2)).toArray)
    let _ := i
    goOn c (← goal v) h free real?
  -- Which one is it, of these? Each question is about a number.
  let rec among (cs : List Name) (tags : List (Bool × Nat × Expr)) (question : Nat → MakeM (Expr × (Expr → MakeM Expr) × (Expr → MakeM Expr))) (bareFact : Bool × Expr) (free : Bool) (real? : Option Expr) : MakeM Expr := do
    match cs with
    | [] => throwError "This type has no constructors:{indentExpr type}"
    | [c] => found c bareFact tags free real?
    | c :: cs =>
      let i ← idx c
      let (p, yes, no) ← question i
      decidingWord p (fun h => do found c bareFact ((true, i, ← yes h) :: tags) free real?) (fun h => do among cs ((false, i, ← no h) :: tags) question bareFact free real?)
  let cell ← forAll (← motiveOf fun x => return eqOf bool (mkApp (mkConst ``Made.isCell) (← madeIn x)) (mkConst ``true)) fun _ _ _ => return rflTrue
  let small (i : Nat) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 256])
  let real := mkApp2 (mkConst ``Layout.real) m.way.layout kn.word
  let onCells (hr : Expr) : MakeM Expr := do
    let bareFact ← mkAppM ``And.left #[← mkAppM ``Fine.real_tag #[s.fine, cell, hr]]
    if cells.length == 1 then return ← among cells [] (fun _ => throwError "nothing to ask") (false, bareFact) false (some hr)
    let can ← mkAppM ``Fine.can_head #[s.fine, hr]
    let head ← headOf s kn.word can
    naming `tag wordType (mkApp2 (mkConst ``Bits.get) (mkApp2 (mkConst ``Counts.tag) m.way.layout m.way.C) head) fun t => do
      let rec iffs (l : List Name) (known : List (Nat × Expr × Expr)) : MakeM Expr := do
        let c :: l := l | do
          let question (i : Nat) : MakeM (Expr × (Expr → MakeM Expr) × (Expr → MakeM Expr)) := do
            let some (p, iff) := known.lookup i | throwError "I didn't write down what tag {i} means."
            return (p, fun h => do mkAppM ``Iff.mp #[iff, h], fun h => do mkAppM ``mt #[← mkAppM ``Iff.mpr #[iff], h])
          among cells [] question (false, bareFact) false (some hr)
        let i ← idx c
        let iff ← mkAppM ``Fine.tag_is #[s.fine, cell, hr, ← small i, can]
        let p := eqOf wordType t (wordIs i)
        noting (mkApp2 (mkConst ``Iff) p (← inferType iff).appArg!) iff fun iff => iffs l ((i, p, iff) :: known)
      -- Nobody asks about the last one.
      iffs cells.dropLast []
  let onBares (hr : Expr) : MakeM Expr := do
    let bareFact ← mkAppM ``And.left #[← mkAppM ``Fine.bare_tag #[s.fine, cell, hr]]
    let question (i : Nat) : MakeM (Expr × (Expr → MakeM Expr) × (Expr → MakeM Expr)) := do
      let iff ← mkAppM ``Fine.bare_is #[s.fine, cell, hr, ← small i]
      let some b ← number? (mkApp2 (mkConst ``Layout.bare) m.way.layout (mkNatLit i)) | throwError "I can't work out the word for constructor {i}."
      let p := eqOf wordType kn.word b
      return (p, fun h => do mkAppM ``Iff.mp #[iff, h], fun h => do mkAppM ``mt #[← mkAppM ``Iff.mpr #[iff], h])
    among bares [] question (true, bareFact) true none
  -- A structure with only one thing in it is that thing, so there's nothing to look at.
  if let some i ← onlyField? tname then
    let some c := info.ctors.head? | throwError "This type has no constructors:{indentExpr type}"
    if ((← rolesOf c)[i]?.getD .gone) == .linked then return ← found c none [] kn.free kn.real?
  if bares.isEmpty then
    let bare ← forAll (← motiveOf fun x => bareIs x false) fun _ _ _ => return mkApp2 (mkConst ``rfl [1]) bool (toExpr false)
    onCells (← mkAppM ``Fine.has_cell #[s.fine, cell, bare])
  else if cells.isEmpty then
    let bare ← forAll (← motiveOf fun x => bareIs x true) fun _ _ _ => return rflTrue
    onBares (← mkAppM ``Fine.bare_free #[s.fine, bare])
  else
    let some mask ← number? (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp2 (mkConst ``Counts.mask) m.way.layout m.way.C)) | throwError "I can't work out what tells an address from a number."
    let p := eqOf wordType (← mkAppM ``HAnd.hAnd #[kn.word, mask]) (wordIs 0)
    let iff := mkApp3 (mkConst ``Counts.real_test) m.way.layout m.way.C kn.word
    decidingWord p (fun h => do onCells (saying real (← mkAppM ``Iff.mp #[iff, h]))) (fun h => do onBares (saying (mkNot real) (← mkAppM ``mt #[← mkAppM ``Iff.mpr #[iff], h])))
where
  headOf (s : Now) (w can : Expr) : MakeM Expr := do
    let m ← read
    return mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, mkApp2 (mkConst ``Counts.headAt) m.way.layout m.way.C, can]

/-! ### Getting at what's in a value -/

/-- Is there a use for one more empty cell of `n` boxes in what's still to do? If there are as many as it can use already, there isn't. Each time that somebody asks if a cell can be used again, the code goes one way or
the other. So without this, a function that opens many cells would get twice as long with each of them. -/
def wantsRoom (way : Way) (s : Now) (n : Nat) : MetaM Bool := do
  unless way.reuses do return false
  let there := s.has.countP fun | .room _ n' _ => n' == n | _ => false
  let found ← IO.mkRef 0
  let env ← getEnv
  let rec go (e : Expr) : Nat → MetaM Unit
    | 0 => return
    | fuel + 1 => do
      if there < (← found.get) then return
      match e with
      | .app .. =>
        if let some (.ctorInfo c) := e.getAppFn.constName?.bind env.find? then
          if e.getAppNumArgs == c.numParams + c.numFields && !(← getConstInfo c.induct).type.getForallBody.isProp then
            if let some kinds ← kindsOf? c.name then
              if kinds != [] then if (← way.room kinds) == n then found.modify (· + 1)
        for a in argsThere e do go a fuel
        unless e.getAppFn.isConst do go e.getAppFn fuel
      | .lam _ _ b _ => go b fuel
      | .letE _ _ v b _ => go v fuel; go b fuel
      | .mdata _ b | .proj _ _ b => go b fuel
      | _ => return
  go s.cur 100
  if n == (← way.room [.inside 8]) then
    -- A number with a cell of its own. What's inside of a calculation doesn't need one.
    s.cur.forEach' fun e => do
      unless e.isAppOf ``UInt64.add || (e.isApp && e.getAppNumArgs == 6 && (e.getArg! 2).isConstOf ``UInt64) || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``UInt64) do return true
      found.modify (· + 1)
      return false
  return there < (← found.get)
where
  kindsOf? (c : Name) : MetaM (Option (List LeanLean.Kind)) := do
    try return some ((← rolesInCell c).toList.filterMap Role.kind?)
    catch _ => return none

/-- The cell in front, with its parts written out. -/
def cellOfNow (tag : Nat) (parts : Array Piece') : MetaM (Expr × Expr) := do
  let ps ← parts.toList.mapM fun p => do
    match p.role with
    | .inside n => return insidePart n (← numberIn (← inferType p.v) p.v)
    | .special kind => return specialPart kind (← numberIn (← inferType p.v) p.v)
    | _ => return linkedPart (← madeOfValue (← inferType p.v) p.v)
  return (cellOf tag ps, partOf madeType ps)

/-- Get a link's word out of the cell. -/
def slotOf (p : Piece') : MetaM Expr := do
  return mkApp4 (mkConst ``Prod.mk [0, 0]) natType madeType (mkNatLit p.offset) (← madeOfValue (← inferType p.v) p.v)

/-- A cell is no array and no string. -/
def noRow (cell : Expr) : Expr := saying (eqOf (mkConst ``Bool) (mkApp (mkConst ``Made.row) cell) (mkConst ``false)) (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``false))

/-- Part `j` of a cell is the `USize` or `Float` `x`. -/
def alongAt (ps : Expr) (j : Nat) (x : Expr) : MetaM Expr := do
  let n ← plainOf x
  let part := mkApp3 (mkConst ``Part.special) madeType (mkAppN (mkConst ``Along.special) n.getAppArgs[:2]) (mkApp (mkConst ``UInt64.toNat) n)
  let there ← mkAppM ``Option.some #[part]
  return saying (← mkEq (← mkAppM ``GetElem?.getElem? #[ps, mkNatLit j]) there) (← mkEqRefl there)

/-- A `USize` or a `Float`, from the bits `w` that were in a cell. `h` says that they stand for it. For a `Float` that isn't a number those can be any of many, and what goes in a register is the one that Lean has. -/
def fromBits (kind : Special) (w h : Expr) (k : Expr → Expr → MakeM Expr) : MakeM Expr := do
  let some (_, plain, _) := (← inferType h).eq? | throwError "no equation"
  let u64 := mkConst ``UInt64
  let done (h : Expr) : MakeM Expr := do
    let is ← mkAppM ``Along.named_is #[h]
    k (← mkEqRhs is) is
  naming `n u64 (← mkAppM ``UInt64.ofBitVec #[w]) fun n => do
    match kind with
    | .usize => noting (← mkEq plain n) h done
    | .float =>
      -- One note for each name. Otherwise Lean's checker would try to do without one of them, and that takes it seconds.
      noting (← mkEq plain (mkApp (mkConst ``Point.usual) n)) h fun h => do
        let bits := mkApp (mkConst ``Point.fast) n
        -- That takes a few steps, so it gets a register of its own.
        naming `b wordType (mkApp (mkConst ``noted) (mkApp (mkConst ``UInt64.toBitVec) bits)) fun b => do
          noting (← mkEq plain (mkApp (mkConst ``UInt64.ofBitVec) b)) (← mkEqTrans (← mkEqTrans h (mkApp (mkConst ``Point.usual_fast) n)) (mkApp (mkConst ``noted_u64) bits)) done

/-- Get number `p` out of the cell of `v`. The cell stays as it is. With `just?`, all that's needed is the number `x`, and the proof that `p.v = x`. -/
def loading (s : Now) (v : Expr) (p : Piece') (k : Now → MakeM Expr) (just? : Option (Expr → Expr → MakeM Expr) := none) : MakeM Expr := do
  unless p.role.isInside do throwError "that's no number"
  let some { now? := some (now, is, parts), word := w, first?, .. } := s.knownFor v | throwError "I don't know which constructor this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
  let m ← read
  -- What's in the cell is said with the names from before any number came out. If it were said with the numbers that are in registers by now, the proof about each number would have the proofs about all the others in it, and each of those would too.
  let first := (first?.filter fun (_, _, qs) => qs[p.place]?.any (·.v == p.v)).getD (now, is, parts)
  let before ← s.front i
  let s ← before.saidAs first.1 first.2.1
  let (cell, ps) ← cellOfNow c.cidx first.2.2
  let rest ← s.rest 1
  noting (m.way.fine m.desk s.P (consHolder (valueHolder w cell) rest.appArg!)) s.fine fun fine => do
  let type ← withoutId (← inferType p.v)
  let number ← numberIn type p.v
  let part := match p.role with | .special kind => specialPart kind number | .inside n => insidePart n number | _ => number
  let atType ← mkEq (← mkAppM ``GetElem?.getElem? #[ps, mkNatLit p.place]) (← mkAppM ``Option.some #[part])
  let at_ := saying atType (← mkEqRefl (← mkAppM ``Option.some #[part]))
  let put (x is' : Expr) : MakeM Expr := do
      if let some just := just? then return ← just x is'
      noting (← mkEq p.v x) is' fun is' => do
        let s ← before.itself
        let cur := s.cur
        let s ← s.swap type (fun z => cur.replaceFVar p.v z) p.v x (some is')
        -- What `v` is made of still says `v.hash` there, and whoever asks for that again gets it from the cell again.
        if p.hidden?.isSome then return ← k s
        -- From here on, `v` is made of the number that's in the register.
        let now' := now.replaceFVar p.v x
        let f ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (now.replaceFVar p.v z)
        let is := saying (← mkEq v now') (← mkEqTrans is (← mkCongrArg f is'))
        noting (← mkEq v now') is fun is => do
          let parts := parts.map fun q => if q.v == p.v then { q with v := x, got := true } else q
          sayingAgain s p.v x now now' is' parts.toList #[] fun s parts => do
          k { s with known := s.known.map fun k => if k.v == v then { k with now? := some (now', is, parts), first? := some first } else k }
  let get (x is' : Expr) : MakeM Expr := naming `x type x (put · is')
  -- Where the number lies is worked out from the whole cell. So these say the place themselves, because `mkAppM` would compare it step by step, and with ten parts that takes minutes. Lean's checker is quick at it.
  if type.isConstOf ``UInt64 then
    let can ← mkAppM ``Fine.word_can #[fine, at_]
    get (← mkAppM ``UInt64.ofBitVec #[mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, mkNatLit p.offset, can]]) (← mkAppM ``Fine.word_is #[fine, at_, can])
  else if type.isConstOf ``UInt8 then
    let can ← mkAppM ``Fine.byte_can #[fine, at_]
    get (mkAppN (mkConst ``Pool.getByte) #[s.P, w, mkNatLit p.offset, ghost type p.v, can]) (← mkAppM ``Pool.getByte_is #[can])
  else if type.isConstOf ``Bool then
    let can ← mkAppM ``Fine.bool_can #[fine, at_]
    let b := mkAppN (mkConst ``Pool.getByte) #[s.P, w, mkNatLit p.offset, ghost (mkConst ``UInt8) (← mkAppM ``UInt8.ofNat #[← mkAppM ``Bool.toNat #[p.v]]), can]
    -- The byte is the `Bool`: 1 for `true`, and 0 for `false`. If it were `b != 0`, there'd be a question in it, and with that two ways to go on.
    let is ← mkAppM ``boolBy_is #[← mkExpectedTypeHint (← mkAppM ``Pool.getBool_is #[can]) (← mkEq (mkApp (mkConst ``Bool.toNat) p.v) (mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``UInt8.toUInt64) b)))]
    get (← mkEqRhs is) is
  else if ← isNameType type then
    let can ← mkAppM ``Fine.which_can #[fine, at_]
    let which ← mkAppM ``Choice.which #[p.v]
    let b := mkAppN (mkConst ``Pool.getByte) #[s.P, w, mkNatLit p.offset, ghost (mkConst ``UInt8) (mkApp (mkConst ``UInt8.ofNat) which), can]
    let is ← mkAppM ``Choice.named_is #[← mkExpectedTypeHint (← mkAppM ``Pool.getWhich_is #[can]) (← mkEq which (mkApp (mkConst ``UInt8.toNat) b))]
    get (← mkEqRhs is) is
  else if let (true, .special kind) := (isAlongType type, p.role) then
    let at_ ← alongAt ps p.place p.v
    let can ← mkAppM ``Fine.along_can #[fine, at_]
    fromBits kind (mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, mkNatLit p.offset, can]) (← mkAppM ``Fine.along_is #[fine, at_, can]) get
  else if isShortType type then
    -- Two or four boxes, one after the other. Each byte gets a name, and then they're one number again. A letter is the number that it has.
    let letter := type.isConstOf ``Char
    let x := if letter then mkApp (mkConst ``Char.val) p.v else p.v
    let (inner, size, can, all, join) := if type.isConstOf ``UInt16 then (``UInt16, 2, ``Fine.two_can, ``two_bytes, ``twoBytes) else (``UInt32, 4, ``Fine.four_can, ``four_bytes, ``fourBytes)
    let n := mkApp (mkConst (inner ++ `toNat)) x
    let at_ ← if letter then pure (saying (← mkEq (← mkAppM ``GetElem?.getElem? #[ps, mkNatLit p.place]) (← mkAppM ``Option.some #[insidePart size n])) at_) else pure at_
    let can ← mkAppM can #[fine, at_]
    let rec bytes (l : List Nat) (bs are : Array Expr) : MakeM Expr := do
      match l with
      | j :: l =>
        let can := mkApp4 can (mkNatLit j) (mkNatLit (p.offset + j)) (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit j, mkNatLit size])) (mkApp2 (mkConst ``rfl [1]) natType (mkNatLit (p.offset + j)))
        let byte := mkApp (mkConst ``UInt8.ofNat) (← mkAppM ``HDiv.hDiv #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit j]]])
        naming `b (mkConst ``UInt8) (mkAppN (mkConst ``Pool.getByte) #[s.P, w, mkNatLit (p.offset + j), ghost (mkConst ``UInt8) byte, can]) fun b => do
          noting (← mkEq byte b) (← mkAppM ``Pool.getByte_is #[can]) fun is => bytes l (bs.push b) (are.push is)
      | [] =>
        let whole := mkAppN (mkConst join) bs
        naming `n (mkConst inner) whole fun n => do
          noting (← mkEq x n) (mkAppN (mkConst all) (#[x] ++ bs ++ are)) fun is => do
            if letter then
              let is ← mkAppM ``letter_is #[is]
              put (← mkEqRhs is) is
            else put n is
    bytes (List.range size) #[] #[]
  else throwError "So far I can only load numbers of one, two, four or eight bytes from a value, and this one has type{indentExpr type}"

where
  /-- The value is made of the number `x` by now, so its computed fields are about that one too. -/
  sayingAgain (s : Now) (p x now now' same : Expr) (l : List Piece') (done : Array Piece') (k : Now → Array Piece' → MakeM Expr) : MakeM Expr := do
    match l with
    | [] => k s done
    | q :: l =>
      let some h := q.hidden? | return ← sayingAgain s p x now now' same l (done.push q) k
      let type ← inferType q.v
      let e := mkApp h.appFn! now'
      imagining (.mkSimple h.getAppFn.constName!.getString!) type e fun v' => do
        let mut s := s
        if mentions q.v s.cur then
          let f ← withLocalDeclD `z (← inferType p) fun z => do mkLambdaFVars #[z] (mkApp h.appFn! (now.replaceFVar p z))
          let cur := s.cur
          s ← s.swap type (fun z => cur.replaceFVar q.v z) q.v v' (some (saying (← mkEq q.v v') (← mkCongrArg f same)))
        sayingAgain s p x now now' same l (done.push { q with v := v', hidden? := some e }) k

/-- After it's known which constructor `v` is, get whatever is needed from it. If `v` itself isn't needed any more, take it apart. -/
partial def gettingAt (s : Now) (v : Expr) (k : Now → MakeM Expr) (just? : Option Piece' := none) (there : Array Expr := #[]) : MakeM Expr := do
  let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
  let some (now, is, parts) := kn.now? | throwError "I don't know which constructor this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | return ← k s
  let wanted ← match just? with
    | some p => pure #[p]
    | none => parts.filterM fun p => pure (!p.got && !(s.has.any (·.isFor p.v))) <&&> s.reaches p.v s.cur
  if wanted.isEmpty then return ← k s
  let m ← read
  let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
  if let some only ← onlyField? c.induct then
    -- The value is the same as the one thing that's in it.
    let some p := parts.find? (·.v == now.getAppArgs[c.numParams + only]!) | throwError "I lost a part of this:{indentExpr v}"
    let copies := if ← s.looks v s.cur then 2 else 1
    return ← sharing s v copies fun s => do
      let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
      let s ← (← s.front i).saidAs now is
      let has := .value p.v kn.word p.v kn.free :: s.has.tail
      let type ← inferType p.v
      noting (← s.fineFor has) s.fine fun fine => do k { s with has, fine, known := { v := p.v, word := kn.word, type, free := kn.free, real? := kn.real?, now? := ← s.asBefore p.v } :: s.knownBut p.v }
  -- The numbers first.
  if let some p := wanted.find? (·.role.isInside) then return ← loading s v p fun s => gettingAt s v k none there
  -- Somebody may have a copy of one of the links. It comes out of the cell in a moment, so the copy can go now.
  let stays := kn.free || just?.isSome || (← s.looks v s.cur)
  -- With few registers left, no link comes out of the cell only to be let go of. Whoever lets go of the cell does that too.
  let stays := stays || !m.way.early && parts.any fun p => p.role == .linked && !wanted.any (·.v == p.v)
  if !stays then
    if let some p := parts.find? fun p => p.role == .linked && s.has.any (·.isFor p.v) then
      let some i := s.has.findIdx? (·.isFor p.v) | throwError "I lost a part of this:{indentExpr v}"
      return ← dropFirst (← s.front i) fun s => gettingAt s v k none (there.push p.v)
  let s ← (← s.front i).saidAs now is
  let (cell, _) ← cellOfNow c.cidx parts
  let rest ← s.rest 1
  let w := kn.word
  noting (m.way.fine m.desk s.P (consHolder (valueHolder w cell) rest.appArg!)) s.fine fun fine => do
  let links := wanted.filter (·.role == .linked)
  -- With all the settings of a big program in it, most of the parts are for nobody here. Then one call cleans up the whole cell afterwards, and that's shorter than going through all of its parts.
  let many := links.size + 4 ≤ (parts.filter (·.role == .linked)).size
  if stays || many then
    -- It stays, and we only want some of what's in it.
    return ← looksAt s v now is w c.cidx parts links.toList k
  let real ← match kn.real? with
    | some real => pure real
    | none =>
      -- It went into a cell and came out again. What it's made of says that it's an address.
      let says (f : Name) (b : Bool) : MetaM Expr := do
        let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst f) cell) (toExpr b)
        return saying p (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (toExpr b))
      unless parts.any (·.role != .gone) do throwError "I don't know that this is an address:{indentExpr v}"
      mkAppM ``Fine.has_cell #[fine, ← says ``Made.isCell true, ← says ``Made.bare false]
  let all := parts.filter (·.role == .linked)
  let room ← m.way.room (parts.toList.map fun p => p.role.kind?.getD .linked)
  let inPlace ← wantsRoom m.way s room
  -- All the links, as they are now.
  let rec read_ (only? : Option (Expr × Expr)) (l : List Piece') (words : List (Expr × Expr)) (slots : Array Expr) : MakeM Expr := do
    match l with
    | p :: l =>
      let slot ← slotOf p
      -- Nobody needs this one, and it isn't an address, so there's nothing to clean up. It's only there for the proof, and no register has to hold it.
      if (p.got || !(← s.reaches p.v s.cur)) && (← neverAddress (← inferType p.v)) then
        let x := mkApp3 (mkConst ``Piece.num) (mkNatLit 64) s.bytes (← addOf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) w) (mkApp3 (mkConst ``Prod.fst [0, 0]) natType madeType slot))
        return ← read_ only? l ((x, mkApp2 (mkConst ``rfl [1]) wordType x) :: words) (slots.push slot)
      let (x, h) ← linkIn s.P fine w cell slots (all.toList.drop slots.size) p
      let isThere := (← inferType h).appArg!
      -- That's noted for the name, so that nobody after this has to know where the word is from.
      naming `link wordType x fun x => do noting (eqOf wordType x isThere) h fun h => read_ only? l ((x, h) :: words) (slots.push slot)
    | [] => do
      let words := words.reverse
      let made ← all.mapM fun p => do madeOfValue (← inferType p.v) p.v
      -- `[x₁, …] = [slot₁, …].map …`
      let bytes := s.bytes
      let mut ws := mkApp (mkConst ``List.nil [0]) wordType
      let toWord ← withLocalDeclD `s (mkApp2 (mkConst ``Prod [0, 0]) natType madeType) fun x => do
        mkLambdaFVars #[x] (mkApp3 (mkConst ``Piece.num) (mkNatLit 64) bytes (← addOf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) w) (mkApp3 (mkConst ``Prod.fst [0, 0]) natType madeType x)))
      let slotType := mkApp2 (mkConst ``Prod [0, 0]) natType madeType
      let mapped (l : Expr) := mkApp4 (mkConst ``List.map [0, 0]) slotType wordType toWord l
      let mut sl := mkApp (mkConst ``List.nil [0]) slotType
      let mut same := mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``List [0]) wordType) ws
      for ((x, h), slot) in (words.toArray.zip slots).reverse do
        same := mkAppN (mkConst ``slots_cons) #[w, bytes, slot, sl, x, ws, h, same]
        ws := mkApp3 (mkConst ``List.cons [0]) wordType x ws
        sl := mkApp3 (mkConst ``List.cons [0]) slotType slot sl
      let slotsOf := mkApp2 (mkConst ``Made.slots) m.way.layout cell
      let same' := saying (eqOf (mkApp (mkConst ``List [0]) wordType) ws (mapped slotsOf)) same
      let new ← all.toList.zip words |>.mapM fun (p, (x, _)) => do
        let free ← neverAddress (← inferType p.v)
        return (Has.value p.v x p.v free, ({ v := p.v, word := x, type := ← inferType p.v, free } : Known))
      -- Somebody may have asked already which constructor one of them is. That stays true, and if it has no parts or it was there a moment ago, nobody asks again.
      let known := (new.map fun (_, k) => match s.knownFor k.v with | some { now? := some (now, is, ps), .. } => if s.packs || ps.isEmpty || there.contains k.v then { k with now? := some (now, is, ps) } else k | _ => k) ++ (if s.packs then s.known.filter fun k => !new.any (·.2.v == k.v) else s.known)
      let after := new.map (·.1) ++ s.has.tail
      let held := (words.toArray.zip made).foldr (fun ((x, _), mv) r => consHolder (valueHolder x mv) r) rest.appArg!
      let l ← s.left
      let ghostMade := ghost madeType cell
      let ghostWords := ghost (mkApp (mkConst ``List [0]) wordType) ws
      let few ← mkAppM ``And.intro #[noRow cell, saying (m.way.few rest.appArg! (← mkAppM ``List.length #[slotsOf])) (← fewWith s.has.tail m.tail (mkNatLit all.size))]
      let went (P h : Expr) : MakeM Expr := do
        naming `P poolType P fun P' => do
          noting (m.way.fine m.desk P' held) (← mkAppM ``Went.fine #[h]) fun fine => do
            noting (← leOf l (leftOf m.desk P')) (← mkAppM ``Went.left #[h]) fun _ => k { s with P := P', fine, has := after, known }
      if inPlace then
        match only? with
        | some (can, one) => do
            let only ← mkAppM ``Fine.only #[fine, real, can, one, same', noRow cell]
            let nz ← mkAppM ``And.left #[only]
            noting (m.way.fine m.desk s.P (consHolder (roomHolder w room) held)) (← mkAppM ``And.right #[only]) fun fine =>
              k { s with fine, has := .room w room nz :: after, known }
        | none => do
            let pre ← mkAppM ``And.intro #[fine, ← mkAppM ``And.intro #[real, ← mkAppM ``And.intro #[same', ← mkAppM ``And.intro #[Now.le_refl l, few]]]]
            calling (← poolFn ``unshare) #[m.desk, w, ghostMade, ghostWords, ghost natType l, rest, s.P] pre fun P _ h => went P h
      else
        let n := mkNatLit room
        let nW := wordIs room
        let boxes := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) nW
        let sizes ← mkAppM ``And.intro #[← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[boxes, mkNatLit 8]) (mkNatLit 0)), ← mkAppM ``And.intro #[← mkDecideProof (← mkAppM ``GE.ge #[boxes, mkNatLit 16]),
          ← mkAppM ``And.intro #[← mkDecideProof (← ltOf boxes (mkConst ``cellTop)), few]]]
        let isRoom := saying (eqOf natType (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) nW) (mkApp2 (mkConst ``Made.room) m.way.layout cell)) (mkApp2 (mkConst ``rfl [1]) natType n)
        let pre ← mkAppM ``And.intro #[fine, ← mkAppM ``And.intro #[real, ← mkAppM ``And.intro #[same', ← mkAppM ``And.intro #[Now.le_refl l, ← mkAppM ``And.intro #[isRoom, sizes]]]]]
        calling (← poolFn ``LeanLean.split) #[m.desk, w, nW, ghostMade, ghostWords, ghost natType l, rest, s.P] pre fun P _ h => went P h
  unless inPlace do return ← read_ none all.toList [] #[]
  -- Does anybody else hold it? That question comes before the links, because then there are more registers for it.
  let can ← mkAppM ``Fine.can_head #[fine, real]
  let head ← looking.headOf s w can
  let p := eqOf wordType (mkApp2 (mkConst ``Bits.get) (mkApp2 (mkConst ``Counts.count) m.way.layout m.way.C) head) (wordIs 1)
  decidingWord p (fun one => read_ (some (can, one)) all.toList [] #[]) (fun _ => read_ none all.toList [] #[])
where
  /-- The word of link `p`, and the proof of `x = num (w + offset)`. `before` are the slots that come before it, and `from_` is it and all the others. -/
  linkIn (P fine w cell : Expr) (before : Array Expr) (from_ : List Piece') (p : Piece') : MakeM (Expr × Expr) := do
    let can ← canSlot fine w cell before from_ p
    let x := mkAppN (mkConst ``Pool.get) #[mkNatLit 64, P, w, mkNatLit p.offset, can]
    return (x, ← mkAppM ``Pool.get_eq #[P, w, mkNatLit p.offset, can])
  slotMem (cell : Expr) (before : Array Expr) (from_ : List Piece') (p : Piece') : MakeM (Expr × Expr) := do
    let m ← read
    let slotType := mkApp2 (mkConst ``Prod [0, 0]) natType madeType
    let slot ← slotOf p
    let mut l := mkApp (mkConst ``List.nil [0]) slotType
    for q in (from_.drop 1).reverse do l := mkApp3 (mkConst ``List.cons [0]) slotType (← slotOf q) l
    let mut mem := mkApp3 (mkConst ``List.Mem.head [0]) slotType slot l
    l := mkApp3 (mkConst ``List.cons [0]) slotType slot l
    for q in before.reverse do
      mem := mkApp5 (mkConst ``List.Mem.tail [0]) slotType slot q l mem
      l := mkApp3 (mkConst ``List.cons [0]) slotType q l
    let slots := mkApp2 (mkConst ``Made.slots) m.way.layout cell
    return (slot, saying (← mkAppM ``Membership.mem #[slots, slot]) mem)
  canSlot (fine w cell : Expr) (before : Array Expr) (from_ : List Piece') (p : Piece') : MakeM Expr := do
    let (slot, mem) ← slotMem cell before from_ p
    let _ := w
    let t ← inferType fine
    let hs := t.appArg!
    let front := mkApp3 (mkConst ``List.Mem.head [0]) holderType (hs.appFn!.appArg!) hs.appArg!
    mkAppM ``Fine.can_slot #[fine, front, slot, mem]
  /-- Get some links out of a cell that stays: each one has a holder more now. -/
  looksAt (s : Now) (v now is w : Expr) (tag : Nat) (parts : Array Piece') (l : List Piece') (k : Now → MakeM Expr) : MakeM Expr := do
    match l with
    | [] => k (← s.itself)
    | p :: l => do
      let m ← read
      let (cell, _) ← cellOfNow tag parts
      let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
      let s ← s.front i
      let all := parts.filter (·.role == .linked)
      let some j := all.findIdx? (·.v == p.v) | throwError "I lost a part of this:{indentExpr v}"
      let before ← (all.toList.take j).toArray.mapM fun p => (slotOf p : MetaM Expr)
      let from_ := all.toList.drop j
      let rest ← s.rest 1
      noting (m.way.fine m.desk s.P (consHolder (valueHolder w cell) rest.appArg!)) s.fine fun fine => do
        let (slot, mem) ← slotMem cell before from_ p
        let can ← canSlot fine w cell before from_ p
        let x := mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, mkNatLit p.offset, can]
        let front := mkApp3 (mkConst ``List.Mem.head [0]) holderType (valueHolder w cell) rest.appArg!
        let seen ← mkAppM ``Fine.see #[fine, front, slot, mem, can]
        let pm ← madeOfValue (← inferType p.v) p.v
        naming `link wordType x fun x => do
          let seenT := mkAppN (mkConst ``LeanLean.Seen) #[mkNatLit 64, m.way.layout, m.way.C, m.desk, s.bytes, ← sayAll s.has (m.tail),
            ← mkListLit (mkApp2 (mkConst ``Prod [0, 0]) wordType madeType) [mkApp4 (mkConst ``Prod.mk [0, 0]) wordType madeType x pm]]
          noting seenT seen fun seen => do
          sharing.sharedNow s x pm (← s.rest 0) seen fun s P fine => do
            let type ← inferType p.v
            let free ← neverAddress type
            let has := .value p.v x p.v free :: s.has
            noting (m.way.fine m.desk P (← sayAll has (m.tail))) fine fun fine => do
              looksAt { s with P, has, fine, known := { v := p.v, word := x, type, free, now? := ← s.asBefore p.v } :: s.knownBut p.v } v now is w tag parts l k

/-- Get link `p` out of the cell of `v`, where `p` is a number and never an address. The cell stays as it is. -/
def peeking (s : Now) (v : Expr) (p : Piece') (k : Now → MakeM Expr) : MakeM Expr := do
  let some { now? := some (now, is, parts), word := w, .. } := s.knownFor v | throwError "I don't know which constructor this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
  let m ← read
  let s ← (← s.front i).saidAs now is
  let (cell, _) ← cellOfNow c.cidx parts
  let all := parts.filter (·.role == .linked)
  let some j := all.findIdx? (·.v == p.v) | throwError "I lost a part of this:{indentExpr v}"
  let before ← (all.toList.take j).toArray.mapM fun p => (slotOf p : MetaM Expr)
  let from_ := all.toList.drop j
  let rest ← s.rest 1
  noting (m.way.fine m.desk s.P (consHolder (valueHolder w cell) rest.appArg!)) s.fine fun fine => do
    let (slot, mem) ← gettingAt.slotMem cell before from_ p
    let can ← gettingAt.canSlot fine w cell before from_ p
    let x := mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, mkNatLit p.offset, can]
    let front := mkApp3 (mkConst ``List.Mem.head [0]) holderType (valueHolder w cell) rest.appArg!
    let seen ← mkAppM ``Fine.see #[fine, front, slot, mem, can]
    let type ← inferType p.v
    let type' ← whnfR type
    let some size := if ← isNameType type' then some 1 else (sizeOfNumber.find? (type'.isConstOf ·.1)).map (·.2) |
      throwError "I can't just look at this:{indentExpr p.v}"
    let pm := mkApp2 (mkConst ``Made.number) (mkNatLit size) (← numberIn type' p.v)
    let seenT (x : Expr) : MakeM Expr := do
      return mkAppN (mkConst ``LeanLean.Seen) #[mkNatLit 64, m.way.layout, m.way.C, m.desk, s.bytes, ← sayAll s.has (m.tail),
        ← mkListLit (mkApp2 (mkConst ``Prod [0, 0]) wordType madeType) [mkApp4 (mkConst ``Prod.mk [0, 0]) wordType madeType x pm]]
    let seen := saying (← seenT x) seen
    let alone := mkApp2 (mkConst ``Layout.alone) m.way.layout (mkNatLit size)
    let took ← mkAppM ``Seen.take_number #[seen, ← mkExpectedTypeHint (← mkEqRefl alone) (← mkEq alone (← whnf alone))]
    naming `link wordType x fun x => do
      let has := .value p.v x p.v true :: s.has
      noting (m.way.fine m.desk s.P (← sayAll has (m.tail))) took fun fine => do
        k (← { s with has, fine, known := { v := p.v, word := x, type, free := true } :: s.known }.itself)

/-! ### Numbers -/

/-- Is this `Nat` small enough for a word? If that isn't clear, ask. -/
def fitting (s : Now) (n : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let p ← goesInWord n
  if let some h ← byNumbers? p then return ← noting p h fun h => s.fits p true h k
  let q := eqOf natType (← mkAppM ``HShiftRight.hShiftRight #[n, mkNatLit (← (← read).way.natBits)]) (mkNatLit 0)
  deciding q (mkApp2 (mkConst ``instDecidableEqNat) q.appFn!.appArg! (mkNatLit 0))
    (fun h => do noting p (← mkAppM ``still_fits #[h]) fun h => s.fits p true h k)
    (fun h => do s.fits p false (← mkAppM ``mt #[← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← mkAppM ``fits_still #[h]), h]) fun s => do
      noting (← ltOf (← s.left) (mkNatLit tooMuch)) (← mkAppM ``Piece.left_lt #[s.bytes, (← read).desk]) fun _ => giveUp s)

/-- Give the number a name. -/
def binding (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let type ← withoutId (← inferType spot.e)
  let e := spot.e
  let type' ← whnfR type
  if type'.isConstOf ``UInt64 then
    return ← naming `n wordType (mkApp (mkConst ``noted) (mkApp (mkConst ``UInt64.toBitVec) e)) fun c => do
      k (← s.swap type spot.fill e (mkApp (mkConst ``UInt64.ofBitVec) c) (some (mkApp (mkConst ``noted_u64) e)))
  -- A `USize` is worked out as 64 bits, and then it has a name too.
  if type'.isConstOf ``USize then
    let bits ← plainOf e
    return ← naming `n wordType (mkApp (mkConst ``noted) (mkApp (mkConst ``UInt64.toBitVec) bits)) fun c => do
      let is ← mkAppM ``Along.named_is #[saying (← mkEq bits (mkApp (mkConst ``UInt64.ofBitVec) c)) (mkApp (mkConst ``noted_u64) bits)]
      naming `i type (← mkEqRhs is) fun n => do
        noting (← mkEq e n) (saying (← mkEq e n) is) fun is => do
          let now ← s.swap type spot.fill e n (some is)
          k { now with said := (e, n, is) :: s.said }
  unless type'.isConstOf ``Nat do return ← naming `n type e fun n => do
    noting (← mkEq e n) (saying (← mkEq e n) (← mkEqRefl e)) fun is => do
      let now ← s.swap type spot.fill e n (some is)
      k { now with said := (e, n, is) :: s.said }
  -- It's below 2⁶⁴ for sure? Then it's worked out once, and the question whether it's small enough is about that.
  let word := mkApp (mkConst ``noted) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) e)
  let some small ← byNumbers? (← ltOf e (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])) | throwError "I can't see that this fits in a register:{indentExpr e}"
  -- How big the numbers in it can get. Once it has a name, nobody sees them any more.
  let rec sizes (l : List (Expr × Expr)) (k : MakeM Expr) : MakeM Expr := match l with | [] => k | (p, h) :: l => noting p h fun _ => sizes l k
  naming `n wordType word fun c => do
    let n := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) c
    noting (← mkEq e n) (mkApp2 (mkConst ``noted_nat) e small) fun is => sizes (plainSizes e) do
      let s ← s.swap type spot.fill e n (some is)
      fitting s n k

/-- `s` with a new holder in front, of a word that isn't an address. -/
def withFree (s : Now) (spot : Spot) (w fine : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  withNew s spot.e w true fun s v => do
    let has := .value v w v true :: s.has
    noting (← s.fineFor has) fine fun fine => do k (← { s with has, fine }.swap (← inferType spot.e) spot.fill spot.e v none)

/-- The new cell is in front, and now it has a name. -/
def withCell (s : Now) (spot : Spot) (a P took : Expr) (rest : List Has) (now : Option (Nat × Array (Role × Expr)) := none) (k : Now → MakeM Expr) (written := false) : MakeM Expr := do
  let m ← read
  let l ← s.left
  let _ := now
  -- For something that's written from a number, `P` stays what it is: a part of what came back. With a name of its own, Lean would sometimes work out how the number gets written, only to see that it's the same one.
  let poolNow (k : Expr → MakeM Expr) : MakeM Expr := if written then k P else naming `P poolType P k
  poolNow fun P' => do
    noting (← leOf l (leftOf m.desk P')) (← mkAppM ``Nat.le_of_eq #[← mkEqSymm (← mkAppM ``Took.left #[took])]) fun _ => do
      withNew { s with P := P' } spot.e a false fun s v => do
        let has := .value v a v false :: rest
        noting (← s.fineFor has) (← mkAppM ``Took.fine #[took]) fun fine => do k (← { s with has, fine }.swap (← inferType spot.e) spot.fill spot.e v none)

/-- The word for `Int.ofNat n` or `Int.negSucc n`, where `n` is a small number from the program. -/
def boxingInt (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let n := spot.e.appArg!
  let some i := numeral? n | throwError "I can't work out the word for this:{indentExpr spot.e}"
  let below0 := spot.e.isAppOf ``Int.negSucc
  let (shift, plus) ← inWord (mkApp (mkConst ``Layout.nat) m.way.layout)
  -- Below 0 it's counted down from the top.
  let all := 2 ^ (← m.way.intBits) - 1
  let w := wordIs ((if below0 then all - i else i) * 2 ^ shift + plus)
  let small ← mkDecideProof (← ltOf n (mkApp (mkConst ``Layout.intMost) m.way.layout))
  let fine ← if below0 then mkAppOptM ``Fine.addBelow #[none, none, none, none, none, w, none, mkNatLit all, s.fine, small, mkApp2 (mkConst ``rfl [1]) natType (mkNatLit (all + 1)), rflWord w]
    else mkAppOptM ``Fine.addPlain #[none, none, none, none, none, w, none, s.fine, small, rflWord w]
  naming `w wordType w fun w => withNew s spot.e w false fun s v => do
    let has := .value v w v false :: s.has
    noting (← s.fineFor has) fine fun fine => do k (← { s with has, fine }.swap (← inferType spot.e) spot.fill spot.e v none)
where
  rflWord (w : Expr) : Expr := mkApp2 (mkConst ``rfl [1]) wordType w

/-- The bits that Lean says for `e` are the ones that come out of a cell that has them in it. -/
def steadyOf (e : Expr) : MetaM Expr := do mkEqSymm (← mkAppM ``Along.steady #[e])

/-- Put a number where somebody can link to it. -/
def boxing (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let type ← withoutId (← inferType e)
  -- Something longer gets a register of its own first.
  if !isSmall e then if type.isConstOf ``Nat || type.isConstOf ``UInt64 || isAlongType type then return ← binding s spot k
  if type.isConstOf ``Int then return ← boxingInt s spot k
  let rest ← sayAll s.has (m.tail)
  let wordOf (i n : Expr) : MetaM Expr := do
    let (shift, plus) ← inWord i
    return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (← addOf (← mkAppM ``HMul.hMul #[n, mkNatLit (2 ^ shift)]) (mkNatLit plus))
  let two64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
  -- `n * 2 + 1` is the same as what the layout says, but with the number first a machine needs fewer registers.
  let sameNumber (i n w : Expr) : MetaM Expr := do
    let (shift, plus) ← inWord i
    let two ← addOf (← mkAppM ``HMul.hMul #[mkNatLit (2 ^ shift), n]) (mkNatLit plus)
    let of := mkApp2 (mkConst ``InWord.of) i n
    let h ← byNumbers (eqOf natType w.appArg! two)
    let word := mkApp (mkConst ``BitVec.ofNat) (mkNatLit 64)
    return saying (eqOf wordType w (mkApp word of)) (mkAppN (mkConst ``congrArg [1, 1]) #[natType, wordType, w.appArg!, of, word, saying (eqOf natType w.appArg! of) h])
  if type.isConstOf ``Nat then
    return ← fitting s e fun s => do
      let i := mkApp (mkConst ``Layout.nat) m.way.layout
      let (shift, plus) ← inWord i
      let (w, ofIs) ← match numeral? e with
        | some n =>
          let w := wordIs (n * 2 ^ shift + plus)
          pure (w, saying (eqOf wordType w (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp2 (mkConst ``InWord.of) i e))) (mkApp2 (mkConst ``rfl [1]) wordType w))
        | none => let w ← wordOf i e; pure (w, ← sameNumber i e w)
      let small ← wordFits m.way e
      let fine := mkAppN (mkConst ``Fine.addNat) #[m.way.layout, m.way.C, m.desk, rest, s.bytes, e, s.fine, small]
      let fine ← mkAppM ``Fine.sameWord #[fine, ofIs]
      naming `w wordType w fun w => withFree s spot w fine k
  -- A `USize` or a `Float` gets a cell of its own.
  if let some (_, kind) := alongTypes.find? (type.isConstOf ·.1) then
    let f ← cellFor m.way (some 0) [.special kind]
    let room ← m.way.room [.special kind]
    return ← s.spends room fun s => withRoom s room fun s => do
      let .room a _ nz := s.has[0]! | throwError "there's no room"
      let l ← s.left
      let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[nz, mkApp2 (mkConst ``rfl [1]) natType l]]
      calling f #[m.desk, a, ← plainOf e, ghost natType l, ← s.rest 1, s.P] pre fun P _ h => do
        let is ← mkCongrArg (← withLocalDeclD `n (mkConst ``UInt64) fun n => do mkLambdaFVars #[n] (cellOf 0 [specialPart kind (mkApp (mkConst ``UInt64.toNat) n)])) (← steadyOf e)
        let h ← mkAppM ``took_as #[h, saying (← mkEq (← madeOfValue type e) (← mkEqRhs is)) is]
        withCell s spot a P h s.has.tail none k
  -- A name is a number too.
  let name ← isNameType type
  let some (_, size) := if name then some (`_, 1) else sizeOfNumber.find? (type.isConstOf ·.1) | throwError "I can't put a number of this type in a word yet:{indentExpr type}"
  if ← neverAddress type then
    let alone := mkApp2 (mkConst ``Layout.alone) m.way.layout (mkNatLit size)
    let i ← whnf alone
    unless i.isAppOfArity ``Option.some 2 do throwError "This layout has no word for a number like this:{indentExpr type}"
    let i := i.appArg!
    -- `true.toNat` is a question too, so here it's just 1.
    let n ← if e.isConstOf ``true then pure (mkNatLit 1) else if e.isConstOf ``false then pure (mkNatLit 0) else if let some i ← nameNumber? e then pure (mkNatLit i) else numberIn type e
    let w ← wordOf i n
    let is ← mkExpectedTypeHint (← mkEqRefl alone) (← mkEq alone (← mkAppM ``Option.some #[i]))
    let (shift, plus) ← inWord i
    let (less, most) := match type.getAppFn.constName! with | ``UInt8 => (``UInt8.toNat_lt, 256) | ``UInt16 => (``UInt16.toNat_lt, 65536) | ``UInt32 => (``UInt32.toNat_lt, 4294967296) | ``Char => (``char_small, 4294967296) | ``Bool => (``bit_small, 2) | _ => (``Choice.small, 256)
    let less ← if name then mkAppM ``Choice.small #[e] else pure (mkApp (mkConst less) e)
    let enough ← mkDecideProof (← ltOf (mkNatLit (2 ^ shift * most + plus)) (mkNatLit (2 ^ 64)))
    let below := mkAppN (mkConst ``word_small) #[n, mkNatLit most, mkNatLit (2 ^ shift), mkNatLit plus, less, enough]
    let small := saying (← ltOf (mkApp2 (mkConst ``InWord.of) i n) two64) below
    let fine := mkAppN (mkConst ``Fine.addNumber) #[m.way.layout, m.way.C, m.desk, rest, s.bytes, mkNatLit size, n, i, s.fine, is, small]
    let fine ← mkAppM ``Fine.sameWord #[fine, ← sameNumber i n w]
    return ← naming `w wordType w fun w => withFree s spot w fine k
  -- It needs a cell of its own.
  let f ← cellFor m.way none [.inside 8]
  s.spends (← m.way.room [.inside 8]) fun s => do
  withRoom s (← m.way.room [.inside 8]) fun s => do
    let .room a _ nz := s.has[0]! | throwError "there's no room"
    let l ← s.left
    let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[nz, mkApp2 (mkConst ``rfl [1]) natType l]]
    calling f #[m.desk, a, e, ghost natType l, ← s.rest 1, s.P] pre fun P _ h => withCell s spot a P h s.has.tail none k

/-- `w &&& mask = 0`: is this word an address? -/
def isRealWord (w : Expr) : MakeM Expr := do
  let m ← read
  let some mask ← number? (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp2 (mkConst ``Counts.mask) m.way.layout m.way.C)) | throwError "I can't work out what tells an address from a number."
  return eqOf wordType (← mkAppM ``HAnd.hAnd #[w, mask]) (wordIs 0)

/-- The question `p`, asked about the words of the numbers in it, with the proof that it's the same. There's nothing if all the numbers are in registers. -/
partial def onWords (s : Now) (p : Expr) : MakeM (Option (Expr × Expr)) := do
  let iff (p q : Expr) := mkApp2 (mkConst ``Iff) p q
  let two (f same : Name) (a b : Expr) : MakeM (Option (Expr × Expr)) := do
    let (a', b') := (← onWords s a, ← onWords s b)
    if a'.isNone && b'.isNone then return none
    let (a', ha) := a'.getD (a, mkApp (mkConst ``Iff.refl) a)
    let (b', hb) := b'.getD (b, mkApp (mkConst ``Iff.refl) b)
    let q := mkApp2 (mkConst f) a' b'
    return some (q, saying (iff p q) (← mkAppM same #[ha, hb]))
  let not_ (p a : Expr) (r : Option (Expr × Expr)) : MakeM (Option (Expr × Expr)) := do
    let some (a', h) := r | return none
    return some (mkNot a', saying (iff p (mkNot a')) (mkApp3 (mkConst ``not_congr) a a' h))
  match p.getAppFnArgs with
  | (``And, #[a, b]) => two ``And ``and_congr a b
  | (``Or, #[a, b]) => two ``Or ``or_congr a b
  | (``Not, #[a]) => not_ p a (← onWords s a)
  | (``LT.lt, #[.const ``Nat _, _, a, b]) => less a b
  | (``GT.gt, #[.const ``Nat _, _, a, b]) => less b a
  | (``LE.le, #[.const ``Nat _, _, a, b]) => atMost p a b
  | (``GE.ge, #[.const ``Nat _, _, a, b]) => atMost p b a
  | (``Eq, #[.const ``Nat _, a, b]) => same a b
  | (``Ne, #[.const ``Nat _, a, b]) => not_ p (eqOf natType a b) (← same a b)
  | _ => return none
where
  shifted (v : Expr) : MakeM Expr := do
    let some k := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    let (shift, _) ← inWord (mkApp (mkConst ``Layout.nat) (← read).way.layout)
    return mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (← mkAppM ``HShiftRight.hShiftRight #[k.word, mkNatLit shift])
  wordOf (v : Expr) : MakeM Expr := do
    let some k := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    return k.word
  /-- `m < limit` -/
  low (m : Expr) : MakeM Expr := do
    return saying (← ltOf m (mkApp (mkConst ``InWord.limit) (mkApp (mkConst ``Layout.nat) (← read).way.layout))) (← byNumbers (← goesInWord m))
  asks (thm : Name) (v m p q : Expr) : MakeM (Option (Expr × Expr)) := do
    return some (q, saying (mkApp2 (mkConst ``Iff) p q) (← mkAppM thm #[s.fine, ← s.holding v, ← low m]))
  less (a b : Expr) : MakeM (Option (Expr × Expr)) := do
    let p ← ltOf a b
    if (s.knownFor a).isSome then
      return ← asks ``Fine.ask_less a b p (mkAnd (mkNot (← isRealWord (← wordOf a))) (← ltOf (← shifted a) b))
    if (s.knownFor b).isSome then
      return ← asks ``Fine.ask_more b a p (mkOr (← isRealWord (← wordOf b)) (← ltOf a (← shifted b)))
    return none
  atMost (p a b : Expr) : MakeM (Option (Expr × Expr)) := do
    let some (q, h) ← less b a | return none
    let h' ← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[← mkAppOptM ``Nat.not_lt #[b, a]], ← mkAppM ``not_congr #[h]]
    return some (mkNot q, saying (mkApp2 (mkConst ``Iff) p (mkNot q)) h')
  same (a b : Expr) : MakeM (Option (Expr × Expr)) := do
    let p := eqOf natType a b
    let (v, m, turned) ← if (s.knownFor a).isSome then pure (a, b, false) else if (s.knownFor b).isSome then pure (b, a, true) else return none
    let p' := eqOf natType v m
    let some (q, h) ← (do
      if let some n := numeral? m then
        let (shift, plus) ← inWord (mkApp (mkConst ``Layout.nat) (← read).way.layout)
        asks ``Fine.ask_is v m p' (eqOf wordType (← wordOf v) (wordIs (n * 2 ^ shift + plus)))
      else asks ``Fine.ask_same v m p' (mkAnd (mkNot (← isRealWord (← wordOf v))) (eqOf natType (← shifted v) m))) | return none
    unless turned do return some (q, h)
    return some (q, saying (mkApp2 (mkConst ``Iff) p q) (← mkAppM ``Iff.trans #[← mkAppOptM ``eq_comm #[natType, a, b], h]))

/-- The call of a function that works out the number `byItself x`. It gets the numbers that `x` speaks of. -/
partial def asideOf (e : Expr) : MakeM Expr := do
  -- A part of it may get a function of its own too.
  let e ← Meta.transform e.appArg! (pre := fun x => do if x.isAppOfArity ``byItself 2 then return .done (← asideOf x) else return .continue) >>= fun x => return mkApp e.appFn! x
  -- They come in the order in which they're there. While we count how much room there has to be, the same numbers have other names, and it should be the same function then.
  let xs := (collectFVars {} e).fvarIds.map mkFVar
  -- The machine has a number in a register, and the function gets it as a number.
  let xs ← xs.mapM fun x => do
    let number := mkApp (mkConst ``UInt64.ofBitVec) x
    return if (← whnfR (← inferType x)).isAppOf ``BitVec && (e.replace fun y => if y == number then some (.sort .zero) else none).containsFVar x.fvarId! == false then number else x
  let nats ← xs.mapM fun x => return (← whnfR (← inferType x)).isConstOf ``Nat
  let types ← xs.zip nats |>.mapM fun (x, nat) => do
    let t ← inferType x
    let whole := (← whnf t).isConstOf ``UInt64
    return (`n, if nat then wordType else if whole then mkConst ``UInt64 else t)
  -- A `Nat` is in a register too by then.
  let toNat (n : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n
  let what ← withLocalDeclsDND types fun ns => do
    let e := e.replace fun y => (xs.idxOf? y).map fun i => if nats[i]! then toNat ns[i]! else ns[i]!
    -- A part of it that has a function of its own already gets the register, and nothing around it.
    mkLambdaFVars ns (e.replace fun y => match y.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => if n.isAppOfArity ``BitVec.toNat 2 && ns.contains n.appArg! then some n.appArg! else none
      | _ => none)
  if what.hasFVar then throwError "I didn't expect this in a number:{indentExpr e}"
  let args := xs.zip nats |>.map fun (x, nat) => if nat then mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) x else x
  return mkAppN (mkConst (← (← read).lowFor what args).name) args

/-- Is there something in here whose type says something about `x`, like a proof? The same piece can be in there many times, and one look at it is enough. -/
partial def hasProofAbout (x e : Expr) : MetaM Bool := (go e).run' {}
where
  go (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Bool := do
    if e == x || (← get).contains e then return false
    modify (·.insert e)
    unless mentions x e do return false
    match e with
    | .lam .. => lambdaTelescope e fun _ b => go b
    | .app .. =>
      let args := e.getAppArgs
      let mut type ← inferType e.getAppFn
      for a in args do
        unless type.isForall do type ← whnf type
        let .forallE _ d b _ := type | return true
        if mentions x d then return true
        type := b.instantiate1 a
      (#[e.getAppFn] ++ args).anyM go
    | .letE _ _ v b _ => if mentions x v then return true else go (b.instantiate1 v)
    | .mdata _ b | .proj _ _ b => go b
    | _ => return false

/-- Get a number out of its box. -/
def unboxing (s : Now) (spot : Spot) (v : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let s ← s.front i
  let type ← withoutId kn.type
  let w := kn.word
  let get (x is : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
    if type.isConstOf ``Bool then if ← hasProofAbout v s.cur then
      -- With a proof about it further on, like in `match h : b with`, it's clear right away which one it is.
      let on (b : Expr) (h : Expr) : MakeM Expr := do
        let yes := b.isConstOf ``true
        let h ← mkEqTrans is h
        let h' ← if yes then pure h else pure (saying (mkNot (eqOf type v (mkConst ``true))) (← mkAppM ``Bool.ne_true_of_eq_false #[h]))
        s.answered (eqOf type v (mkConst ``true)) yes h' fun s => do
          k { (← s.swap type (fun z => spot.fill (spot.e.replaceFVar v z)) v b (some h)) with said := s.said }
      return ← deciding (eqOf type x (mkConst ``true)) (mkApp2 (mkConst ``instDecidableEqBool) x (mkConst ``true))
        (fun h => on (mkConst ``true) h) (fun h => on (mkConst ``false) (mkApp2 (mkConst ``not_true) x h))
    -- A question about a letter is about the number in it, and by then that number is all that's left of the letter.
    let s ← match x.getAppFnArgs with
      | (``Char.mk, #[n, _]) => do
        let val := mkConst ``Char.val
        pure { s with said := (mkApp val v, n, saying (← mkEq (mkApp val v) n) (← mkCongrArg val is)) :: s.said }
      | _ => pure s
    naming `x type x fun x => do
      noting (← mkEq v x) is fun is => do k (← s.swap type (fun z => spot.fill (spot.e.replaceFVar v z)) v x (some is))
  if type.isConstOf ``Nat then
    let (shift, _) ← inWord (mkApp (mkConst ``Layout.nat) m.way.layout)
    let u ← mkAppM ``HShiftRight.hShiftRight #[w, mkNatLit shift]
    let fits ← goesInWord v
    let out (s : Now) : MakeM Expr := do
      naming `u wordType (mkApp (mkConst ``noted) u) fun u => do
        let n := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) u
        noting (← mkEq v n) (← mkAppM ``Fine.nat_is #[s.fine, ← wordFits m.way v]) fun is => do
          noting (← goesInWord n) (← byNumbers (← goesInWord n)) fun _ => do
            k (← s.swap type (fun z => spot.fill (spot.e.replaceFVar v z)) v n (some is))
    if let some h ← byNumbers? fits then return ← noting fits h fun h => s.fits fits true h out
    -- Something wants it in a register, and it may be too big for that.
    let q ← isRealWord w
    let iff := saying (mkApp2 (mkConst ``Iff) fits (mkNot q)) (← mkAppM ``Fine.ask_small #[s.fine, ← s.holding v])
    return ← decidingWord q
      (fun h => do s.fits fits false (← mkAppM ``mt #[mkApp3 (mkConst ``Iff.mp) fits (mkNot q) iff, mkApp2 (mkConst ``not_not_intro) q h]) fun s => do
        noting (← ltOf (← s.left) (mkNatLit tooMuch)) (← mkAppM ``Piece.left_lt #[s.bytes, m.desk]) fun _ => giveUp s)
      (fun h => do noting fits (mkApp4 (mkConst ``Iff.mpr) fits (mkNot q) iff h) fun h => s.fits fits true h out)
  if let some (_, kind) := alongTypes.find? (type.isConstOf ·.1) then
    -- It has a cell of its own, with only this in it.
    let part := specialPart kind (← numberIn type v)
    let ps := partOf madeType [part]
    let cell := cellOf 0 [part]
    let fine := saying (m.way.fine m.desk s.P (consHolder (valueHolder w cell) (← s.rest 1).appArg!)) s.fine
    let at_ ← alongAt ps 0 v
    let some off ← number? (mkApp3 (mkConst ``Layout.partAt) m.way.layout (listOf (mkConst ``LeanLean.Kind) [toExpr (LeanLean.Kind.special kind)]) (mkNatLit 0)) | throwError "I can't work out where the number is in its box."
    let can ← mkAppM ``Fine.along_can #[fine, at_]
    let is ← mkAppM ``Fine.along_is #[fine, at_, can]
    return ← fromBits kind (mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, off, can]) is fun x is => get x is k
  let name ← isNameType type
  let some (_, size) := if name then some (`_, 1) else sizeOfNumber.find? (type.isConstOf ·.1) | throwError "I can't get a number of this type out of a word yet:{indentExpr type}"
  let alone := mkApp2 (mkConst ``Layout.alone) m.way.layout (mkNatLit size)
  let out ← whnf alone
  let is ← mkExpectedTypeHint (← mkEqRefl alone) (← mkEq alone out)
  if out.isAppOfArity ``Option.some 2 then
    let shifted ← mkAppM ``UInt64.ofBitVec #[← mkAppM ``HShiftRight.hShiftRight #[w, mkNatLit (← inWord out.appArg!).1]]
    if spot.todo matches .bit _ then
      return ← naming `n (mkConst ``UInt64) shifted fun x => do
        noting (← mkEq spot.e x) (← mkAppM ``Fine.bit_in #[s.fine, is]) fun is => do k (← s.swap (mkConst ``UInt64) spot.fill spot.e x (some is))
    if name then
      let h ← mkAppM ``Fine.which_in #[s.fine, is]
      let is ← mkAppM ``Choice.named_is #[h]
      return ← get (← mkEqRhs is) is k
    match type.constName! with
    | ``UInt8 => get (← mkAppM ``UInt64.toUInt8 #[shifted]) (← mkAppM ``Fine.u8_in #[s.fine, is]) k
    | ``UInt16 => get (← mkAppM ``UInt64.toUInt16 #[shifted]) (← mkAppM ``Fine.u16_in #[s.fine, is]) k
    | ``UInt32 => get (← mkAppM ``UInt64.toUInt32 #[shifted]) (← mkAppM ``Fine.u32_in #[s.fine, is]) k
    | ``Char =>
      let is ← mkAppM ``letter_is #[← mkAppM ``Fine.char_in #[s.fine, is]]
      get (← mkEqRhs is) is k
    | _ =>
      let is ← mkAppM ``boolBy_is #[← mkAppM ``Fine.bool_in #[s.fine, is]]
      get (← mkEqRhs is) is k
  else
    let can ← mkAppM ``Fine.u64_can #[s.fine, is]
    let some off ← number? (mkApp3 (mkConst ``Layout.partAt) m.way.layout (listOf (mkConst ``LeanLean.Kind) [toExpr (LeanLean.Kind.inside 8)]) (mkNatLit 0)) | throwError "I can't work out where the number is in its box."
    let x ← mkAppM ``UInt64.ofBitVec #[mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, w, off, can]]
    get x (← mkAppM ``Fine.u64_is #[s.fine, is, can]) fun s => do
      -- Is the box any use, now that the number is out?
      let boxes ← m.way.room [.inside 8]
      if (← s.looks v s.cur) || !(← wantsRoom m.way s boxes) then return ← k s
      let real ← mkAppM ``Fine.u64_real #[s.fine, is]
      let can ← mkAppM ``Fine.can_head #[s.fine, real]
      let head ← looking.headOf s w can
      let p := eqOf wordType (mkApp2 (mkConst ``Bits.get) (mkApp2 (mkConst ``Counts.count) m.way.layout m.way.C) head) (wordIs 1)
      decidingWord p
        (fun one => do
          let none_ := mkApp (mkConst ``List.nil [0]) wordType
          let only ← mkAppM ``Fine.only #[s.fine, real, can, one, mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``List [0]) wordType) none_, noRow (← madeOfValue type v)]
          let nz ← mkAppM ``And.left #[only]
          let has := .room w boxes nz :: s.has.tail
          noting (← s.fineFor has) (← mkAppM ``And.right #[only]) fun fine => k { s with has, fine })
        (fun _ => k s)

/-! ### New cells, and other functions -/

/-- Everything that an argument or a field needs is in front, in this order. Whatever is needed later is still there too. -/
partial def gathering (s : Now) (vs : List Expr) (later : Expr → MetaM Bool) (k : Now → MakeM Expr) : MakeM Expr := do
  let rec copies (s : Now) (l : List Expr) : MakeM Expr := do
    match l with
    | [] =>
      let mut used : List Nat := []
      for v in vs do
        let some i := (List.range s.has.length).find? fun i => !used.contains i && s.has[i]!.isFor v | throwError "I lost this value:{indentExpr v}"
        used := used ++ [i]
      k (← s.fronts used)
    | v :: l => sharing s v (vs.countP (· == v) + if ← later v then 1 else 0) fun s => copies s l
  copies (← s.itself) vs.eraseDups

/-- The newest value is `e`, which has just been made. So everybody knows what's in it. -/
def Now.madeOf (s : Now) (e : Expr) (parts : Array Piece') : MetaM Now := do
  unless parts.all (fun p => p.v.isFVar && p.role == .linked) do return s
  let k :: known := s.known | return s
  return { s with known := { k with now? := some (e, saying (← mkEq k.v e) (← mkEqRefl e), parts) } :: known }

/-- `withKept (withKept x f a) g b` is `x`, with `f x` and `g x` in front of its fields. -/
partial def withoutKept (e : Expr) : Expr × Array Expr :=
  if e.isAppOfArity ``withKept 5 then let (x, l) := withoutKept (e.getArg! 2); (x, l.push e) else (e, #[])

/-- Make a cell for a constructor. -/
def making (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let (e, ks) := withoutKept spot.e
  let spot := { spot with e }
  let some (.ctorInfo c) := e.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
  if ← isChoice c.induct then return ← boxing s spot k
  let fields := e.getAppArgs[c.numParams:].toArray
  let (roles, only?) ← rolesHere c e.getAppArgs
  let first ← ks.mapM fun k => do return (← roleOf (k.getArg! 1), k.getArg! 4)
  let inside ← if only?.isSome then pure fields else (roles.zip fields).mapM fun (r, x) => do inCell r x
  let there := first ++ (roles.zip inside).filter (·.1 != .gone)
  -- For each computed field, what it is and the proof that this is the number.
  let isFirst ← ks.mapM fun k => do
    let some (_, h) := s.owed.find? (·.1 == k) | throwError "I lost what goes in this cell:{indentExpr k}"
    return (mkApp (k.getArg! 3) e, saying (← mkEq (mkApp (k.getArg! 3) e) (k.getArg! 4)) h)
  let type ← withoutId (← inferType e)
  if let some only := only? then
    let x := fields[only]!
    let some kx := s.knownFor x | throwError "I don't know what this is:{indentExpr x}"
    let later (v : Expr) : MetaM Bool := s.wants v (spot.fill (mkConst ``Nat.zero))
    return ← gathering s [x] later fun s => do
      withNew s e kx.word kx.free fun s v => do
        let has := .value v kx.word v kx.free :: s.has.tail
        -- Remember what's in it.
        let is := saying (← mkEq v e) (← mkEqRefl e)
        let s := { s with known := s.known.map fun (k : Known) => if k.v == v then { k with now? := some (e, is, #[{ v := x, role := roles[only]!, offset := 0, place := 0 }]) } else k }
        noting (← s.fineFor has) s.fine fun fine => do k (← { s with has, fine }.swap type spot.fill e v none)
  if there.isEmpty then
    let some w ← number? (mkApp2 (mkConst ``Layout.bare) m.way.layout (mkNatLit c.cidx)) | throwError "I can't work out the word for '{c.name}'."
    let rest ← sayAll s.has (m.tail)
    let small ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit c.cidx, mkNatLit 256])
    let fine := mkAppN (mkConst ``Fine.addBare) #[m.way.layout, m.way.C, m.desk, rest, s.bytes, s.fine, mkNatLit c.cidx, small]
    return ← withNew s e w true fun s v => do
      let is ← mkEqRefl e
      let is := saying (← mkEq v e) is
      let known := s.known.map fun k => if k.v == v then { k with now? := some (e, is, #[]) } else k
      let has := .value v w v true :: s.has
      let s := { s with known, has }
      noting (← s.fineFor has) fine fun fine => do k (← { s with fine }.swap type spot.fill e v none)
  let kinds := there.toList.map fun (r, _) => r.kind?.getD .linked
  let links := (there.filter (·.1 == .linked)).toList.map (·.2)
  let free := m.way.regs (← m.params.filterM fun x => do let t ← inferType x; return t.isConstOf ``LeanLean.Word || (← isNative t)).size
  let held := (← there.filterM fun (_, x) => fromCell s x).toList.map (·.2) |>.eraseDups.length
  if held ≥ free then throw (.internal needsStack)
  let f ← cellFor m.way (some c.cidx) kinds
  -- Something that's in this cell and nowhere else isn't needed later.
  -- What's in the cell of one of these can come out through the new cell too, if the names say so.
  let rest := spot.fill (mkConst ``Nat.zero)
  let later (v : Expr) : MetaM Bool := (if s.packs then pure (mentions v rest) else s.wants v rest) <||> pure (there.any fun (r, x) => r != .linked && mentions v x)
  let boxes ← m.way.room kinds
  (if s.ahead then fun k => k { s with ahead := false } else s.spends boxes) fun s => do
  withRoom s boxes fun s => do
    let some r := s.has.findIdx? (fun | .room .. => true | _ => false) | throwError "there's no room"
    let .room a n nz := s.has[r]! | throwError "there's no room"
    let _ := n
    gathering s links later fun s => do
      let some r := s.has.findIdx? (fun | .room a' .. => a' == a | _ => false) | throwError "there's no room"
      let s ← s.front r
      let mut args := #[m.desk, a]
      for (r, x) in there do
        match r with
        | .linked =>
          let some kx := s.knownFor x | throwError "I don't know what this is:{indentExpr x}"
          args := args ++ #[kx.word, ghost madeType (← madeOfValue (← inferType x) x)]
        | .inside 8 => args := args.push x
        | .special _ => args := args.push (← plainOf x)
        | .inside _ =>
          let t ← whnfR (← inferType x)
          if t.isConstOf ``UInt8 || t.isConstOf ``UInt16 || t.isConstOf ``UInt32 then args := args.push x
          else if t.isConstOf ``Char then args := args.push (mkApp (mkConst ``Char.val) x)
          else
            unless t.isConstOf ``Bool || (← isNameType t) do throwError "So far I can't make a cell with something of this type in it:{indentExpr t}"
            args := args.push (mkApp (mkConst ``UInt8.ofNat) (← numberIn t x))
        | .gone => pure ()
      let l ← s.left
      let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[nz, mkApp2 (mkConst ``rfl [1]) natType l]]
      calling f (args ++ #[ghost natType l, ← s.rest (links.length + 1), s.P]) pre fun P _ h => do
        let h ← match ← asBytes c.cidx there.toList isFirst with | some is => mkAppM ``took_as #[h, saying (← mkEq (← madeOfValue type e) (← mkEqRhs is)) is] | none => pure h
        withCell s spot a P h (s.has.drop (links.length + 1)) none fun s => do
          -- What's needed after a call comes back out of the cell under the names that it had before.
          if m.way.packs then
            let mut parts := #[]
            for ((r, x), j) in there.zipIdx do
              let some off ← number? (mkApp3 (mkConst ``Layout.partAt) m.way.layout (listOf (mkConst ``LeanLean.Kind) (kinds.map toExpr)) (mkNatLit j)) | throwError "I can't work out where the parts of this are:{indentExpr e}"
              parts := parts.push { v := x, role := r, offset := off.nat?.getD (off.rawNatLit?.getD 0), place := j, hidden? := isFirst[j]?.map (·.1) }
            k (← s.madeOf e parts)
          else k s
where
  /-- Does this sit in a register, because it came out of a cell or out of a call? -/
  fromCell (s : Now) (x : Expr) : MakeM Bool := do
    if let some k := s.knownFor x then return k.word.isFVar && !(← read).params.contains k.word
    let .fvar x := x | return false
    let some v := (← x.getDecl).value? | return false
    return (v.find? fun e => e.isAppOf ``Pool.get || e.isAppOf ``Pool.getByte).isSome
  partOf (r : Role) (type x : Expr) : MetaM Expr := do
    match r with
    | .inside n => return insidePart n (← numberIn (← whnfR type) x)
    | .special kind => return specialPart kind (← numberIn (← whnfR type) x)
    | _ => return linkedPart (← madeOfValue type x)
  /-- A `Bool` or a name goes into its box as a byte. The cell with those bytes is the same one. It's also the same one if somebody gets the bits of a `Float` out of it again. And so is the one with the numbers that Lean keeps in there too. -/
  asBytes (tag : Nat) (there : List (Role × Expr)) (first : Array (Expr × Expr)) : MetaM (Option Expr) := do
    let mut parts := #[]
    let mut odd := #[]
    let mut out := none
    for ((r, x), j) in there.toArray.zipIdx do
      match r with
      | .inside n =>
        let t ← whnfR (← inferType x)
        let i ← numberIn t x
        parts := parts.push (insidePart n i)
        if n == 1 && !t.isConstOf ``UInt8 then odd := odd.push (j, i, insidePart 1, mkApp (mkConst ``UInt8.toNat) (mkApp (mkConst ``UInt8.ofNat) i), ← if t.isConstOf ``Bool then pure (mkApp (mkConst ``bool_byte) x) else mkAppM ``Choice.in_byte #[x])
      | .special kind =>
        let n ← plainOf x
        let i := mkApp (mkConst ``UInt64.toNat) n
        parts := parts.push (specialPart kind i)
        odd := odd.push (j, i, specialPart kind, mkApp (mkConst ``UInt64.toNat) (mkApp2 (mkConst ``Special.reads) (toExpr kind) n), ← mkCongrArg (mkConst ``UInt64.toNat) (← steadyOf x))
      | _ => parts := parts.push (linkedPart (← madeOfValue (← inferType x) x))
    -- First they're what Lean says they are, and then one after the other gets its number.
    let mut before := parts
    for ((x, _), j) in first.zipIdx do
      before := before.set! j (← partOf there[j]!.1 (← inferType there[j]!.2) x)
    for ((x, is), j) in first.zipIdx do
      let (r, z') := there[j]!
      let type ← inferType z'
      let f ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (cellOf tag (before.set! j (← partOf r type z)).toList)
      before := before.set! j (← partOf r type z')
      let h := saying (eqOf madeType (f.beta #[x]) (f.beta #[z'])) (← mkCongrArg f is)
      out := some (← match out with | none => pure h | some o => mkEqTrans o h)
    for (j, i, part, byte, h) in odd do
      let f ← withLocalDeclD `z natType fun z => do mkLambdaFVars #[z] (cellOf tag (parts.set! j (part z)).toList)
      let h ← mkCongrArg f (← mkExpectedTypeHint h (← mkEq i byte))
      parts := parts.set! j (part byte)
      let h := saying (eqOf madeType (f.beta #[i]) (f.beta #[byte])) h
      out := some (← match out with | none => pure h | some o => mkEqTrans o h)
    return out

/-- How many boxes does the new cell of `spot` need, if it's one with many numbers in it that are still in another cell? Asking for a cell is a call, and with all those numbers out already, each of them would have to go on the stack
for that. So then the cell comes first, and after that one number after the other goes straight from the old cell to the new one. -/
def roomAhead? (s : Now) (spot : Spot) (free : Nat) : MakeM (Option Nat) := do
  unless spot.todo matches .alloc do return none
  let m ← read
  let (e, ks) := withoutKept spot.e
  let some (.ctorInfo c) := e.getAppFn.constName?.bind (← getEnv).find? | return none
  let fields := e.getAppArgs[c.numParams:].toArray
  let waiting := fields.filter fun x => s.closed.any fun (_, p) => p.role.isInside && mentions p.v x
  -- Without a part of the stack, they have to be in registers all at once.
  if !m.way.framed && waiting.toList.eraseDups.length ≥ free then throw (.internal needsStack)
  if !m.way.framed || waiting.size < 8 then return none
  let (roles, only?) ← rolesHere c e.getAppArgs
  if only?.isSome then return none
  let first ← ks.mapM fun k => do roleOf (k.getArg! 1)
  let n ← m.way.room ((first ++ roles).toList.filterMap Role.kind?)
  return if s.ahead || s.has.any (fun | .room _ n' _ => n' == n | _ => false) then none else some n

/-- The arguments of a call that are there when the program runs, and the function of just those. -/
def splitCall (s : Now) (e : Expr) : MetaM (Expr × Array Expr) := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let here (x : Expr) : MetaM Bool := do return (s.knownFor x).isSome || s.isIn x || s.closed.any (·.2.v == x) || (← isNative (← inferType x))
  -- A function that this one got itself is an argument like any other, and stays in its place.
  let ms ← (args.zip (← find.fnArgs f args)).mapM fun (a, m) => do
    -- The world is an argument for the proofs.
    if ← isWorld (← inferType a) then return .linked
    if m == .gone && a.isFVar then return if ← here a then .linked else m else return m
  -- A proof that the function gets too keeps its name, and then it's the loop's own.
  let args ← (args.zip ms).mapM fun (a, m) => do if m == .gone && !(← isProof a) then written a args else return a
  -- What a function that goes in as an argument uses from outside is an argument too.
  let mut outside := #[]
  for (a, m) in args.zip ms do
    if ← pure (m == .gone) <&&> notM (isProof a) then
      for x in (collectFVars {} a).fvarIds do
        let x := mkFVar x
        if ← here x then unless outside.contains x do outside := outside.push x
  -- A place in a string has a type that speaks of the string, so then the string has to come first.
  let types ← outside.mapM fun x => do instantiateMVars (← inferType x)
  if types.any fun t => outside.any fun x => mentions x t then outside := (← outside.mapM fun x => return ((← x.fvarId!.getDecl).index, x)).qsort (·.1 < ·.1) |>.map (·.2)
  withLocalDeclsD (← outside.mapIdxM fun i x => return (← freshName, fun out => do return (← instantiateMVars (← inferType x)).replaceFVars (outside.extract 0 i) out)) fun out => do
    let rec go' (l : List (Expr × Matters)) (xs dyn args' : Array Expr) : MetaM (Expr × Array Expr) := do
      match l with
      | [] =>
        let what ← mkLambdaFVars (out ++ xs) (mkAppN f args')
        if what.hasFVar then throwError "So far I can't call a function when the type of what it gets depends on another value:{indentExpr e}"
        let cs ← marksOf what
        return (← withMarks (named what) cs, (← cs.mapM sameProof) ++ outside ++ dyn)
      | (a, m) :: l =>
        if m == .gone && !(← isProof a) then
          -- What a loop does in one turn can speak of a proof that the loop gets too, like the one that its step isn't 0. Then it speaks of the loop's own.
          let proofs ← (dyn.zip xs).filterM fun (p, _) => pure p.isFVar <&&> isProof p
          return ← go' l xs dyn (args'.push (a.replaceFVars (outside ++ proofs.map (·.1)) (out ++ proofs.map (·.2))))
        -- What it's a proof of, or how long an array is, can speak of the other arguments. The function itself says how.
        let mut type ← inferType a
        if m == .gone || type.hasFVar then
          let .forallE _ t _ _ ← whnfCore (← inferType (mkAppN f args')) | throwError "I didn't expect this type:{indentExpr (← inferType (mkAppN f args'))}"
          type := t
        withLocalDeclD (← freshName) type fun x => go' l (xs.push x) (dyn.push a) (args'.push x)
    go' (args.zip ms).toList #[] #[] #[]
where
  freshName : MetaM Name := return `x
  named (e : Expr) : Expr := go e 1
  go (e : Expr) (i : Nat) : Expr := match e with
    | .lam _ t b _ => .lam ((`x).appendIndexAfter i) t (go b (i + 1)) .default
    | e => e

/-- `x`, only for the proofs, as the next argument of `f`. -/
def ghostFor (type x : Expr) (f : Expr) (args : Array Expr) : MetaM Expr := do
  -- Its type can speak of another argument, and there that's only there for the proofs.
  unless type.hasFVar do return ghost type x
  let .forallE _ t _ _ ← whnfCore (← inferType (mkAppN f args)) | throwError "I didn't expect this type."
  return ghost t.appArg! (← alongTo t.appArg! x)

/-- The function's own arguments, and the ones for the pool: what a call of the second function looks like. -/
def lowArgs (s : Now) (f : Expr) (first args : Array Expr) : MetaM (Array Expr × List Expr) := do
  let mut out := #[]
  let mut vs := []
  for x in args do
    let type ← inferType x
    match s.knownFor x with
    | some k => out := out ++ #[← ghostFor type x f (first ++ out), k.word]; vs := vs ++ [x]
    | none =>
      -- For the other function, a proof is about what's only there for the proofs.
      let x ← if ← isProof x then do
          let .forallE _ p _ _ ← whnfCore (← inferType (mkAppN f (first ++ out))) | throwError "I didn't expect this type."
          pure (saying p (← intoGhosts p x))
        else if ← isWorld type then pure (ghost type x)
        else pure x
      out := out.push x
  return (out, vs)

/-- What's next needs `need` boxes at most, and `is` says that it's what the count has here. -/
def Now.spending (s : Now) (need before is : Expr) (k : Now → Expr → MakeM Expr) : MakeM Expr := do
  s.enough do
  unseen need (fun x => return (eqOf natType x x, mkApp2 (mkConst ``rfl [1]) natType need)) fun n => do
    if s.short then return ← k s n
    let both? := Now.spends.plus? s.needs
    let (first, others) := both?.getD (s.needs, mkNatLit 0)
    unless ← isDefEq before first do throwError "I counted this another way before:{indentExpr before}\nand{indentExpr first}"
    -- If nothing comes after it, the count doesn't say `+ 0`, and Lean shouldn't have to find out how much this is to see that it's the same.
    let isSum ← if both?.isNone then mkEqTrans is (← mkEqSymm (mkApp (mkConst ``Nat.add_zero) need)) else mkCongrArg (← withLocalDeclD `z natType fun z => do mkLambdaFVars #[z] (← addOf z others)) is
    unseen others (fun x => return (eqOf natType s.atom (← addOf n x), isSum)) fun atom => k { s with needs := others, atom } n

/-- A function gave back `r`, a new value and a pool, or 0 if there was no room. -/
def Now.receives (s : Now) (spot : Spot) (l n : Expr) (after : List Has) (r h : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let type ← withoutId (← inferType e)
  let (w, P) := if r.isAppOfArity ``Prod.mk 4 then (r.getArg! 2, r.getArg! 3) else (Expr.proj ``Prod 0 r, Expr.proj ``Prod 1 r)
  naming `w wordType w fun w => naming `P poolType P fun P => do
    decidingZero w
      (fun z => do
        let h := mkApp (← mkAppM ``Gives.none #[h]) z
        noting (← { s with P }.fineFor after) (← mkAppM ``And.left #[h]) fun fine => do
          knowing (← ltOf l n) (← mkAppM ``And.right #[h]) do giveUp { s with P, fine, has := after })
      (fun nz => do
        let h := mkApp (← mkAppM ``Gives.found #[h]) nz
        knowing (← leOf l (← addOf (leftOf m.desk P) n)) (← mkAppM ``And.right #[h]) do
          withNew { s with P } e w (← neverAddress type) fun s v => do
            let has := .value v w v (← neverAddress type) :: after
            noting (← s.fineFor has) (← mkAppM ``And.left #[h]) fun fine => do
              k (← { s with has, fine }.swap type spot.fill e v none))

/-- Is there enough of the stack left for a function that somebody handed over? If that isn't clear, ask, and if there isn't, that's like no memory. -/
def affording (s : Now) (spare : Expr) (k : Now → Expr → MakeM Expr) : MakeM Expr := do
  if let some h := s.paid? then return ← k s h
  let m ← read
  let can ← mkAppOptM ``Fine.can_desk #[none, none, none, none, none, none, some s.fine, some (mkConst ``noteAt), some (← mkDecideProof (← leOf (← addOf (mkConst ``noteAt) (mkNatLit 8)) (mkConst ``deskSize)))]
  let read_ := mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, m.desk, mkConst ``noteAt, can]
  naming `s wordType read_ fun w => do
    let same := eqOf wordType w spare
    let noted ← mkAppOptM ``Fine.noted #[none, none, none, none, none, some spare, some (← listOfHolders s.has), some (ghostOut holdersType m.R), some s.fine]
    let same_ := saying same (← mkEqTrans (← mkAppM ``Pool.get_eq #[s.P, m.desk, mkConst ``noteAt, can]) noted)
    noting same same_ fun same => do
    let (p, q) := (← affordable w, ← affordable spare)
    let along (h : Expr) (f : Expr → Expr) : MetaM Expr := do
      let motive ← withLocalDeclD `z wordType fun z => do mkLambdaFVars #[z] (f (← affordable z))
      return saying (f q) (← mkAppOptM ``Eq.mp #[none, none, some (← mkCongrArg motive same), some h])
    decidingWord p
      (fun h => do noting q (← along h id) fun h => s.fits q true h fun s => k { s with paid? := some h } h)
      (fun h => do noting (mkNot q) (← along h mkNot) fun h => s.fits q false h fun s => do
        noting (← ltOf (← s.left) (mkNatLit tooMuch)) (← mkAppM ``Piece.left_lt #[s.bytes, m.desk]) fun _ => giveUp s)
where listOfHolders (has : List Has) : MetaM Expr := sayAll has (mkApp (mkConst ``List.nil [0]) holderType)

/-- How much of the stack a function may use that we call, and what it wants to know about that. `mine` says that it's this one or one that calls it back, and `last` that nothing comes after it. -/
def withSpareFor (s : Now) (low : Low) (mine last : Bool) (k : Now → Array Expr → (Expr → MakeM Expr) → Option Expr → MakeM Expr) : MakeM Expr := do
  unless low.spare do return ← k s #[] pure none
  let m ← read
  let (some spare, some small) := (m.spare?, m.small?) | throw (.internal needsSpare)
  if mine && last then return ← k s #[spare] (fun h => mkAppM ``And.intro #[h, small]) none
  affording s spare fun s h => do
    let enough ← mkAppM ``spend_enough #[h, small]
    k s #[mkApp2 (mkConst ``spend) spare h] (fun h' => do mkAppM ``And.intro #[h', ← if low.handed then pure enough else mkAppM ``Enough.small #[enough]]) (some h)

/-- Where the code is of the functions that it makes, and the proof that it's there. -/
def homeFor (low : Low) (mine : Bool) : MakeM (Option (Expr × Expr)) := do
  let m ← read
  if !low.home then return none else if mine then return some (m.home?.get!, m.kept?.get!) else some <$> placedAt low.name

/-- The function's own part of the stack goes off the note, before it calls one with what's left. The first `count` holders go into the call. `k` gets the pool, the proof that it's fine, everybody else, and the way back: that puts the note
back as it was. -/
def takingOff (s : Now) (count : Nat) (left' paid : Expr) (k : Expr → Expr → Expr → (Expr → Expr → (Expr → (Name → Expr → MakeM Expr) → MakeM Expr) → MakeM Expr) → MakeM Expr) : MakeM Expr := do
  let m ← read
  let some was := m.spare? | throwError "there's no note"
  let nil := mkApp (mkConst ``List.nil [0]) holderType
  let R := ghostOut holdersType m.R
  let after := s.has.drop count
  let (A, B) := (← sayAll (s.has.take count) nil, ← sayAll after nil)
  let isThere (P A s B fine : Expr) : MetaM Expr := do
    let some_ (type : Expr) (f : Expr → MetaM Expr) : MetaM Expr := do withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← f z)
    let says (A s B : Expr) := do return m.way.fine m.desk P (← mkAppM ``HAppend.hAppend #[A, consHolder (noteHolder s) B])
    let pC ← some_ holdersType fun B => says A s B
    let pB ← some_ wordType fun s => do mkAppM ``Exists #[← some_ holdersType fun B => says A s B]
    let pA ← some_ holdersType fun A => do mkAppM ``Exists #[← some_ wordType fun s => do mkAppM ``Exists #[← some_ holdersType fun B => says A s B]]
    return mkApp4 (mkConst ``Exists.intro [1]) holdersType pA A (mkApp4 (mkConst ``Exists.intro [1]) wordType pB s (mkApp4 (mkConst ``Exists.intro [1]) holdersType pC B fine))
  calling (← poolFn ``spendNote) #[m.desk, s.P] (← isThere s.P (← sayAll s.has nil) was R s.fine) fun P₁ _ h₁ => do
    naming `P poolType P₁ fun P₁ => do
    let h₁ := saying (← renoted ``HSub.hSub s.P P₁) h₁
    let restE ← sayAll after R
    let nowE ← sayAll (s.has.take count) (consHolder (noteHolder left') restE)
    noting (m.way.fine m.desk P₁ nowE) (← mkAppOptM ``Renoted.takes #[none, some m.way.C, some m.desk, some was, some s.P, some P₁, some h₁, some paid, some A, some B, some R, some s.fine]) fun fine => do
      -- `there` says that the note is still somewhere, and `k` gets the new pool, and what turns a proof about the answer into one with the note as it was.
      k P₁ fine restE fun P₂ there k => do
        calling (← poolFn ``restoreNote) #[m.desk, P₂] there fun P₃ _ h₃ => do
          naming `P poolType P₃ fun P₃ => do
          let h₃ := saying (← renoted ``HAdd.hAdd P₂ P₃) h₃
          k P₃ fun restored h => do
            let restored ← mkConstWithFreshMVarLevels restored
            let (xs, _, _) ← forallMetaTelescope (← inferType restored)
            -- The last five are what the caller held, everybody else, the answer, and the two notes.
            let given := #[B, R, h, h₁, h₃]
            for (x, v) in xs[xs.size - 5:].toArray.zip given do unless ← isDefEq x v do throwError "I can't put the note back:{indentExpr (← inferType v)}"
            instantiateMVars (mkAppN restored xs)
where
  /-- `Renoted C desk (· - 256) P P'`, or with `+`. -/
  renoted (op : Name) (P P' : Expr) : MakeM Expr := do
    let m ← read
    let f ← withLocalDeclD `x wordType fun x => do mkLambdaFVars #[x] (← mkAppM op #[x, wordIs 256])
    mkAppOptM ``Renoted #[none, none, some m.way.C, some m.desk, some f, some P, some P']

/-- Call another function that makes values, or this one again. -/
def callingOther (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let (what, args) ← splitCall s e
  let mate? := m.mate? what
  let mine := mate?.isSome
  let low ← if let some t := mate? then pure { name := .anonymous, chip := .anonymous, what, need? := t.need?, most := t.most, spare := m.spare?.isSome, home := m.home?.isSome && !m.lifted } else m.lowFor what args
  withSpareFor s low mine spot.whole fun s spare alsoSpare paid? => do
  let some need := low.need?.map (·.beta (args ++ spare)) | throwError "I don't know how much room '{low.name}' needs."
  let most := low.most.beta (args ++ spare)
  let (before, is) ← s.before need
  let f := (mate?.map (·.self)).getD low.fn
  let (args', vs) ← lowArgs s f #[m.desk] args
  let home? ← homeFor low mine
  let args' := args' ++ (home?.map (·.1)).toArray ++ spare.map fun s => if s.isAppOfArity ``Erased.out 2 then s.appArg! else ghost wordType s
  let alsoSpare (h : Expr) : MakeM Expr := do
    let h ← alsoSpare h
    let some (_, kept) := home? | return h
    mkAppM ``And.intro #[h, kept]
  let type ← withoutId (← inferType e)
  let count := vs.length
  let later (v : Expr) : MetaM Bool := pure !spot.whole <&&> s.wants v (spot.fill (mkConst ``Nat.zero))
  smaller s args mate? fun smaller => do
  gathering s vs later fun s => do
    if spot.whole && (mine || m.spare?.isNone) then
      unless ← isDefEq before s.needs do throwError "I counted this another way before:{indentExpr before}\nand{indentExpr s.needs}"
      s.goesOn need is fun s => do
      dropRest s count fun s => do
        let args'' := #[m.desk] ++ args' ++ #[m.y, m.R, m.b, m.n, s.P]
        let room := saying (← leOf (← addOf (ghostOut natType m.b) need) (← addOf (← s.left) (ghostOut natType m.n)))
          (← byNumbers (← leOf (← addOf (ghostOut natType m.b) s.atom) (← addOf (← s.left) (ghostOut natType m.n))))
        let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[s.same, ← alsoSpare room]]
        let g := mkAppN f args''
        let .forallE _ preT _ _ ← whnfR (← inferType g) | throwError "'{low.name}' wants something else."
        smaller args'' fun less why => do
          let call := mkApp g (← intoGhosts preT (← mkAppM ``And.intro #[pre, ← fewWith [] (ghostOut holdersType m.R) most why]))
          return match less with | some h => mkApp call h | none => call
    else
      let made ← madeOfValue type e
      let l ← s.left
      s.spending need before is fun s n => do
      let after := s.has.drop count
      let some paid := paid? |
        let args'' := #[m.desk] ++ args' ++ #[ghost madeType made, ← s.rest count, ghost natType l, ghost natType need, s.P]
        let room := Now.le_refl (← addOf l need)
        let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[mkApp2 (mkConst ``rfl [1]) madeType made, ← alsoSpare room]]
        return ← smaller args'' fun less why => do
          let pre ← mkAppM ``And.intro #[pre, ← fewWith after m.tail most why]
          callingWith f args'' pre less fun r _ h => do
            s.receives spot l n after r h k
      -- The function's own part of the stack goes off the note first.
      takingOff s count spare[0]! paid fun P₁ fine restE puttingBack => do
        let left := leftOf m.desk P₁
        let args'' := #[m.desk] ++ args' ++ #[ghost madeType made, ghost holdersType restE, ghost natType left, ghost natType need, P₁]
        let room := Now.le_refl (← addOf left need)
        let pre ← mkAppM ``And.intro #[fine, ← mkAppM ``And.intro #[mkApp2 (mkConst ``rfl [1]) madeType made, ← alsoSpare room]]
        smaller args'' fun less why => do
          let pre ← mkAppM ``And.intro #[pre, ← fewWith after (ghostOut holdersType m.R) most why]
          callingWith f args'' pre less fun r _ h => do
            let (w, P₂) := (Expr.proj ``Prod 0 r, Expr.proj ``Prod 1 r)
            naming `w wordType w fun w => naming `P poolType P₂ fun P₂ => do
            let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) wordType poolType
            let gives (R left r : Expr) := mkAppN (mkConst ``Gives) #[m.way.layout, m.way.C, m.desk, made, R, left, need, r]
            noting (gives (consHolder (noteHolder spare[0]!) restE) left (pair w P₂)) h fun h => do
            puttingBack P₂ (← mkAppM ``Gives.note_there #[h]) fun P₃ restored => do
              let h := saying (gives (← sayAll after m.tail) l (pair w P₃)) (← restored ``Gives.restored h)
              s.receives spot l n after (pair w P₃) h k
where
  /-- The proof that it gets smaller, the way that Lean and the reader ask for it. `k` gets a function for that, for later. -/
  smaller (s : Now) (args : Array Expr) (mate? : Option Mate) (k : (Array Expr → (Option Expr → Option (Expr × Expr) → MakeM Expr) → MakeM Expr) → MakeM Expr) : MakeM Expr := do
    let m ← read
    k fun args'' k => do
    let some mate := mate? | return ← k none none
    let (some measure, some own) := (mate.measure?, m.measure?) | return ← k none none
    let p ← ltOf (measure.beta args) (own.beta m.args)
    let found ← match ← byNumbers? p with
      | some h => pure (some h)
      | none => do
        let (now, is) ← s.inNumbers p
        match ← byNumbers? now with
        | some h => pure (some (mkApp4 (mkConst ``Eq.mpr [0]) p now is h))
        | none =>
          -- A number in a register has a new name by now, and what's known is about the old one.
          let (p', is) ← s.before p
          pure ((← s.smaller? p').map fun h => mkApp4 (mkConst ``Eq.mp [0]) p' p is h)
    let some h := found | throwError "I can't see that this gets smaller:{indentExpr (measure.beta args)}\n{(← mkFreshExprMVar p).mvarId!}"
    noting p h fun h => do
      let (some size, some ownSize) := (mate.size?, m.size?) | return ← k none (p, h)
      let q ← ltOf (mkAppN size args'') (mkAppN ownSize m.params)
      noting q (saying q (← intoGhosts (← ltOf (measure.beta (← outs mate args'')) (own.beta m.args)) h)) fun less => k (some less) (p, h)
  outs (m : Mate) (args : Array Expr) : MakeM (Array Expr) := do
    let mut out := #[]
    let mut i := 1
    for t in m.takes do
      match t with
      | .value => out := out.push (ghostOut (args[i]!.getArg! 0) args[i]!); i := i + 2
      | .world => out := out.push (ghostOut (args[i]!.getArg! 0) args[i]!); i := i + 1
      | .plain => out := out.push args[i]!; i := i + 1
    return out
  dropRest (s : Now) (count : Nat) (k : Now → MakeM Expr) : MakeM Expr := do
    let extra := s.has.length - count
    let rec go (s : Now) : Nat → MakeM Expr
      | 0 => k s
      | n + 1 => do dropFirst (← s.front count) fun s => go s n
    go s extra
  callingWith (g : Expr) (args : Array Expr) (h : Expr) (less : Option Expr) (k : Expr → Expr → Expr → MakeM Expr) : MakeM Expr := do
    let g := mkAppN g args
    let .forallE _ pre _ _ ← whnfR (← inferType g) | throwError "I can't call this:{indentExpr g}"
    let call := mkApp g (← intoGhosts pre h)
    let call := match less with | some h => mkApp call h | none => call
    let type ← withoutId (← inferType call)
    let .app (.app (.const ``Subtype us) α) p := type | throwError "I can't call this:{indentExpr g}"
    naming `r type call fun r => do
      let v := mkApp3 (mkConst ``Subtype.val us) α p r
      let h := mkApp3 (mkConst ``Subtype.property us) α p r
      let (q, h) ← outOfGhosts (p.beta #[v]) h
      k v q h

/-! ### New functions -/

/-- `f (g x)`, for `(f ∘ g) x`, and the same for a few more that only put functions together. -/
def spelledOut (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let some n := e.getAppFn.constName? | return .continue
    unless [``id, ``Function.comp, ``Function.const, ``flip].contains n do return .continue
    let some e ← unfoldDefinition? e | return .continue
    return .visit e.headBeta)

/-- `x`, for `(x, y).1`. -/
def fieldsOut (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let field (i : Nat) (b : Expr) (l : Array Expr) : TransformStep := match b.getAppFn.constName?.bind env.find? with
    | some (.ctorInfo c) => match b.getAppArgs[c.numParams + i]? with | some x => .visit (mkAppN x l).headBeta | none => .continue
    | _ => .continue
  Core.transform e (pre := fun e => do
    match e.getAppFn with
    | .proj _ i b => return field i b e.getAppArgs
    | .const c _ => match env.getProjectionFnInfo? c with
      | some info => match e.getAppArgs[info.numParams]? with
        | some b => if info.fromClass then return .continue else return field info.i b e.getAppArgs[info.numParams + 1:]
        | none => return .continue
      | none => return .continue
    | _ => return .continue)

/-- `fun x => …` as code of its own: a function of what's in the cell, and `x`. This gives back its name, and what it remembers. -/
def liftOf (root : Name) (s : Now) (e : Expr) : MetaM (Name × Expr) := do
  let e ← instantiateMVars e
  let type ← whnf (← inferType e)
  let some (α, _) := type.arrow? | throwError "So far I can't make a function when the type of what it answers depends on what it gets:{indentExpr e}"
  let e ← fieldsOut e
  -- Names for something that's only there for the proofs, like a `let`, go away first.
  let rec there (e : Expr) : Nat → MetaM (Expr × Array Expr)
    | 0 => throwError "I can't find out what this function remembers:{indentExpr e}"
    | n + 1 => do
      let mut out := #[]
      for x in (collectFVars {} e).fvarIds do
        let x := mkFVar x
        if x == libVar then continue
        if (s.knownFor x).isSome || s.isIn x || s.closed.any (·.2.v == x) || (← isNative (← inferType x)) then out := out.push x else
          let some v ← x.fvarId!.getValue? | throwError "So far a new function can only remember values, and this one needs more than that, '{x}':{indentExpr e}"
          return ← there (← fieldsOut (e.replaceFVar x v)) n
      return (e, out)
  let (e, outside) ← there e 1000
  -- What it remembers, as one pair in the other.
  let unit := (mkConst ``Unit, mkConst ``Unit.unit)
  let pairs (l : List Expr) : MetaM (Expr × Expr) := do
    let rec go : List Expr → MetaM (Expr × Expr)
      | [] => pure unit
      | [x] => do pure (← inferType x, x)
      | x :: l => do
        let (β, v) ← go l
        let α ← inferType x
        let us := madeLevel α ++ madeLevel β
        pure (mkApp2 (mkConst ``Prod us) α β, mkApp4 (mkConst ``Prod.mk us) α β x v)
    go l
  let (E, env) ← pairs outside.toList
  let cell := mkApp2 (mkConst ``Prod (0 :: madeLevel E)) natType E
  let value ← withLocalDeclD `c cell fun c => withLocalDeclD `x (mkApp (mkConst ``Held (madeLevel α)) α) fun x => do
    let mut rest ← mkAppM ``Prod.snd #[c]
    let mut parts := #[]
    for i in [0:outside.size] do
      if i + 1 == outside.size then parts := parts.push rest else
        parts := parts.push (← mkAppM ``Prod.fst #[rest]); rest ← mkAppM ``Prod.snd #[rest]
    let body ← spelledOut (mkApp e (← mkAppM ``Held.get #[x])).headBeta
    mkLambdaFVars #[c, x] (body.replaceFVars outside parts)
  if let some (_, name) := (lifts.getState (← getEnv)).find? (·.1 == value) then return (name, env)
  let mut i := 1
  while (← getEnv).contains (root ++ (`new).appendIndexAfter i) do i := i + 1
  let name := root ++ (`new).appendIndexAfter i
  addDecl <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .regular 0, safety := .safe }
  enableRealizationsForConst name
  modifyEnv (lifts.addEntry · (value, name))
  if isOnRefsType type then
    let ran ← ranOfNew name
    modifyEnv (lifts.addEntry · (mkConst ran, ran))
  return (name, env)

/-- The function as the maker sees it: `fun c x => f c x`. For one that works with references that's what comes of it, so what's in those and the world go in too. -/
def liftWhat (f : Name) : MetaM Expr := do
  let ran? := ((ranFor.getState (← getEnv)).find? f).map (·.1)
  let f := ran?.getD f
  forallBoundedTelescope (← getConstInfo f).type (some (if ran?.isSome then 4 else 2)) fun xs _ => do
    let e ← mkLambdaFVars xs (mkAppN (mkConst f) xs)
    let rec go (e : Expr) (i : Nat) : Expr := match e with
      | .lam _ t b _ => .lam ((`x).appendIndexAfter i) t (go b (i + 1)) .default
      | e => e
    return go e 1

/-- `closure f (a, env)`, and for a function that works with references it's `closureOn f (a, env)`. -/
def closureOf (f : Name) (a env : Expr) : MetaM Expr := do
  let c ← mkAppM ``Prod.mk #[a, env]
  mkAppM (if (ranFor.getState (← getEnv)).contains f then ``closureOn else ``closure) #[mkConst f, c]

/-- `closure f (a, env)` for a new function: the address comes first, as a number, and the rest is the same as for any other pair. -/
def closing (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let (f, env) ← liftOf m.root s spot.e
  let low ← m.lowFor (← liftWhat f) #[]
  let (at_, kept) ← placedAt low.name
  let i := mkApp (mkConst ``Layout.nat) m.way.layout
  let (shift, plus) ← inWord i
  let address ← mkAppM ``BitVec.toNat #[at_]
  let word ← mkAppM ``HAdd.hAdd #[← mkAppM ``HShiftLeft.hShiftLeft #[at_, mkNatLit shift], wordIs plus]
  let kept ← mkAppOptM ``id #[some (← keptBy m.way low at_), some kept]
  let small ← mkAppM (if (← inferType kept).isAppOf ``Lib.KeptOn then ``Lib.KeptOn.small else ``Lib.Kept.small) #[kept]
  let fine := mkAppN (mkConst ``Fine.addNat) #[m.way.layout, m.way.C, m.desk, ← sayAll s.has m.tail, s.bytes, address, s.fine, small]
  let is := saying (eqOf wordType word (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp2 (mkConst ``InWord.of) i address))) (mkApp2 (mkConst ``address_word) i at_)
  let fine ← mkAppM ``Fine.sameWord #[fine, is]
  naming `w wordType word fun w => do
    withNew s address w true fun s a => do
    let two64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    noting (← ltOf (← addOf (← mkAppM ``HMul.hMul #[mkNatLit (2 ^ shift), a]) (mkNatLit plus)) two64) small fun _ => do
      let has := .value a w a true :: s.has
      noting (← s.fineFor has) fine fun fine => do
        let e ← closureOf f a env
        let s := { s with has, fine, lifted := (a, spot.e, low.name, kept) :: s.lifted }
        k (← s.swap (← inferType spot.e) spot.fill spot.e e none)
where
  /-- `lib.Kept code f a`, or `lib.KeptOn code f a` -/
  keptBy (way : Way) (low : Low) (at_ : Expr) : MetaM Expr := do
    let f ← low.new
    let .forallE _ c (.forallE _ x β _) _ ← inferType f | throwError "That's no new function."
    let (E, α) := (c.appArg!, x.appArg!)
    let inst (t : Expr) : MetaM Expr := do
      let some i ← madeOf? t | throwError "I can't describe yet what a value of this type is made of:{indentExpr t}"
      return i
    let code := mkConst (low.name ++ low.chip ++ `code)
    if let (``Doing, #[σ, β]) := β.getAppFnArgs then
      return mkAppN (mkConst ``Lib.KeptOn (madeLevel E ++ madeLevel α)) #[way.layout, way.target, way.C, libVar, E, α, σ, β, ← inst E, ← inst α, ← inst β, code, f, at_]
    return mkAppN (mkConst ``Lib.Kept) #[way.layout, way.target, way.C, libVar, E, α, β, ← inst E, ← inst α, ← inst β, code, f, at_]

/-- Which address is in this pair, and what's known about it. -/
def Now.liftIn (s : Now) (v : Expr) : MetaM (Expr × Name × Expr) := do
  let some e ← v.fvarId!.getValue? | throwError "I lost a new function."
  let some (_, l) := s.lifted.find? (·.1 == e.getArg! 2) | throwError "I lost a new function."
  return l

/-- The word for the world, for whoever wants one. -/
def worldNow (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let zero := mkNatLit 0
  let some w ← number? (mkApp2 (mkConst ``Layout.bare) m.way.layout zero) | throwError "I can't work out the word for the world."
  let small ← mkDecideProof (← ltOf zero (mkNatLit 256))
  let fine := mkAppN (mkConst ``Fine.addBare) #[m.way.layout, m.way.C, m.desk, ← sayAll s.has m.tail, s.bytes, s.fine, zero, small]
  withNew s spot.e w true fun s v => do
    let has := .value v w v true :: s.has
    noting (← s.fineFor has) fine fun fine => do k (← { s with has, fine }.swap (← inferType spot.e) spot.fill spot.e v none)

/-- The cell of a new function is there, so now that's the function. -/
def closedNow (s : Now) (spot : Spot) (v : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  gathering s [v] (fun _ => return false) fun s => do
    let .value _ w _ free :: rest := s.has | throwError "I lost a new function."
    let (e, _, kept) ← s.liftIn v
    let fine ← mkAppM (if (← inferType kept).isAppOf ``Lib.KeptOn then ``Fine.closing_on else ``Fine.closing) #[kept, s.fine]
    withNew s e w free fun s f => do
      let has := .value f w f free :: rest
      noting (← s.fineFor has) fine fun fine => do k (← { s with has, fine }.swap (← inferType spot.e) spot.fill spot.e f none)

/-! ### Arrays -/

/-- `made xs = array(made x₁, …, made xₖ)`, for an array of this type. -/
def itemwiseFor (type : Expr) : MetaM Expr := do
  let some inst ← madeOf? type | throwError "I can't describe yet what a value of this type is made of:{indentExpr type}"
  let α := (← whnf type).appArg!
  let some one ← madeOf? α | throwError "I can't describe yet what a value of this type is made of:{indentExpr α}"
  let p := mkApp3 (mkConst ``Itemwise) α one inst
  if let .const f _ := inst.getAppFn then if (← getEnv).contains (f ++ sameItems) then return saying p (mkAppN (mkConst (f ++ sameItems)) inst.getAppArgs)
  return saying p (mkApp2 (mkConst ``itemwise) α one)

/-- `[made x₁, …, made xₖ]` -/
def itemsOf (xs : Expr) : MetaM Expr := do
  let α := (← whnf (← inferType xs)).appArg!
  let made ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (← madeOfValue α x)
  return mkApp4 (mkConst ``List.map [0, 0]) α madeType made (mkApp2 (mkConst ``Array.toList [0]) α xs)

/-- A small `Nat` as a word, and the proof that it's that. -/
def rawNat (i : Expr) : MetaM (Expr × Expr) := do
  let word := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) i
  if i.isAppOfArity ``BitVec.toNat 2 then return (i.appArg!, saying (eqOf wordType i.appArg! word) (mkApp (mkConst ``word_again) i.appArg!))
  -- The same, with `UInt64` around it. Without this, Lean would have to look into what the word is, and it could end up counting to a large number there.
  if let some x := i.app1? ``UInt64.toNat then if let some w := x.app1? ``UInt64.ofBitVec then return (w, saying (eqOf wordType w word) (mkApp (mkConst ``word_again) w))
  let w := match i.nat? <|> i.rawNatLit? with | some n => wordIs n | none => word
  return (w, saying (eqOf wordType w word) (mkApp2 (mkConst ``rfl [1]) wordType w))

/-- Where the bytes of a string start. -/
def textAt (way : Way) : MetaM Nat := do
  let some n := (← number? (mkApp (mkConst ``Rows.textAt) (mkApp (mkConst ``Layout.rows) way.layout))).bind (·.nat?) | throwError "I can't work out where the bytes of a string are."
  return n
/-- A string literal: how many boxes it takes, its bytes, and how many letters it has. -/
def literal (way : Way) (e : Expr) : MetaM (Nat × List UInt8 × Nat) := do
  let .lit (.strVal t) := e | throwError "That's no string literal:{indentExpr e}"
  let bytes := t.toByteArray.data.toList
  let n := (← textAt way) + 8 * ((bytes.length + (← endsOf way.layout).length + 7) / 8)
  let n := max 16 (8 * ((n + 7) / 8))
  if n ≥ cellTop then throwError "So far a string in the program can't be longer than {cellTop} boxes, and this one takes {n}."
  return (n, bytes, t.length)
/-- A block for the text of a number that fits in a register. It has 20 digits at most, and what comes at the end is written as one word. -/
def numberRoom (way : Way) : MetaM Nat := return 8 * (((← textAt way) + 28 + 7) / 8)

/-- Make the function that writes this literal. -/
def textFor (way : Way) (e : Expr) : MetaM Name := do
  let .lit (.strVal t) := e | throwError "That's no string literal:{indentExpr e}"
  let name := way.counts ++ `text ++ .mkSimple t ++ (← getEnv).mainModule
  if (← getEnv).contains name then return name
  let (n, bytes, letters) ← literal way e
  let mut all := bytes ++ (← endsOf way.layout).map .ofNat
  let mut words := []
  while !all.isEmpty do
    words := wordIs (bytesWord (all.takeAtMost 8)) :: words
    all := all.dropAtMost 8
  withLocalDeclsDND #[(`desk, wordType), (`a, wordType), (`l, ghostType natType), (`R, ghostType holdersType), (`P, poolType)] fun xs => do
    let #[desk, a, l, R, P] := xs | unreachable!
    let l' := ghostOut natType l
    let rest := ghostOut holdersType R
    let holding (h : Expr) := mkApp3 (mkConst ``List.cons [0]) holderType h rest
    let pre := mkAnd (way.fine desk P (holding (roomHolder a n))) (mkAnd (notZero a) (mkApp3 (mkConst ``Eq [1]) natType (leftOf desk P) l'))
    withLocalDeclD `h pre fun h => do
      let bs ← mkListLit (mkConst ``UInt8) (bytes.map toExpr)
      let made := mkApp2 (mkConst ``Made.text) bs (mkNatLit letters)
      let fn := mkAppN (mkConst ``Pool.text) #[way.layout, way.C, desk, a, mkNatLit n, bs, mkNatLit letters, listOf wordType words.reverse]
      let .forallE _ ok _ _ ← whnfR (← inferType fn) | throwError "'Pool.text' wants something else."
      let value ← mkLambdaFVars (xs.push h) (← straighten (mkAppN fn #[← mkDecideProof ok, l, R, P, h]))
      let type ← mkForallFVars (xs.push h) (way.took desk l' (holding (valueHolder a made)))
      addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  return name

/-- How many boxes this step can take. -/
def rowNeedFor (way : Way) (e : Expr) : MetaM (Option Expr) := do
  let args := e.getAppArgs
  if e.isStringLit then return some (mkNatLit (← literal way e).1)
  if let some (f, a, b) := (natOp? e).orElse fun _ => if let some (f, x) := intStep? e then some (f, x, x) else if isSmall e then some (``wordNat, e, e) else none then
    let num (x : Expr) : MetaM Expr := do
      let some n ← number? x | throwError "I can't work out how big numbers lie in memory."
      return n
    let on (f : Name) : Expr := mkApp2 (mkConst f) way.layout way.C
    let words (x : Expr) : Expr := mkApp (mkConst ``wordsFor) x
    let (n, k) ← match f with
      | ``addNat => pure (e, ← addOf (← mkAppM ``Max.max #[words a, words b]) (mkNatLit 1))
      | ``subNat => pure (a, words a)
      | ``mulNat => pure (e, ← addOf (words a) (words b))
      | ``andNat | ``orNat | ``xorNat => pure (← mkAppM ``Max.max #[a, b], ← mkAppM ``Max.max #[words a, words b])
      | ``divNat | ``modNat => pure (a, ← addOf (← addOf (words a) (words b)) (mkNatLit 1))
      | ``belowInt | ``sizeInt => pure (e, words (if f == ``sizeInt then e else a))
      | _ => pure (e, mkNatLit 1)
    if [``plainInt, ``belowInt, ``signedInt].contains f then
      return some (mkApp5 (mkConst ``intNeed) (mkNatLit (← way.intMost)) (← num (on ``Counts.bigAt)) (← num (on ``Counts.bigMost)) n k)
    return some (mkApp5 (mkConst ``numberNeed) (← num (mkApp (mkConst ``InWord.limit) (mkApp (mkConst ``Layout.nat) way.layout))) (← num (on ``Counts.bigAt)) (← num (on ``Counts.bigMost)) n k)
  if e.isAppOf ``Nat.repr || e.isAppOf ``String.singleton then return some (mkNatLit (← numberRoom way))
  if e.isAppOf ``String.append then
    let bytes (s : Expr) : Expr := mkApp (mkConst ``String.utf8ByteSize) s
    return some (mkApp3 (mkConst ``textNeed) (mkNatLit (← textAt way)) (mkNatLit (← endsOf way.layout).length) (← addOf (bytes args[0]!) (bytes args[1]!)))
  let some at_ ← number? (mkApp (mkConst ``Rows.linksAt) (mkApp (mkConst ``Layout.rows) way.layout)) | throwError "I can't work out where the links of an array are."
  let need (k : Expr) : Option Expr := some (mkApp2 (mkConst ``rowNeed) at_ k)
  let size (xs : Expr) : MetaM Expr := mkAppM ``Array.size #[xs]
  match e.getAppFn.constName! with
  | ``itemIn => return none
  | ``Array.empty => return need (mkNatLit 0)
  | ``Array.push => return need (← addOf (← size args[1]!) (mkNatLit 1))
  | _ => return need (← size args[1]!)

/-- A step with numbers of any size: work out `a + b`, `a - b` or `a * b`, make a value from a number in a register, or go from a `Nat` to an `Int` and back. -/
def numberStep (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let later (v : Expr) : MetaM Bool := s.wants v (spot.fill (mkConst ``Nat.zero))
  let some need ← rowNeedFor m.way e | throwError "I don't know how much room this needs:{indentExpr e}"
  let (before, is) ← s.before need
  let wordFor (v : Expr) : MetaM Expr := do
    let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    return kn.word
  let step? := intStep? e
  let vs := match natOp? e, step? with | some (_, a, b), _ => [a, b] | none, some (f, x) => if f == ``signedInt then [] else [x] | _, _ => []
  gathering s vs later fun s => do
    let l ← s.left
    s.spending need before is fun s n => do
      let (f, own) ← match natOp? e with
        | some (f, a, b) => pure (f, #[m.desk, ghost natType a, ← wordFor a, ghost natType b, ← wordFor b])
        | none =>
          if let some (f, x) := step? then
            if f == ``signedInt then pure (f, #[m.desk, mkApp (mkConst ``UInt64.toBitVec) x]) else pure (f, #[m.desk, ghost (← inferType x) x, ← wordFor x])
          else
            let w ← match e.getAppFnArgs with
              | (``UInt64.toNat, #[x]) => pure (mkApp (mkConst ``UInt64.toBitVec) x)
              | _ => pure (← rawNat e).1
            pure (``wordNat, #[m.desk, w])
      let pre ← mkAppM ``And.intro #[s.fine, Now.le_refl (← addOf l need)]
      calling (← poolFn f) (own ++ #[← s.rest vs.length, ghost natType l, ghost natType need, s.P]) pre fun r _ h => s.receives spot l n (s.has.drop vs.length) r h k

/-- Note that this array isn't too long to count its items. -/
def shortening (s : Now) (xs : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let some kn := s.knownFor xs | throwError "I don't know what this is:{indentExpr xs}"
  let some i := s.has.findIdx? (·.isFor xs) | throwError "I lost this value:{indentExpr xs}"
  let s ← s.front i
  let is ← itemwiseFor kn.type
  noting (← below (← mkAppM ``Array.size #[xs]) 61) (← mkAppM ``size_small #[is, s.fine]) fun _ => k { s with sized := xs :: s.sized }

/-- How long is this array? -/
def sizing (s : Now) (spot : Spot) (v : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
  let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
  let s ← s.front i
  let is ← itemwiseFor kn.type
  let can ← mkAppM ``size_can #[is, s.fine]
  let at_ := mkApp (mkConst ``Rows.sizeAt) (mkApp (mkConst ``Layout.rows) m.way.layout)
  naming `n wordType (mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, kn.word, at_, can]) fun n => do
    let n := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n
    noting (eqOf natType spot.e n) (← mkAppM ``size_got #[is, s.fine, can]) fun got => do
      noting (← ltOf spot.e (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 61])) (← mkAppM ``size_small #[is, s.fine]) fun _ => do
        k (← s.swap natType spot.fill spot.e n (some got))

/-- Something about strings or big numbers: how long a string is, or whether two of them are the same, or which number is larger. -/
def reading (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let args := spot.e.getAppArgs
  let c := spot.e.getAppFn.constName!
  let wordFor (v : Expr) : MetaM Expr := do
    let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    return kn.word
  let there (v : Expr) : MakeM Now := do
    let some i := s.has.findIdx? (·.isFor v) | throwError "I lost this value:{indentExpr v}"
    s.front i
  if c == ``String.hash || c == ``Literal.natHash then
    unless m.way.counts == ``leanCounts do throwError "Lean's own C only knows Lean's own memory:{indentExpr spot.e}"
    let x := args[0]!
    let there ← there x
    let hash := mkConst (if c == ``String.hash then ``textHash else ``numberHash)
    let g := mkAppN hash #[ghost wordType m.desk, ghost (← inferType x) x, ← wordFor x, ← there.rest 1, s.P]
    let .forallE _ pre _ _ ← whnfR (← inferType g) | throwError "I didn't expect this type."
    let h ← intoGhosts pre there.fine
    return ← naming `n wordType (mkApp (mkConst ``noted) (mkApp (mkConst ``UInt64.toBitVec) (mkApp g h))) fun n => do
      let n := mkApp (mkConst ``UInt64.ofBitVec) n
      let is := mkAppN (mkConst (if c == ``String.hash then ``textHash_is else ``numberHash_is)) ((g.getAppArgs.set! 1 x).push h)
      noting (← mkEq spot.e n) is fun is => do k (← s.swap (mkConst ``UInt64) spot.fill spot.e n (some is))
  -- A number that Lean worked out when the value was made.
  if let some x ← asksHidden? spot.e then
    let type ← whnf (← inferType spot.e)
    let low ← m.lowFor (.lam `x (← inferType x) (mkApp spot.e.appFn! (.bvar 0)) .default) #[x]
    let there ← there x
    return ← calling low.name #[ghost wordType m.desk, ghost (← inferType x) x, ← wordFor x, ← there.rest 1, s.P] there.fine fun r _ h => do
      if type.isConstOf ``UInt64 then return ← naming `n wordType r fun n => do
        let n := mkApp (mkConst ``UInt64.ofBitVec) n
        noting (← mkEq spot.e n) (← mkAppM ``word_of #[h]) fun is => do
          let now ← s.swap type spot.fill spot.e n (some is)
          k { now with said := (spot.e, n, is) :: s.said }
      naming `n type r fun n => do
        noting (← mkEq spot.e n) (← mkEqSymm h) fun is => do
          let now ← s.swap type spot.fill spot.e n (some is)
          k { now with said := (spot.e, n, is) :: s.said }
  if c == ``natLess || c == ``natSame then
    let (a, b) := (args[0]!, args[1]!)
    let pre ← mkAppM ``nats_pre #[s.fine, ← s.holding a, ← s.holding b]
    return ← calling (← poolFn (if c == ``natLess then ``lessNat else ``sameNat)) #[ghost wordType m.desk, ← wordFor a, ← wordFor b, ghost natType a, ghost natType b, ← s.rest 0, s.P] pre fun r _ h => do
      naming `is (mkConst ``Bool) r fun x => do
        noting (← mkEq spot.e x) (← mkAppM (if c == ``natLess then ``natLess_got else ``natSame_got) #[h]) fun is => do k (← s.swap (mkConst ``Bool) spot.fill spot.e x (some is))
  if let some (f, got) := [(``intNeg, ``negInt, ``intNeg_got), (``intSmall, ``smallInt, ``intSmall_got), (``intLess, ``lessInt, ``intLess_got), (``intSame, ``sameInt, ``intSame_got), (``intLow, ``lowInt, ``intLow_got)].lookup c then
    let ghosts := args.map (ghost (mkConst ``Int))
    let there ← if h : args.size = 2 then mkAppM ``And.intro #[← s.holding args[0], ← s.holding args[1]] else s.holding args[0]!
    let pre ← mkAppM ``And.intro #[s.fine, there]
    let own := #[ghost wordType m.desk] ++ (← args.mapM fun v => (wordFor v : MetaM Expr)) ++ ghosts ++ #[← s.rest 0, s.P]
    return ← calling (← poolFn f) own pre fun r _ h => do
      if c == ``intLow then return ← naming `low wordType r fun x => do
        let u64 := mkConst ``UInt64
        let x := mkApp (mkConst ``UInt64.ofBitVec) x
        noting (eqOf u64 spot.e x) (← mkAppM got #[h]) fun is => do k (← s.swap u64 spot.fill spot.e x (some is))
      naming `is (mkConst ``Bool) r fun x => do
        noting (← mkEq spot.e x) (← mkAppM got #[h]) fun is => do k (← s.swap (mkConst ``Bool) spot.fill spot.e x (some is))
  if c == ``lowOf then
    let n := args[0]!
    let pre ← mkAppM ``And.intro #[s.fine, ← s.holding n]
    return ← calling (← poolFn ``lowWord) #[ghost wordType m.desk, ← wordFor n, ghost natType n, ← s.rest 0, s.P] pre fun r _ h => do
      naming `low wordType r fun x => do
        let u64 := mkConst ``UInt64
        let x' := mkApp (mkConst ``UInt64.ofBitVec) x
        noting (eqOf u64 spot.e x') (← mkAppM ``low_got #[h]) fun is => do k (← s.swap u64 spot.fill spot.e x' (some is))
  if c == ``letterAt || c == ``isLetterAt || c == ``afterAt then
    let (t, i) := (args[0]!, args[1]!)
    let (iw, hi) ← rawNat i
    -- To find the place behind the letter, there has to be room for a few more.
    let after := c == ``afterAt
    let small? := match i.app1? ``UInt64.toNat with
      | some x => if after then none else some (mkApp (mkConst ``UInt64.toNat_lt) x)
      | none => none
    let fits ← below i (if after then 63 else 64)
    let some small ← (if small?.isSome then pure small? else byNumbers? fits : MetaM (Option Expr)) | throwError "I can't see that this fits in a register:{indentExpr i}"
    let pre ← if after then mkAppM ``after_pre #[s.fine, ← s.holding t, hi, small] else mkAppM ``letter_pre #[s.fine, ← s.holding t]
    return ← calling (← poolFn (if after then ``afterText else if c == ``letterAt then ``letterText else ``letterStarts)) #[ghost wordType m.desk, ← wordFor t, iw, ghost (mkConst ``String) t, ← s.rest 0, s.P] pre fun r _ h => do
      if after then return ← naming `n wordType r fun x => do
        let n := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x
        let near := mkApp2 (mkConst ``after_near) t i
        noting (← inferType near) near fun _ => do noting (eqOf natType spot.e n) (← mkAppM ``after_got #[h, hi, small]) fun is => do
          fitting (← s.swap natType spot.fill spot.e n (some is)) n k
      if c == ``isLetterAt then return ← naming `is (mkConst ``Bool) r fun x => do
        noting (← mkEq spot.e x) (← mkAppM ``starts_got #[h, hi, small]) fun is => do k (← s.swap (mkConst ``Bool) spot.fill spot.e x (some is))
      naming `n (mkConst ``UInt32) r fun x => do
        let is ← mkAppM ``letter_got #[h, hi, small]
        -- That there is such a letter gets a name, so that nothing about the string is left in the new one.
        let valid ← mkAppM ``letter_valid #[is]
        noting (← mkAppM ``Nat.isValidChar #[mkApp (mkConst ``UInt32.toNat) x]) valid fun valid => do
          let c' := mkApp2 (mkConst ``Char.mk) x valid
          let s := { s with said := (mkApp (mkConst ``Char.val) spot.e, x, is) :: s.said }
          noting (← mkEq spot.e c') (← mkAppM ``Char.ext #[← mkExpectedTypeHint is (← mkEq (mkApp (mkConst ``Char.val) spot.e) (mkApp (mkConst ``Char.val) c'))]) fun is => do
            k (← s.swap (mkConst ``Char) spot.fill spot.e c' (some is))
  if c == ``textSame then
    let (a, b) := (args[0]!, args[1]!)
    let bytes (v : Expr) : Expr := ghost (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) (mkApp (mkConst ``textBytes) v)
    let letters (v : Expr) : Expr := ghost natType (mkApp (mkConst ``String.length) v)
    let pre ← mkAppM ``same_pre #[s.fine, ← s.holding a, ← s.holding b]
    return ← calling (← poolFn ``sameText) #[m.desk, ← wordFor a, ← wordFor b, bytes a, bytes b, letters a, letters b, ← s.rest 0, s.P] pre fun r _ h => do
      naming `same (mkConst ``Bool) r fun x => do
        noting (← mkEq spot.e x) (← mkAppM ``same_got #[h]) fun is => do k (← s.swap (mkConst ``Bool) spot.fill spot.e x (some is))
  let s ← there args[0]!
  let (place, can, got, small) := if c == ``String.length then (``Rows.lettersAt, ``letters_can, ``letters_got, ``letters_small) else (``Rows.sizeAt, ``bytes_can, ``bytes_got, ``bytes_small)
  let can ← mkAppM can #[s.fine]
  let w := mkAppN (mkConst ``Pool.get) #[mkNatLit 64, s.P, ← wordFor args[0]!, mkApp (mkConst place) (mkApp (mkConst ``Layout.rows) m.way.layout), can]
  let w ← if c == ``String.length then pure w else mkAppM ``HSub.hSub #[w, wordIs (← endsOf m.way.layout).length]
  naming `n wordType w fun n => do
    let n := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n
    noting (eqOf natType spot.e n) (← mkAppM got #[s.fine, can]) fun is => do
      noting (← ltOf spot.e (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 63])) (← mkAppM small #[s.fine]) fun _ => do
        k (← s.swap natType spot.fill spot.e n (some is))

/-- A string from the program, or from a number. Either way it's clear how many boxes that takes. -/
def writing (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let some n := (← rowNeedFor m.way e).bind (·.nat?) | throwError "I don't know how much room this needs:{indentExpr e}"
  s.spends n fun s => do
  withRoom s n fun s => do
    let .room a _ nz := s.has[0]! | throwError "there's no room"
    let l ← s.left
    let rest ← s.rest 1
    let start ← mkAppM ``And.intro #[nz, mkApp2 (mkConst ``rfl [1]) natType l]
    if e.isStringLit then
      let .lit (.strVal t) := e | unreachable!
      let is := mkApp (mkConst ``made_text) (← mkListLit (mkConst ``Char) (t.toList.map toExpr))
      return ← calling (← textFor m.way e) #[m.desk, a, ghost natType l, rest, s.P] (← mkAppM ``And.intro #[s.fine, start]) fun P _ h => do
        let some (_, _, bytes) := (← inferType is).eq? | throwError "no equation"
        let is := saying (eqOf madeType (← madeOfValue (mkConst ``String) e) bytes) is
        withCell s spot a P (← mkAppM ``took_as #[h, is]) s.has.tail none k
    let i := e.appArg!
    let empty ← mkAppM ``number_pre #[m.way.C, s.fine, start, ← mkDecideProof (← mkAppM ``NumberRoom #[m.way.layout, mkNatLit n])]
    let cap := wordIs (n - (← textAt m.way))
    if e.isAppOf ``String.singleton then
      let x := mkApp (mkConst ``Char.val) i
      return ← calling (← poolFn ``oneText) #[m.desk, a, x, cap, ghost natType (mkNatLit n), ghost natType l, ghost (mkConst ``Char) i, rest, s.P] (← mkAppM ``letter_text_pre #[empty, ← mkEqRefl x]) fun P _ h => do
        withCell s spot a P (← mkAppM ``letter_took #[h]) s.has.tail none k (written := true)
    let (iw, hi) ← rawNat i
    let small ← if i.isAppOfArity ``UInt64.toNat 1 then pure (mkApp (mkConst ``UInt64.toNat_lt) i.appArg!) else byNumbers (← ltOf i (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]))
    calling (← poolFn ``numberText) #[m.desk, a, iw, cap, ghost natType (mkNatLit n), ghost natType l, rest, s.P] empty fun P _ h => do
      withCell s spot a P (← mkAppM ``number_took #[h, hi, small]) s.has.tail none k (written := true)

/-- One step with an array or a string. -/
def rowStep (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  if e.isStringLit || e.isAppOf ``Nat.repr || e.isAppOf ``String.singleton then return ← writing s spot k
  if (natOp? e).isSome || (intStep? e).isSome || isSmall e then return ← numberStep s spot k
  let args := e.getAppArgs
  let c := e.getAppFn.constName!
  let type ← withoutId (← inferType e)
  let later (v : Expr) : MetaM Bool := s.wants v (spot.fill (mkConst ``Nat.zero))
  let wordFor (v : Expr) : MetaM Expr := do
    let some kn := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    return kn.word
  let listType := mkApp (mkConst ``List [0]) madeType
  let inRange (i xs : Expr) : MetaM Expr := do byNumbers (← ltOf i (← mkAppM ``Array.size #[xs]))
  let code (f : Name) : MakeM Name := poolFn f
  if c == ``itemIn then
    let (xs, i) := (args[2]!, args[3]!)
    let some j := s.has.findIdx? (·.isFor xs) | throwError "I lost this value:{indentExpr xs}"
    let s ← s.front j
    let is ← itemwiseFor (← inferType xs)
    let (iw, hi) ← rawNat i
    let less ← inRange i xs
    let pre ← mkAppM ``get_pre #[is, s.fine, hi, less, ← fewWith s.has.tail m.tail (mkNatLit 1)]
    let l ← s.left
    return ← calling (← code ``getArray) #[m.desk, ghost listType (← itemsOf xs), ← wordFor xs, ghost natType i, iw, ← s.rest 1, s.P] pre fun r _ h => do
      let (w, P) := (Expr.proj ``Prod 0 r, Expr.proj ``Prod 1 r)
      naming `link wordType w fun w => naming `P poolType P fun P => do
        noting (← leOf l (leftOf m.desk P)) (← mkAppM ``Nat.le_of_eq #[← mkEqSymm (← mkAppM ``Got.left #[h])]) fun _ => do
          let free ← neverAddress type
          let fine ← mkAppM ``get_fine #[is, less, args[1]!, h]
          withNew { s with P } e w free fun s v => do
            let has := .value v w v free :: s.has
            noting (← s.fineFor has) fine fun fine => do k (← (← { s with has, fine }.itself).swap type spot.fill e v none)
  let some need ← rowNeedFor m.way e | throwError "I don't know how much room this needs:{indentExpr e}"
  let (before, is') ← s.before need
  let vs : List Expr := match c with | ``Array.empty => [] | ``Array.push => [args[1]!, args[2]!] | ``String.append => [args[0]!, args[1]!] | ``putAt => [args[1]!, args[3]!] | _ => [args[1]!]
  gathering s vs later fun s => do
    let made ← madeOfValue type e
    let l ← s.left
    let is ← if type.isConstOf ``String then pure rflTrue else itemwiseFor type
    s.spending need before is' fun s n => do
      let count := vs.length
      let few (n : Nat) : MakeM Expr := do fewWith (s.has.drop count) m.tail (mkNatLit n)
      let more := #[ghost madeType made, ← s.rest count, ghost natType l, ghost natType need, s.P]
      let room := Now.le_refl (← addOf l need)
      let array (_ : Unit) : MetaM (Array Expr) := return #[ghost listType (← itemsOf args[1]!), ← wordFor args[1]!]
      let item (x : Expr) : MetaM (Array Expr) := return #[ghost madeType (← madeOfValue (← inferType x) x), ← wordFor x]
      let (f, own, pre) ← show MakeM (Name × Array Expr × Expr) from match c with
        | ``Array.empty => return (``emptyArray, #[], ← mkAppM ``empty_pre #[is, s.fine, room])
        | ``Array.push => return (``pushArray, (← array ()) ++ (← item args[2]!), ← mkAppM ``push_pre #[is, s.fine, room, ← few 2])
        | ``String.append =>
          let text (v : Expr) : MetaM (Array Expr) := return #[ghost (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) (mkApp (mkConst ``textBytes) v), ghost natType (mkApp (mkConst ``String.length) v), ← wordFor v]
          return (``appendText, (← text args[0]!) ++ (← text args[1]!), ← mkAppM ``append_pre #[s.fine, room])
        | ``Array.pop => return (``popArray, ← array (), ← mkAppM ``pop_pre #[is, s.fine, room, ← few 1])
        | ``putAt => do
          let (iw, hi) ← rawNat args[2]!
          return (``setArray, (← array ()) ++ #[ghost natType args[2]!, iw] ++ (← item args[3]!), ← mkAppM ``set_pre #[is, s.fine, hi, ← inRange args[2]! args[1]!, room, ← few 2])
        | ``swapAt => do
          let (iw, hi) ← rawNat args[2]!
          let (jw, hj) ← rawNat args[3]!
          return (``swapArray, (← array ()) ++ #[ghost natType args[2]!, iw, ghost natType args[3]!, jw],
            ← mkAppM ``swap_pre #[is, s.fine, hi, ← inRange args[2]! args[1]!, hj, ← inRange args[3]! args[1]!, room, ← few 1])
        | _ => throwError "I don't know this step with an array:{indentExpr e}"
      calling (← code f) (#[m.desk] ++ own ++ more) pre fun r _ h => s.receives spot l n (s.has.drop count) r h k

/-! ### References -/

/-- How many boxes a new reference takes. -/
def Way.refRoom (way : Way) : MetaM Nat := do
  let some n ← number? (mkApp (mkConst ``LeanLean.refRoom) way.layout) | throwError "I can't work out how much room a reference needs."
  return n.nat?.getD (n.rawNatLit?.getD 0)

/-- Where it says what's in the references. -/
def Now.storeAt (s : Now) : MakeM Nat := do
  let some i := s.has.findIdx? (fun | .store _ => true | _ => false) | throwError "I lost what's in the references."
  return i

/-- Is this what comes of a function that works with references? -/
def isOnRefs (e : Expr) : MetaM Bool := do
  return (← whnfR (← inferType e)).isAppOfArity ``Course 1

/-- What's around the next step, as a function, and the proof that this step comes first. That's so by definition. -/
def around (spot : Spot) : MakeM (Expr × Expr) := do
  let type ← withoutId (← inferType spot.e)
  let all ← whnfR (← inferType (spot.fill spot.e))
  let (β, α) := (type.appArg!, all.appArg!)
  let F ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (spot.fill z)
  let rest ← withLocalDeclD `x β fun x => withLocalDeclD `S storeType fun S => do mkLambdaFVars #[x, S] (F.beta #[mkApp3 (mkConst ``Doing.now) β x S])
  let p := mkApp3 (mkConst ``Eq [2]) all (F.beta #[spot.e]) (mkApp4 (mkConst ``Doing.next) β α spot.e rest)
  return (F, saying p (mkApp2 (mkConst ``rfl [2]) all (F.beta #[spot.e])))

/-- `x` and `S` came of `e`, and `is` says that everything that goes by what comes of `e` goes by those. The count of the rest does, if it depends on them. -/
def Now.wentOn (s : Now) (e x S is : Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  if s.short then return ← k s
  let (``Course.room, #[β, e₀, f]) := s.needs.getAppFnArgs | k s
  let (e', h) ← s.before e
  unless ← isDefEq e' e₀ do throwError "I counted this another way before:{indentExpr e₀}\nand it's{indentExpr e'}"
  let g ← withLocalDeclD `z (mkApp (mkConst ``Course) β) fun z => do mkLambdaFVars #[z] (mkApp3 (mkConst ``Course.room) β z f)
  let same := mkApp6 (mkConst ``congrArg [2, 1]) (mkApp (mkConst ``Course) β) natType e' e g h
  let (a, b, c) := (g.beta #[e'], g.beta #[e], f.beta #[x, S])
  s.goesOn c (mkApp6 (mkConst ``Eq.trans [1]) natType a b c same (mkApp is f)) k

/-- `h : ∃ a b …, p`: give those names, and nobody can look into them. What's in the references is written down with what was in them before, so without names of their own the terms would get longer with each step. -/
partial def withHidden (h : Expr) (done : Array Expr) (k : Array Expr → Expr → MakeM Expr) : MakeM Expr := do
  let t ← whnfR (← inferType h)
  unless t.isAppOfArity ``Exists 2 do return ← k done h
  let .const _ us := t.getAppFn | unreachable!
  let (α, p) := (t.appFn!.appArg!, t.appArg!)
  let a := mkApp3 (mkConst ``Classical.choose us) α p h
  naming `x (ghostType α) (ghost α a) fun e => do
    let x := ghostOut α e
    let q := p.beta #[x]
    noting q (saying q (mkApp4 (mkConst ``Erased.into (ghostLevel α)) α p a (mkApp3 (mkConst ``Classical.choose_spec us) α p h))) fun h => withHidden h (done.push x) k

/-- Read a reference, write it, or make one. -/
def stepRef (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  unless m.onRefs do throwError "I didn't expect a reference here:{indentExpr spot.e}"
  let (F, strict) ← around spot
  let args := spot.e.getAppArgs
  let S := args[3]!
  let made (S : Expr) := mkApp (mkConst ``Store.made) S
  let listType := mkApp (mkConst ``List [0]) madeType
  let wordFor (v : Expr) : MetaM Expr := do
    let some k := s.knownFor v | throwError "I don't know what this is:{indentExpr v}"
    return k.word
  let numberOf (r : Expr) : MetaM Expr := do mkAppM ``refNumber #[← mkAppM ``ST.Ref.ref #[r]]
  let y := ghostOut m.yType m.y
  let next (thm : Name) (k : Array Expr → Expr → MakeM Expr) : MakeM Expr := do
    withHidden (← mkAppOptM thm #[none, m.answer, none, F, y, S, args[2]!, args[4]!, s.same, strict]) #[] k
  -- `v` has a name now, `S'` is what's in the references, and these hold something.
  let goOn (s : Now) (x w S' : Expr) (rest : Expr → List Has) (fine passed is same : Expr) : MakeM Expr := do
    let free ← neverAddress (← inferType x)
    s.wentOn spot.e x S' is fun s => do
    noting (m.may S') passed fun passed => do
    withNew s x w free fun s v => do
      let has := .value v w v free :: rest v
      noting (← s.fineFor has) fine fun fine => do
        let cur := spot.fill (mkApp3 (mkConst ``Doing.now) (← inferType x) v S')
        k { s with has, fine, cur, passed, same := saying (← sameFor cur) same }
  match spot.e.getAppFn.constName? with
  | some ``Store.read? =>
    let r := args[4]!
    let some i := s.has.findIdx? (·.isFor r) | throwError "I lost this value:{indentExpr r}"
    let s ← s.fronts [i, ← s.storeAt]
    next ``Doing.Leads.read fun xs h => do
      let x := xs[0]!
      let mx ← madeOfValue (← inferType x) x
      let l ← s.left
      let there ← mkAppM ``Store.made_at #[Expr.proj ``And 0 h]
      let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[there, ← fewWith (s.has.drop 2) m.tail (mkNatLit 1)]]
      calling (← poolFn ``getRef) #[m.desk, ← wordFor r, ghost natType (← numberOf r), ghost listType (made S), ghost madeType mx, ← s.rest 2, s.P] pre fun o _ h' => do
        naming `w wordType (.proj ``Prod 0 o) fun w => naming `P poolType (.proj ``Prod 1 o) fun P => do
          noting (← leOf l (leftOf m.desk P)) (← mkAppM ``Nat.le_of_eq #[← mkEqSymm (← mkAppM ``Got.left #[h'])]) fun _ => do
            goOn { s with P } x w S (fun _ => s.has) (← mkAppOptM ``Got.on #[none, none, none, none, none, none, none, none, S, r, x, none, none, h']) s.passed (.proj ``And 0 (.proj ``And 1 h)) (.proj ``And 1 (.proj ``And 1 h))
  | some ``Store.swap? =>
    let (r, x) := (args[4]!, args[5]!)
    let later (v : Expr) : MetaM Bool := pure (v == r) <||> s.wants v (spot.fill (mkConst ``Nat.zero))
    gathering s [x] later fun s => do
      let some i := s.has.findIdx? (·.isFor r) | throwError "I lost this value:{indentExpr r}"
      let s ← s.fronts [i, 0, ← s.storeAt]
      withHidden (← mkAppOptM ``Doing.Leads.swap #[none, m.answer, none, F, y, S, args[2]!, r, x, s.same, strict]) #[] fun xs h => do
        let (old, S') := (xs[0]!, xs[1]!)
        let h' := Expr.proj ``And 1 h
        let last := Expr.proj ``And 1 h'
        let (mx, mold) := (← madeOfValue (← inferType x) x, ← madeOfValue (← inferType old) old)
        let l ← s.left
        let there ← mkAppM ``Store.made_at #[Expr.proj ``And 0 h']
        let pre ← mkAppM ``And.intro #[s.fine, there]
        calling (← poolFn ``swapRef) #[← wordFor r, ← wordFor x, ghost wordType m.desk, ghost natType (← numberOf r), ghost listType (made S), ghost madeType mold, ghost madeType mx, ← s.rest 3, s.P] pre fun o _ gives => do
          naming `w wordType (.proj ``Prod 0 o) fun w => naming `P poolType (.proj ``Prod 1 o) fun P => do
            noting (← leOf l (leftOf m.desk P)) (← mkAppM ``Nat.le_of_eq #[← mkEqSymm (← mkAppM ``Swapped.left #[gives])]) fun _ => do
              goOn { s with P } old w S' (fun _ => s.has[0]! :: .store S' :: s.has.drop 3)
                (← mkAppOptM ``Swapped.on #[none, none, none, none, none, none, none, none, S, S', r, x, old, none, none, some (.proj ``And 0 h), gives]) (.proj ``And 0 last) (.proj ``And 0 (.proj ``And 1 last)) (.proj ``And 1 (.proj ``And 1 last))
  | some ``Store.new? =>
    let x := args[4]!
    let later (v : Expr) : MetaM Bool := s.wants v (spot.fill (mkConst ``Nat.zero))
    let n ← m.way.refRoom
    s.spends n fun s => do
    gathering s [x] later fun s => do
      let s ← s.fronts [0, ← s.storeAt]
      withHidden (← mkAppOptM ``Doing.Leads.new #[none, m.answer, none, y, S, F, args[2]!, x, s.same, strict]) #[] fun xs h => do
        let (r, S') := (xs[0]!, xs[1]!)
        let last := Expr.proj ``And 1 h
        let more := Expr.proj ``And 1 last
        let mx ← madeOfValue (← inferType x) x
        let l ← s.left
        let fits ← mkDecideProof (← mkEq (mkApp2 (mkConst ``Counts.fitsRef) m.way.layout m.way.C) (mkConst ``true))
        let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[fits, Now.le_refl (← addOf l (mkNatLit n))]]
        calling (← poolFn ``newRef) #[m.desk, ← wordFor x, ghost listType (made S), ghost madeType mx, ← s.rest 2, ghost natType l, ghost natType (mkNatLit n), s.P] pre fun o _ h' => do
          naming `w wordType (.proj ``Prod 0 o) fun w => naming `P poolType (.proj ``Prod 1 o) fun P => do
            decidingZero w
              (fun z => do
                let has := s.has.drop 1
                let h' := mkApp (← mkAppM ``Began.none #[h']) z
                noting (← { s with P }.fineFor has) (← mkAppM ``And.left #[h']) fun fine => do
                  knowing (← ltOf l (mkNatLit n)) (← mkAppM ``And.right #[h']) do giveUp { s with P, fine, has })
              (fun nz => do
                knowing (← leOf l (← addOf (leftOf m.desk P) (mkNatLit n))) (← mkAppM ``And.right #[mkApp (← mkAppM ``Began.found #[h']) nz]) do
                goOn { s with P } r w S' (fun _ => .store S' :: s.has.drop 2)
                  (← mkAppOptM ``Began.on #[none, none, none, none, none, none, none, S, S', r, x, none, none, none, some (.proj ``And 0 h), h', some (.proj ``And 0 last), nz]) (.proj ``And 0 more) (.proj ``And 0 (.proj ``And 1 more)) (.proj ``And 1 (.proj ``And 1 more)))
  | _ => throwError "I don't know this step with a reference:{indentExpr spot.e}"

/-- Call another function that works with references, or this one again. -/
def callingOnRefs (s : Now) (spot : Spot) (k : Now → MakeM Expr) : MakeM Expr := do
  let m ← read
  let e := spot.e
  let (what, args) ← splitCall s e
  let mate? := m.mate? what
  let low ← if let some t := mate? then pure { name := .anonymous, chip := .anonymous, what, need? := t.need?, most := t.most, spare := m.spare?.isSome, home := m.home?.isSome && !m.lifted } else m.lowFor what args
  let mine := mate?.isSome
  withSpareFor s low mine spot.whole fun s spare alsoSpare paid? => do
  let some need := low.need?.map (·.beta (args ++ spare)) | throwError "I don't know how much room '{low.name}' needs."
  let (before, is) ← s.before need
  let f := (mate?.map (·.self)).getD low.fn
  let most := low.most.beta (args ++ spare)
  let (args', vs) ← lowArgs s f #[m.desk] args
  let home? ← homeFor low mine
  let args' := args' ++ (home?.map (·.1)).toArray ++ spare.map fun s => if s.isAppOfArity ``Erased.out 2 then s.appArg! else ghost wordType s
  let alsoSpare (h : Expr) : MakeM Expr := do
    let h ← alsoSpare h
    let some (_, kept) := home? | return h
    mkAppM ``And.intro #[h, kept]
  let count := vs.length
  let later (v : Expr) : MetaM Bool := pure !spot.whole <&&> s.wants v (spot.fill (mkConst ``Nat.zero))
  callingOther.smaller s args mate? fun smaller => do
  gathering s vs later fun s => do
    let s ← s.fronts (List.range count ++ [← s.storeAt])
    if spot.whole && (mine || m.spare?.isNone) then
      unless ← isDefEq before s.needs do throwError "I counted this another way before:{indentExpr before}\nand{indentExpr s.needs}"
      return ← s.goesOn need is fun s => do
      callingOther.dropRest s (count + 1) fun s => do
        let args'' := #[m.desk] ++ args' ++ #[m.y, m.R, m.b, m.n, s.P]
        let room := saying (← leOf (← addOf (ghostOut natType m.b) need) (← addOf (← s.left) (ghostOut natType m.n)))
          (← byNumbers (← leOf (← addOf (ghostOut natType m.b) s.atom) (← addOf (← s.left) (ghostOut natType m.n))))
        let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[← mkAppM ``And.intro #[s.same, s.passed], ← alsoSpare room]]
        let g := mkAppN f args''
        let .forallE _ preT _ _ ← whnfR (← inferType g) | throwError "'{low.name}' wants something else."
        smaller args'' fun less why => do
          let call := mkApp g (← intoGhosts preT (← mkAppM ``And.intro #[pre, ← fewWith [] (ghostOut holdersType m.R) most why]))
          return match less with | some h => mkApp call h | none => call
    let (F, first) ← around spot
    let answer := (← whnfR (← inferType e)).appArg!
    let y := ghostOut m.yType m.y
    let l ← s.left
    s.spending need before is fun s n => do
    withHidden (← mkAppOptM ``Doing.Leads.call #[m.answer, answer, F, y, e, s.same, first]) #[] fun ps h => do
      let (x, S') := (Expr.proj ``Prod 0 ps[0]!, Expr.proj ``Prod 1 ps[0]!)
      let aim := mkApp4 (mkConst ``Doing.Aim.mk) answer x S' m.madeY.2.2
      let leads := saying (mkApp3 (mkConst ``Doing.Leads) answer aim e) (.proj ``And 0 h)
      -- At the end of a function there's what was there after its last step.
      let some body ← delta? e | throwError "I can't look into this:{indentExpr e}"
      let last ← mkAppM (if body.headBeta.isAppOf ``Doing.ranE then ``Doing.Leads.lastE else ``Doing.Leads.last) #[saying (mkApp3 (mkConst ``Doing.Leads) answer aim body.headBeta) leads, s.passed]
      noting (m.may S') last fun passed => do
      let after := s.has.drop (count + 1)
      -- What came back, with the pool as it is then.
      let back (w P h' : Expr) : MakeM Expr := do
        decidingZero w
          (fun z => do
            let h' := mkApp (← mkAppM ``GivesOn.none #[h']) z
            knowing (← ltOf l n) (← mkAppM ``And.right #[h']) do
            withFields (← mkAppM ``And.left #[h']) #[] fun Ss h' => do
              let has := .store Ss[0]! :: after
              noting (← { s with P }.fineFor has) (.proj ``And 1 h') fun fine => giveUp { s with P, fine, has, passed := saying (m.may Ss[0]!) (.proj ``And 0 h') })
          (fun nz => do
            let h' := mkApp (← mkAppM ``GivesOn.found #[h']) nz
            knowing (← leOf l (← addOf (leftOf m.desk P) n)) (← mkAppM ``And.right #[h']) do
            s.wentOn e x S' (.proj ``And 0 (.proj ``And 1 h)) fun s => do
            let free ← neverAddress answer
            withNew { s with P } x w free fun s v => do
              let has := .value v w v free :: .store S' :: after
              noting (← s.fineFor has) (← mkAppM ``And.left #[h']) fun fine => do
                let cur := spot.fill (mkApp3 (mkConst ``Doing.now) answer v S')
                k { s with has, fine, cur, passed, same := saying (← sameFor cur) (.proj ``And 1 (.proj ``And 1 h)) })
      let some paid := paid? |
        let args'' := #[m.desk] ++ args' ++ #[ghost (aimFor answer) aim, ← s.rest (count + 1), ghost natType l, ghost natType need, s.P]
        let pre ← mkAppM ``And.intro #[s.fine, ← mkAppM ``And.intro #[← mkAppM ``And.intro #[leads, s.passed], ← alsoSpare (Now.le_refl (← addOf l need))]]
        return ← smaller args'' fun less why => do
          let pre ← mkAppM ``And.intro #[pre, ← fewWith after m.tail most why]
          callingOther.callingWith f args'' pre less fun r _ h' => do
            naming `w wordType (.proj ``Prod 0 r) fun w => naming `P poolType (.proj ``Prod 1 r) fun P => back w P h'
      -- The function's own part of the stack goes off the note first.
      takingOff s (count + 1) spare[0]! paid fun P₁ fine restE puttingBack => do
        let left := leftOf m.desk P₁
        let args'' := #[m.desk] ++ args' ++ #[ghost (aimFor answer) aim, ghost holdersType restE, ghost natType left, ghost natType need, P₁]
        let pre ← mkAppM ``And.intro #[fine, ← mkAppM ``And.intro #[← mkAppM ``And.intro #[leads, s.passed], ← alsoSpare (Now.le_refl (← addOf left need))]]
        smaller args'' fun less why => do
          let pre ← mkAppM ``And.intro #[pre, ← fewWith after (ghostOut holdersType m.R) most why]
          callingOther.callingWith f args'' pre less fun r _ h' => do
            naming `w wordType (.proj ``Prod 0 r) fun w => naming `P poolType (.proj ``Prod 1 r) fun P₂ => do
            let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) wordType poolType
            let made ← madeOfValue answer x
            let gives (R left r : Expr) := mkAppN (mkConst ``GivesOn) #[m.way.layout, m.way.C, m.desk, made, mkApp (mkConst ``Store.made) S', m.madeY.2.2, R, left, need, r]
            noting (gives (consHolder (noteHolder spare[0]!) restE) left (pair w P₂)) h' fun h' => do
            puttingBack P₂ (← mkAppM ``GivesOn.note_there #[h']) fun P₃ restored => do
              back w P₃ (saying (gives (← sayAll after m.tail) l (pair w P₃)) (← restored ``GivesOn.restored h'))

/-- What the next step works with. -/
def Spot.about (spot : Spot) (s : Now) : Expr := match spot.todo with | .ask p .. => p | .look v | .unbox v | .bit v | .size v | .short v => v | .done => s.cur | _ => spot.e
/-- May this step just look at a number that's in a cell? -/
def Spot.looks (spot : Spot) : Bool := spot.todo matches .unbox _ || spot.todo matches .bit _ || spot.todo matches .ask .. || spot.todo matches .bind || spot.todo matches .box || spot.todo matches .text

/-- With few registers left, may this step get a copy of just the one field that it's about? A question may, and so may a look into a structure: `p.x` for a pair `p` that's in a list. -/
def Spot.copies (spot : Spot) : MetaM Bool := do
  if spot.looks then return true
  let .look v := spot.todo | return false
  let .const c _ := (← whnf (← inferType v)).getAppFn | return false
  return (getStructureInfo? (← getEnv) c).isSome

/-- With hardly any registers left, everything that's needed after a call goes into one cell before it: `let kept := (a, b); …`, with `kept.1` for `a` and `kept.2` for `b` from there on.
That's one register for all of them. What came in as an argument stays in its register anyway. -/
def packing? (s : Now) (args : Array Expr) (spot : Spot) : MetaM (Option Expr) := do
  let .call := spot.todo | return none
  if spot.whole then return none
  withLocalDeclD `z (← inferType spot.e) fun z => do
    let rest := spot.fill z
    let held := s.has.filterMap fun | .value v _ _ false => some v | _ => none
    let closed := (s.has.toArray.flatMap fun | .value v .. => (s.partsInside v).filterMap fun p => if p.role == .linked then some p.v else none | _ => #[]).toList
    let mut later := #[]
    for v in held ++ closed do
      if v.isFVar && !args.contains v && !later.contains v && mentions v rest then unless ← neverAddress (← inferType v) do later := later.push v
    -- What came in as an argument stays in its register, with everything that's in there. That's still so if some of it came out for this call.
    let there := s.has.toArray.flatMap fun | .value v .. => if args.contains v then s.inside v else #[] | _ => #[]
    later := later.filter (!there.contains ·)
    -- What's in the cell of another one of them already stays there. Otherwise this would never end.
    let inside := later.flatMap s.inside
    later := later.filter (!inside.contains ·)
    -- And all that's in one cell takes only the register for that cell. If that one came in as an argument, it takes none.
    let keepers := s.keepers args rest
    let cell (v : Expr) : Expr := (keepers.find? fun c => c == v || (s.inside c).contains v).getD v
    later := later.filter fun v => !args.contains (cell v)
    let cells := later.foldl (init := #[]) fun out v => if out.contains (cell v) then out else out.push (cell v)
    if cells.size < 2 then return none
    unless ← later.allM fun v => return (← getLevel (← inferType v)).isEquiv 1 do return none
    let pair ← later.pop.foldrM (init := later.back!) fun a b => mkAppM ``Prod.mk #[a, b]
    let type ← inferType pair
    withLocalDeclD `kept type fun kept => do
      let mut parts := #[]
      let mut others := kept
      for _ in later.pop do
        parts := parts.push (← mkAppM ``Prod.fst #[others])
        others ← mkAppM ``Prod.snd #[others]
      -- What goes into the call is still as it was.
      let rest := (rest.replaceFVars later (parts.push others)).replaceFVar z spot.e
      return some (.letE `kept type pair (rest.abstract #[kept]) false)

/-- The proofs in `e` that got to know that a number is said in another way by now. -/
def turnedProofs (e : Expr) : MetaM (Array (Expr × Expr)) := do
  if (e.find? (·.isAppOf ``Eq.rec)).isNone then return #[]
  let found ← IO.mkRef #[]
  e.forEach' fun x => do
    unless x.isAppOf ``Eq.rec && !x.hasLooseBVars do return true
    if ← isProof x then
      unless (← found.get).any (·.2 == x) do found.modify (·.push (← instantiateMVars (← inferType x), x))
      return false
    return true
  found.get

/-- Each of those gets a name. Otherwise there'd be one more around it with each step, and Lean would go through all of them every time. -/
def Now.namingProofs (s : Now) (note : Expr → Expr → (Expr → MakeM Expr) → MakeM Expr) (k : Now → MakeM Expr) : MakeM Expr := do
  go (← turnedProofs s.cur).toList s
where go (l : List (Expr × Expr)) (s : Now) : MakeM Expr := match l with
  | [] => k s
  | (p, h) :: l => note p h fun h' => go l { s with cur := s.cur.replace fun x => if x == h then some h' else none }

/-! ### In parts

Everything that comes after an `if` is there once for each answer, and the longer a function is, the more each further step costs. So a function that would be too long comes in parts, and each of them is a function of its own. -/

/-- `e` as a call of a new function, which gets everything that `e` needs and does just that. If there's one already that does the same, it's that one. There's nothing if `e` needs something that no function can get.

**Math:** e = part(x₁, …, xₙ), by definition -/
partial def partOf? (root : Name) (s : Now) (e : Expr) : MetaM (Option Expr) := do
  -- A number that's in a register by now is an argument like any other, however it got there. The count only has a name for it.
  let word (x : Expr) : Bool := x.isFVar || x.isAppOf ``BitVec.toNat || x.isAppOf ``UInt64.ofBitVec
  if let some x := e.find? fun x => (x.isAppOfArity ``BitVec.toNat 2 || x.isAppOfArity ``UInt64.ofBitVec 1 || x.isAppOfArity ``UInt32.ofBitVec 1) && x.appArg!.isFVar || x.isAppOfArity ``Char.mk 2 && word (x.getArg! 0) then
    return ← withLocalDeclD `n (← inferType x) fun n => do
      let some e ← partOf? root s (e.replace fun y => if y == x then some n else none) | return none
      return some (e.replaceFVar n x)
  let here (x : Expr) : MetaM Bool := do return (s.knownFor x).isSome || s.isIn x || s.closed.any (·.2.v == x) || (← isNative (← inferType x))
  -- A name for something that's only there for the proofs, like a `let`, goes away first.
  let rec plain (e : Expr) : Nat → MetaM (Option Expr)
    | 0 => return none
    | n + 1 => do
      let e ← instantiateMVars e
      for x in (collectFVars {} e).fvarIds do
        let x := mkFVar x
        if x == libVar then return none
        if ← here x <||> isProof x then continue
        let some v ← x.fvarId!.getValue? | return none
        return ← plain (e.replaceFVar x v) n
      return some e
  let some e ← plain e 1000 | return none
  -- A proof that comes from outside is an argument too. Then it doesn't matter how long it is.
  let proofs ← IO.mkRef (#[] : Array (Expr × Expr))
  let outer ← getLCtx
  let found ← Meta.transform e (pre := fun x => do
    if x.isAtomic && !x.isFVar then return .continue
    unless ← isProof x do return .continue
    let t ← Core.betaReduce (← instantiateMVars (← inferType x))
    let inside (e : Expr) : Bool := (collectFVars {} e).fvarIds.any fun y => !outer.contains y && !(y.name == `LeanLean.proof)
    if inside x || inside t then return .continue
    unless (collectFVars {} t).fvarIds.size > 0 do return .done x
    let some t ← plain t 1000 | return .done x
    proofs.modify fun l => if l.any (·.1 == t) then l else l.push (t, x)
    return .done (mkApp (.const `LeanLean.proofOf []) t))
  let proofs ← proofs.get
  -- Everything that it needs, and for each of those first what its type speaks of.
  let mut xs : Array Expr := #[]
  let mut todo := ((collectFVars {} found).fvarIds.map mkFVar).toList
  let mut fuel := 1000
  while !todo.isEmpty do
    if fuel == 0 then return none
    fuel := fuel - 1
    let x := todo.head!
    if xs.contains x then todo := todo.tail!; continue
    let t ← instantiateMVars (← inferType x)
    let waits := ((collectFVars {} t).fvarIds.map mkFVar).filter (!xs.contains ·)
    if waits.any todo.contains && !(← waits.allM fun y => pure (y != x)) then return none
    for y in waits do unless ← here y <||> isProof y do return none
    if waits.isEmpty then xs := xs.push x; todo := todo.tail! else todo := waits.toList ++ todo
  -- Some of them are names for something that was worked out before. In the new function, they're arguments like all the others.
  let value ← withLocalDeclsD (← xs.mapIdxM fun i x => return (← x.fvarId!.getUserName, fun ys => return (← instantiateMVars (← inferType x)).replaceFVars (xs.extract 0 i) ys)) fun ys => do
    withLocalDeclsD (proofs.mapIdx fun i (t, _) => ((`h).appendIndexAfter (i + 1), fun _ => pure (t.replaceFVars xs ys))) fun hs => do
      let body := found.replace fun x => if x.isApp && x.appFn!.isConstOf `LeanLean.proofOf then (proofs.zip hs).findSome? fun ((t, _), h) => if t == x.appArg! then some h else none else none
      mkLambdaFVars (ys ++ hs) (body.replaceFVars xs ys)
  let args := xs ++ proofs.map (·.2)
  let value ← instantiateMVars value
  if value.hasFVar || value.hasMVar then return none
  if let some (_, name) := (partsMade.getState (← getEnv)).find? (·.1 == value) then return some (mkAppN (mkConst name) args)
  let mut i := 1
  while (← getEnv).contains (root ++ (`part).appendIndexAfter i) do i := i + 1
  let name := root ++ (`part).appendIndexAfter i
  let before ← getEnv
  try
    addDecl <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .regular (getMaxHeight before value + 1), safety := .safe }
    setEnv (← ofExcept (Lean.Compiler.setInlineAttribute (← getEnv) name .noinline))
    enableRealizationsForConst name
    modifyEnv (partsMade.addEntry · (value, name))
  catch ex =>
    if ex.isInterrupt then throw ex
    setEnv before
    return none
  return some (mkAppN (mkConst name) args)

/-- Does this step count? -/
def Todo.isStep : Todo → Bool
  | .done | .never _ | .again .. | .first .. | .aside | .limit | .made => false
  | _ => true

/-- How many steps a part takes. -/
def partSteps : Nat := 8
/-- A function that's more work than this comes in parts, see `Maker.work?`. -/
def mostInOne : Nat := 1500
/-- And so does one that's more work than this, if it also needs more registers than there are. Then everything that it has to keep goes to the stack, and that makes each step a lot longer. -/
def mostWithStack : Nat := 750
/-- If everything goes to the stack, and it's more work than this, it doesn't look any more if an old cell can be used again. -/
def mostReusing : Nat := 500

/-- Is it clear after the question in `e` which constructor comes out, whatever the answer is? -/
partial def comesClear (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let rec inner : Expr → Expr | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => inner b | e => e
  let e := inner e
  if e.isLit || isDecided e then return true
  let .const c _ := e.getAppFn | return false
  let args := e.getAppArgs
  if env.find? c matches some (.ctorInfo _) then return true
  if [``ite, ``dite].contains c && args.size == 5 then return (← comesClear args[3]!) && (← comesClear args[4]!)
  if c == ``askFor && args.size == 7 then return (← comesClear args[5]!) && (← comesClear args[6]!)
  if let some info ← getMatcherInfo? c then return args.size == info.arity && (← (List.range info.numAlts).allM fun i => comesClear args[info.getFirstAltPos + i]!)
  if let some i ← majorOf? c then return args.size > i + 1 && (← args[i + 1:].toArray.allM comesClear)
  return false

/-- How many questions there are in `e`, if it's worked out from numbers alone and the questions are only about them. -/
partial def onNumbers (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  let args := e.getAppArgs
  let rec inner : Expr → Expr | .lam _ _ b _ => inner b | e => e
  let rec asked (p : Expr) : MetaM Bool := do
    match p.getAppFnArgs with
    | (``Eq, #[t, a, b]) | (``Ne, #[t, a, b]) | (``LT.lt, #[t, _, a, b]) | (``LE.le, #[t, _, a, b]) | (``GT.gt, #[t, _, a, b]) | (``GE.ge, #[t, _, a, b]) =>
      return ((← isNative t) || (← whnfR t).isConstOf ``Nat) && (← isQuiet a) && (← isQuiet b)
    | (``Not, #[p]) => asked p
    | (``And, #[p, q]) | (``Or, #[p, q]) => asked p <&&> asked q
    | _ => return false
  unless e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 do return if ← isQuiet e then some 0 else none
  let (yes, no) := (inner args[3]!, inner args[4]!)
  if yes.hasLooseBVars || no.hasLooseBVars then return none
  unless ← asked args[1]! do return none
  let some m ← onNumbers yes | return none
  let some n ← onNumbers no | return none
  return some (m + n + 1)

/-- A piece of `fill e` with the spot in it. -/
structure Around where
  e     : Expr
  fill  : Expr → Expr
  /-- Does what's around it only look which constructor this is? -/
  looks : Bool
  /-- And is there more than one way to go on from there? -/
  asks  : Bool := false
  deriving Inhabited

/-- Every piece with the spot in it, from the outside to the inside. The spot itself is the last one. -/
partial def piecesAround (spot : Spot) : MetaM (Array Around) := do
  let env ← getEnv
  withLocalDeclD `z (← inferType spot.e) fun z => do
    let rec path (e : Expr) (out : Array Around) (fill : Expr → Expr) : MetaM (Array Around) := do
      if e == z then return out
      match e with
      | .letE n t v b nd => if mentions z t || mentions z b then return #[] else
        let fill := fun x => fill (.letE n t x b nd)
        path v (out.push { e := v, fill, looks := false }) fill
      | .mdata _ b => path b out fill
      | .proj c i b => let fill := fun x => fill (.proj c i x); path b (out.push { e := b, fill, looks := true }) fill
      | .app .. =>
        let args := e.getAppArgs
        if mentions z e.getAppFn then return #[]
        let is := (Array.range args.size).filter fun i => mentions z args[i]!
        let some i := is[0]? | return #[]
        let (looks, asks) ← match e.getAppFn.constName? with
          | some c => do
            if [``ite, ``dite].contains c then pure (i == 1 || i == 2, true)
            else if c == ``askFor then pure (i == 3 || i == 4, true)
            else if let some info ← getMatcherInfo? c then pure (i ≥ info.getFirstDiscrPos && i < info.getFirstAltPos, info.numAlts > 1)
            else if let some j ← majorOf? c then pure (i == j, match env.find? c.getPrefix with | some (.inductInfo t) => t.ctors.length > 1 | _ => false)
            else pure ((env.getProjectionFnInfo? c).isSome, false)
          | none => pure (false, false)
        if is.size > 1 then return if looks then out.push { e, fill, looks, asks } else #[]
        let fill := fun x => fill (mkAppN e.getAppFn (args.set! i x))
        path args[i]! (out.push { e := args[i]!, fill, looks, asks := looks && asks }) fill
      | _ => return #[]
    let c := spot.fill z
    return (← path c #[{ e := c, fill := id, looks := false }] id).map fun a => { a with e := a.e.replaceFVar z spot.e }

/-- A piece of what's still to do that a function of its own can work out, from a question in `e`. If the answer only says which way a `match` around it goes, that's the whole `match`. `asks` says whether the machine asks it right now. -/
def aroundOf (spot : Spot) (asks : Bool) (pieces : Array Around) : MetaM (Option (Expr × (Expr → Expr))) := do
  -- If what it asks takes some steps first, it begins before those.
  for i in [1:pieces.size] do
    if pieces[i]!.asks then
      let q := pieces[i - 1]!
      if i > 1 then return ← clear pieces[:i].toArray q
  if asks then clear pieces { spot with looks := false } else return none
where
  clear (pieces : Array Around) (q : Around) : MetaM (Option (Expr × (Expr → Expr))) := do
    unless ← comesClear q.e do return some (q.e, q.fill)
    let some a := pieces.reverse.find? (!·.looks) | return some (q.e, q.fill)
    return some (a.e, a.fill)

/-- If some of the numbers in the question of `e` are there already, this puts back what they were worked out from, with the proof that it's the same. A part starts from the beginning, and then it knows what the
answer says. -/
def beforeIt (s : Now) (e : Expr) (fill : Expr → Expr) : MetaM (Expr × Option Expr) := do
  let some x := e.find? (·.isAppOfArity ``askFor 7) | return (e, none)
  let args := x.getAppArgs
  let (p, q) := (args[1]!, args[3]!)
  if p == q || x.hasLooseBVars then return (e, none)
  let (q', is) ← s.before q
  let is ← if ← isDefEq q' p then pure is else do
    let (p', now) ← s.after p
    unless ← isDefEq q' p' do return (e, none)
    mkEqTrans (← mkEqSymm now) is
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return (e, none)
  let same := mkAppN (mkConst ``askFor_before x.getAppFn.constLevels!) #[args[0]!, p, q, args[2]!, args[4]!, args[5]!, args[6]!, inst, is]
  let some (_, _, x') := (← inferType same).eq? | return (e, none)
  let put (z : Expr) : Expr := e.replace fun y => if y == x then some z else none
  let all ← withLocalDeclD `z (← inferType x) fun z => mkLambdaFVars #[z] (fill (put z))
  unless ← isTypeCorrect all do return (e, none)
  return (put x', some (← mkCongrArg all same))

/-- How many steps it takes to make `e`, if that's only constructors with numbers, texts and things that are there. -/
partial def toMake? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if e.isFVar then return some 0
  if e.isLit || (numeral? e).isSome then return some 1
  let .const c _ := e.getAppFn | return none
  if isPart (← getEnv) c then return some 1
  let some (.ctorInfo info) := (← getEnv).find? c | return none
  if info.numFields == 0 then return some 0
  let mut all := 1
  for a in e.getAppArgs[info.numParams:] do
    if ← (isProof a <||> (isType a : MetaM Bool)) then continue
    let some n ← toMake? a | return none
    all := all + n
  return some all

/-- A piece of a large value that's all written out, like the end of a long list: one that takes up to `most` steps. With a function of its own for each such piece, nobody has to hold all of the value at once. -/
partial def ofLarge? (e : Expr) (most : Nat) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then return (← ofLarge? v most) <|> (← ofLarge? b most)
  unless e.isApp do return none
  if let some n ← if e.hasLooseBVars then pure none else toMake? e then
    if n ≤ most then return none
    let mut best : Option (Nat × Expr) := none
    for a in e.getAppArgs do
      let some n ← (try toMake? a catch _ => pure none) | continue
      if n > most then return ← ofLarge? a most
      if n > (best.elim (most / 2) (·.1)) then best := some (n, a)
    return best.map (·.2)
  for a in e.getAppArgs do if let some a ← (if a.isApp then ofLarge? a most else pure none) then return some a
  return none

/-- What's still to do, with a part of it as a function of its own, if this is a place for that. If that's not the same by definition, there's a proof too. -/
def parting? (s : Now) (spot : Spot) : MakeM (Option (Expr × Option Expr)) := do
  let m ← read
  unless m.way.parts && !m.isNew && !m.onRefs do return none
  let ours := (#[m.what] ++ m.mates.map (·.what)).filterMap (·.getLambdaBody.getAppFn.constName?)
  let calls (e : Expr) : Bool := (e.find? fun x => x.isConst && ours.contains x.constName!).isSome
  let asks ← match spot.todo with
    | .ask .. => pure true
    | .look v => match (← whnf (← inferType v)).getAppFn.constName?.bind (← getEnv).find? with
      | some (.inductInfo i) => pure (i.ctors.length > 1)
      | _ => pure false
    | _ => pure false
  let env ← getEnv
  if s.cur.getAppFn.constName?.any (isPart env) then return none
  -- Something that's kept next to a value has a proof with it, and that's about how it gets worked out.
  if (s.cur.find? (·.isAppOf ``withKept)).isSome then return none
  let isData (e : Expr) : MetaM Bool := do
    let t ← inferType e
    return !(← whnf t).isSort && (← mattersFor t) != .gone && !(← whnf t).isForall
  let hasPart (e : Expr) : Bool := e.getAppFn.constName?.any (isPart env)
  if let some e ← ofLarge? s.cur (partSteps + 2) then if let some new ← partOf? m.root s e then
    return some (s.cur.replace fun x => if x == e then some new else none, none)
  let pieces ← if asks || spot.todo.isStep then piecesAround spot else pure #[]
  -- From numbers to a number: the machine does that with a few instructions, and it needs no pool.
  let onlyNumbers (e : Expr) : MetaM Bool := do
    let native (e : Expr) : MetaM Bool := do return (← isNative (← inferType e)) || (← isProof e)
    return (← native e) && (← (collectFVars {} e).fvarIds.allM fun x => native (mkFVar x))
  if !spot.whole then if let some (e, fill) ← aroundOf spot asks pieces then
    -- A question in the middle: everything after it would be there once for each answer.
    let (e, back?) ← beforeIt s e fill
    let type ← withoutId (← inferType e)
    if e != s.cur && !hasPart e then if ← isData e then
      if !calls e then
        -- From numbers to a number: that needs no pool.
        let new? ← if (← isNative type) && !type.isConstOf ``Nat && isPure s e then (if (← onNumbers e).isSome then some <$> asideOf (mkApp2 (mkConst ``byItself) type e) else pure none) else partOf? m.root s e
        if let some new := new? then
          -- The count says what a number is, and not which register it's in. So that's how the function gets it.
          let mut args := new.getAppArgs
          let mut same? := back?
          for i in [0:args.size] do
            let u := args[i]!
            unless u.isFVar && (e.find? fun x => x.isAppOfArity ``BitVec.toNat 2 && x.appArg! == u).isSome do continue
            let u' := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) u)
            let around := .lam `n wordType (fill (mkAppN new.getAppFn (args.set! i (.bvar 0)))) .default
            args := args.set! i u'
            let same ← mkEqSymm (← mkCongrArg around (mkApp (mkConst ``its_own) u))
            same? := some (← match same? with | none => pure same | some h => mkEqTrans h same)
          let cur := fill (mkAppN new.getAppFn args)
          if ← makesSense cur then return some (cur, same?)
      if !calls (fill (.sort .zero)) then
        if let some f ← (withLocalDeclD `z type fun z => do
          let s' := { s with known := { v := z, word := wordIs 0, type, free := false } :: s.known }
          if ← onlyNumbers (fill z) then return none
          let some rest ← partOf? m.root s' (fill z) | return none
          return some (← mkLambdaFVars #[z] rest) : MetaM (Option Expr)) then return some (f.beta #[e], back?)
  if s.steps < partSteps || !spot.todo.isStep || spot.whole && spot.todo matches .call || calls s.cur then return none
  -- It would be a part of hardly anything.
  if (← toMake? s.cur).any (· ≤ 2) || (← onlyNumbers s.cur) then return none
  return (← partOf? m.root s s.cur).map (·, none)

/-- **One step after the other**, until the answer is there. -/
partial def running (s : Now) : MakeM Expr := withReader (fun m => { m with goOn? := some fun s => (running s).run m }) do
  let s := s.byName
  worldApart s.cur fun cur? => do
  if let some cur := cur? then return ← running { s with cur }
  s.namingProofs noting fun s => do
  let m ← read
  let s ← if m.way.packs then pure s else s.forgets
  let spot ← (← find s s.cur true).once
  if m.way.packs then if let some cur ← packing? s m.args spot then return ← running (← s.swap (← inferType s.cur) id s.cur cur none)
  if let .again e same? _ means? := spot.todo then
    let now ← s.swap (← inferType spot.e) spot.fill spot.e e same?
    -- What came apart everywhere came apart in the count too, so there's nothing to say about before.
    let said := if spot.everywhere then s.said else now.said
    return ← running { now with said := means?.toList ++ said, whole := spot.apart e same? ++ s.whole, onTheWay := ← s.stepping spot.e e same? }
  if let .first p h go := spot.todo then
    return ← noting p h fun fact => do
      let (e, same) ← go fact
      let items := if e.isAppOf ``itemIn then (spot.e, e, same) :: s.items else s.items
      running { (← s.swap (← inferType spot.e) spot.fill spot.e e (some same)) with said := s.said, items, onTheWay := ← s.stepping spot.e e same }
  if let some (cur, same?) ← parting? s spot then return ← running { (← s.swap (← inferType s.cur) id s.cur cur same?) with steps := 0 }
  noting (← sameFor s.cur) s.same fun same => do
    let s := { s with same }
    -- What this step works with may still be in a cell. Then that comes first. As long as nothing needs it, it stays there: that's one register for the whole cell.
    let about := spot.about s
    let inCell ← s.inCell? about
    let unwanted := s.unwanted m.args inCell.isNone
    -- If it's too much already, there's no need to write the rest of it this way. What a call uses up is in its arguments then, and only the rest has to stay somewhere.
    let isCall := spot.todo matches .call
    let rest := spot.fill (mkConst ``Nat.zero)
    let words := (← s.has.filterMapM fun h => match h with
      -- What's never an address and nobody needs isn't in a register, so with the last way it doesn't count.
      | .value v w _ free => return if isCall && (spot.whole || !(← s.wants v rest)) || m.way.packs && free && !(← s.wants v s.cur) then none else some w
      | .room a .. => return some a
      | .store _ => return none).eraseDups
    let held := words.countP (!m.params.contains ·)
    let room := m.way.regs (← m.params.filterM fun x => do let t ← inferType x; return t.isConstOf ``LeanLean.Word || (← isNative t)).size
    if (if m.way.packs then held > room else held ≥ room) then throw (.internal needsFewer)
    -- With few registers left, what nobody needs goes first, before the next cell gets opened.
    -- Only a question about something that's in a register comes before that. The answer to it needs no register any more after that.
    let first := !m.way.early && spot.todo matches .ask .. && inCell.isNone
    let unwanted (h : Has) : MetaM Bool := pure !first <&&> unwanted h
    let unused ← s.has.filterMapM fun h => match h with | .value v .. => return if ← unwanted h then some v else none | _ => return none
    if !m.way.early && !unused.isEmpty then return ← dropAll (← s.itself) (fun h => unused.any (h.isFor ·)) running
    if let some (k, p) := inCell then
      -- Is there enough of the stack for this call? With few registers left, that comes before its arguments come out of their cells.
      if let (false, .call, false, some spare) := (m.way.early, spot.todo, s.paid?.isSome, m.spare?) then
        let (what, args) ← splitCall s spot.e
        let mine := (m.mate? what).isSome
        let asks ← if mine then pure !spot.whole else pure (← m.lowFor what args).spare
        if asks then return ← affording s spare fun s _ => running s
      if s.has.any (s.spare k.v about m.args) then return ← dropAll (← s.itself) (s.spare k.v about m.args) running
      if p.role.isInside then if !(← isOnly k.type) then
        if let some n ← roomAhead? s spot room then return ← (← s.itself).spends n fun s => withRoom s n fun s => running { s with ahead := true }
        return ← loading s k.v p running
      let small ← pure !(← isOnly k.type) <&&> neverAddress (← inferType p.v)
      if small && spot.looks then return ← peeking s k.v p running
      -- With few registers left, a question about one thing gets a copy of just that one, and the rest of the cell stays where it is. With hardly any, everything does.
      if !m.way.early && !(← isOnly k.type) && (m.way.packs || (← spot.copies)) then return ← gettingAt s k.v running p
      return ← gettingAt s k.v running
    let s ← s.itself
    -- Letting go of something is a call too. With all the numbers for a new cell on hand, that waits until they're in it.
    dropAll s (fun h => !s.ahead && unused.any (h.isFor ·)) fun s => do
      let before := s
      let s := { s with steps := s.steps + if spot.todo.isStep then 1 else 0 }
      match spot.todo with
      | .again .. | .first .. => throwError "that's done already"
      | .size v => sizing s spot v running
      | .short v => shortening s v running
      | .text => reading s spot running
      | .step => stepRef s spot running
      | .row => rowStep s spot running
      | .made =>
        let some (α, make, fill) := makeIn? s.cur | throwError "I lost the 'make'."
        let cur := fill (mkApp3 (mkConst ``Asks.done) (mkNatLit 64) α make.appArg!)
        let a ← s.makes make fill
        let b ← mkAppM ``Asks.Toward.yes #[a]
        running { s with cur, same := saying (← sameFor cur) b }
      -- Any answer will do here. This is the shortest one.
      | .never h =>
        let r := mkApp2 (mkConst ``Prod [0, 0]) wordType poolType
        let p ← giveUp.givesFor
        let it := mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, wordIs 0, s.P]
        return mkApp4 (mkConst ``Subtype.mk [1]) r p it (mkApp2 (mkConst ``False.elim [0]) (p.beta #[it]) h)
      | .done =>
        unless spot.whole do throwError "I don't know what to do with this:{indentExpr spot.e}"
        let left (s : Now) : MakeM Expr := do byNumbers (← leOf (ghostOut natType m.b) (← addOf (← s.left) (ghostOut natType m.n)))
        if m.onRefs then
          let (``Doing.now, #[_, v, S]) := s.cur.getAppFnArgs | throwError "I don't know what to do with this:{indentExpr s.cur}"
          return ← gathering s [v] (fun _ => return false) fun s => do
            let s ← s.fronts [0, ← s.storeAt]
            let .value _ w _ _ :: _ := s.has | throwError "I lost the answer."
            callingOther.dropRest s 2 fun s => do
              let r := mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, w, s.P]
              return mkApp4 (mkConst ``Subtype.mk [1]) (mkApp2 (mkConst ``Prod [0, 0]) wordType poolType) (← giveUp.givesFor) r
                (← mkAppOptM ``GivesOn.done #[m.way.layout, m.way.C, m.desk, w, m.tail, m.answer, m.made.appArg!, ghostOut m.yType m.y, v, S, ghostOut natType m.b, ghostOut natType m.n, s.P, s.fine, s.same, ← left s])
        let answer (r h : Expr) : MakeM Expr := return mkApp4 (mkConst ``Subtype.mk [1]) (mkApp2 (mkConst ``Prod [0, 0]) wordType poolType) (← giveUp.givesFor) r h
        if s.cur.isAppOf ``Asks.fail then
          return ← dropAll s (fun _ => true) fun s => do
            answer (mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, wordIs 0, s.P]) (← mkAppOptM ``GivesNew.fail
              #[m.way.layout, m.way.C, m.desk, m.tail, m.answer, m.made, ghostOut m.yType m.y, none, ghostOut natType m.b, ghostOut natType m.n, s.P, s.fine, s.same, ← left s])
        let v := if m.isNew then s.cur.appArg! else s.cur
        gathering s [v] (fun _ => return false) fun s => do
          let .value _ w _ _ :: _ := s.has | throwError "I lost the answer."
          callingOther.dropRest s 1 fun s => do
            let left ← left s
            let r := mkAppN (mkConst ``Prod.mk [0, 0]) #[wordType, poolType, w, s.P]
            unless m.isNew do return ← answer r (← mkAppM ``Gives.done #[s.fine, s.same, left])
            answer r (← mkAppOptM ``GivesNew.done #[m.way.layout, m.way.C, m.desk, m.tail, w, m.answer, m.made, ghostOut m.yType m.y, v,
              ghostOut natType m.b, ghostOut natType m.n, s.P, s.fine, s.same, left])
      | .look v => looking s v running
      | .unbox v | .bit v => unboxing s spot v running
      | .bind => binding s spot running
      | .box => boxing s spot running
      | .world => worldNow s spot running
      | .close => closing s spot running
      | .closed v => closedNow s spot v running
      | .alloc =>
        -- Something of the same size may still be closed, and only its parts are needed. Opening it first may give its cell for this one.
        if let some v ← sameSize? s (withoutKept spot.e).1 then return ← gettingAt before v running
        making s spot running
      | .aside => running (← s.swap (← inferType spot.e) spot.fill spot.e (← asideOf spot.e) none)
      | .limit => noting (← ltOf (← s.left) (mkNatLit tooMuch)) (← mkAppM ``Piece.left_lt #[s.bytes, m.desk]) fun _ => giveUp s
      | .call => if (← isOnRefs spot.e) then callingOnRefs s spot running else callingOther s spot running
      | .ask p inst yes no =>
        let type ← withoutId (← inferType spot.e)
        let go (is : Bool) (f : Expr → MetaM (Expr × Option Expr)) (h : Expr) : MakeM Expr := s.answered p is h fun s => do
          let (e, same?) ← f h
          running { (← s.swap type spot.fill spot.e e same?) with said := s.said, onTheWay := ← s.stepping spot.e e same? }
        let some (q, is) ← onWords s p | deciding p inst (go true yes) (go false no)
        -- The words are what's asked about. What that says about the numbers is worth a note too.
        decidingWord q (fun h => noting p (mkApp4 (mkConst ``Iff.mpr) p q is h) (go true yes)) (fun h => do noting (mkNot p) (← mkAppM ``mt #[mkApp3 (mkConst ``Iff.mp) p q is, h]) (go false no))

where
  sameSize? (s : Now) (e : Expr) : MakeM (Option Expr) := do
    let m ← read
    unless m.way.early do return none
    let some c := e.getAppFn.constName? | return none
    let some (.ctorInfo info) := (← getEnv).find? c | return none
    if (← onlyField? info.induct).isSome then return none
    let kinds := (← rolesInCell c).toList.filterMap Role.kind?
    if kinds.isEmpty then return none
    let n ← m.way.room kinds
    if s.has.any fun h => match h with | .room _ k _ => k == n | _ => false then return none
    for k in s.known do
      let some (_, _, parts) := k.now? | continue
      if k.free || k.real?.isNone || mentions k.v s.cur then continue
      unless s.has.any (fun | .value v .. => v == k.v | _ => false) && parts.any (fun p => !p.got && mentions p.v s.cur && !(s.has.any (·.isFor p.v))) do continue
      if (← m.way.room (parts.toList.filterMap (·.role.kind?))) == n then return some k.v
    return none

/-! ## How much room it can need -/

/-- `f.room`: it goes through `f` in the same steps as `running`, but all it does is count. Each cell that `f` makes counts, also if there's an empty one to use, because whether there is one depends on
who else has the values that came in. The numbers and values keep the names that they have in `f`. -/
partial def costing (s : Now) : MakeM Expr := do
  let s := s.byName
  worldApart s.cur fun cur? => do
  if let some cur := cur? then return ← costing { s with cur }
  s.namingProofs noting fun s => do
  let m ← read
  let s ← if m.way.packs then pure s else s.forgets
  let spot ← (← find s s.cur true).once
  let put (e : Expr) (s : Now := s) : Now := { s with cur := spot.fill e }
  -- Something else goes there, which is the same. A proof about it goes along.
  let turned (e : Expr) (same? : Option Expr) (s : Now) : MetaM Now := do
    let some h := same? | return put e s
    unless ← hasProofAbout spot.e s.cur do return put e s
    let some F ← spot.changing (← inferType spot.e) | return put e s
    return { s with cur := F.beta #[e, h] }
  if m.way.packs then if let some cur ← packing? s m.args spot then return ← costing { s with cur }
  if let .again e same? _ means? := spot.todo then
    let type ← withoutId (← inferType spot.e)
    let said ← if spot.everywhere then pure s.said else s.renamed type spot.e e same?
    -- A proof about what stood there, like the one that something is short enough, has to be about the new one then.
    let proved ← if same?.isSome then hasProofAbout spot.e s.cur else pure false
    let s := put e { s with said := means?.toList ++ said, whole := spot.apart e same? ++ s.whole, onTheWay := ← s.stepping spot.e e same? }
    -- A name may have to go, just as in `Now.swap`. If a structure came apart everywhere, there can be a proof about it anywhere. And a number can have a proof with it that it's below a limit, which has to be about the new number then, because it can stay in the count.
    let some h := same? | return ← costing s
    -- The same goes for one side of `match h : n with …`, which asks for a proof about `n`.
    let still (x : Expr) : Bool := type.isConstOf ``Nat && x == spot.e
    unless spot.everywhere || proved || (s.cur.find? fun e => e.isLet || e.isAppOf ``Fin.mk || e.isAppOf ``BitVec.ofNatLT || still e).isSome do return ← costing s
    return ← costing { s with cur := (← spot.changing type).elim s.cur (·.beta #[e, h]) }
  if let .first p h go := spot.todo then return ← withLocalDeclD `fact p fun fact => do
    let (e, same) ← go fact
    let s := { s with onTheWay := ← s.stepping spot.e e same }
    let s := if e.isAppOf ``itemIn then { s with items := (spot.e, e, same) :: s.items } else s
    return (← instantiateMVars (← costing (← turned e (some same) s))).replaceFVar fact h
  if let some (cur, _) ← parting? s spot then return ← costing { s with cur, steps := 0 }
  let clean (s : Now) (ready : Bool := true) : MetaM Now := do
    return { s with has := ← s.has.filterM fun h => match h with | .value .. => return !(← s.unwanted m.args ready h) | _ => return false }
  let s ← if m.way.early then pure s else clean s (← s.inCell? (spot.about s)).isNone
  if let some (k, p) ← s.inCell? (spot.about s) then
    let s := { s with has := s.has.filter (!s.spare k.v (spot.about s) m.args ·) }
    if p.role.isInside then if !(← isOnly k.type) then return ← costing (got s k.v p.v)
    if (← neverAddress (← inferType p.v)) && spot.looks then return ← costing (← have_ s p.v true)
    if !m.way.early && !(← isOnly k.type) && (m.way.packs || (← spot.copies)) then return ← costing (← have_ s p.v false)
    return ← costing (← opened s k.v)
  let s ← clean s
  let s := { s with steps := s.steps + if spot.todo.isStep then 1 else 0 }
  if spot.todo.isStep then if let some work := m.work? then
    let now := (← getLCtx).foldl (fun n d => if d.isImplementationDetail then n else n + 1) 0
    work.modify (· + now)
    if let some most := m.most? then if (← work.get) > most then throw (.internal needsParts)
  let named (e : Expr) (free : Bool) (k : Expr → Now → MakeM Expr) (s := s) : MakeM Expr := do
    imagining `v (← inferType e) e fun v => do
      notingSizes v e (saying (← mkEq v e) (← mkEqRefl e)) do
        let s := put v s
        k v (← have_ (← if s.packs then clean s else pure s) v free)
  let asked (p inst : Expr) (yes no : Expr → MetaM (Expr × Option Expr)) : MakeM Expr := do
    -- Whoever reads this doesn't have to know how the machine asks.
    let asks := p
    let (p, inst, is?) ← (do
      let special (e : Expr) : Bool := (e.find? fun x => [``natLess, ``natSame, ``intLess, ``intSame].any (x.isAppOf ·)).isSome
      unless special p || s.said.any (fun (old, new, _) => special old && !special new && (p.find? (· == new)).isSome) do return (p, inst, none)
      let (p', is) ← s.before p
      return (p', ← synthInstance (mkApp (mkConst ``Decidable) p'), some is) : MetaM (Expr × Expr × Option Expr))
    let was (yes : Bool) (h : Expr) : MetaM Expr := do
      let some is := is? | return h
      if yes then return mkApp4 (mkConst ``Eq.mp [0]) p asks is h
      return mkApp4 (mkConst ``Eq.mp [0]) (mkNot p) (mkNot asks) (← mkCongrArg (mkConst ``Not) is) h
    let side (p : Expr) (f : Expr → MetaM (Expr × Option Expr)) : MakeM (Expr × Bool) := withLocalDeclD `h p fun h => do
      let (now, same?) ← f h
      let body ← costing (← turned now same? { s with onTheWay := ← s.stepping spot.e now same? })
      let body ← instantiateMVars body
      return (← mkLambdaFVars #[h] body, mentions h (← withoutProofs body))
    let (a, a?) ← side p fun h => do yes (← was true h)
    let (b, b?) ← side (mkNot p) fun h => do no (← was false h)
    if a? || b? then throwError "So far I can't count how much room this needs, because it uses the answer to a question as a proof:{indentExpr p}"
    return mkApp5 (mkConst ``dite [1]) natType p inst a b
  -- A number that's in a register from here on.
  let number (e : Expr) (free : Bool) (fill : Expr → Expr) : MakeM Expr := do
    let type ← withoutId (← inferType e)
    withLocalDeclD `n type fun n => do
      withLocalDeclD `is (← mkEq e n) fun is => do
        -- There may be a proof about it in there. It gets to know why it's the same.
        let cur := fill n
        let cur ← if ← makesSense cur then pure cur else forEveryNamed e n is cur
        let s := { s with cur, said := (e, n, is) :: s.said }
        let go : MakeM Expr := costing s
        let body ← if !type.isConstOf ``Nat || free then go else do
          let p ← goesInWord n
          if (← byNumbers? p).isSome then go else
            let rest ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← instantiateMVars (← go))
            pure <| mkApp5 (mkConst ``dite [1]) natType p (← synthInstance (mkApp (mkConst ``Decidable) p)) rest (.lam `h (mkNot p) (mkNatLit tooMuch) .default)
        return (← instantiateMVars body).replaceFVars #[n, is] #[e, ← mkEqRefl e]
  -- What comes of a step with references can decide how much the rest needs.
  let went (s : Now) : MakeM Expr := do
    let β := (← whnfR (← inferType spot.e)).appArg!
    withLocalDeclD (nameIn spot) β fun x => withLocalDeclD `S storeType fun S => do
      let body ← instantiateMVars (← costing (← have_ (put (mkApp3 (mkConst ``Doing.now) β x S) s) x (← neverAddress β)))
      if !(mentions x body || mentions S body || (body.find? (·.isConstOf ``Course.room)).isSome) then return body
      return mkApp3 (mkConst ``Course.room) β spot.e (← mkLambdaFVars #[x, S] body)
  match spot.todo with
  | .again .. | .first .. => throwError "that's done already"
  | .step =>
    let rest ← went s
    unless spot.e.isAppOf ``Store.new? do return rest
    let n ← m.way.refRoom
    plus (mkNatLit n) rest
  | .size _ => do assuming (← below spot.e 61) (number spot.e true spot.fill)
  | .short v => do assuming (← below (← mkAppM ``Array.size #[v]) 61) (costing { s with sized := v :: s.sized })
  | .text =>
    unless (← withoutId (← inferType spot.e)).isConstOf ``Nat do return ← number spot.e true spot.fill
    if let (``afterAt, #[t, i]) := spot.e.getAppFnArgs then
      let near := mkApp2 (mkConst ``after_near) t i
      return ← knowing (← inferType near) near (number spot.e false spot.fill)
    assuming (← below spot.e 63) (number spot.e true spot.fill)
  | .row =>
    let more ← named spot.e (← neverAddress (← inferType spot.e)) fun _ s => costing s
    match ← rowNeedFor m.way spot.e with
    | some need => plus need more
    | none => return more
  | .done | .never _ => return mkNatLit 0
  | .made => costing (put (mkApp3 (mkConst ``Asks.done) (mkNatLit 64) spot.e.appFn!.appArg! spot.e.appArg!))
  | .look v => choosing_ s v
  | .unbox v =>
    let type ← withoutId (← inferType v)
    if type.isConstOf ``Bool then if ← hasProofAbout v s.cur then
      let is (b : Name) (h : Expr) : MetaM (Expr × Option Expr) := do
        let new := spot.e.replaceFVar v (mkConst b)
        -- If the type changes too, like for the answer to a question about it, there's no equation.
        unless ← pure !(mentions v (← inferType spot.e)) <&&> hasProofAbout spot.e s.cur do return (new, none)
        let h ← if b == ``true then pure h else mkAppM ``Bool.eq_false_of_ne_true #[h]
        -- `v` can be a name for something, so another one takes its place.
        let f ← withLocalDeclD `b (mkConst ``Bool) fun b => do mkLambdaFVars #[b] (spot.e.replaceFVar v b)
        return (new, some (← mkCongrArg f h))
      return ← asked (eqOf type v (mkConst ``true)) (mkApp2 (mkConst ``instDecidableEqBool) v (mkConst ``true)) (is ``true) (is ``false)
    number v (!type.isConstOf ``Nat) fun z => spot.fill (spot.e.replaceFVar v z)
  | .bind | .bit _ => number spot.e false spot.fill
  | .box =>
    let type ← withoutId (← inferType spot.e)
    if !isSmall spot.e then if type.isConstOf ``Nat || type.isConstOf ``UInt64 || isAlongType type then return ← number spot.e false spot.fill
    if type.isConstOf ``Int then return ← named spot.e false fun _ s => costing s
    if type.isConstOf ``Nat || (← neverAddress type) then return ← named spot.e true fun _ s => costing s
    plus (mkNatLit (← m.way.room [.inside 8])) (← named spot.e false fun _ s => costing s)
  | .alloc =>
    let (e, ks) := withoutKept spot.e
    let some (.ctorInfo c) := e.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
    let first ← ks.mapM fun k => do return (← roleOf (k.getArg! 1), k.getArg! 4)
    if let some only ← onlyField? c.induct then
      let x := e.getAppArgs[c.numParams + only]!
      return ← named e ((s.knownFor x).any (·.free)) fun _ s => costing s
    let kinds := (first.map (·.1) ++ (← rolesOf c.name)).toList.filterMap Role.kind?
    if kinds.isEmpty then
      return ← named e true fun v s => do
        let is := saying (← mkEq v e) (← mkEqRefl e)
        costing { s with known := s.known.map fun k => if k.v == v then { k with now? := some (e, is, #[]) } else k }
    plus (mkNatLit (← m.way.room kinds)) (← named e false fun _ s => do
      unless m.way.packs do return ← costing s
      let there := first ++ (← ((← rolesOf c.name).zip e.getAppArgs[c.numParams:].toArray).mapM fun (r, x) => do return (r, ← inCell r x)).filter (·.1 != .gone)
      -- What went in there isn't in a register any more, unless it's needed itself.
      let s := { s with has := s.has.filter fun h => match h with | .value v .. => !(there.any (·.2 == v)) || mentions v s.cur | _ => true }
      costing (← s.madeOf e (there.zipIdx.map fun ((r, x), j) => { v := x, role := r, offset := 0, place := j, hidden? := ks[j]?.map fun k => mkApp (k.getArg! 3) e })))
  | .close =>
    let (f, env) ← liftOf m.root s spot.e
    m.place (← m.lowFor (← liftWhat f) #[])
    imagining `a natType (mkNatLit 0) fun a => do
      let e ← closureOf f a env
      let s ← have_ (put e) a true
      costing { s with lifted := (a, spot.e, f, default) :: s.lifted }
  | .closed v => named (← s.liftIn v).1 false fun _ s => costing s
  | .aside => costing (put (← asideOf spot.e))
  | .limit => return mkNatLit tooMuch
  | .world => named spot.e true fun _ s => costing s
  | .call =>
    let (what, args) ← splitCall s spot.e
    let mate? := m.mate? what
    let mine := mate?.isSome
    let low? ← if mine then pure none else some <$> m.lowFor what args
    if let some low := low? then if low.home then m.place low
    let spares := low?.elim m.spare?.isSome (·.spare)
    if spares && m.spare?.isNone then throw (.internal needsSpare)
    if mine && !spot.whole && !spares then m.sinks
    let go (s : Now) (spare : Array Expr) : MakeM Expr := do
      let first ← match low? with
        | none => do
          let some mate := mate? | throwError "I lost a function."
          let (some measure, some own) := (mate.measure?, m.measure?) | throwError "I can't see why this ends:{indentExpr spot.e}"
          let p ← ltOf (measure.beta args) (own.beta m.args)
          let some h ← s.smaller? p m.assumed | throwError "I can't see that this gets smaller:{indentExpr (measure.beta args)}\n{(← mkFreshExprMVar p).mvarId!}"
          pure (mkApp (mkAppN mate.self (args ++ spare)) h)
        | some low => do
          let some need := low.need? | throwError "I don't know how much room this needs:{indentExpr what}"
          pure (need.beta (args ++ spare))
      if spot.whole then return first
      if ← isOnRefs spot.e then return ← plus first (← went s)
      plus first (← named spot.e (← neverAddress (← inferType spot.e)) (fun _ s => costing s) s)
    let some spare := (if spares then m.spare? else none) | return ← go s #[]
    -- What comes last goes on in the same place, so it takes nothing off.
    if mine && spot.whole then return ← go s #[spare]
    let left ← spending spare (mkConst ``True.intro)
    if s.paid?.isSome then return ← go s #[left]
    let p ← affordable spare
    let rest ← withLocalDeclD `h p fun h => do mkLambdaFVars #[h] (← instantiateMVars (← go { s with paid? := some h } #[left]))
    return mkApp5 (mkConst ``dite [1]) natType p (← synthInstance (mkApp (mkConst ``Decidable) p)) rest (.lam `h (mkNot p) (mkNatLit tooMuch) .default)
  | .ask p inst yes no => asked p inst yes no
where
  /-- The name that the function has for what comes of the next step. -/
  nameIn (spot : Spot) : Name :=
    let z := Expr.fvar ⟨`LeanLean.next⟩
    match (spot.fill z).find? fun e => e.isAppOfArity ``Doing.next 4 && e.getArg! 2 == z with
    | some e => match e.appArg! with | .lam n .. => n.eraseMacroScopes | _ => `x
    | none => `x
  /-- Go on, knowing something that only holds because of the pool. It can decide which way to go, but it can't be a part of the count. -/
  assuming (p : Expr) (k : MakeM Expr) : MakeM Expr := do
    withLocalDeclD `small p fun h => do
      let body ← instantiateMVars (← withReader (fun m => { m with assumed := m.assumed.push h }) k)
      if mentions h body then throwError "So far I can't count how much room this needs, because that depends on how long something can be:{indentExpr p}"
      return body
  plus (a b : Expr) : MetaM Expr := do
    let b ← instantiateMVars b
    if b == mkNatLit 0 then return a else addOf a b
  have_ (s : Now) (v : Expr) (free : Bool) : MakeM Now := do
    let type ← inferType v
    let free := free || (← neverAddress type)
    return { s with known := { v, word := wordIs 0, type, free, now? := ← s.asBefore v } :: s.knownBut v, has := .value v (wordIs 0) v free :: s.has }
  got (s : Now) (v x : Expr) : Now :=
    { s with known := s.known.map fun k => if k.v == v then { k with now? := k.now?.map fun (now, is, ps) => (now, is, ps.map fun q => if q.v == x then { q with got := true } else q) } else k }
  /-- What `gettingAt` does to the names. -/
  opened (s : Now) (v : Expr) : MakeM Now := do
    let some { now? := some (now, _, parts), free, .. } := s.knownFor v | throwError "I don't know which constructor this is:{indentExpr v}"
    let wanted ← parts.filterM fun p => pure (!p.got && !(s.has.any (·.isFor p.v))) <&&> s.reaches p.v s.cur
    let mut s := s
    for p in wanted do if p.role.isInside then s := got s v p.v
    let stays ← s.looks v s.cur
    let some (.ctorInfo c) := now.getAppFn.constName?.bind (← getEnv).find? | throwError "not a constructor"
    unless stays || (free && (← onlyField? c.induct).isNone) do s := { s with has := s.has.filter (!·.isFor v) }
    for p in wanted do if p.role == .linked then s ← have_ s p.v ((← onlyField? c.induct).isSome && free)
    return s
  /-- One count for each constructor. -/
  choosing_ (s : Now) (v : Expr) : MakeM Expr := do
    let type ← whnf (← inferType v)
    let .const tname tus := type.getAppFn | throwError "I can't look into this type:{indentExpr type}"
    let .inductInfo info ← getConstInfo tname | throwError "I can't look into this type:{indentExpr type}"
    let params := type.getAppArgs[:info.numParams].toArray
    let minors ← info.ctors.toArray.mapM fun c => do
      let ctor := mkAppN (mkConst c tus) params
      forallTelescope (← inferType ctor) fun ys _ => onlyOurs do
        let now := mkAppN ctor ys
        withLocalDeclD `is (← mkEq v now) fun is => do
          mkLambdaFVars (ys.push is) <| ← withInner v now is c ys fun now is fields => do withParts now (← rolesInCell c) fields fun parts => do
          let body ← notingSizes v now is do
            costing { s with known := s.known.map fun k => if k.v == v then { k with now? := some (now, is, parts), free := k.free || parts.isEmpty } else k }
          instantiateMVars body
    -- The proofs inside may use that `v` is this one. The count itself doesn't.
    let motive ← withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← mkArrow (← mkEq v z) natType)
    return mkApp (mkAppN (mkConst (mkCasesOnName tname) (.succ .zero :: tus)) (params ++ #[motive, v] ++ minors)) (← mkEqRefl v)

/-! ## The whole function -/

/-- Give each proof in `e` a name of its own, as a theorem.

What the pool holds after a step depends on what went in, and a proof goes in with each step. So with all the proofs written out, what the pool holds after a hundred steps would have a hundred proofs in it, one inside of the
other, and Lean would have to go through all of them each time that it compares two of those. -/
partial def nameProofs (root : Name) (many : Bool) (e : Expr) : MetaM Expr := do
  let c ← IO.mkRef { root? := root ++ `_proof }
  for d in ← getLCtx do Spoken.learn c d.fvarId
  (visit c true e).run' (1, 1)
where
  /-- `last` says that this is what the function does in the end, and not something on the way. -/
  visit (c : IO.Ref Spoken) (last : Bool) (e : Expr) : StateT (Nat × Nat) MetaM Expr := do
    match e with
    | .letE .. => notes c last e #[]
    | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← visit c last (b.instantiate1 x))
    | .mdata d b => return .mdata d (← visit c last b)
    | .proj n i b => return .proj n i (← visit c false b)
    | .app .. =>
      -- What's only there for the proofs isn't there when the program runs, so nobody looks into it.
      if e.isAppOf ``Erased.mk then return e
      let asks := last && (e.isAppOf ``dite || e.isAppOf ``ite)
      let args ← e.getAppArgs.mapIdxM fun i a => do
        if asks && (i == 3 || i == 4) then return ← rest c a
        if a.isAtomic then return a
        if ← isProof a then named c (← inferType a) a else visit c false a
      return mkAppN (← visit c false e.getAppFn) args
    | _ => return e
  /-- One name after the other, and all of them go into the rest at once. There can be hundreds, and going through the rest for each of them would take minutes. -/
  notes (c : IO.Ref Spoken) (last : Bool) (e : Expr) (xs : Array Expr) : StateT (Nat × Nat) MetaM Expr := do
    let .letE n t v b _ := e | mkLetFVars xs (usedLetOnly := false) (← visit c last (e.instantiateRev xs))
    let (t, v) := (t.instantiateRev xs, v.instantiateRev xs)
    -- The reader wants to see what a note says.
    let v ← if ← isProp t then saying t <$> named c t v else if v.isAppOf ``Erased.mk && v.appArg!.isAppOf ``Classical.choose then hidden t v else visit c false v
    withLetDecl n t v fun x => do
      Spoken.learn c x.fvarId!
      notes c last b (xs.push x)
  /-- What the function still does after a question gets a name, if that's much. Otherwise it would be there in full behind every question before it, and in every step of the proof up to there. With names,
  each of them says only the name of the next one. In a short function that's not worth it. -/
  rest (c : IO.Ref Spoken) (e : Expr) : StateT (Nat × Nat) MetaM Expr := do
    let e ← visit c true e
    if !many || (← e.numObjs) < 60 then return e
    let i ← modifyGet fun (i, j) => (j, (i, j + 1))
    return (← namedAs c (root ++ (`_rest).appendIndexAfter i) (← inferType e) e).getD e
  /-- Something that's only there for the proofs, and that nobody can work out: it's what a proof says there is. With a name of its own, Lean sees that two of those are the same without looking into them. It only depends on what
  the proof is about, and not on the proof. -/
  hidden (t v : Expr) : StateT (Nat × Nat) MetaM Expr := do
    let mut used : FVarIdSet := {}
    let mut todo := (collectFVars (collectFVars {} t) v).fvarIds
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if used.contains x then continue
      used := used.insert x
      todo := todo ++ (collectFVars {} (← x.getType)).fvarIds
    let xs := (← getLCtx).foldl (init := #[]) fun xs d => if used.contains d.fvarId then xs.push d.toExpr else xs
    let i ← modifyGet fun (i, j) => (i, (i + 1, j))
    let name := root ++ (`_hidden).appendIndexAfter i
    let value := (← xs.foldrM (init := v) fun x e => return .lam (← x.fvarId!.getUserName) (← inferType x) (e.abstract #[x]) .default)
    let type := (← xs.foldrM (init := t) fun x e => return .forallE (← x.fvarId!.getUserName) (← inferType x) (e.abstract #[x]) .default)
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .opaque, safety := .safe }
    return mkAppN (mkConst name) xs
  /-- What it's about can use things that got a name on the way. The theorem says the others again. -/
  named (c : IO.Ref Spoken) (t v : Expr) : StateT (Nat × Nat) MetaM Expr := do
    if v.isAtomic then return v
    let i ← modifyGet fun (i, j) => (i, (i + 1, j))
    let name := root ++ (`_proof).appendIndexAfter i
    if let some e ← namedAs c name t v then return e
    let mut used : FVarIdSet := {}
    let mut todo := (collectFVars (collectFVars {} t) v).fvarIds
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if used.contains x then continue
      used := used.insert x
      let d ← x.getDecl
      todo := todo ++ (collectFVars (collectFVars {} d.type) (if ← onlyItsType d then d.type else d.value?.getD d.type)).fvarIds
    let xs := (← getLCtx).foldl (init := #[]) fun xs d => if used.contains d.fvarId then xs.push d.toExpr else xs
    let close (forall_ : Bool) (e : Expr) : MetaM Expr := do
      xs.size.foldRevM (init := e.abstract xs) fun i _ e => do
        let d ← xs[i].fvarId!.getDecl
        let type := d.type.abstractRange i xs
        if let some v := d.value? then unless ← onlyItsType d do return .letE d.userName type (v.abstractRange i xs) e false
        return if forall_ then .forallE d.userName type e .default else .lam d.userName type e .default
    let type ← close true t
    let value ← close false v
    addDecl <| .thmDecl { name, levelParams := [], type, value }
    return mkAppN (mkConst name) (← xs.filterM fun x => do let d ← x.fvarId!.getDecl; return !d.isLet || (← onlyItsType d))

/-- What the function does, instead of its name. If that's not the same by definition, there's a proof. -/
def insideOf (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let .const g us := e.getAppFn | return none
  if let some eq := ranStep? (← getEnv) g then
    let h := mkAppN (mkConst eq) e.getAppArgs
    let some (_, _, rhs) := (← inferType h).eq? | throwError "no equation"
    return some (rhs, some h)
  -- Lean gives up at `x <<< 192` while it makes that equation, because it counts the 192 down one by one. For a function that doesn't call itself, there's another way.
  let thm? ← match forLoop? (← getEnv) g with | some (_, thm) => pure (some thm) | none => tryCatchRuntimeEx (getUnfoldEqnFor? g (nonRec := true)) fun ex => do if ex.isInterrupt || (← callsItself g) then throw ex else return none
  if let some thm := thm? then
    -- `f = g` is an equation without arguments, so they come afterwards.
    let some eq := (← getEnv).find? thm | cantLook g
    let many := eq.type.getNumHeadForalls
    let args := e.getAppArgs
    let h ← args[many:].foldlM (fun h x => mkCongrFun h x) (mkAppN (mkConst thm us) args[:many])
    if let some (_, _, rhs) := (← inferType h).eq? then return some (← withDefaults rhs.headBeta, some h)
  let some e' ← unfoldDefinition? e | cantLook g
  return some (← withDefaults e', none)

/-- The arguments of `what`, as they are before anybody has looked at them. -/
def heldAtFirst (args : Array Expr) : MetaM (List Known × List Has) := do
  let mut known := []
  let mut has := []
  for x in args do
    let type ← inferType x
    if (← mattersFor type) == .native || (← isProp type) || (← isWorld type) then continue
    let free ← neverAddress type
    known := known ++ [{ v := x, word := wordIs 0, type, free : Known }]
    has := has ++ [.value x (wordIs 0) x free]
  return (known, has)

/-- This function, and all the others that it calls and that call it back, each for the arguments that are there when the program runs. If a type goes in there, that's in it already. -/
partial def matesOf (what : Expr) : MetaM (Array Expr) := do
  let some g := what.getLambdaBody.getAppFn.constName? | return #[what]
  unless ← callsItself g do return #[what]
  let group ← togetherWith g
  if group.size ≤ 1 then return #[what]
  let rec go (all : Array Expr) (i : Nat) : MetaM (Array Expr) := do
    let some w := all[i]? | return all
    if all.size > 100 then throwError "I can't find an end to this. Each time that I look into it, it calls something new."
    let next ← lambdaTelescope w fun args e => onlyOurs do
      let some (rhs, _) ← insideOf e | return #[]
      let (known, has) ← heldAtFirst args
      let s : Now := { P := default, fine := default, has, known, cur := rhs, same := default, needs := default, atom := default }
      let found ← IO.mkRef #[]
      let _ ← Meta.transform rhs (pre := fun e => do
        if e.getAppFn.constName?.any group.contains && !e.isConst then
          let there ← try pure (some (← splitCall s e).1) catch ex => if ex.isInterrupt then throw ex else pure none
          if let some w := there then found.modify fun l => if l.contains w then l else l.push w
        return .continue)
      found.get
    go (next.foldl (fun l w => if l.contains w then l else l.push w) all) (i + 1)
  go #[what] 0

/-- What gets smaller when one of these functions calls another one, or itself, as a function of the arguments that are there when the program runs. -/
def measuresIn (whats : Array Expr) : MetaM (Array (Option Expr)) := do
  let some gs := whats.mapM (·.getLambdaBody.getAppFn.constName?) | return whats.map fun _ => none
  unless ← gs.allM (callsItself ·) do return whats.map fun _ => none
  let _ : Size := ⟨64⟩
  -- The same function can be there twice, for two types.
  let each := gs.foldl (fun l g => if l.contains g then l else l.push g) #[]
  let ms ← measuresFor each
  whats.mapM fun what => lambdaTelescope what fun xs e => onlyOurs do
    let .const g us := e.getAppFn | return none
    let info ← getConstInfo g
    let m := (ms[(each.idxOf? g).getD 0]!).instantiateLevelParams info.levelParams us
    -- A function in `IO` gets the world too, after everything that its own first line says.
    return some (← mkLambdaFVars xs (← stepsLeft (← Core.betaReduce (m.beta e.getAppArgs[:m.getNumHeadLambdas]))))
where
  /-- How many steps an iterator has left is written down with its kind. -/
  stepsLeft (m : Expr) : MetaM Expr := do
    if (m.find? (·.isConstOf ``OneByOne.left)).isNone then return m
    Meta.transform m (pre := fun m => do
      unless m.isAppOfArity ``OneByOne.left 4 do return .continue
      let there ← whnf (m.getArg! 2)
      unless there.isAppOf ``OneByOne.mk do return .continue
      return .visit (← Core.betaReduce (mkApp (there.getArg! 3) m.appArg!)))

/-- How a function calls itself, if it does. -/
def measureFor? (what : Expr) : MetaM (Option Expr) := do
  let some g := what.getLambdaBody.getAppFn.constName? | return none
  unless ← callsItself g do return none
  return (← measuresIn (← matesOf what))[0]!

/-- Stop with an error if a value of this type isn't one that a function can hold: a type, or a number that Lean puts in a register and that nobody here can work with. Everything else can be handed on, even if nobody can describe it. -/
def sayable (type : Expr) : MetaM Unit := do
  -- A function that works with references can be handed over too, or be in what another one remembers.
  if ← pure (isOnRefsType type) <&&> return (← madeOf? type).isSome then return
  if (← bareNumber? type) || !(← isDefEq (← inferType type) (.sort 1)) then throwError "So far I can't do this with a value of this type:{indentExpr type}"

/-- How a function goes about the stack: does everything that it calls look how much is left, did somebody ask for that, and does it have the note itself? -/
structure Going where
  careful : Bool := false
  asked   : Bool := careful
  spares  : Bool := false
  /-- Does it open old cells early, so that new ones can go there? -/
  early   : Bool := true
  /-- Does it put what's needed after a call in a cell? -/
  packs   : Bool := false
  /-- Does it get a part of the stack for itself? That's for when neither of these two is enough. -/
  frames  : Bool := false
  /-- And is it clear already that the registers aren't enough? -/
  surely  : Bool := false
  /-- Does it call what's in there more than once, so that the code for that is only there once? -/
  shorter : Bool := false
  /-- Does it come in parts? -/
  parts   : Bool := false
  /-- And is that settled? -/
  sure    : Bool := false
  /-- Does it look if an old cell can be used again? -/
  reuses  : Bool := true
  /-- How much work it may be in one piece. -/
  most?   : Option Nat := some mostInOne
  /-- How much work it was for the count in one piece, as far as it got. -/
  work    : IO.Ref Nat
  /-- Everything that was finished on the way. A second try starts with it, so that nobody compiles the same function twice. -/
  done    : IO.Ref (Option Environment)

/-- From here on, a function is long: that many parts, the same ones counted once. -/
def long : Nat := 150000

/-- First without the note about how much of the stack is left, and if that doesn't work, with it. If that isn't enough either, everything that it calls has to look too. -/
def withSpare (f? : Option Name) (careful : Bool) (write : Going → TermElabM Low) : TermElabM Low := do
  let before ← saveState
  let done ← IO.mkRef none
  let work ← IO.mkRef 0
  let written (how : Going) : TermElabM Low := do
    -- If a proof doesn't check in parts, it has to come out right here, and not when somebody waits for it later. Then there's still time for one piece.
    let write := if how.parts then fun how => withOptions (Elab.async.set · false) (write how) else write
    let some f := if how.packs || how.shorter then f? else none | write how
    let before ← setApart.get
    for f in ← togetherWith f do
      if how.packs then setApart.set ((← setApart.get) ∪ (← callers f))
      if how.shorter then setApart.set ((← setApart.get) ∪ (← callers f (often := true)))
    try write how finally setApart.set before
  let rec go (how : Going) : Nat → TermElabM Low
    | 0 => written how
    | more + 1 => do
      try written how catch e =>
        if e.isInterrupt then throw e
        -- From the start again, in one piece.
        let whole (most? : Option Nat) := { how with parts := false, sure := true, most?, early := true, packs := false, frames := false, shorter := false }
        let onStack (surely : Bool) := do return { how with early := true, packs := false, frames := true, surely, reuses := (← work.get) ≤ mostReusing }
        let .internal id _ := e | do
          -- There are functions that can't come in parts, and some that can't put everything in cells.
          let some how ← if how.parts && !how.sure then pure (some (whole none)) else if how.packs then some <$> onStack false else pure none | throw e
          before.restore
          if let some env := ← done.get then setEnv env
          return ← go how more
        if id == needsParts then work.set (how.most?.getD 0)
        -- It's only worth it if the parts take at least half of the work away. If nobody knows how much work it is in one piece, the next count finds out if it's that much.
        let how ← if id == needsWhole then pure (whole (some (2 * (← work.get))))
          else if id == needsParts && !how.parts then pure { how with parts := true }
          else if id == needsFewer && !how.parts && !how.sure && (← work.get) > mostWithStack then pure { how with parts := true }
          else if id == needsCare && !how.careful then pure { how with careful := true, asked := false, spares := true } else if id == needsSpare && !how.spares then pure { how with spares := true }
          -- A part is long enough to need all of its own stack at once, so there's no use in trying the two ways between.
          else if id == needsFewer && how.parts && !how.frames then pure { how with packs := false, frames := true }
          else if id == needsFewer && how.early then pure { how with early := false } else if id == needsFewer && !how.packs && !how.frames then pure { how with packs := true }
          else if (id == needsFewer || id == needsStack) && !how.frames then onStack (id == needsStack)
          else if id == needsShorter && !how.shorter then pure { how with shorter := true } else throw e
        before.restore
        if let some env := ← done.get then setEnv env
        go how more
  let parts := f?.any (isPart (← getEnv))
  go { careful, done, parts, sure := parts, most? := if parts then none else some mostInOne, work } 10

/-- The C that this function calls, or that somebody calls who it calls. -/
def trustsOf (backend : Backend) (env : Environment) (f : Name) : Array Name := ((backend.callee? env f).map (·.trusts)).getD #[]

/-- Compile this one, and first everything that it calls. -/
partial def compileLow (backend : Backend) (name : Name) (deep : Nat := 100) : TermElabM Unit := do
  if (← getEnv).contains (name ++ backend.names ++ `code) then return
  if deep == 0 then throwError "too many functions"
  let some low := (lows.getState (← getEnv)).find? (·.name == name) | throwError "I lost '{name}'."
  for u in low.uses do compileLow backend u (deep - 1)
  let env ← getEnv
  let theirs := low.uses.foldl (fun l u => (trustsOf backend env u).foldl (fun l c => if l.contains c then l else l.push c) l) #[]
  trusting theirs 20
where
  /-- With a condition for each bit of C that it calls, and no other. -/
  trusting (cs : Array Name) : Nat → TermElabM Unit
    | 0 => throwError "I can't find out which C '{name}' calls."
    | more + 1 => do
      let before ← saveState
      nowTrusts.set cs
      try compile backend (mkIdent name) (cs.map mkIdent) catch e =>
        let .internal id _ := e | throw e
        unless id == needsTrust do throw e
        before.restore
        trusting (← nowTrusts.get) more

/-- Compile it right away. If there aren't enough registers to do it the best way, there are two that need fewer. Only if those are too much too, it gets a part of the stack for itself. -/
def compileNow (backend : Backend) (low : Low) (how : Going) : TermElabM Unit := do
  onlyRegisters.set !how.frames
  notInRegisters.set (if how.surely then some low.name else none)
  try try withLCtx {} {} <| compileLow backend low.name finally do onlyRegisters.set false; notInRegisters.set none catch e =>
    if !how.frames then if (← e.toMessageData.toString).contains "too much to remember" then throw (.internal needsFewer)
    throw e

/-- `spare.toNat < 2 ^ 31` -/
def smallSpare (x : Expr) : MetaM Expr := do ltOf (← mkAppM ``BitVec.toNat #[x]) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 31])

/-- What kind of value it makes, whether it's a function in `New`, and whether it works with references. -/
def answerOf_ (e : Expr) : MetaM (Expr × Bool × Bool) := do
  let type ← inferType e
  match (← whnfR type).getAppFnArgs with
  | (``Asks, #[_, β]) => return (β, true, false)
  | (``Course, #[α]) => return (α, false, true)
  | _ => return (type, false, false)

/-- Whoever calls a function by its word only knows that there are 1024 boxes of the stack. -/
def tooDeep {α : Type} (low : Low) : TermElabM α := do
  lambdaTelescope (← unfoldDefinition? (← low.new)).get! fun xs e => onlyOurs do
    throwError "So far a new function has to get by with 1024 boxes of the stack for itself, no matter what it gets, and this one needs more:{indentExpr (← mkLambdaFVars xs[1:] e)}"

/-- What has to be true about the code that a function needs. `home` is where that ends. The code of a new function finds that in its own cell `c`. -/
def keptAt (way : Way) (kept : Name) (home? : Option Expr) (c : Expr) : MetaM Expr := do
  if let some x := home? then return mkApp2 (mkConst kept) libVar x
  let n ← mkAppM ``Prod.fst #[c]
  mkAppM ``And #[mkApp2 (mkConst kept) libVar (← mkAppM ``BitVec.ofNat #[mkNatLit 64, n]), ← ltOf (mkApp2 (mkConst ``InWord.of) (mkApp (mkConst ``Layout.nat) way.layout) n) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])]

/-- Give the arguments that nobody named a name that people can write, and call the world `world`. -/
def withNames (what : Expr) (taken : List Name := []) : Expr := match what with
  | .lam n t b i =>
    let n := if t.isAppOf ``ST.Internal.Void then `world else n.eraseMacroScopes
    let n := ((List.range (taken.length + 1)).map fun k => if k == 0 then n else n.appendIndexAfter k).find? (!taken.contains ·) |>.getD n
    .lam n t (withNames b (n :: taken)) i
  | e => e

/-- What somebody from outside may count on, with no names in it that are only there for the proofs: `f.compiled`. -/
partial def claiming (way : Way) (backend : Backend) (low : Low) (what : Expr) (code compiled : Name) : TermElabM Unit := do
  let _ : Size := ⟨backend.bits⟩
  let trusts := trustsOf backend (← getEnv) low.name
  controlAt MetaM fun run => onlyLib way <| run do
  -- For each bit of C that it calls there's a condition, and then it's about any real chip.
  let env ← getEnv
  withTrust backend (trusts.map fun c => (c, ((backend.callee? env c).map (·.stack)).getD 0)) fun trust? => do
  let that := (trust?.map (·.all)).getD #[]
  let named (part : Name) : Expr := let c := mkAppN (mkConst (low.name ++ backend.names ++ part)) that; if low.lib then mkApp c libVar else c
  let proof := named `compiled
  lambdaTelescope (withNames what) fun xs v => onlyOurs do
    let (type, isNew, onRefs) ← answerOf_ v
    let some inst ← madeOf? type | throwError "I can't describe what this is made of:{indentExpr type}"
    withLocalDeclD `desk wordType fun desk => do
    let rec withWords (l : List Expr) (params : Array Expr) (args : Array Expr) (has : Array Expr) (k : Array Expr → Array Expr → Array Expr → TermElabM Unit) : TermElabM Unit := do
      match l with
      | [] => k params args has
      | x :: l => do
        let type ← inferType x
        if (← mattersFor type) == .native then return ← withWords l params (args.push x) has k
        if ← isProp type then
          let .forallE _ p _ _ ← whnfCore (← inferType (mkAppN low.fn args)) | throwError "I didn't expect this type."
          return ← withWords l params (args.push (← intoGhosts p x)) has k
        if ← isWorld type then return ← withWords l params (args.push (ghost type x)) has k
        withLocalDeclD ((← x.fvarId!.getUserName).eraseMacroScopes.appendAfter "_word") wordType fun w => do
          withWords l (params.push w) (args ++ #[← ghostFor type x low.fn args, w]) (has.push (valueHolder w (← madeOfValue type x))) k
    withWords xs.toList #[] #[desk] #[] fun words args has => do
    -- What's in the references comes after the arguments.
    let has := has ++ (if onRefs then xs[xs.size - 2]?.toArray.map storeHolder else #[])
    withLocalDeclsDND (if low.spare then #[(`spare, wordType)] else #[]) fun spare => do
    withLocalDeclsDND (if low.home then #[(`home, wordType)] else #[]) fun home => do
    let args := args ++ home ++ spare.map (ghost wordType)
    let thereIs ← low.kept?.toArray.mapM fun kept => do keptAt way kept home[0]? xs[0]!
    withLocalDeclsD (thereIs.map fun t => (`kept, fun _ => pure t)) fun kept => do
    withLocalDeclsD (← spare.mapM fun x => return (`small, fun _ => do smallSpare x)) fun small => do
    withLocalDeclD `others holdersType fun others => withLocalDeclD `P poolType fun P => do
      let R₀ := others
      let others := if let some s := spare[0]? then consHolder (noteHolder s) R₀ else R₀
      let fineType := way.fine desk P (has.foldr consHolder others)
      withLocalDeclD `fine fineType fun fine => do
        -- What a function answers that works with references: it does something that ends with `answer`, and `S'` is in the references then.
        let ends (k : Array Expr → Option (Expr × Expr × Expr × Expr) → TermElabM Unit) : TermElabM Unit := do
          unless onRefs do return ← k #[] none
          let .const ran _ := v.getAppFn | throwError "no name"
          let some (does, _) := (ranFor.getState (← getEnv)).toList.find? (·.2.1 == ran) | throwError "I lost '{ran}'."
          let some e ← delta? v | throwError "I can't look into '{ran}'."
          let e := e.headBeta
          let _ := does
          let args := e.getAppArgs
          let (t, S) := (args[args.size - 3]!, args[args.size - 2]!)
          let α := (← whnfR (← inferType t)).appArg!
          withLocalDeclD `answer α fun a => withLocalDeclD `S' storeType fun S' => do
            let on ← mkAppM ``Doing.on #[t, S]
            let p ← mkEq on (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[a, S']])
            withLocalDeclD `does p fun h => do
              let leads ← mkAppM (if e.isAppOf ``Doing.ranE then ``Doing.leads_ranE else ``Doing.leads_ran) #[h, args.back!]
              k #[a, S', h] (some (((← inferType leads).getArg! 0).getArg! 1, t, S, leads))
        ends fun ending ending? => do
        let need := (low.need?.getD (mkNatLit 0)).beta (xs ++ spare)
        let made := if onRefs then mkConst ``Made.other else mkApp3 (mkConst ``MadeOf.made (madeLevel type)) type inst v
        let left := leftOf desk P
        let room ← addOf left need
        let yType := if isNew then mkApp2 (mkConst ``Asks) (mkNatLit 64) type else madeType
        let y := if isNew then v else made
        let enough ← leOf need left
        let (same, is) := if isNew then (mkApp5 (mkConst ``Asks.Toward) (mkNatLit 64) type enough v v, mkApp4 (mkConst ``Asks.Toward.here) (mkNatLit 64) type enough v)
          else (eqOf madeType made made, mkApp2 (mkConst ``rfl [1]) madeType made)
        let argsFor (R : Expr) := args ++ (match ending? with
          | some (aim, _) => #[ghost (aimFor type) aim]
          | none => #[ghost yType y]) ++ #[ghost holdersType R, ghost natType left, ghost natType need, P]
        -- How much of the stack it needs says who still knows afterwards which cells stay for good.
        let stackNow ← do
          let .forallE _ pre _ _ ← whnfR (← inferType (mkAppN low.fn (argsFor R₀))) | throwError "I didn't expect this type."
          withLocalDeclD `h pre fun h => do forallTelescope (← instantiateMVars (← inferType (mkAppN proof ((argsFor R₀).push h)))) fun _ claim => return bareGhosts claim.appArg!
        let (stillR, R) := (mkAppN (mkConst ``still) #[way.layout, way.C, others, stackNow], mkAppN (mkConst ``still) #[way.layout, way.C, R₀, stackNow])
        let stillFine ← do
          let nil := mkApp (mkConst ``List.nil [0]) holderType
          pure <| saying (way.fine desk P (has.foldr consHolder (if let some s := spare[0]? then consHolder (noteHolder s) R else stillR)))
            (← mkAppOptM ``Fine.still #[none, none, some way.C, none, none, none, some (has.foldr consHolder nil), some stackNow, some (saying (way.fine desk P (← mkAppM ``HAppend.hAppend #[has.foldr consHolder nil, others])) fine)])
        let few ← do
          let most := low.most.beta (xs ++ spare)
          let small ← leOf most (← addOf stackNow (mkNatLit 1024))
          let some h ← byNumbers? small | throwError "I can't see that it doesn't hold more values at once than its stack is long:{indentExpr small}"
          pure (saying (way.few R most) (← mkAppOptM ``Few.still #[none, some way.C, some R₀, some stackNow, some most, some h]))
        let args := argsFor R
        let f := mkAppN low.fn args
        let .forallE _ pre _ _ ← whnfR (← inferType f) | throwError "I didn't expect this type."
        let enough := Now.le_refl room
        let enough ← match small[0]? with | none => pure enough | some small => mkAppM ``And.intro #[enough, small]
        let enough ← match kept[0]? with | none => pure enough | some kept => mkAppM ``And.intro #[enough, kept]
        let same := match ending? with | some (_, _, _, leads) => leads | none => saying same is
        let h ← mkAppM ``And.intro #[← mkAppM ``And.intro #[stillFine, ← mkAppM ``And.intro #[same, enough]], few]
        let h ← intoGhosts pre h
        let y := mkApp f h
        let proof := mkAppN proof (args.push h)
        -- What's left are the claim's own conditions, like the one about how deep the stack gets.
        let rec plain (type proof : Expr) (conditions conditions' : Array Expr) (k : Array Expr → Array Expr → Expr → Expr → TermElabM Unit) : TermElabM Unit := do
          match type with
          | .forallE n d b _ =>
            -- What's left of the stack is small, and so is what it needs for itself.
            let rec parts (e : Expr) : List Expr := match e.getAppFnArgs with | (``Max.max, #[_, _, a, b]) => a :: parts b | _ => []
            let own := match small[0]?, (bareGhosts d).getAppFnArgs with | some _, (``LT.lt, #[_, _, most, _]) => parts most | _, _ => []
            if !own.isEmpty then
              -- What it needs for itself may depend on what it gets.
              let open_ := (own.filter (·.hasFVar)).toArray
              return ← withLocalDeclsD (← open_.mapM fun m => return (n, fun _ => do ltOf m (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 31]))) fun hs => do
                let h ← own.foldrM (init := small[0]!) fun m rest => do
                  let h ← match open_.idxOf? m with | some i => pure hs[i]! | none => mkDecideProof (← ltOf m (mkRawNatLit (2 ^ 31)))
                  mkAppM ``spare_small #[h, rest]
                let h ← intoGhosts d h
                plain (b.instantiate1 h) (mkApp proof h) (conditions ++ hs) (conditions'.push h) k
            withLocalDeclD n (bareGhosts d) fun h => do
            if isLift (← getEnv) (low.what.getLambdaBody.getAppFn.constName?.getD .anonymous) then tooDeep low
            let some h' ← sameBare (bareGhosts d) d h | throwError "I can't say this in a simpler way:{indentExpr d}"
            plain (b.instantiate1 h') (mkApp proof h') (conditions.push h) (conditions'.push h') k
          | _ => k conditions conditions' type proof
        let ownArgs := args.push h
        plain (← instantiateMVars (← inferType proof)) proof #[] #[] fun conditions conditions' returns proof => do
          let args := returns.getAppArgs
          let anywhere := returns.isAppOfArity ``Comes 10
          if isNew && anywhere then throwError "So far a function in `New` can't get another function or make one, unless it's clear from the start which one."
          unless returns.isAppOfArity ``Returns 10 || anywhere do throwError "I didn't expect this claim:{indentExpr returns}"
          let (T, x, stack) := (args[1]!, args[7]!, stackNow)
          let some same ← sameBare (← mkEq stack stack) (← mkEq args[9]! stack) (← mkEqRefl stack) | throwError "I can't say this in a simpler way:{indentExpr args[9]!}"
          let proof ← mkAppM ``Eq.mp #[mkApp6 (mkConst ``congrArg [1, 1]) natType (.sort 0) args[9]! stack returns.appFn! same, proof]
          let code := mkConst code
          let answer? := ending?.map fun (aim, t, S, _) => #[some (aim.getArg! 1), some (aim.getArg! 2), none, none, some t, some S]
          let claim ← if let some ending := answer? then mkAppOptM (if anywhere then ``MakesOnAnywhere else ``MakesOn) (#[none, some T, some code, some (mkConst way.counts), some (← inferType x), some type, some args[4]!, some inst, some desk, some x] ++ ending ++ #[some others, some P, some need, some stack]) else mkAppOptM (if isNew then ``MakesNew else if anywhere then ``MakesAnywhere else ``Makes) #[none, some T, some code, some (mkConst way.counts), some (← inferType x), some type, some args[4]!, some inst, some desk, some x, some v, some others, some P, some need, some stack]
          -- The pool comes last, and nothing before it has any memory.
          let rec last (x : Expr) : MetaM Expr := do
            let some (a, b) ← pair? x | return .lam `a (addressType) (.lam `h (mkApp3 (mkConst ``Piece.Has) boxBits (poolBytes P) (.bvar 0)) (.bvar 0) .default) .default
            mkAppM ``comes_last #[a, b, ← mkEqRefl (← memoryPiece a), ← last b]
          let keeps := mkAppN (named `keeps) (ownArgs ++ conditions')
          let same ← match spare[0]? with
            | some s => mkAppM ``note_out #[s, R]
            | none => mkAppM ``Erased.out_mk #[R]
          let value ← if let some ending := answer? then mkAppOptM (if anywhere then ``MakesOnAnywhere.of else ``MakesOn.of) <| #[none, some (mkConst way.counts), some T, some code, some (← inferType x), some type, some args[4]!, some inst, some desk, some x] ++ ending ++ #[some others, some P, some need, some stack] ++ (if anywhere then #[none, some same] else #[]) ++ #[some y, some proof, some keeps, some (← last x)] else mkAppOptM (if isNew then ``MakesNew.of else if anywhere then ``MakesAnywhere.of else ``Makes.of) (#[none, some (mkConst way.counts), some T, some code, some (← inferType x), some type, some args[4]!, some inst, some desk, some x, some v, some others, some P, some need, some stack] ++ #[none, some same, some y, some proof, some keeps, some (← last x)])
          let bare := bareGhosts claim
          let some value ← sameBare claim bare value | throwError "I can't say this in a simpler way:{indentExpr claim}"
          let claim := bare
          let hyps := that ++ (if low.lib then #[libVar] else #[]) ++ xs ++ #[desk] ++ words ++ home ++ spare ++ #[R₀, P, fine] ++ ending ++ small ++ kept ++ conditions
          let whole ← instantiateMVars (← mkLambdaFVars hyps value)
          let claim ← instantiateMVars (← mkForallFVars hyps claim)
          withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := compiled, levelParams := [], type := claim, value := whole }

/-- The proof that a new function keeps its promise, once its code is in the text: `f.making_new_1.promise`. -/
def promising (way : Way) (backend : Backend) (low : Low) : TermElabM Unit := do
  let of (part : Name) := low.name ++ backend.names ++ part
  if (← getEnv).contains (of `promise) then return
  claiming way backend low low.what (of `code) (of `claim)
  let hard {α : Type} : TermElabM α := tooDeep low
  -- It can go by a `USize` having 64 bits. But it can't call C so far, because nobody would say what that does.
  let trusts := trustsOf backend (← getEnv) low.name
  if trusts.contains usualPoints then throwError "So far a new function can't calculate with numbers with a decimal point. What only looks at their bits works, like -x, x.abs and x.isNaN."
  if let some c := trusts.find? (! onlyAboutLean (← getEnv) ·) then throwError "So far a new function can't call C, and this one calls '{c}'."
  let _ : Size := ⟨backend.bits⟩
  controlAt MetaM fun run => onlyLib way <| run do
  withTrust backend (trusts.map (·, 0)) fun trust? => do
  let that := (trust?.map (·.all)).getD #[]
  withLocalDeclD `a wordType fun a => do
  let goal ← closing.keptBy way low a
  let f ← low.new
  let onRefs := goal.isAppOf ``Lib.KeptOn
  let i := mkApp (mkConst ``Layout.nat) way.layout
  let number ← mkAppM ``BitVec.toNat #[a]
  let there ← mkAppM ``Target.Has #[← mkAppM ``Lib.on #[libVar], mkConst (of `code), a]
  let small ← ltOf (mkApp2 (mkConst ``InWord.of) i number) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
  let inner := low.kept?.toArray.map fun k => mkApp2 (mkConst k) libVar a
  let args := goal.getAppArgs
  let (E, α) := (args[4]!, args[5]!)
  -- What's in the references goes in too, and the world.
  let withStore {α : Type} (k : Array Expr → MetaM α) : MetaM α := do
    unless onRefs do return ← k #[]
    withLocalDeclD `S storeType fun S => withLocalDeclD `world (mkApp (mkConst ``ST.Internal.Void) args[6]!) fun w => k #[S, w]
  let need (e x : Expr) (Sw : Array Expr) (spare : Expr) : MetaM Expr := do
    let c ← mkAppM ``Prod.mk #[number, e]
    return low.need?.get!.beta (#[c, ← mkAppM ``Held.mk #[x]] ++ Sw ++ if low.spare then #[spare] else #[])
  let least (n : Expr) : MetaM Expr := do mkAppM ``Min.min #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let room ← withLocalDeclD `e E fun e => withLocalDeclD `x α fun x => withStore fun Sw => withLocalDeclD `spare wordType fun spare => do
    withLocalDeclD `enough (← mkAppM ``Enough #[spare]) fun enough => do
      let c ← mkAppM ``Prod.mk #[number, e]
      let most ← if onRefs then mkAppOptM ``Lib.roomOn #[none, none, none, some libVar, none, none, some (← madeOfValue α x), some (mkApp2 f c (← mkAppM ``Held.mk #[x])), some Sw[0]!, some spare]
        else mkAppOptM ``Lib.room #[none, none, none, some libVar, none, none, some (← mkAppM ``closure #[f, c]), some x, some spare]
      mkForallFVars (#[e, x] ++ Sw ++ #[spare, enough]) (← leOf (← least (← need e x Sw spare)) most)
  withLocalDeclD `there there fun there => withLocalDeclD `small small fun low_ => do
  withLocalDeclsD (inner.map fun t => (`inner, fun _ => pure t)) fun inner => do
  withLocalDeclD `room room fun room => do
    let same (n : Name) : MetaM Expr := do mkEqRefl (← mkAppM n #[way.target])
    let common := #[some libVar, some (mkConst backend.speaks), some (← mkAppM ``And.intro #[← same ``Target.text, ← same ``Target.base])]
    let own := #[some (mkConst (of `code)), some f, some a, some there, some low_]
    let start ← if onRefs then mkAppOptM ``Lib.KeptOn.of (#[none, none, none, none, none, some args[10]!, none, none] ++ common ++ #[some E, some α, some args[8]!, some args[9]!] ++ own)
      else mkAppOptM ``Lib.Kept.of (#[none, none, none, none, none, none, none, none, none] ++ common ++ #[some E, some args[7]!] ++ own)
    let .forallE _ all _ _ ← whnfR (← inferType start) | throwError "I didn't expect this type."
    let right ← forallTelescope all fun xs claim => onlyOurs do
      let (some (e, desk, x, w, v, spare, others, P), some (enough, fine, Sw, ending)) := (match xs with
        | #[e, desk, x, w, v, spare, others, P, enough, fine] => (some (e, desk, x, w, v, spare, others, P), some (enough, fine, #[], #[]))
        | #[e, desk, x, y, S, S', w, v, spare, others, P, enough, does, fine] => (some (e, desk, x, w, v, spare, others, P), some (enough, fine, #[S], #[y, S', does]))
        | _ => (none, none) : Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) × Option (Expr × Expr × Array Expr × Array Expr)) | throwError "I didn't expect these arguments."
      -- Any world will do. There's nothing in it.
      let Sw ← if !onRefs then pure Sw else do
        let void := mkApp (mkConst ``ST.Internal.Void) args[6]!
        pure (Sw.push (mkApp2 (mkConst ``Classical.choice [1]) void (← synthInstance (mkApp (mkConst ``Nonempty [1]) void))))
      let c ← mkAppM ``Prod.mk #[number, e]
      let small ← mkAppM ``Enough.small #[enough]
      let mut h := mkAppN (mkConst (of `claim)) (that ++ #[libVar, c, ← mkAppM ``Held.mk #[x]] ++ Sw ++ #[desk, w, v] ++ (if low.spare then #[spare, others, P, fine] ++ ending ++ #[small] else #[consHolder (noteHolder spare) others, P, fine] ++ ending))
      if low.kept?.isSome then
        let .forallE _ d _ _ ← whnfR (← inferType h) | throwError "I didn't expect this type."
        let is ← mkAppM ``Eq.mpr #[← mkCongrArg (← withLocalDeclD `z wordType fun z => do mkLambdaFVars #[z] (mkApp2 (mkConst low.kept?.get!) libVar z)) (← mkAppM ``its_own #[a]), inner[0]!]
        h := mkApp h (saying d (← mkAppM ``And.intro #[is, low_]))
      let t ← instantiateMVars (← inferType h)
      unless t.isAppOf (if onRefs then ``MakesOnAnywhere else ``MakesAnywhere) do hard
      let stack := t.appArg!
      let deepT ← leOf stack (← mkAppM ``BitVec.toNat #[spare])
      let least ← mkAppM ``Enough.least #[enough]
      let deep ← match stack.getAppFnArgs with
        | (``Max.max, #[_, _, k, _]) => mkAppM ``at_most #[← fits k least hard]
        | _ => fits stack least hard
      let proof ← mkAppM ``And.intro #[saying deepT deep, ← mkAppM ``And.intro #[mkAppN room (#[e, x] ++ Sw ++ #[spare, enough]), h]]
      let roomIs := t.appFn!.appArg!
      let (``Exists, #[_, p]) := claim.getAppFnArgs | throwError "I didn't expect this claim."
      let q := p.beta #[stack]
      let (``Exists, #[_, p']) := q.getAppFnArgs | throwError "I didn't expect this claim."
      mkLambdaFVars xs (mkApp4 (mkConst ``Exists.intro [1]) natType p stack (mkApp4 (mkConst ``Exists.intro [1]) natType p' roomIs (saying (p'.beta #[roomIs]) proof)))
    let hyps := that ++ #[libVar, a, there, low_] ++ inner ++ #[room]
    let value ← instantiateMVars (← mkLambdaFVars hyps (mkApp start right))
    let type ← instantiateMVars (← mkForallFVars hyps goal)
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := of `promise, levelParams := [], type, value }
where
  /-- `k ≤ spare.toNat`, because `k ≤ 1024`. -/
  fits (k least : Expr) (hard : TermElabM Expr) : TermElabM Expr := do
    let some n ← depth? k | hard
    if n > 1024 then return ← hard
    mkAppM ``Nat.le_trans #[← mkDecideProof (← leOf k (mkNatLit 1024)), least]

/-- How many bytes of code a function has. The kernel counts them again where it matters. -/
def codeLength (code : Name) : MetaM Nat := return (← bytesOf code).length

/-- A function that's ready to be defined. `body` gets everything that comes in, and then the function itself, or all of the ones that call each other. -/
structure Written where
  name     : Name
  type     : Expr
  body     : Expr
  /-- How big the arguments are, as a function of all of them, and the same as a function that the reader looks into. -/
  size?    : Option Expr
  measure? : Option Expr
  deriving Inhabited

/-- One of several functions that call each other, while they get written: what it's for, the name that it gets, its room, and what gets smaller. -/
structure Plan where
  what     : Expr
  name     : Name
  need     : Expr
  measure? : Option Expr
  deriving Inhabited

/-- The arguments of the second function, with everything that's known about them, and its type. -/
structure Signed where
  maker  : Maker
  /-- Everything that comes in, with the proof last, and the function's own arguments with what's left of the stack. -/
  all    : Array Expr
  given  : Array Expr
  /-- What the proof says, and the type of the whole function. -/
  pre    : Expr
  type   : Expr
  known  : List Known
  has    : List Has
  homeIs : Option Expr

/-- Make the second function for `what`. `root` is the function that somebody wants to compile, and `doing` are the ones that wait for this one. -/
partial def makeLow (way : Way) (backend : Backend) (root : Name) (doing : List Expr) (what : Expr) (how : Going) : TermElabM Low := do
  try write way backend root doing what how catch e =>
    if let .internal id _ := e then if id == needsSame then
      -- So this one needs the proof too, and all the ones that it calls and that call it back.
      for w in (← controlAt MetaM fun run => onlyLib way <| run (matesOf what)) do mark w (← nowSame.get)
    throw e
where
  write (way : Way) (backend : Backend) (root : Name) (doing : List Expr) (what : Expr) (how : Going) : TermElabM Low := Term.withoutErrToSorry <| controlAt MetaM fun run => onlyLib way <| run do
    let { careful, spares, .. } := how
    let ours := way
    let way := { way with early := way.early && how.early, packs := how.packs, framed := how.frames, parts := how.parts, reuses := how.reuses && !how.parts, regs := if how.frames then fun _ => 1000 else way.regs }
    let chip := backend.names
    if let some low := (lows.getState (← getEnv)).find? (fun l => l.what == what && l.chip == chip && !(if careful then l.deep else l.careful)) then return low
    fillIn way.counts
    let env ← getEnv
    if doing.contains what then 
      let names := doing.reverse.map fun w => m!"'{w.getLambdaBody.getAppFn}'"
      throwError "These functions call each other through something else, like through a function that one of them hands over, and so far I can't do that: {MessageData.andList names}"
    -- A long function has many parts, and each of them waits for the next one. Each of those is shorter, so that has an end.
    let waits := doing.filter fun w => !w.getLambdaBody.getAppFn.constName?.any (isPart env)
    if waits.length > 40 || doing.length > 1000 then throwError "I can't find an end to this. Each time that I look into it, it calls something new."
    let short (what : Expr) := match what.getLambdaBody.getAppFn with
      -- One that nobody proved to end has its code in `f.run`, and `f` is what people call it.
      | .const (.str f "run") _ => if env.contains (f ++ `within) then toString ((f.components.filter (!chip.components.contains ·)).getLastD f) else "run"
      | .const c _ => c.components.getLast!.toString
      | _ => "part"
    -- Functions that call each other get written together.
    let whats ← matesOf what
    for what in whats do lambdaTelescope what fun xs e => onlyOurs do
      for x in xs do
        let type ← inferType x
        if (← whnf type).isSort then throwError "So far I can only compile functions for one fixed type, and '{← x.fvarId!.getUserName}' can be any type."
        unless (← isProp type) || (← isWorld type) do sayable type
      sayable (← answerOf_ e).1
    let mut names := #[]
    for w in whats do
      let base := if doing.isEmpty && w == what then root ++ `making else root ++ .mkSimple s!"making_{short w}"
      let mut name := base
      let mut i := 1
      -- Its room comes first, and on the way there may already be another one that wants the same name.
      while names.contains name || [name, name ++ `room].any (← getEnv).contains || (← inWork.get).contains name do
        i := i + 1
        name := base.appendIndexAfter i
      names := names.push name
    let name := names[0]!
    if what.getLambdaBody.isAppOf ``applied then return ← handedOver name
    if what.getLambdaBody.isAppOf ``acted then return ← handedOver name (onRefs := true)
    if what.getLambdaBody.isAppOfArity ``byItself 2 then return ← onItsOwn name
    if ← lambdaTelescope what fun _ e => return (← asksHidden? e).isSome then return ← justLooking name
    let measures ← measuresIn whats
    let itself := (measures[0]?.join).isSome
    let used ← IO.mkRef (#[] : Array Low)
    -- Once it's written down how much room it needs, a second try can't start from here.
    let settled ← IO.mkRef false
    let lowFor (w : Expr) (args : Array Expr) : MetaM Low := do
      -- Whoever calls a new function doesn't know how deep it goes, so that one has to look itself.
      let careful := careful || w.getLambdaBody.getAppFn.constName?.any (isLift (← getEnv))
      let old ← getEnv
      let before ← inWork.get
      inWork.set (names.foldl (·.insert ·) before)
      let (low, _) ← try (withSpare w.getLambdaBody.getAppFn.constName? careful fun how => do
        let low ← makeLow ours backend root (whats.toList ++ doing) w how
        unless itself && low.deep do compileNow backend low how
        return low).run
        finally inWork.set before
      if itself && low.deep then
        -- `copies 3 x` always goes equally deep, also if `copies n x` doesn't. Then nobody has to look.
        let known := lows.getState (← getEnv)
        -- The same goes for a function that only makes calls like that. How much of the stack it needs is just a number then.
        let clear ← if !low.spare && !(low.most.beta args).hasFVar then pure true else if (known.find? (·.name == low.name)).any (·.uses.any fun u => u != low.name && known.any fun l => l.name == u && l.deep) then pure false else match ← measureFor? w with
          | some n => pure (← depth? (← zetaReduce (n.beta args))).isSome
          | none => pure false
        unless clear do throw (.internal needsCare)
        (compileNow backend low { careful, done := ← IO.mkRef none, work := ← IO.mkRef 0 }).run'
      unless old.contains low.name || (← settled.get) do how.done.set (some (← getEnv))
      used.modify fun l => if l.any (·.name == low.name) then l else l.push low
      return low
    let lifted := what.getLambdaBody.getAppFn.constName?.any (isLift (← getEnv))
    -- Counting how much room it needs also finds everything whose code has to be there.
    let places ← IO.mkRef (#[] : Array Low)
    let place (low : Low) : MetaM Unit := places.modify fun l => if l.any (·.name == low.name) then l else l.push low
    let sunk ← IO.mkRef false
    let sinks : MetaM Unit := do
      if careful then throw (.internal needsSpare)
      sunk.set true
    let needs ← addRooms root (whats.zip names |>.map fun (w, n) => (if doing.isEmpty && w == what then root ++ `room else n ++ `room, w)) way measures lowFor spares place sinks (if how.parts && how.sure then none else some how.work) (if how.parts then none else how.most?)
    settled.set true
    let (placed, block?) ← putInText name backend (← places.get)
    let homed := !placed.isEmpty
    let plans := (whats.zip names).mapIdx fun i (what, name) => ({ what, name, need := needs[i]!, measure? := (measures[i]?).join } : Plan)
    let base : Maker := { way, desk := default, y := default, R := default, b := default, n := default, answer := default, made := default, what, self := default, lowFor, placed, lifted, root }
    let kept := if homed then some (name ++ `kept) else none
    let mosts ← if plans.size == 1 then
        match plans[0]? with
        | none => throwError "nothing to do"
        | some p => pure #[← writeOne p base how spares kept]
      else writeAll plans base how spares kept
    let deep := (← sunk.get) || (← used.get).any (·.deep)
    for (p, most) in plans.zip mosts do
      -- Whoever asked for a call to `f` means the function that does the work too.
      if let some f := p.what.getLambdaBody.getAppFn.constName? then
        if Lean.Compiler.hasNoInlineAttribute (← getEnv) f || (← setApart.get).contains f then setEnv (← ofExcept (Lean.Compiler.setInlineAttribute (← getEnv) p.name .noinline))
      let lib := takesLib (← getConstInfo p.name).type
      modifyEnv (lows.addEntry · { name := p.name, chip, what := p.what, deep, careful := how.asked && spares, need? := some p.need, uses := (← used.get).map (·.name), lib, spare := spares, home := homed && !lifted, block?, kept? := kept, most })
    let some low := (lows.getState (← getEnv)).find? (·.name == name) | throwError "I lost '{name}'."
    return low
  /-- Everything that comes before the function's own work: its arguments, and what it wants to know about them. `most` stands for how many values it holds at once, until it's written. -/
  signed {α : Type} [Inhabited α] (p : Plan) (base : Maker) (spares : Bool) (kept : Option Name) (most : Expr) (k : Signed → TermElabM α) : TermElabM α := do
    let (what, need, way) := (p.what, p.need, base.way)
    let homed := !base.placed.isEmpty
    let lifted := base.lifted
    lambdaTelescope what fun xs e => onlyOurs do
    let (answer, isNew, onRefs) ← answerOf_ e
    let answerInst ← madeOf? answer
    let some inst := answerInst | throwError "I can't describe yet what a value of this type is made of:{indentExpr answer}"
    -- The arguments of the second function.
    let rec withArgs (l : List Expr) (params args values : Array Expr) (known : List Known) (has : List Has) (k : Array Expr → Array Expr → Array Expr → List Known → List Has → TermElabM α) : TermElabM α := do
      match l with
      | [] => k params args values known has
      | x :: l => do
        let type := (← inferType x).replaceFVars xs[:args.size] args
        let n := (← x.fvarId!.getUserName).eraseMacroScopes
        -- A number in a register, or a proof, which isn't there when the program runs.
        if (← mattersFor type) == .native || (← isProp type) then
          return ← withLocalDeclD n type fun x' => withArgs l (params.push x') (args.push x') values known has k
        -- The world is only there for the proofs.
        if ← isWorld type then
          return ← withLocalDeclD n (ghostType type) fun x' => withArgs l (params.push x') (args.push (ghostOut type x')) values known has k
        withLocalDeclD n (ghostType type) fun x' => withLocalDeclD (n.appendAfter "_word") wordType fun w => do
          let v := ghostOut type x'
          let free ← neverAddress type
          withArgs l (params ++ #[x', w]) (args.push v) (values.push v) (known ++ [{ v, word := w, type, free }]) (has ++ [.value v w v free]) k
    withLocalDeclD `desk wordType fun desk => do
    withArgs xs.toList #[desk] #[] #[] [] [] fun params args values known has => do
    -- From here on it's only about the new ones.
    let (answer, inst) := (answer.replaceFVars xs args, inst.replaceFVars xs args)
    withErasedFVars (xs.map (·.fvarId!)) do
    withLocalDeclsDND (if spares then #[(`spare, ghostType wordType)] else #[]) fun spare => do
    withLocalDeclsDND (if homed && !lifted then #[(`home, wordType)] else #[]) fun home => do
    let params := params ++ home ++ spare
    let spare := spare.map (ghostOut wordType)
    let yType := if isNew then mkApp2 (mkConst ``Asks) (mkNatLit 64) answer else if onRefs then aimFor answer else madeType
    -- What's in the references is the last argument but one, and the world comes after it.
    let has := has ++ (if onRefs then [.store args[args.size - 2]!] else [])
    withLocalDeclsDND #[(`y, ghostType yType), (`R, ghostType holdersType), (`b, ghostType natType), (`n, ghostType natType), (`P, poolType)] fun more => do
      let (y, R, b, n, P) := (more[0]!, more[1]!, more[2]!, more[3]!, more[4]!)
      let cur := what.beta args
      let made := mkApp2 (mkConst ``MadeOf.made [0]) answer inst
      let few ← leOf (← addOf (ghostOut natType b) (need.beta (args ++ spare))) (← addOf (leftOf desk P) (ghostOut natType n))
      let takes ← args.mapM fun x => do if values.contains x then return Takes_.value else if ← isWorld (← inferType x) then return .world else return .plain
      let maker : Maker := { base with desk, y, R, b, n, answer, made, isNew, onRefs, what, args, values, params := params ++ more, measure? := p.measure?, need? := some need, spare? := spare[0]?, home? := home[0]?, most, takes }
      let same ← (sameFor cur).run maker
      -- With references, it may also stop right here.
      let same := if onRefs then mkAnd same (maker.may args[args.size - 2]!) else same
      let rest ← match spare[0]? with
        | none => pure few
        | some x => (mkAnd few ·) <$> smallSpare x
      let pre := mkAnd (way.fine desk P (← sayAll has maker.tail)) (mkAnd same rest)
      -- The code of a new function finds out from its cell where it is itself.
      let homeIs ← if let some x := home[0]? then pure (some x) else if !homed then pure none else do
        some <$> mkAppM ``BitVec.ofNat #[mkNatLit 64, ← mkAppM ``Prod.fst #[args[0]!]]
      let pre ← match homeIs, kept with
        | some _, some kept => do
          let .app (.app (.const ``And _) f) (.app (.app (.const ``And _) s) rest) := pre | throwError "no condition"
          pure (mkAnd f (mkAnd s (mkAnd rest (← keptAt way kept home[0]? args[0]!))))
        | _, _ => pure pre
      let pre := mkAnd pre (way.few (ghostOut holdersType R) (mkAppN most (args ++ spare)))
      withLocalDeclD `h pre fun h => do
        let all := (params ++ more).push h
        let type ← mkForallFVars all (← resultType.run maker)
        k { maker, all, given := args ++ spare, pre, type, known, has, homeIs }

  /-- How many values it holds at once is a function of its arguments. -/
  mostTypeOf (what : Expr) (spares : Bool) : MetaM Expr := lambdaTelescope what fun xs _ => do
    withLocalDeclsDND (if spares then #[(`spare, wordType)] else #[]) fun spare => do mkForallFVars (xs ++ spare) natType

  /-- What gets smaller, with a name that both Lean and the reader see. -/
  sizeFor (p : Plan) (s : Signed) : MetaM (Option Expr) := p.measure?.mapM fun measure => do
    let size := p.name ++ `size
    let value ← mkLambdaFVars s.all.pop (measure.beta s.maker.args)
    addDecl <| .defnDecl { name := size, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
    return mkConst size

  /-- The type of a function that's called in here, if it calls this one back, or if it's this one: then it also says why that ends. -/
  selfTypeFor (s : Signed) (own size? : Option Expr) (type : Expr) : MetaM Expr := do
    let (some own, some size) := (own, size?) | return type
    forallTelescope type fun ys result => onlyOurs do
      mkForallFVars ys (← mkArrow (← ltOf (mkAppN size ys[:ys.size - 1]) (mkAppN own s.all.pop)) result)

  /-- What the function does, in registers. The proofs that it doesn't hold too many values wait: `mark` stands for them. -/
  bodyFor (p : Plan) (s : Signed) (maker : Maker) (kept : Option Name) (h : Expr) : TermElabM Expr := do
    let (args, need, way, P) := (maker.args, p.need, maker.way, maker.params.back!)
    let (few', h) := (Expr.proj ``And 1 h, Expr.proj ``And 0 h)
    let maker := { maker with few := few' }
    let spare := maker.spare?.toArray
    let (b, n) := (maker.b, maker.n)
    let same ← (sameFor (p.what.beta args)).run maker
    let same := if maker.onRefs then mkAnd same (maker.may args[args.size - 2]!) else same
    let few ← leOf (← addOf (ghostOut natType b) (need.beta (args ++ spare))) (← addOf (leftOf maker.desk P) (ghostOut natType n))
    let body ← (do
      noting (← inferType (.proj ``And 0 h)) (.proj ``And 0 h) fun fine => do
        let h' := Expr.proj ``And 1 h
        noting same (.proj ``And 0 h') fun same => do
          let (same, passed) := if maker.onRefs then (Expr.proj ``And 0 same, Expr.proj ``And 1 same) else (same, default)
          let h' := Expr.proj ``And 1 h'
          notingHome kept fine P s.homeIs h' fun h' => do
          notingSmall h' fun h' => do
          noting few h' fun few => do
            -- Every argument gets a name of its own.
            naming_ args #[] fun names => do
              let sub (e : Expr) : Expr := e.replace fun x => (args.zip names).findSome? fun (a, n) => if x == a && !a.isFVar then some n else none
              let known := s.known.map fun k => { k with v := sub k.v, type := sub k.type }
              let has := s.has.map fun | .value v w said f => .value (sub v) w (sub said) f | .store S => .store (sub S) | h => h
              let needs := need.beta (names ++ spare)
              unseen needs (fun x => return (← leOf (← addOf (ghostOut natType b) x) (← addOf (leftOf maker.desk P) (ghostOut natType n)), few)) fun atom => do
              let s : Now := { P, fine, has, known, cur := p.what.beta names, same, passed, needs, atom, bits := ← way.natBits, intBits := ← way.intBits, packs := way.packs }
              let s := { s with fine := saying (← s.fineFor has) fine, same := saying (← sameFor s.cur) same }
              withReader ({ · with args := names, values := maker.values.map sub }) do
                let (needs', is) ← opened need (names ++ spare)
                s.goesOn needs' is fun s => do running (← opening s) : MakeM Expr).run maker
    instantiateMVars body

  /-- `mark i l c p h` proves `l + c ≤ most`, with `h : p`. -/
  withMark {α : Type} (most : Expr) (given : Array Expr) (k : Expr → TermElabM α) : TermElabM α := do
    let markType ← withLocalDeclsDND #[(`i, natType), (`l, natType), (`c, natType), (`p, .sort 0)] fun xs => do
      withLocalDeclD `h xs[3]! fun h => do mkForallFVars (xs.push h) (← leOf (← addOf xs[1]! xs[2]!) (mkAppN most given))
    withLocalDeclD `mark markType k

  tooLong (p : Plan) (how : Going) (body : Expr) : MetaM Bool := do
    let size ← body.numObjs
    if !how.shorter && size > long then if let some f := p.what.getLambdaBody.getAppFn.constName? then unless (← callers f (often := true)).isEmpty do throw (.internal needsShorter)
    return size > long / 5

  /-- Write one function by itself. This gives back how many values it holds at once. -/
  writeOne (p : Plan) (base : Maker) (how : Going) (spares : Bool) (kept : Option Name) : TermElabM Expr := do
    let found ← IO.mkRef (default : Expr)
    withLocalDeclD `most (← mostTypeOf p.what spares) fun most => signed p base spares kept most fun s => withMark most s.given fun mark => do
      let sites ← IO.mkRef #[]
      let size? ← sizeFor p s
      let selfType ← selfTypeFor s size? size? s.type
      withLocalDeclD p.name selfType fun self => do
        let given := s.all.back!
        let body ← bodyFor p s { s.maker with self, size?, mark, sites? := some sites } kept given
        let isLong ← tooLong p how body
        let (own, others) := Site.sums (← sites.get)
        let (most', body) ← counted p.what p.measure? spares (← sites.get) mark most s.given body own others
        found.set most'
        let known := unnamed most most'
        withLocalDeclD `h (known s.pre) fun h => withLocalDeclD p.name (known selfType) fun self' => do
          let body := (known body).replaceFVars #[given, self] #[h, self']
          addLow p.name (s.all.pop.push h) (known s.type) self' (← nameProofs p.name isLong body) size? (p.measure?.map (·.beta s.maker.args)) (always := base.lifted)
    return ← found.get

  /-- Write several functions that call each other. First come the types of all of them, then what each of them does, and then they all get defined at once. -/
  writeAll (plans : Array Plan) (base : Maker) (how : Going) (spares : Bool) (kept : Option Name) : TermElabM (Array Expr) := do
    let mostTypes ← plans.mapM fun p => return (p.name ++ `most, ← mostTypeOf p.what spares)
    withLocalDeclsDND mostTypes fun mosts => do
      let mates ← (plans.zip mosts).mapM fun (p, most) => signed p base spares kept most fun s => do
        return (({ what := p.what, self := default, measure? := p.measure?, size? := ← sizeFor p s, need? := some p.need, most, takes := s.maker.takes } : Mate), s.type)
      -- What each of them does, as a function of everything that comes in and of all of them.
      let mut bodies := #[]
      for i in [0:plans.size] do
        let p := plans[i]!
        let body ← signed p base spares kept mosts[i]! fun s => withMark mosts[i]! s.given fun mark => do
          let sites ← IO.mkRef #[]
          let own := (mates[i]!).1.size?
          let types ← mates.mapM fun (t, type) => return (t.what.getLambdaBody.getAppFn.constName?.getD `f, ← selfTypeFor s own t.size? type)
          withLocalDeclsDND types fun selves => do
            let mates' := (mates.zip selves).map fun ((t, _), self) => { t with self }
            let others := (mates'.zipIdx.filter (·.2 != i)).map (·.1)
            let body ← bodyFor p s { s.maker with self := selves[i]!, size? := own, mark, sites? := some sites, mates := others } kept s.all.back!
            return (← mkLambdaFVars (s.all ++ selves) body, ← mkLambdaFVars (s.all ++ selves) (mkAppN (mkConst ``Unit.unit) s.given), ← sites.get, mark, ← tooLong p how body)
        bodies := bodies.push body
      -- They have to agree on how many each step down takes.
      let (each, least) := bodies.foldl (fun (a, b) (_, _, sites, _) => let ((x, y), _) := Site.sums sites; (max a x, max b y)) (0, 0)
      if bodies.any fun (_, _, sites, _) => !(Site.sums sites).2.isEmpty then throwError "These functions call each other, and one of them also calls a function whose stack depends on what it gets. So far I can't put a number on that."
      let mosts' ← plans.mapM fun p => mostOf p.what p.measure? spares (each, least) #[]
      let known (e : Expr) : Expr := (mosts.zip mosts').foldl (fun e (m, m') => unnamed m m' e) e
      let size? := mates.map (·.1.size?)
      let mut lows := #[]
      for i in [0:plans.size] do
        let p := plans[i]!
        let (body, given, sites, mark, isLong) := bodies[i]!
        let body ← lambdaTelescope body fun ys body => do
          let given := (given.beta ys).getAppArgs
          let (_, body) ← counted p.what p.measure? spares sites mark mosts[i]! given body (each, least) #[] known
          return known (← mkLambdaFVars ys body)
        lows := lows.push ({ name := p.name, type := known mates[i]!.2, body := ← lambdaTelescope body fun ys body => do mkLambdaFVars ys (← nameProofs p.name isLong body), size? := size?[i]!, measure? := p.measure? } : Written)
      addLows lows
      return mosts'

  /-- If it can use what's left of the stack, that's what counts. If it calls itself, or a function that calls it back, it holds `each` values for each step down. -/
  lastOf (measure? : Option Expr) (spares : Bool) (sums : Nat × Nat) (args : Array Expr) : MetaM Expr := do
    let (each, least) := sums
    if spares then return ← addOf (← mkAppM ``BitVec.toNat #[args.back!]) (mkNatLit 1024)
    if each == 0 then return mkNatLit least
    addOf (← mkAppM ``HMul.hMul #[mkNatLit each, (measure?.getD default).beta args]) (mkNatLit least)
  /-- How many values the function holds at once, as a function of its arguments: `max other₁ (max other₂ … last)`. -/
  mostOf (what : Expr) (measure? : Option Expr) (spares : Bool) (sums : Nat × Nat) (others : Array Expr) : MetaM Expr := lambdaTelescope what fun xs _ => do
    withLocalDeclsDND (if spares then #[(`spare, wordType)] else #[]) fun spare => do
      let xs := xs ++ spare
      mkLambdaFVars xs (← others.foldrM (init := ← lastOf measure? spares sums xs) fun a b => do mkAppM ``Max.max #[a.beta xs, b])
  /-- Now that's clear, and every `mark` gets its proof. `known` puts in how many values the functions hold that call this one back. -/
  counted (what : Expr) (measure? : Option Expr) (spares : Bool) (sites : Array Site) (mark name : Expr) (args : Array Expr) (body : Expr) (sums : Nat × Nat) (others : Array Expr) (known : Expr → Expr := id) : MetaM (Expr × Expr) := do
    let (each, base) := sums
    if sites.any (· matches .again _) && !others.isEmpty then throwError "It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that."
    if spares && (base > 1024 || sites.any fun | .spent c | .again c => c > 256 | _ => false) then throwError "This function holds more values at once than it can while it calls functions that somebody handed over."
    let last := lastOf measure? spares sums
    let maxOf (a b : Expr) := mkAppM ``Max.max #[a, b]
    let most ← mostOf what measure? spares sums others
    -- `l ≤ last`, and from there to `l ≤ most`.
    let lastHere ← last args
    let mut tails := #[lastHere]
    for a in others.reverse do tails := tails.push (← maxOf (a.beta args) tails.back!)
    tails := tails.reverse
    let mut paths := #[mkApp (mkConst ``Nat.le_refl) tails[0]!]
    for i in [0:others.size] do paths := paths.push (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_max_right #[others[i]!.beta args, tails[i + 1]!], paths[i]!])
    let whole := tails[0]!
    let upTo ← others.mapIdxM fun i a => do mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_max_left #[a.beta args, tails[i + 1]!], paths[i]!]
    let toLast (l h : Expr) : Expr := if others.isEmpty then h else mkAppN (mkConst ``Nat.le_trans) #[l, lastHere, whole, h, paths.back!]
    let prove (i : Nat) (l c h : Expr) : Expr :=
      let sum := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) natType natType natType (mkApp2 (mkConst ``instHAdd [0]) natType (mkConst ``instAddNat)) l c
      let lit (a b : Expr) := Stack.leLit a b
      let measured := fun (k : Expr → Expr) => if let some μ := measure? then k (μ.beta args) else default
      match sites[i]! with
      | .fixed _ => toLast sum <|
        if spares then mkAppN (mkConst ``Nat.le_trans) #[sum, mkNatLit 1024, lastHere, lit sum (mkNatLit 1024), mkApp2 (mkConst ``Nat.le_add_left) (mkNatLit 1024) (lastHere.getArg! 4)]
        else if each == 0 then lit sum lastHere
        else measured fun μ => mkAppN (mkConst ``fewer_there) #[mkNatLit each, mkNatLit base, μ, sum, lit sum (mkNatLit base)]
      | .again _ =>
        if spares then match l.find? (·.isAppOfArity ``spend 2) with
          | some e => mkApp4 (mkConst ``spend_few) e.appFn!.appArg! e.appArg! c (lit c (mkNatLit 256))
          | none => mkApp (mkConst ``Nat.le_refl) sum
        else if each == 0 then lit sum lastHere
        else measured fun μ => mkAppN (mkConst ``fewer_below) #[mkNatLit each, mkNatLit base, μ, (l.getArg! 4).getArg! 5, c, h, lit c (mkNatLit each)]
      | .spent _ => toLast sum <| match l.find? (·.isAppOfArity ``spend 2) with
          | some e => mkApp4 (mkConst ``spend_few) e.appFn!.appArg! e.appArg! c (lit c (mkNatLit 256))
          | none => default
      | .other all => upTo[(others.idxOf all)]!
    let rec go (e : Expr) : Expr := e.replace fun e =>
      if e.getAppFn == mark && e.getAppNumArgs == 5 then
        let xs := e.getAppArgs
        some (prove (xs[0]!.nat?.getD 0) (known (unnamed name most (go xs[1]!))) xs[2]! (go xs[4]!))
      else none
    return (most, go body)
  /-- What the name `x` stands for, instead of the name. -/
  unnamed (x v e : Expr) : Expr := e.replace fun e => if e.getAppFn == x then some (v.beta (e.getAppArgs.map (unnamed x v))) else none
  /-- Put the code of all of these in one row, and say what has to be true about it. -/
  putInText (name : Name) (backend : Backend) (lows : Array Low) : TermElabM (Array Placed × Option (Name × Nat)) := do
    if lows.isEmpty then return (#[], none)
    let mut after := 0
    let mut placed := #[]
    let mut blocks := []
    for low in lows.reverse do
      let env ← getEnv
      if isLift env low.what.getLambdaBody.getAppFn.constName! then
        compileLow backend low.name
        promising way backend low
        let code := low.name ++ backend.names ++ `code
        let size ← codeLength code
        placed := placed.push { low, before := after + size : Placed }
        after := after + size
        blocks := mkConst code :: blocks
      else placed := placed.push { low, before := after : Placed }
      if let some (block, size) := low.block? then
        after := after + size
        blocks := mkConst block :: blocks
    placed := placed.reverse
    let bytes := mkApp (mkConst ``List [0]) (mkConst ``Byte)
    let some first := blocks.getLast? | throwError "no code"
    let value ← blocks.dropLast.foldrM (init := first) fun a b => mkAppM ``HAppend.hAppend #[a, b]
    let block := name ++ `block
    addAndCompile <| .defnDecl { name := block, levelParams := [], type := bytes, value, hints := .abbrev, safety := .safe }
    -- What has to be there.
    let kept ← withLocalDeclD `home wordType fun home => do
      let parts ← placed.mapM fun p => do
        let at_ ← mkAppM ``HSub.hSub #[home, wordIs p.before]
        if isLift (← getEnv) p.low.what.getLambdaBody.getAppFn.constName! then closing.keptBy way p.low at_ else
          pure (mkApp2 (mkConst (p.low.kept?.getD .anonymous)) libVar at_)
      mkLambdaFVars #[libVar, home] (parts.pop.foldr mkAnd parts.back!)
    addDecl <| .defnDecl { name := name ++ `kept, levelParams := [], type := ← inferType kept, value := kept, hints := .abbrev, safety := .safe }
    return (placed, some (block, after))
  /-- Where the code of the functions that it makes ends. The code of a new function finds that in its cell. That comes last of all. -/
  notingHome (kept? : Option Name) (fine P : Expr) (homeIs : Option Expr) (h : Expr) (k : Expr → MakeM Expr) : MakeM Expr := do
    let (some x, some kept) := (homeIs, kept?) | k h
    let m ← read
    let kept (x : Expr) := mkApp2 (mkConst kept) libVar x
    let h' := Expr.proj ``And 0 h
    if let some _ := m.home? then return ← noting (kept x) (.proj ``And 1 h) fun kept => withReader ({ · with kept? := some kept }) (k h')
    let facts ← mkAppM ``Fine.home #[fine, .proj ``And 1 (.proj ``And 1 h)]
    let shift := mkNatLit (← inWord (mkApp (mkConst ``Layout.nat) m.way.layout)).1
    let word ← mkAppM ``HShiftRight.hShiftRight #[mkAppN (mkConst ``Pool.get) #[mkNatLit 64, P, m.params[2]!, mkApp2 (mkConst ``Counts.linkAt) m.way.layout m.way.C, .proj ``And 0 facts], shift]
    naming `home wordType word fun home => do
      let f ← withLocalDeclD `z wordType fun z => do mkLambdaFVars #[z] (kept z)
      let same := saying (eqOf wordType home x) (← mkAppM ``Eq.trans #[← mkCongrArg (← withLocalDeclD `z wordType fun z => do mkLambdaFVars #[z] (← mkAppM ``HShiftRight.hShiftRight #[z, shift])) (← mkAppM ``Pool.get_eq #[P, m.params[2]!, mkApp2 (mkConst ``Counts.linkAt) m.way.layout m.way.C, .proj ``And 0 facts]), .proj ``And 1 facts])
      noting (kept home) (← mkAppM ``Eq.mpr #[← mkCongrArg f same, .proj ``And 0 (.proj ``And 1 h)]) fun kept => withReader ({ · with home? := some home, kept? := some kept }) (k h')
  /-- If there's a number for how much of the stack is left, it's below 2³¹. That comes last. -/
  notingSmall (h : Expr) (k : Expr → MakeM Expr) : MakeM Expr := do
    let some x := (← read).spare? | k h
    noting (← smallSpare x) (.proj ``And 1 h) fun small => withReader ({ · with small? := some small }) (k (.proj ``And 0 h))
  /-- For a function that somebody handed over there's only one step, and everybody calls the same code for that. -/
  handedOver (name : Name) (onRefs : Bool := false) : TermElabM Low := do
    let chip := backend.names
    let some backend := [x86, arm].find? (·.names == chip) | throwError "I don't know this computer."
    lambdaTelescope what fun xs e => do
      let inst (t : Expr) : MetaM Expr := do
        let some i ← madeOf? t | throwError "I can't describe yet what a value of this type is made of:{indentExpr t}"
        return i
      let get (α x : Expr) := mkApp2 (mkConst ``Held.get (madeLevel α)) α x
      -- How much room it can need, and everything that the two functions and the theorem want to know first.
      let (levels, common, room) ← if onRefs then do
          let #[σ, β, α, F, x, S, _] := e.getAppArgs | throwError "I didn't expect this call:{indentExpr e}"
          let common := #[σ, β, α, ← inst α, ← inst β]
          let m := mkApp3 (mkConst ``MadeOf.made (madeLevel α)) α common[3]! (get α x)
          pure (madeLevel α, common, fun spare => mkAppN (mkConst ``Lib.roomOn) #[way.target, way.layout, way.C, libVar, σ, β, m, .app F (get α x), S, spare])
        else do
          let #[α, β, f, x] := e.getAppArgs | throwError "I didn't expect this call:{indentExpr e}"
          pure ([], #[α, β, ← inst α, ← inst β], fun spare => mkAppN (mkConst ``Lib.room) #[way.target, way.layout, way.C, libVar, α, β, f, get α x, spare])
      let need ← withLocalDeclD `spare wordType fun spare => do mkLambdaFVars (xs.push spare) (room spare)
      let most ← withLocalDeclD `spare wordType fun spare => do mkLambdaFVars (xs.push spare) (← addOf (← mkAppM ``BitVec.toNat #[spare]) (mkNatLit 1024))
      let common := #[way.layout, way.target, way.C] ++ common.push libVar
      let value ← mkLambdaFVars #[libVar] (mkAppN (mkConst (if onRefs then ``Lib.acting else ``Lib.calling) levels) common)
      addDecl <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .regular 0, safety := .safe }
      let .ok env := Compiler.setInlineAttribute (← getEnv) name .noinline | throwError "'{name}' can't be marked."
      setEnv env
      let of (part : Name) := name ++ backend.names ++ part
      addBytes (of `code) (← bytesOf backend.handed)
      let right := mkAppN (mkConst (if onRefs then backend.actingRight else backend.handedRight) levels) (if onRefs then #[libVar, e.getArg! 2, e.getArg! 0, e.getArg! 1] ++ common[6:8] else #[libVar] ++ common[3:7])
      let same (e : Expr) : MetaM Expr := do
        -- The claim says the names that are only for this function.
        forallTelescope e fun ys claim => do
          let args := claim.getAppArgs
          mkForallFVars (#[libVar] ++ ys) (mkAppN claim.getAppFn (args.set! 6 (mkConst (of `code)) |>.set! 8 (mkAppN (mkApp (mkConst name) libVar) ys)))
      addDecl <| .thmDecl { name := of `compiled, levelParams := [], type := ← same (← inferType right), value := ← mkLambdaFVars #[libVar] right }
      let keeps := mkAppN (mkConst (if onRefs then ``Lib.acting_keeps else ``Lib.calling_keeps) levels) common
      let keepsType ← forallTelescope (← inferType keeps) fun ys claim => do mkForallFVars (#[libVar] ++ ys) (mkApp claim.appFn! (mkAppN (mkApp (mkConst name) libVar) ys))
      addDecl <| .thmDecl { name := of `keeps, levelParams := [], type := keepsType, value := ← mkLambdaFVars #[libVar] keeps }
      modifyEnv (callees.addEntry · (name ++ backend.names, { stack := 0, isC := false, trusts := #[] }))
      let low : Low := { name, chip, what, need? := some need, most, lib := true, spare := true, handed := true }
      modifyEnv (lows.addEntry · low)
      return low
  /-- A function from numbers to a number. -/
  onItsOwn (name : Name) : TermElabM Low := do
    let value ← lambdaTelescope what fun xs e => do mkLambdaFVars xs e.appArg!
    addDecl <| .defnDecl { name, levelParams := [], type := ← inferType what, value, hints := .regular 0, safety := .safe }
    let .ok env := Compiler.setInlineAttribute (← getEnv) name .noinline | throwError "'{name}' can't be marked."
    setEnv env
    setIrreducibleAttribute name
    let low : Low := { name, chip := backend.names, what }
    modifyEnv (lows.addEntry · low)
    return low
  /-- A function for `x.hash`. It only looks at `x`, and gives back the number with the proof. -/
  justLooking (name : Name) : TermElabM Low := do
    let chip := backend.names
    lambdaTelescope what fun xs e => onlyOurs do
      let x := xs[0]!
      let type ← inferType x
      withLocalDeclsDND #[(`desk, ghostType wordType), (`x, ghostType type), (`w, wordType), (`R, ghostType holdersType), (`P, markBorrowed poolType)] fun all => do
      let #[desk, x', w, R, P] := all | throwError "I lost an argument."
      let v := ghostOut type x'
      let f := e.appFn!
      let answer ← whnf (← inferType e)
      -- A number of 64 bits goes back as a word.
      let whole := answer.isConstOf ``UInt64
      let bits (e : Expr) := if whole then mkApp (mkConst ``UInt64.toBitVec) e else e
      let answer := if whole then wordType else answer
      let is ← withLocalDeclD `n answer fun n => do mkLambdaFVars #[n] (eqOf answer n (bits (mkApp f v)))
      let gives := mkApp2 (mkConst ``Subtype [1]) answer is
      let lost := mkConst ``Nat.zero
      let maker : Maker := { way, desk := ghostOut wordType desk, y := lost, R, b := lost, n := lost, answer, made := lost, what, self := default, args := #[v], values := #[v], params := all, root, gives? := some gives
                             lowFor := fun w _ => throwError "I didn't expect this call:{indentExpr w}" }
      let has := [Has.value v w v false]
      let fineType := way.fine maker.desk P (← sayAll has maker.tail)
      withLocalDeclD `h fineType fun h => do
        let body ← (noting fineType h fun fine => do
          let s : Now := { P, fine, has, known := [{ v, word := w, type, free := false }], cur := lost, same := lost, needs := lost, atom := lost, short := true, bits := ← way.natBits, intBits := ← way.intBits }
          let result (n h : Expr) : MakeM Expr := return mkApp4 (mkConst ``Subtype.mk [1]) answer is (bits n) (saying (eqOf answer (bits n) (bits (mkApp f v))) (← if whole then mkAppM ``of_word #[h] else pure h))
          looking s v fun s => do
            let some { now? := some (now, same, parts), .. } := s.knownFor v | throwError "I don't know which constructor this is:{indentExpr v}"
            -- `f now = f v`
            let same ← mkEqSymm (← mkCongrArg f same)
            let some p := parts.find? fun p => p.hidden?.any (·.getAppFn == f.getAppFn) | result (← workedOut (mkApp f now)) same
            loading s v p (fun _ => throwError "there's nothing more to do") (just? := some fun n h => do result n (← mkEqTrans (← mkEqSymm h) same)) : MakeM Expr).run maker
        let value ← nameProofs name false (← instantiateMVars body)
        let own := all.push h
        addDecl <| .defnDecl { name, levelParams := [], type := ← mkForallFVars own gives, value := ← mkLambdaFVars own value, hints := .regular 0, safety := .safe }
    let .ok env := Compiler.setInlineAttribute (← getEnv) name .noinline | throwError "'{name}' can't be marked."
    setEnv env
    -- Nobody should look into it to see if two calls are the same. With many constructors that would take forever.
    setIrreducibleAttribute name
    let low : Low := { name, chip, what }
    modifyEnv (lows.addEntry · low)
    return low
  /-- What the function does, instead of its name. -/
  opening (s : Now) : MakeM Now := do
    let some (e', same?) ← insideOf s.cur | return s
    return { (← s.swap (← inferType s.cur) id s.cur e' same?) with said := s.said }
  /-- How much room it needs, written out, and the proof that it's the same. -/
  opened (need : Expr) (args : Array Expr) : MetaM (Expr × Expr) := do
    let .const room _ := need.getAppFn | throwError "no name"
    let e := need.beta args
    if (← getEnv).contains (room ++ `does) then
      let h := mkAppN (mkConst (room ++ `does)) (need.getAppArgs ++ args)
      let some (_, _, rhs) := (← inferType h).eq? | throwError "no equation"
      return (rhs, h)
    let some e' ← unfoldDefinition? e | throwError "I can't look into '{room}'."
    return (e'.headBeta, saying (eqOf natType e e'.headBeta) (mkApp2 (mkConst ``rfl [1]) natType e))
  /-- `f.room`: how many boxes `f` can need. Functions that call each other get one each, all at once. -/
  addRooms (root : Name) (rooms : Array (Name × Expr)) (way : Way) (measures : Array (Option Expr)) (lowFor : Expr → Array Expr → MetaM Low) (spares : Bool) (place : Low → MetaM Unit) (sinks : MetaM Unit) (work? : Option (IO.Ref Nat)) (most? : Option Nat) : TermElabM (Array Expr) := do
    -- Its arguments, with what's left of the stack.
    let opening {α : Type} [Inhabited α] (what : Expr) (k : Array Expr → Array Expr → Expr → TermElabM α) : TermElabM α := lambdaTelescope what fun args e => onlyOurs do
      withLocalDeclsDND (if spares then #[(`spare, wordType)] else #[]) fun spare => k args spare e
    let mates ← (rooms.zip measures).mapM fun ((name, what), plain?) => opening what fun args spare _ => do
      let xs := args ++ spare
      let measure? ← plain?.mapM fun measure => mkLambdaFVars xs (measure.beta args)
      let size? ← measure?.mapM fun measure => do
        -- It may be there from the first try.
        let mut size := name ++ `size
        let mut i := 1
        repeat
          let some (.defnInfo d) := (← getEnv).find? size | break
          if d.value == measure then return mkConst size
          i := i + 1
          size := name ++ (`size).appendIndexAfter i
        addDecl <| .defnDecl { name := size, levelParams := [], type := ← inferType measure, value := measure, hints := .abbrev, safety := .safe }
        return mkConst size
      return (({ what, self := default, measure? := plain?, size? } : Mate), ← mkForallFVars xs natType, measure?)
    let all? := work?
    let work? ← if work?.isNone then pure none else some <$> IO.mkRef 0
    let written ← (rooms.zipIdx).mapM fun ((name, what), i) => opening what fun args spare e => do
      let xs := args ++ spare
      let own? := (mates[i]!).1.size?
      let types ← (rooms.zip mates).mapM fun ((name, _), t, type, _) => do
        let (some own, some size) := (own?, t.size?) | return (name, type)
        return (name, ← forallTelescope type fun ys _ => onlyOurs do mkForallFVars ys (← mkArrow (← ltOf (mkAppN size ys) (mkAppN own xs)) natType))
      withLocalDeclsDND types fun selves => do
        let all := (mates.zip selves).map fun ((t, _), self) => { t with self }
        let maker : Maker := { way, desk := default, y := default, R := default, b := default, n := default, answer := ← inferType e, made := default, what, self := selves[i]!, args, measure? := (mates[i]!).1.measure?, size? := own?, lowFor, spare? := spare[0]?, place, sinks, root, work?, most?, mates := (all.zipIdx.filter (·.2 != i)).map (·.1) }
        let (known, has) ← heldAtFirst args
        let cur := (← insideOf e).elim e (·.1)
        let s : Now := { P := default, fine := default, has, known, cur, same := default, needs := default, atom := default, bits := ← way.natBits, intBits := ← way.intBits, packs := way.packs }
        let body ← (costing s).run maker
        return { name, type := (mates[i]!).2.1, body := ← mkLambdaFVars (xs ++ selves) (plainCalls (noLets (← instantiateMVars body))), size? := own?, measure? := (mates[i]!).2.2 : Written }
    if let (some all, some work) := (all?, work?) then
      let now ← work.get
      -- The parts have to take most of the work away. Otherwise there's only more to call.
      let inOne ← all.get
      if !way.parts || 2 * now > inOne then all.set now
      if way.parts && 2 * now > inOne then throw (.internal needsWhole)
    addLows written (made := false)
    rooms.mapM fun (name, _) => withLib name
  noLets (e : Expr) : Expr := e.replace fun | .letE _ _ v b _ => some (noLets (b.instantiate1 (noLets v))) | _ => none
  /-- `f x` for a function that somebody handed over, the way that people write it. -/
  plainCalls (e : Expr) : Expr := e.replace fun e =>
    if e.isAppOfArity ``applied 4 then some (.app (plainCalls (e.getArg! 2)) (get (plainCalls e.appArg!)))
    else if e.isAppOfArity ``Held.get 2 then some (get (plainCalls e.appArg!)) else none
  get (x : Expr) : Expr := if x.isAppOfArity ``Held.mk 2 then x.appArg! else .proj ``Held 0 x
  naming_ (args done : Array Expr) (k : Array Expr → MakeM Expr) : MakeM Expr := do
    let some x := args[done.size]? | k done
    -- A type can speak of the others, above all what a proof proves, and from here on it's about their names.
    let type := (← inferType x).replace fun y => if y.isFVar then none else (args.zip done).findSome? fun (a, n) => if y == a then some n else none
    if ← isProp type then return ← imagining `h type x fun v => naming_ args (done.push v) k
    if x.isFVar then return ← naming_ args (done.push x) k
    imagining `x type x fun v => naming_ args (done.push v) k
  addLow (name : Name) (all : Array Expr) (type self body : Expr) (size? measure? : Option Expr) (made : Bool := true) (always : Bool := false) : TermElabM Unit := do
    -- The arguments of `measure?` are here already.
    addLows #[{ name, type, body := ← mkLambdaFVars (all.push self) body, size?, measure? := ← measure?.mapM fun m => mkLambdaFVars all m }] made always (direct := true)
  /-- Define them. If they call themselves or each other, it's by recursion over all their arguments together, and there's an equation for the reader that says what each of them does. `direct` says that `measure?` is already
  about everything that comes in, and not only about the arguments of the function that it's for. -/
  addLows (fs : Array Written) (made : Bool := true) (always : Bool := false) (direct : Bool := !made) : TermElabM Unit := do
    let lib := if always || fs.any (fun f => usesLib f.body || usesLib f.type) then #[libVar] else #[]
    if fs.any fun f => f.size?.any usesLib then throwError "So far a function that calls itself can't go by how big another function is."
    -- The proof that comes last doesn't count for how big the arguments are.
    let counts (l : Array Expr) : Array Expr := if made then l.pop else l
    let define (name : Name) (type value : Expr) : MetaM Unit := do
      -- When Lean compares a count with what it says, it should look into the count first, and not work out the numbers in there. With a large one, that would take forever.
      let env ← getEnv
      let hints := if made then .regular 0 else .regular (getMaxHeight env value + 1)
      addDecl <| .defnDecl { name, levelParams := [], type := ← mkForallFVars lib type, value := ← mkLambdaFVars lib value, hints, safety := .safe }
    -- What comes in, all of the functions, and what this one does.
    let opened {α : Type} [Inhabited α] (f : Written) (k : Array Expr → Array Expr → Expr → TermElabM α) : TermElabM α := lambdaTelescope f.body fun ys body => k ys[:ys.size - fs.size] ys[ys.size - fs.size:] body
    let some sizes := fs.mapM (·.size?) | do
      for f in fs do
        define f.name f.type (← opened f fun all _ body => mkLambdaFVars all body)
        -- So that the reader can say `rw [f.room]`.
        unless made do enableRealizationsForConst f.name
      return
    -- All the arguments in one.
    let rec packed (l : List Expr) : MetaM (Expr × Expr) := do
      match l with
      | [] => throwError "no arguments"
      | [x] => return (← inferType x, x)
      | x :: l => do
        let (β, v) ← packed l
        let α ← inferType x
        let (u, v') := (← getLevel α, ← getLevel β)
        let β ← mkLambdaFVars #[x] β
        return (mkApp2 (mkConst ``PSigma [u, v']) α β, mkApp4 (mkConst ``PSigma.mk [u, v']) α β x v)
    let unpacked (n : Nat) (x : Expr) : MetaM (Array Expr) := do
      let mut out := #[]
      let mut x := x
      for i in [0:n] do
        if i + 1 == n then out := out.push x else
          -- Written like this, it doesn't say the types of the parts. Those have the arguments in them, which have types in them, and so on, so with a dozen arguments that never ends.
          out := out.push (.proj ``PSigma 0 x); x := .proj ``PSigma 1 x
      return out
    -- For each function: the type of all its arguments together, how to put them together, how big they are, and what comes out.
    let parts ← (fs.zip sizes).mapM fun (f, size) => opened f fun all _ body => do
      let result ← inferType body
      let (α, whole) ← packed all.toList
      let sizeOf ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (mkAppN size (counts (← unpacked all.size x)))
      let motive ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (result.replaceFVars all (← unpacked all.size x))
      return (α, ← mkLambdaFVars all whole, sizeOf, motive, all.size, ← getLevel result, ← getLevel α)
    let level := (parts[0]!).2.2.2.2.2.1
    -- Several functions are one that gets the arguments of the first, or of the second, and so on.
    let rec sum (l : List (Expr × Level)) : Expr × Level := match l with
      | [] => (mkConst ``PUnit [1], 1)
      | [(α, u)] => (α, u)
      | (α, u) :: l => let (β, v) := sum l; (mkApp2 (mkConst ``PSum [u, v]) α β, mkLevelMax (mkLevelMax 1 u) v)
    let types := (parts.map fun p => (p.1, p.2.2.2.2.2.2)).toList
    let rec put (l : List (Expr × Level)) (i : Nat) (x : Expr) : Expr := match l, i with
      | [], _ | [_], _ => x
      | (α, u) :: l, 0 => let (β, v) := sum l; mkApp3 (mkConst ``PSum.inl [u, v]) α β x
      | (α, u) :: l, i + 1 => let (β, v) := sum l; mkApp3 (mkConst ``PSum.inr [u, v]) α β (put l i x)
    -- A function of the sum, from one for each part. `motive` gives a type for something in the sum.
    let rec each (l : List (Expr × Level)) (us : Level) (motive : Expr → MetaM Expr) (hs : List Expr) (x : Expr) : MetaM Expr := do
      match l, hs with
      | [_], [h] => return h.beta #[x]
      | (α, u) :: l, h :: hs =>
        let (β, v) := sum l
        let left ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (h.beta #[x])
        let right ← withLocalDeclD `y β fun y => do mkLambdaFVars #[y] (← each l us (fun y => motive (mkApp3 (mkConst ``PSum.inr [u, v]) α β y)) hs y)
        let m ← withLocalDeclD `x (sum ((α, u) :: l)).1 fun x => do mkLambdaFVars #[x] (← motive x)
        return mkAppN (mkConst ``PSum.rec [us, u, v]) #[α, β, m, left, right, x]
      | _, _ => throwError "I lost a function."
    let (α, αLevel) := sum types
    let sizeOf ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (← each types 1 (fun _ => return natType) (parts.toList.map (·.2.2.1)) x)
    let motive ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (← each types (mkLevelSucc level) (fun _ => return .sort level) (parts.toList.map (·.2.2.2.1)) x)
    let againFor (x : Expr) : MetaM Expr := withLocalDeclD `y α fun y => do mkForallFVars #[y] (← mkArrow (← ltOf (sizeOf.beta #[y]) (sizeOf.beta #[x])) (motive.beta #[y]))
    let steps ← (fs.zip parts).mapIdxM fun i (f, αᵢ, _, _, _, n, _) => withLocalDeclD `x αᵢ fun x => do
      withLocalDeclD `again (← againFor (put types i x)) fun again => opened f fun all selves body => do
        -- A function calls itself or another one with all its arguments and a proof.
        let gs ← selves.mapIdxM fun j self => do forallTelescope (← inferType self) fun ys _ => do mkLambdaFVars ys (mkApp2 again (put types j ((parts[j]!).2.1.beta ys.pop)) ys.back!)
        let body := (body.replaceFVars selves gs).replaceFVars all (← unpacked n x)
        mkLambdaFVars #[x, again] (← Core.betaReduce body)
    let step ← if let #[one] := steps then pure one else withLocalDeclD `x α fun x => do
      let typeOf (x : Expr) : MetaM Expr := do mkArrow (← againFor x) (motive.beta #[x])
      mkLambdaFVars #[x] (← each types (mkLevelMax αLevel level).normalize typeOf steps.toList x)
    let args := #[α, motive, sizeOf, step]
    let levels := [(level.normalize.dec).getD .zero, (αLevel.normalize.dec).getD .zero]
    let whole' := mkAppN (mkConst ``bySize levels) args
    for i in [0:fs.size] do
      let f := fs[i]!
      define f.name f.type (← opened f fun all _ _ => mkLambdaFVars all (mkApp whole' (put types i ((parts[i]!).2.1.beta all))))
    for i in [0:fs.size] do
      let f := fs[i]!
      opened f fun all selves body => do
        let does := f.name ++ `does
        let me (n : Name) := mkAppN (mkConst n) lib
        let gs ← selves.mapIdxM fun j self => do forallTelescope (← inferType self) fun ys _ => do mkLambdaFVars ys (mkAppN (me (fs[j]!).name) ys.pop)
        let result ← inferType body
        let rhs ← Core.betaReduce (body.replaceFVars selves gs)
        addDecl <| .thmDecl { name := does, levelParams := [], type := ← mkForallFVars (lib ++ all) (eqOf result (mkAppN (me f.name) all) rhs (← getLevel result)),
                              value := ← mkLambdaFVars (lib ++ all) (mkApp (mkAppN (mkConst ``bySize_eq levels) args) (put types i ((parts[i]!).2.1.beta all))) }
        let some measure := f.measure? | throwError "Nothing gets smaller."
        if made then
          let own ← if direct then pure (measure.beta all) else
            -- Out of everything that comes in, these are the function's own arguments.
            let some size := f.size? | throwError "Nothing gets smaller."
            pure ((← unfoldDefinition? (mkAppN size all.pop)).getD (mkAppN size all.pop))
          modifyEnv (forLoops.addEntry · (f.name, ← mkLambdaFVars (lib ++ all) own, does))
    if fs.size > 1 then for f in fs do modifyEnv (families.addEntry · (f.name, fs.map (·.name)))

/-- Is this a function that makes a value? One that answers with a number or with blocks goes another way. -/
partial def makesValue (f : Name) : MetaM Bool := do
  -- A function that works for every size of address is about blocks.
  if ← anySize f then return false
  let _ : Size := ⟨64⟩
  let whole := (← getConstInfo f).type
  forallTelescopeReducing whole fun xs type => do
    let type ← whnfR type
    -- A `Nat` fits in a register or it doesn't. If there's a value to clean up, that takes a pool anyway, and then the answer can be of any size.
    if type.isConstOf ``Nat then return ← (← realArgs xs).anyM fun (x, i) => do
      let α ← inferType x
      return !isMarkedBorrowed (argument whole i) && (← isValueType α) && (← passing? α).isNone
    let type ← match type.getAppFnArgs with | (``Asks, #[_, β]) => whnfR β | _ => pure type
    if type.isSort || (← isProp type) || (← isNumber type) then return false
    if (← passing? type).isSome then return false
    unless type.getAppFn.isConst do return false
    return (← anyLib do madeOf? type).isSome
where
  /-- A number, one of several names, or a structure with only that in it. -/
  isNumber (type : Expr) : MetaM Bool := do
    if ← isNative type then return true
    let type ← whnf type
    let some c := type.getAppFn.constName? | return false
    if ← isChoice c then return true
    let some i ← onlyField? c | return false
    let .inductInfo info ← getConstInfo c | return false
    forallTelescopeReducing (← inferType (mkAppN (mkConst info.ctors.head! type.getAppFn.constLevels!) type.getAppArgs[:info.numParams])) fun xs _ => do isNumber (← inferType xs[i]!)

/-- Has this function to do with blocks of memory? Then only one way is right for it. -/
def aboutBlocks (f : Name) : MetaM Bool := do
  if ← anySize f then return true
  forallTelescopeReducing (← getConstInfo f).type fun xs type => do
    if (← whnfR type).isAppOf ``Asks then return true
    (← realArgs xs).anyM fun (x, _) => return !(← Once.atoms .copy (← inferType x)).isEmpty

/-- Does this function get a value to keep? Cleaning that up takes a pool. -/
def keepsValue (f : Name) : MetaM Bool := do
  if ← aboutBlocks f then return false
  let _ : Size := ⟨64⟩
  let type := (← getConstInfo f).type
  forallTelescopeReducing type fun xs _ => do (← realArgs xs).anyM fun (x, i) => do
    let α ← inferType x
    return !isMarkedBorrowed (argument type i) && (← isValueType α) && (← passing? α).isNone

/-- Is there a `Nat` in what this function gets, or in its answer? That's a number of any size, so it may not fit in a register. The same goes for one that only has to be below a limit, like a `BitVec w`. -/
partial def hasNat (f : Name) : MetaM Bool := do
  if ← aboutBlocks f then return false
  forallTelescopeReducing (← getConstInfo f).type fun xs type => do
    ((← (← realArgs xs).mapM fun (x, _) => inferType x).push type).anyM isNat
where
  isNat (type : Expr) : MetaM Bool := do
    let type ← whnfR type
    if type.isConstOf ``Nat then return true
    if ← isNative type then return false
    if type.isAppOf ``BitVec || type.isAppOf ``Fin then return true
    type.getAppArgs.anyM fun α => do if (← inferType α).isSort then isNat α else return false

/-- `compile_def` for a function that makes a value: first the second function of `f` and of everything that it calls, then the code for each of them, and then the claim. -/
partial def compileMaking (backend : Backend) (f : Ident) (counts : Name := ``leanCounts) (other : Name := .anonymous) (may : Array Name := #[]) : TermElabM Unit :=
    withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) 4000)) <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let _ : Size := ⟨64⟩
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  let after := name ++ other ++ backend.names
  if (← getEnv).contains (after ++ `code) then throwError "There's already code for '{name}'."
  unless info.levelParams.isEmpty do throwError "So far I can only compile a function for certain types, and '{name}' is for all types."
  let what ← forallTelescopeReducing info.type fun xs _ => onlyOurs do
    for x in xs, i in [0:xs.size] do
      let type ← inferType x
      if isMarkedBorrowed (argument info.type i) && ((← mattersFor type) == .linked || ((← whnf type).isForall && !(← isProp type))) then
        throwError "So far a function that makes values gets everything to keep, so leave out the @& in front of the type of '{x}'."
    -- Lean writes `(n : Nat := 5)` as a type of its own, and for the function it's a `Nat` like any other.
    return (← mkLambdaFVars xs (mkAppN (mkConst name) xs)).replace fun | .app (.app (.const c _) α) _ => if c == ``optParam || c == ``autoParam then some α else none | _ => none
  let way := { ← wayFor counts with target := mkConst backend.target, regs := fun n => if n ≤ backend.limits.args then backend.limits.room n else 1000 }
  -- With references, it's about what comes of the function, given what's in them.
  let what := (← controlAt MetaM fun run => onlyLib way <| run <| ranOf? name after).getD what
  unless (← getEnv).contains (way.counts ++ `take ++ backend.names ++ `code) do throwError "This needs the code of the pool. Say `import LeanLean`."
  asked.set (some { root := name, may })
  -- If it says no, nothing stays behind.
  let before ← getEnv
  let rec write : Nat → TermElabM Low
    | 0 => throwError "I can't find out what '{name}' goes by."
    | more + 1 => do
      let what ← withMarks what (← marksOf what)
      try withSpare (some name) false fun how => do
          let low ← makeLow way backend after [] what how
          compileNow backend low how
          return low
        catch e =>
          setEnv before
          let .internal id _ := e | throw e
          unless id == needsSame do throw e
          let c ← nowSame.get
          unless may.contains c do
            let all := (may.push c).toList.map (m!"{·}")
            throwError "Lean leaves '{c}' to C, and says nothing about what comes out of it. '{(inLean? before c).getD c}' is the same in Lean, but nobody can prove that it is.\nTo use it anyway, say so: compile_def {name}{backend.after} trusting {MessageData.joinSep all " "}. Then the claim gets a condition that everyone can see."
          write more
  let low ← try write 20 finally asked.set none; marks.set []
  let what ← withMarks what (unmarked (← getEnv) low.what).2
  let calls := trustsOf backend (← getEnv) low.name
  let trusts := calls ++ (unmarked (← getEnv) what).2
  for c in may do unless trusts.contains c do
    setEnv before
    throwError "'{name}' doesn't call '{c}', so there's nothing to trust."
  -- The claim.
  let code := after ++ `code
  addAndCompile <| .defnDecl { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := mkConst (low.name ++ backend.names ++ `code), hints := .abbrev, safety := .safe }
  claiming way backend low what code (after ++ `compiled)
  -- When somebody compiled one that calls this one, there can be code already, with the name of a part of the other. Here it gets the name that everybody looks for.
  let own := after ++ `making ++ backend.names
  unless ((callees.getState (← getEnv)).find? own).isSome do modifyEnv (callees.addEntry · (own, { stack := 0, isC := false, trusts := calls }))
  addDocStringCore code s!"The {backend.name} machine code of `{name}`, with everything that it calls."
  addDocStringCore (after ++ `compiled) (claimWords (← getEnv) trusts s!"the {backend.name} machine code of `{name}` always comes back with the same answer as `{name}`, or with 0 if there wasn't enough room. It's Safe, everybody else's values stay as they \
    were, and no cell gets lost, as `Makes` says.")
  Costs.withCost backend.toComputer f name other
  -- From here on, everything there is to know about these is in their claims. To see if two calls are the same, Lean would look into both, and with a large number in there, that took half a minute for each call.
  let old := (lows.getState before).size
  for low in (lows.getState (← getEnv))[old:] do setIrreducibleAttribute low.name

/-- A function can answer `Decidable p`: yes or no, with the proof. In a running program that's a `Bool`, as in Lean's own. So what gets compiled is `f.decided`, which gives that `Bool`, and its claim says that it's what `f` decides. For Arm it's `f.arm.decided`, so that two files can do this for two chips.

**Math:** f.decided(x) = 1 if f(x) is a proof of p(x), and 0 if it's a proof of ¬ p(x) -/
def decidedOf (backend : Backend) (name : Name) : MetaM Name := do
  let _ : Size := ⟨64⟩
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do return name
  let new := decidedName name backend.names
  if (← getEnv).contains new then return new
  let value? ← forallTelescopeReducing info.type fun xs type => do
    let some p ← decides? type | return none
    let value ← mkLambdaFVars xs (mkApp2 (mkConst ``Decidable.decide) p (mkAppN (mkConst name) xs))
    -- It only looks at what it gets.
    let looks ← xs.mapM fun x => return (← mattersFor (← inferType x)) == .linked
    let rec mark (i : Nat) : Expr → Expr
      | .forallE n t b bi => .forallE n (if looks[i]?.getD false && !isMarkedBorrowed t then markBorrowed t else t) (mark (i + 1) b) bi
      | t => t
    return some (mark 0 (← inferType value), value)
  let some (type, value) := value? | return name
  addAndCompile <| .defnDecl { name := new, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDocStringCore new s!"What `{name}` decides, as a `Bool`."
  -- If the function calls itself, this one does too.
  if ← callsItself name then
    let some eq ← getUnfoldEqnFor? name (nonRec := true) | throwError "I can't look into '{name}'."
    let (type, value) ← forallTelescopeReducing info.type fun xs type => do
      let same := mkAppN (mkConst eq) xs
      let (some p, some (_, _, now)) := (← decides? type, (← inferType same).eq?) | throwError "I can't look into '{name}'."
      let get := mkApp (mkConst ``Decidable.decide) p
      return (← mkForallFVars xs (← mkEq (mkAppN (mkConst new) xs) (mkApp get now)), ← mkLambdaFVars xs (← mkCongrArg get same))
    addDecl <| .thmDecl { name := new ++ `turn, levelParams := [], type, value }
    modifyEnv (forLoops.addEntry · (new, ← measureOf name, new ++ `turn))
  return new

/-- **Which way?** Code that only uses registers is small and quick, so that comes first. If a number may not fit in one, there's the way through a pool, where it can be of any size. -/
def compileEither (backend : Backend) (f : Ident) (name : Name) (trusting : Array Ident := #[]) : TermElabM Unit := do
  let may ← trusting.mapM fun c => do
    let c' ← realizeGlobalConstNoOverloadWithInfo c
    unless (inLean? (← getEnv) c').isSome || (backend.callee? (← getEnv) c').any (·.isC) do throwErrorAt c "'{c'}' isn't C, so there's nothing to trust."
    return c'
  -- One that hands references to another function always needs a pool, even if it answers with a number.
  let (acts, hands) ← getsActing name
  if ← pure (may.any (standsInMemory (← getEnv))) <||> makesValue name <||> (pure acts <&&> (pure hands <||> usesRefs name)) then return ← compileMaking backend f (may := may)
  let before ← saveState
  if ← keepsValue name then
    -- Without a pool, there's nobody who could clean the value up.
    try return ← compileMaking backend f (may := may) catch e =>
      before.restore
      -- The other way can't do that either, and it would only ask for an `@&`.
      if e.toMessageData.hasTag (· == `swapped) then throw e
    return ← compile backend f trusting
  tryCatchRuntimeEx (compile backend f trusting) fun e => do
    -- It may also get only small numbers, and call something that works with larger ones.
    let larger := needsMemory (← getEnv) name
    unless !e.isInterrupt && (larger || (← hasNat name)) do throw e
    before.restore
    try compileMaking backend f (may := may) catch e' => before.restore; throw (if larger then e' else e)

/-- The function to compile when somebody asks for this one. -/
def decided (backend : Backend) (f : Ident) (name : Name) : MetaM (Ident × Name) := do
  let new ← decidedOf backend name
  return if new == name then (f, name) else (mkIdentFrom f new, new)

/-- What `compile_def f at any size` does. -/
def compileAny (backend : Backend) (f : Ident) : Lean.Elab.Command.CommandElabM Unit := do
  let name ← Lean.Elab.Command.liftCoreM (realizeGlobalConstNoOverload f)
  Lean.Elab.Command.liftTermElabM do
    if ← makesValue name then throwError "In '{name}', numbers can be of any size already. It's enough to say: compile_def {name}{backend.after}"
    compileMaking backend f (other := `any)

/-- `compile_def f at any size` makes a second version of a function that only uses registers. In `f.any.code`, each `Nat` can be as large as you like, and the claim in `f.any.compiled` has no condition about that.
It's more code, and it's slower, so nobody gets it without asking. Both versions are proved to give what `f` gives. A function that makes values can do this already. For Arm it's `compile_def f at any size for arm`, which makes `f.any.arm.code`. -/
elab "compile_def " f:ident " at " &"any" &" size" : command => compileAny x86 f

/-- `compile_def f at any size`, for a 64-bit Arm. -/
elab "compile_def " f:ident " at " &"any" &" size" " for " &"arm" : command => compileAny arm f

/-- What `compile_def f` does, and `compile_def f trusting g`. -/
def compileEitherOf (backend : Backend) (f : Ident) (trusting : Array Ident := #[]) : Lean.Elab.Command.CommandElabM Unit := do
  let name ← Lean.Elab.Command.liftCoreM (realizeGlobalConstNoOverload f)
  Lean.Elab.Command.liftTermElabM do
    let (f, name) ← decided backend f name
    compileEither backend f name trusting

elab_rules : command
  | `(command| compile_def $f:ident) => compileEitherOf x86 f
  | `(command| compile_def $f:ident for arm) => compileEitherOf arm f
  | `(command| compile_def $f:ident trusting $cs:ident*) => compileEitherOf x86 f cs
  | `(command| compile_def $f:ident for arm trusting $cs:ident*) => compileEitherOf arm f cs

end LeanLean.Compile.Command
