import LeanLean.Compiler.LeansData
import LeanLean.Compiler.Code
import LeanLean.Compiler.C
import LeanLean.Compiler.Real
import LeanLean.Compiler.Glue
import LeanLean.Runtime.Core.Loop
import LeanLean.Runtime.Alloc.New
import LeanLean.Compiler.Look
import LeanLean.Runtime.Core.Same
import LeanLean.Runtime.Core.Letters
import LeanLean.Compiler.Describe
import LeanLean.Lint.Rules
import LeanLean.Compiler.Functions
import LeanLean.Compiler.Speaks
import LeanLean.Compiler.Defaults
import LeanLean.Runtime.Core.PointMath
import LeanLean.Machine.X86.Target
import Lean

/-! # Layer 5: reading a Lean function

This is the first half of the command in `Compile.lean`. It goes through a function the way a machine would: arguments first, then what's done with them. Every
permission it meets gets a line in the account, and every step with a permission is one rule of `Account`. A byte is loaded at the moment when the function
looks at it, so a later store can't change it.

Whenever the function chooses, there are two ways to go on. The reader goes through the whole function once for each way, with the answer to the question as
something that it knows. So what it finds is a tree of questions, with a proof at the end of each way.

Nothing here has to be trusted. If it reads a function wrongly, the proof doesn't check. -/

namespace LeanLean.Compile.Command
open Lean Meta Elab

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-- A kind of computer that the compiler can make code for. What the compiler works out comes from its `Pieces`, and so does the proof. -/
structure Backend extends Computer where
  limits : Limits
  /-- How many bits an address has. -/
  bits   : Nat := 64
  ok     : Whole → Bool
  /-- How long code can get. -/
  reach  : Nat
  /-- The bytes of a function with gaps for its calls, how to fill them in, the bytes of one call, and how much of the stack a call takes. -/
  shape  : Frame → Tree → Shape
  filled : Nat → (Option Nat → Nat) → Shape → List Byte
  call   : Nat → Nat → List Byte
  even   : Nat
  frame  : Frame → Nat → List Num → Nat → Nat
  /-- How much of it a function takes for itself. -/
  keeps  : Frame → Nat
  /-- The name of its `Pieces`, for the proofs. -/
  pieces : Name
  /-- The computer that a claim is about, and the proof that it speaks this language. -/
  target : Name
  speaks : Name
  /-- The same for a program that calls C: the type of all the real chips, the computer with one of those, and the proof that it speaks this language. -/
  real   : Name
  onto   : Name
  speaksReal : Name
  /-- The theorems that move a claim there, and the ones for a function that starts somewhere in its code. -/
  moves    : Name
  movesNew : Name
  movesFrom    : Name
  movesNewFrom : Name
  /-- The code that calls a function that somebody handed over, and the theorem that it's right. The other theorem is for one that works with references. -/
  handed     : Name
  handedRight : Name
  actingRight : Name
  /-- How values sit in memory, and the name of that for the proofs. The whole program uses the same one. -/
  layout     : Layout := leanLayout
  layoutName : Name := ``leanLayout
  deriving Inhabited

/-- Something that the compiler says about `Pieces`, for this kind of computer. -/
def Backend.of (b : Backend) (c : Name) (args : Array Expr) : Expr := mkAppN (mkConst c) (#[mkConst b.pieces] ++ args)

/-- Somebody asked for `root`, and said which C they trust. That one can be made of many functions, and each of them only trusts what it calls. -/
structure Asked where
  root : Name
  may  : Array Name

initialize asked : IO.Ref (Option Asked) ← IO.mkRef none
/-- It turns out what C this function calls. Then it starts again, with a condition for each of those. -/
initialize needsTrust : InternalExceptionId ← registerInternalExceptionId `LeanLean.needsTrust
initialize nowTrusts : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Should a function stop if it doesn't fit in the registers, although it could have a part of the stack? Whoever makes values asks for that first, because then there may be a shorter way to do it. -/
initialize onlyRegisters : IO.Ref Bool ← IO.mkRef false
/-- For this function it's clear from the start that the registers aren't enough. -/
initialize notInRegisters : IO.Ref (Option Name) ← IO.mkRef none

/-- What's known about the machine code of `f`. -/
def Backend.callee? (b : Backend) : Environment → Name → Option Compiled := b.toComputer.callee?

/-- What has to be known about a function to put it into the code of another one. -/
structure Part where
  /-- How long its own part is. -/
  length : Nat
  /-- Its calls: which of the others, and where. -/
  gaps   : Array (Option Nat × Nat)
  /-- The functions that it calls, under the names that come before `code`. -/
  others : Array Name
  /-- If it's one of several functions that call each other: all of them, itself too. -/
  group  : Array Name := #[]
  deriving Inhabited

/-- Where the claims about several functions that call each other are, if it's one of those: next to the first one. -/
def Part.together? (p : Part) : Option Name := p.group[0]?.map (· ++ `_together)

initialize parts : SimplePersistentEnvExtension (Name × Part) (NameMap Part) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, c) => m.insert n c
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, c) => m.insert n c) m) {} }

/-- What the reader writes for where things stand: the whole code, where this function begins in it, where the functions that it calls begin, and that they do. -/
structure Places where
  whole  : Expr
  /-- For several functions that call each other: the list of where each of them begins. -/
  places : Expr
  at_    : Expr
  begins : Expr
  links  : Expr
  deriving Inhabited

/-- The code, and the byte in it where the function starts. -/
def entryAt (whole b : Expr) : Expr := mkApp2 (mkConst ``Entry.mk) whole b

/-- The code from byte `b` on. -/
def codeFrom (whole b : Expr) : Expr := mkApp3 (mkConst ``List.drop [0]) (mkConst ``Byte) b whole

/-- A permission that the reader has met. -/
structure Token where
  /-- What the reader writes for it until it's done. -/
  hole  : Expr
  /-- What it is. -/
  term  : Expr
  piece : Expr
  live  : Bool := true
  deriving Inhabited

/-- Something that the function got on the way: a byte or an answer. -/
structure Gotten where
  /-- What the reader writes for it until it's done. A number that's part of something bigger, like the length of a block, has none. -/
  hole? : Option Expr
  /-- The number, as it is in a register. -/
  word  : Expr
  /-- A `Got`, for the middle. -/
  got   : Expr
  deriving Inhabited

/-- A value in memory that the function may look at, like a list. -/
structure Seen where
  /-- An argument, or what the reader writes for it until it's done. -/
  val    : Expr
  /-- The word that stands for it, and the proof of that. -/
  word   : Expr
  stands : Expr
  /-- Which loan it's in, and that one's piece. -/
  loan   : Nat
  piece  : Expr
  /-- Which constructor it is, with something for each field, and the proof that it's the same value. It's only there once somebody has asked. -/
  now?   : Option (Expr × Expr) := none
  deriving Inhabited

/-- A part of a cell or an array that nobody has looked at yet. It gets loaded when the function needs it, and not before. -/
structure Waiting where
  hole   : Expr
  type   : Expr
  role   : Role
  /-- The address of it. -/
  place  : Expr
  loan   : Nat
  piece  : Expr
  /-- For a link, the proof that the word that's there stands for the value. For a number in the cell, that the number is there. -/
  there  : Expr
  deriving Inhabited

/-- The function calls itself, or starts all over. Or it calls one that calls it back, and then it's the same. -/
structure Self where
  /-- Which function that is. If it isn't the same one, `there?` is its number in the list of what gets called. -/
  name   : Name := .anonymous
  there? : Option Nat := none
  /-- What the reader writes for the proof that this works. It's made at the very end. -/
  mark  : Expr
  /-- The same for the proof that the answer is whole, and for the proof that nothing got lost. -/
  whole : Expr := default
  keeps : Expr := default
  goes  : Expr := default
  head  : Expr := default
  args  : Array Expr
  /-- The proof that something gets smaller. -/
  less  : Expr
  /-- For each number that has to fit in a register: the proof that it still does. -/
  fits  : Array (Option Expr)
  deriving Inhabited

/-- What the middle needs to know about a step. -/
inductive Kind where
  /-- It only forgets something, or puts it away. -/
  | tidy
  | load (byte : Expr)
  | store
  /-- The same with eight bytes at once. -/
  | loadWord (word : Expr)
  | storeWord
  /-- A number that it works out once and keeps, and the proof that it comes to that. -/
  | note (word same : Expr)
  /-- The proof that the function answers, and how much of the stack it needs. -/
  | call (answers stack : Expr)
  deriving Inhabited

/-- Something that happens on the way. -/
inductive Event where
  /-- A step, what it does with memory, and the proof of that. -/
  | step (s : Step) (act does : Expr) (kind : Kind)
  /-- A question, its answer, and the proof that this is the answer. -/
  | chose (c : Cond) (yes : Bool) (right : Expr)

/-- Is `x` somewhere in `e`? A proof can have the same part in it many times, and this looks at each part once. Lean's `containsFVar` starts over each time. -/
def mentions (x e : Expr) : Bool :=
  -- What has no names in it can't have this one in it.
  if x.isFVar then (e.findExt? fun t => if !t.hasFVar then .done else if t == x then .found else .visit).isSome
  else e.hasFVar && (e.find? (· == x)).isSome

/-- Is one of these somewhere in `e`? With many of them, that's much faster than looking for one after the other. -/
def mentionsAny (xs : Array Expr) (e : Expr) : Bool :=
  let names := xs.filter (·.isFVar)
  (e.findExt? fun t => if !t.hasFVar then .done else if t.isFVar && names.contains t then .found else .visit).isSome || xs.any fun x => !x.isFVar && mentions x e

/-- A question that nobody has answered yet. The machine asks for `cond`, and that's the same as `prop`, or the opposite if `flip` is on. -/
structure Question where
  cond : Cond
  prop : Expr
  flip : Bool

/-- What the claim takes for granted: for each C function that it does what it should, and a real chip if there's any C. For one that Lean leaves to C and that has a stand-in in Lean, it's that the two are the same. Two names stand for something else: `numBits` for a `USize` having 64 bits, and `RealChip.Points` for the chip's usual setting for numbers with a decimal point. -/
structure Trust where
  real? : Option Expr := none
  that  : Array (Name × Expr)

/-- The name for that condition, among the names of the C that a function trusts. -/
def sizeOfUSize : Name := ``System.Platform.numBits

/-- **Math:** numBits = 64

**English:** a `USize` has 64 bits. Lean's logic leaves open if it's that or 32, so a claim says it in front if the answer depends on it. -/
def usizeIsWide : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst sizeOfUSize) (mkNatLit 64)

/-- The name for the other condition that isn't about C. What a chip does with a decimal point depends on a setting, so a claim about a function that calculates with those says in front that it's the usual one. -/
def usualPoints : Name := ``X86.RealChip.Points

/-- Is this one of those two? Nobody has to ask for them: a claim has them if its proof needs them. -/
def isSetting (c : Name) : Bool := c == sizeOfUSize || c == usualPoints

/-! ## What Lean leaves to C

Lean says nothing about what comes out of a function like `Float.floor`: it's `opaque`, and C does the work. So nobody can prove anything about it. But somebody can write the same function in Lean, and then the compiler takes that one.
All that a claim takes for granted then is that the two are the same: `∀ x, x.floor = Point.floor x`. `lean_code` in `Compile.lean` says which function that is. -/

initialize inLeans : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (f, g) => m.insert f g
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (f, g) => m.insert f g) m) {} }

/-- The function in Lean that stands for `f`, if Lean itself leaves `f` to C. -/
def inLean? (env : Environment) (f : Name) : Option Name := (inLeans.getState env).find? f

/-- **Math:** f(x) = g(x) for all x

**English:** the function `g` in Lean gives the same as `f`, which Lean leaves to C. -/
def sameInLean (f g : Name) : MetaM Expr := do
  forallTelescope (← getConstInfo f).type fun xs _ => do mkForallFVars xs (← mkEq (mkAppN (mkConst f) xs) (mkAppN (mkConst g) xs))

/-- Is this a condition about Lean, and not about a chip? Then the claim needs no real one. -/
def onlyAboutLean (env : Environment) (c : Name) : Bool := c == sizeOfUSize || (inLean? env c).isSome

/-! ## Numbers with a decimal point -/

/-- Lean's own functions that calculate with them. Each one is a little function in machine code, and `Programs/Points.lean` proves that those are right. -/
def pointSteps : List Name := [``Float.add, ``Float.sub, ``Float.mul, ``Float.div, ``Float.sqrt, ``Float.lt, ``Float.le, ``Float.beq, ``Point.fromSigned,
  ``UInt64.toFloat, ``UInt32.toFloat, ``UInt16.toFloat, ``UInt8.toFloat, ``Float.ofNat, ``Float.minimum, ``Float.minimumNumber, ``Float.maximum, ``Float.maximumNumber]
/-- These are little functions too, but they only look at the bits. So they're the same on every chip. -/
def pointLooks : List Name := [``Float.toUInt64, ``Float.toUInt32, ``Float.toUInt16, ``Float.toUInt8]

/-- And these are just a comparison of bits. The theorem says which one. -/
def pointWays : List (Name × Name) := [(``Float.isNaN, ``Point.isNaN_way), (``Float.isFinite, ``Point.isFinite_way), (``Float.isInf, ``Point.isInf_way)]

/-- What Lean can do with them, and there's no code for it here unless somebody brings some. Most of these are C in Lean too, like `Float.sin`. `lean_code` gives them one in Lean, and `LeansPoints.lean` does that for a few. -/
def notYetPoints : List Name := [``Float.toString, ``Float.toUSize, ``Float.frExp, ``USize.toFloat,
  ``Float.sin, ``Float.cos, ``Float.tan, ``Float.asin, ``Float.acos, ``Float.atan, ``Float.atan2, ``Float.sinh, ``Float.cosh, ``Float.tanh, ``Float.asinh, ``Float.acosh, ``Float.atanh, ``Float.exp, ``Float.exp2, ``Float.log, ``Float.log2,
  ``Float.log10, ``Float.pow, ``Float.fma, ``Float.cbrt, ``Float.ceil, ``Float.floor, ``Float.round, ``Float.scaleB, ``Float.toInt64, ``Float.ofInt, ``Float.ofScientific,
  ``Float.toFloat32]

/-! `for` becomes a function that calls itself. The reader makes one and compiles it, and here it's written down what gets smaller in it, and which theorem says what it does. -/

initialize forLoops : SimplePersistentEnvExtension (Name × Expr × Name) (NameMap (Expr × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, c) => m.insert n c
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, c) => m.insert n c) m) {} }

/-- Is this one of the names that `nameRests` gives? -/
def isRest (f : Name) : Bool := match f with | .str _ s => s.startsWith "_rest_" | _ => false

def forLoop? (env : Environment) (f : Name) : Option (Expr × Name) := (forLoops.getState env).find? f

/-- A function that calls itself. -/
structure Loop where
  /-- What gets smaller, as a function of all the arguments. -/
  measure : Expr
  /-- What the reader writes for "how much of the stack does it need for these arguments". -/
  stack   : Expr
  /-- What the reader writes for the function's code. -/
  code    : Expr
  /-- For a function in `New`: what the reader writes for what comes of it, with these arguments and this heap. -/
  tidy    : Expr := default
  /-- What the arguments are called in `fits`, the numbers that have to fit in a register. -/
  params  : Array Expr := #[]
  fits    : Array Expr := #[]
  deriving Inhabited

structure Reading where
  tokens  : Array Token := #[]
  /-- The permissions that are only lent to the function: what the reader writes for each, and its piece. They aren't lines in the account. -/
  loans   : Array (Expr × Expr) := #[]
  events  : Array Event := #[]
  gotten  : Array Gotten := #[]
  /-- For each call: what the other function got and what it gave back. In the list of everything that the function got, these come after the numbers. -/
  infos   : Array Expr := #[]
  acts    : Array Expr := #[]
  /-- The same as one list, the newest first, as the account says it. Each line of the account has the list of the line before it in it, and that's one part in memory. -/
  done    : Expr
  /-- The functions that it calls. -/
  fns     : Array Name := #[]
  /-- Everything that the reader has written something else for, oldest first. -/
  holes   : Array (Expr × Expr) := #[]
  /-- What the first `closed` of these stand for, with no placeholders left in it. -/
  closed  : Nat := 0
  stand   : Std.HashMap Expr Expr := {}
  /-- The names for what other functions gave back. -/
  given   : Std.HashMap Expr Expr := {}
  /-- Is this a function that's long enough for `nameRests`? -/
  long    : Bool := false
  /-- The proof that the account is as it is: its type is `Ledger start lent done held`, where `held` are the tokens that are still there. -/
  account : Expr
  /-- Arguments that have been taken apart. -/
  opened  : Array (Expr × Expr) := #[]
  /-- Questions that have been answered on this way: the proof is of the question, or of its opposite. -/
  asked   : Array (Expr × Bool × Expr) := #[]
  question? : Option Question := none
  selves  : Array Self := #[]
  /-- Calls that have been made, if they gave back more than a number. -/
  called  : Array Expr := #[]
  /-- Proofs that the stack of another function is below 2 GB: what the reader writes for each, how much stack that is, and which event it belongs to. -/
  rooms   : Array (Expr × Expr × Nat) := #[]
  /-- It starts all over here. This is the number in `selves`. -/
  again?  : Option Nat := none
  /-- The line of the account that has everything for the next round, if there is one already. -/
  gathered? : Option Nat := none
  /-- Simple facts about numbers, like that a byte is below 256. -/
  facts   : Array Expr := #[]
  /-- Other ways to say a number that the function has: what it is, and the proof that the machine's number is that. -/
  also    : Array (Expr × Num × Expr) := #[]
  /-- Blocks that can go back to the heap: where each one is, how long it is, and the proof. -/
  homes   : Array (Expr × Expr × Expr) := #[]
  /-- For each act: the proof that everything came back. There's none if nobody promised that. -/
  backs   : Array (Option Expr) := #[]
  /-- Is there something to do in this function? -/
  busy    : NameMap Bool := {}
  /-- Small questions that came up before, and the proof if there was one. The ways through a function start out the same, so the same questions come up on each of them. -/
  tried   : Std.HashMap Expr (Option Expr) := {}
  /-- Is there memory in a value of this type? The reader asks for the same few types all the time. -/
  carried : Std.HashMap Expr Bool := {}
  /-- The functions that the reader made out of `for`. -/
  made    : Array (Expr × Name) := #[]
  /-- Values in memory, and parts of them that haven't been loaded. -/
  seen    : Array Seen := #[]
  waiting : Array Waiting := #[]
  /-- What the function got out of an array or a string so far, so that it doesn't load the same thing twice: how Lean says it, and what the reader writes for it. -/
  items   : Array (Expr × Expr) := #[]
  /-- Numbers in an answer that comes with a proof: which field that is, and what the reader writes for it. -/
  fields  : Array (Expr × Expr) := #[]
  /-- The line of the account that the function's own memory is on. -/
  only    : Nat := 0
  /-- The very last thing that the function does is the value of the whole function. Here's how the reader got from there to what it looks at now: what it was, what it is, and the proof
  that it's the same. The oldest comes first. -/
  frames  : Array (Expr × Expr × Expr) := #[]

/-- Where the reader was when it began with the last thing that it does. The two sides of a question can both go on from here. -/
structure Mark where
  state : Reading
  mctx  : MetavarContext
  rest  : Expr

/-- What doesn't change while the reader goes through a function. -/
structure Reader where
  backend : Backend
  places  : Places
  /-- The function that's being compiled. -/
  self    : Name
  loop?   : Option Loop
  /-- The other functions that call this one back. -/
  mates   : Array (Name × Loop) := #[]
  target  : Expr
  trust?  : Option Trust
  /-- The function's arguments, with the proofs about them. For each value that it may look at, there's one more: where that is. If it may ask for memory, the heap comes last. -/
  params  : Array Expr
  /-- How many of those are the function's own. -/
  own     : Nat
  /-- What comes in when it's called. -/
  came    : Expr
  /-- The numbers that it's made of. -/
  words   : Array Expr
  xs      : Expr
  start   : Expr
  /-- The proof of `Passed.whole came`. -/
  whole   : Expr := default
  /-- The pieces that are only lent to the function. -/
  lent    : Expr
  /-- What the reader writes for the list of everything that the function got. -/
  gs      : Expr
  /-- Numbers that have to be below 2⁶⁴. -/
  fits    : Array Expr
  /-- The answers so far. -/
  trail   : Array (Bool × Expr)
  /-- Is this a function that may ask for new memory? Then the last thing that comes in is a heap, and this is what the function does, with its own arguments. -/
  new?    : Option Expr := none
  /-- The proof that this is what the equation of the function says, if Lean needs one. -/
  unfolds? : Option Expr := none
  /-- How many things it may get, if registers can be used again once a thing isn't needed any more. -/
  most    : Nat := 0
  /-- Does the function get a part of the stack for itself? Then the numbers for the next time around go there first, so each of them has to be something that it can put away. -/
  framed  : Bool := false
  /-- Compile a function that the reader made. -/
  compile : Name → MetaM Unit
  mark    : IO.Ref (Option Mark)
  /-- How many steps have a name so far. -/
  steps   : IO.Ref Nat
  /-- What the types in the context speak of. -/
  spoken  : IO.Ref Spoken
  /-- How many names there are at the start. A mark is only good where there are no others. -/
  names   : Nat := 0

/-- How many bits an address has, on the kind of computer that the reader makes code for. Nothing else in here knows it. -/
class Size where
  bits : Nat

variable [Size]

def boxBits : Expr := mkNatLit Size.bits

/-- Something from the lower layers that works for every size of address, at the size of this computer. -/
def sized (c : Name) : Expr := mkApp (mkConst c) boxBits

/-- `Address bits` -/
def addressType : Expr := mkApp (mkConst ``BitVec) boxBits

/-- `Passed α bits` -/
def passedType (α : Expr) : MetaM Expr := mkAppM ``Passed #[α, boxBits]

/-- How a value of this type is handed over, if somebody knows. A proof that comes along can be about things that the reader hasn't finished yet, so Lean doesn't get to see it. -/
partial def passing? (α : Expr) : MetaM (Option Expr) := do
  let t ← whnfR (← instantiateMVars α)
  if t.isAppOfArity ``Subtype 2 then
    let α := t.appFn!.appArg!
    let some i ← passing? α | return none
    return some (mkApp4 (mkConst ``passedWithProof) boxBits α i t.appArg!)
  if let some i ← synthInstance? (← passedType α) then return some i
  -- Once a function has been opened up, a type can say the same in another way.
  let plain ← withoutNames t
  if plain == t then return none else synthInstance? (← passedType plain)
def passing (α : Expr) : MetaM Expr := do
  if let some i ← passing? α then return i
  synthInstance (← passedType α)
/-- `CanFail.Tells α bits` -/
def tellsType (α : Expr) : MetaM Expr := do
  return mkApp4 (mkConst ``CanFail.Tells) α boxBits (← synthInstance (← passedType α)) (← synthInstance (mkApp (mkConst ``CanFail) α))

/-- The piece of a value's memory. -/
def memoryPiece (v : Expr) : MetaM Expr := do
  let α ← inferType v
  return mkApp4 (mkConst ``Passed.memory) α boxBits (← passing α) v

/-- `Passed.words v` and `Passed.whole v`, for a `v` of type `α`. -/
def wordsOf (α inst v : Expr) : Expr := mkApp4 (mkConst ``Passed.words) α boxBits inst v
def wholeIn (α inst v : Expr) : Expr := mkApp4 (mkConst ``Passed.whole) α boxBits inst v

/-- `p.addr`, for something of type `α`. -/
def addrOf (α p : Expr) : Expr := mkApp3 (mkConst ``Ptr.addr) α boxBits p

/-- The two parts of a `WithHeap α`. -/
def answerOf (α y : Expr) : Expr := mkApp3 (mkConst ``WithHeap.answer) α boxBits y
def heapOf (α y : Expr) : Expr := mkApp3 (mkConst ``WithHeap.heap) α boxBits y

/-- Everything that the function got: the numbers first, one for each register that there is for that, and then the calls. -/
def Reading.everything (s : Reading) (room : Nat) : Array Expr :=
  let numbers := s.gotten.map (·.got)
  if s.infos.isEmpty then numbers else numbers ++ Array.replicate (room - numbers.size) (mkApp2 (mkConst ``default [1]) (sized ``Got) (sized ``instInhabitedGot)) ++ s.infos

abbrev ReadM := ReaderT Reader (StateRefT Reading MetaM)

/-- If `f` is the function itself, or one that calls it back: what's known about that. -/
def Reader.loopOf? (r : Reader) (f : Name) : Option Loop := if f == r.self then r.loop? else r.mates.find? (·.1 == f) |>.map (·.2)

/-- What something comes to, and the proof that it's the same. There's no proof if it's the same by definition. -/
structure Found where
  val   : Expr
  same? : Option Expr := none
  deriving Inhabited

/-! ## Saying things -/

/-- `(⟨a, h⟩ : Subtype p).val` is `a`. -/
def partsOut (e : Expr) : CoreM Expr := Core.transform e (post := fun x => return match x.getAppFnArgs with
  | (``Subtype.val, #[_, _, s]) => if s.isAppOfArity ``Subtype.mk 4 then .done (s.getArg! 2) else .continue
  | _ => .continue)

/-- What a step gives gets a name, if it's long: a definition for it, applied to everything that it speaks of. The next step speaks of this one, and the one after that of both. So without names, what the
function knows after fifty steps would be all fifty of them, and that again in every question and every proof on the way. -/
partial def stepNamed (e : Expr) : ReadM Expr := do
  let e ← partsNamed (← if (← get).long then partsOut e else pure e)
  if e.approxDepth < 8 then return e
  let lctx ← getLCtx
  let used := collectFVars {} e
  unless used.fvarIds.all (lctx.contains ·) do return e
  let r ← read
  -- What stands for "the function that I call is there" has to stay where `finish` finds it.
  if used.fvarSet.contains r.places.links.fvarId! then return e
  -- It has a name already.
  if let .const (.str _ s) _ := e.getAppFn then if s.startsWith "step_" && e.getAppArgs.all (·.isFVar) then return e
  let n ← r.steps.modifyGet fun n => (n, n + 1)
  let name := r.self ++ r.backend.names ++ (`step).appendIndexAfter n
  let type ← inferType e
  let (xs, ys, type, value) ← over r.spoken {} type (ShareCommon.shareCommon' e)
  if type.hasMVar || value.hasMVar then return e
  if ← ys.anyM fun x => return (← x.fvarId!.getDecl).isLet then return e
  if ← isProof e then addDecl <| .thmDecl { name, levelParams := [], type, value } else
    -- So that Lean first compares what they're about, and looks into them only if that's not enough.
    let hints := .regular (getMaxHeight (← getEnv) value + 1)
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints, safety := .safe }
    setReducibleAttribute name
  return mkAppN (mkConst name) xs
where
  /-- What a function gave back gets a name too, wherever it says a part of that. Otherwise `(f (g x).1).1` would have all of `g x` in it, and the next call would have both. -/
  partsNamed (e : Expr) : ReadM Expr := do
    let found ← IO.mkRef (#[] : Array Expr)
    e.forEach' fun e => do
      let some b := whole? e | return true
      if b.getAppNumArgs == 0 || b.hasLooseBVars || b.approxDepth < 8 then return true
      let some f := b.getAppFn.constName? | return true
      if (← getEnv).isConstructor f then return true
      if let .str _ s := f then if s.startsWith "step_" then return false
      found.modify (·.push b)
      return false
    let found ← found.get
    if found.isEmpty then return e
    let mut names : Std.HashMap Expr Expr := {}
    for b in found do
      if names.contains b then continue
      let b' ← match (← get).given[b]? with
        | some b' => pure b'
        | none => do
          let b' ← stepNamed b
          modify fun s => { s with given := s.given.insert b b' }
          pure b'
      names := names.insert b b'
    return e.replace fun x => if x.isApp then names[x]? else none
  whole? (e : Expr) : Option Expr := match e with
    | .proj _ _ b => some b
    | _ => if e.isAppOfArity ``Subtype.val 3 || e.isAppOfArity ``Subtype.property 3 then some e.appArg! else none

/-- The one permission there is for a piece. It's private, so that no function can make one up. Here it's only in proofs, and what they're about still says how the function got its own. -/
def plainPermission : Name := mkPrivateNameCore `LeanLean.Machine.Permission `LeanLean.Permission.mk

/-- Put back what the placeholders stand for.

What a placeholder stands for can have older ones in it. So each one is worked out once, from the older ones, and kept. Then a part that shows up in many places is one part in
memory, and not many copies of it. With a long function that decides whether it takes a second or a minute. -/
def known (e : Expr) : ReadM Expr := do
  let s ← get
  let close (e : Expr) : Expr := if s.opened.isEmpty then e else e.replace fun x => if x.isMVar || x.isFVar || x.isApp then s.opened.findSome? fun (opened, x') => if x == opened then some x' else none else none
  let put (e : Expr) (stand : Std.HashMap Expr Expr) : Expr :=
    e.replace fun x => if !x.hasExprMVar then some x else if x.isMVar then stand[x]? else none
  if s.closed < s.holes.size then
    let mut stand := s.stand
    for (hole, term) in s.holes[s.closed:] do unless stand.contains hole do
      let type ← instantiateMVars (← hole.mvarId!.getType)
      -- A permission has no content, so for one piece they're all the same by definition, however the function got them. So a proof doesn't have to tell that story.
      let term := if type.isAppOfArity ``Permission 2 then mkAppN (mkConst plainPermission) type.getAppArgs else term
      stand := stand.insert hole (← stepNamed (put (close term) stand))
    modify fun s => { s with stand, closed := s.holes.size }
  return put (close e) (← get).stand

/-- What the reader says for the parts of a value isn't for people. This shows them as `xs.head`. -/
partial def readable (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    -- What got a name on the way is shown as what it is.
    if let .const (.str _ step) _ := e.getAppFn then if step.startsWith "step_" then if let some e' ← unfoldDefinition? e then return .visit e'.headBeta
    let .const (.str ctor "elim") _ := e.getAppFn | return .continue
    let some (.ctorInfo info) := env.find? ctor | return .continue
    let n := info.numParams
    if e.getAppNumArgs < n + 4 then return .continue
    let v ← readable (e.getArg! (n + 1))
    let lctx ← getLCtx
    let some name := (match v with | .fvar x => some (lctx.get! x).userName.eraseMacroScopes | .const c _ => some c | _ => none) | return .continue
    let field := lambdaTelescope (e.getArg! (n + 3)) fun ys y => do if y.isFVar && ys.contains y then return some (← y.fvarId!.getUserName).eraseMacroScopes else return none
    let some field ← field | return .continue
    return .done (mkAppN (mkConst (name ++ field)) e.getAppArgs[n + 4:]))

def oops {α : Type} (e : Expr) (why : MessageData) : ReadM α := do
  throwError "I can't turn this into {(← read).backend.name} code yet:{indentExpr (← readable (← known (← instantiateMVars e)))}\n{why}"

def pieceType : Expr := mkApp (mkConst ``Erased [1]) (sized ``Piece)
def erased (piece : Expr) : Expr := mkApp2 (mkConst ``Erased.mk [1]) (sized ``Piece) piece
def eqAs (type a b : Expr) : Expr := mkApp3 (mkConst ``Eq ((madeLevel type).map .succ)) type a b
def rflOf (type v : Expr) : Expr := mkApp2 (mkConst ``rfl ((madeLevel type).map .succ)) type v
def rflPiece (v : Expr) : Expr := rflOf (sized ``Piece) v
def rflTrue : Expr := rflOf (mkConst ``Bool) (mkConst ``true)
def pieces (ps : List Expr) : Expr := ps.foldr (fun p r => mkApp3 (mkConst ``List.cons [0]) (sized ``Piece) p r) (mkApp (mkConst ``List.nil [0]) (sized ``Piece))
def listOf (type : Expr) (es : List Expr) : Expr := es.foldr (fun p r => mkApp3 (mkConst ``List.cons [0]) type p r) (mkApp (mkConst ``List.nil [0]) type)
def noPiece : Expr := sized ``Piece.empty

/-- `held[i]? = some piece`: both sides are the same once they're worked out. -/
def isThere (piece : Expr) : Expr := rflOf (mkApp (mkConst ``Option [0]) pieceType) (mkApp2 (mkConst ``some [0]) pieceType piece)

/-- `v = (Erased.mk v).out` -/
def isOut (v : Expr) : MetaM Expr := do mkEqSymm (← mkAppM ``Erased.out_mk #[v])

/-- What stands there for a placeholder while two things are compared: a variable, with the type that says the same about the others. `needs` are the placeholders in that type. -/
structure Stand where
  x     : FVarId
  type  : Expr
  needs : Array MVarId

/-- Each placeholder gets its variable once. There can be hundreds, and a long function compares things thousands of times. The reader starts with none. -/
initialize stands : IO.Ref (Std.HashMap MVarId Stand) ← IO.mkRef {}

/-- Are these the same by definition? Lean remembers what it compared, but only if there are no placeholders in it. And without that, a block with a few changes
takes forever. So for this, each placeholder becomes a variable. -/
partial def alike (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return true
  let (_, _, there) ← (inside a *> inside b).run ({}, #[])
  if there.isEmpty then return ← isDefEq a b
  let put := putIn (← stands.get)
  let lctx := there.foldl (init := ← getLCtx) fun lctx d => lctx.mkLocalDecl d.x `x d.type
  withLCtx lctx (← getLocalInstances) do isDefEq (put a) (put b)
where
  putIn (all : Std.HashMap MVarId Stand) (e : Expr) : Expr :=
    e.replace fun e => if !e.hasExprMVar then some e else if e.isMVar then all[e.mvarId!]?.map (mkFVar ·.x) else none
  /-- The variables for all the placeholders in here, and before each of them those that its type needs. -/
  inside (e : Expr) : StateT (MVarIdSet × Array Stand) MetaM Unit := do for m in (e.collectMVars {}).result do visit m
  visit (m : MVarId) : StateT (MVarIdSet × Array Stand) MetaM Unit := do
    if (← get).1.contains m then return
    modify fun (seen, out) => (seen.insert m, out)
    let known? := (← stands.get)[m]?
    let still ← match known? with | some d => (do pure !(← d.needs.anyM (·.isAssigned))) | none => pure false
    let d : Stand ← match known?, still with
      | some d, true => d.needs.forM visit; pure d
      | _, _ => do
        let type ← instantiateMVars (← m.getType)
        let needs := (type.collectMVars {}).result
        needs.forM visit
        let d : Stand := { x := (known?.map (·.x)).getD (← mkFreshFVarId), type := putIn (← stands.get) type, needs }
        stands.modify (·.insert m d)
        pure d
    modify fun (seen, out) => (seen, out.push d)

/-- `m = piece.out`: the line of the account with this piece has the memory `m`. -/
def pieceIs (m piece : Expr) : MetaM Expr := do
  if piece.isAppOfArity ``Erased.mk 2 then if ← alike piece.appArg! m then return ← isOut m
  return rflPiece m

/-- The permissions that are still there, the newest first. -/
def heldList (tokens : Array Token) : Expr := listOf pieceType (tokens.foldl (init := []) fun held t => if t.live then t.piece :: held else held)

/-- Where token `i` is in that list. -/
def Reading.spot (s : Reading) (i : Nat) : Nat := s.tokens.foldl (init := 0) (start := i + 1) fun n t => if t.live then n + 1 else n

/-- Where token `j` is in that list once token `i` is crossed off. -/
def Reading.spotWithout (s : Reading) (i j : Nat) : Nat := { s with tokens := s.tokens.modify i ({ · with live := false }) }.spot j

/-- One step of the account: `rule`, with the arguments that come after the account so far. -/
def account (rule : Name) (args : Array Expr) : ReadM Unit := do
  let r ← read
  modify fun s => { s with account := mkAppN (sized rule) (#[r.start, r.lent, s.done, heldList s.tokens, s.account] ++ args) }

/-- The function does this with memory. -/
def addAct (act : Expr) : ReadM Unit := modify fun s => { s with acts := s.acts.push act, done := mkApp3 (mkConst ``List.cons [0]) (sized ``Act) act s.done }

def addToken (term piece : Expr) : ReadM Expr := do
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkApp (sized ``Permission) piece)
  modify fun s => { s with tokens := s.tokens.push { hole, term, piece }, holes := s.holes.push (hole, term) }
  return hole

/-- What the reader knows about another function that it calls. -/
structure Callee where
  /-- Its number in the list of functions, or none if it's the function itself. -/
  fn      : Option Nat
  /-- Is it the function itself, or one that calls it back? Then the promise is the one about something smaller. -/
  itself  : Bool := false
  theirs  : Expr
  promise : Expr
  stack   : Expr
  /-- The proof that its answer is whole. -/
  whole   : Expr
  /-- The proof that what it gives back is part of what it got, and the other way around, if somebody promised that. -/
  yours   : Expr
  keeps?  : Option Expr
  /-- Its answer says nothing new. So there's no need to keep it. -/
  known   : Bool := false
  /-- What turns its promise into one for here: the theorem, with what comes before the code. Without that, it's the ordinary one. -/
  here?   : Option (Name × Array Expr) := none

/-- Which line of the account a permission is on. It has to be there still. -/
def line (own : Expr) : ReadM Nat := do
  if (← get).loans.any (·.1 == own) then
    let term := ((← get).holes.find? (·.1 == own)).elim own (·.2)
    throwError "This is only lent to the function:{indentExpr (whole (← known term))}\n\
      It may look at it, but not change it or keep it."
  let some i := (← get).tokens.findIdx? (·.hole == own) | oops own "I can't tell where this permission comes from."
  let t := (← get).tokens[i]!
  unless t.live do
    throwError "This was already used up, permission and all:{indentExpr (whole (← known t.term))}\n\
      There's only one, because a permission may not be copied."
  return i
where whole : Expr → Expr
  | .proj _ _ e => whole e
  | e => e

def crossOff (i : Nat) : ReadM Unit := modify fun s => { s with tokens := s.tokens.modify i ({ · with live := false }) }

/-- A small proof from the file `Glue.lean`. They all start with the numbers of the argument, and with everything that the function got. -/
def glue (name : Name) (args : Array Expr) : ReadM Expr := return mkAppN (sized name) (#[(← read).xs, (← read).gs] ++ args)

/-- Somebody has said just this already. Only what's put the same way counts: with `a < b` and `a ≤ b`, Lean would work out both numbers to compare them. -/
elab "said_already" : tactic => Tactic.liftMetaTactic fun goal => goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  for h in (← getLCtx).decls.toArray.reverse do
    let some h := h | continue
    if h.isImplementationDetail then continue
    if (← instantiateMVars h.type).getAppFn == type.getAppFn then
      if ← isDefEq h.type type then
        goal.assign h.toExpr
        return []
  throwError "nobody has said this"

/-- For the small questions that come up on the way, like whether a number is below 2⁶⁴, or whether something gets smaller. -/
macro "small_question" : tactic => `(tactic| first
  | omega
  | said_already
  | decide
  | grind
  | (simp_all; done)
  | (simp_all; omega))

/-- `(Erased.mk x).out` is `x`. This says it that way, to compare things. Such terms stand inside of each other, and the same one stands in many places, so each gets looked at only once. -/
def bareGhosts (e : Expr) : Expr :=
  if (e.find? (·.isConstOf ``Erased.mk)).isNone then e else (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap ExprStructEq Expr) Expr := do
    if e.isAtomic then return e
    if let some out := (← get)[(e : ExprStructEq)]? then return out
    let out ← match e with
      | mkApp2 (.const ``Erased.out _) _ (mkApp2 (.const ``Erased.mk _) _ x) => go x
      | .app f x => pure <| e.updateApp! (← go f) (← go x)
      | .lam _ t b _ => pure <| e.updateLambdaE! (← go t) (← go b)
      | .forallE _ t b _ => pure <| e.updateForallE! (← go t) (← go b)
      | .letE _ t v b _ => pure <| e.updateLetE! (← go t) (← go v) (← go b)
      | .mdata _ b => pure <| e.updateMData! (← go b)
      | .proj _ _ b => pure <| e.updateProj! (← go b)
      | _ => pure e
    modify (·.insert e out)
    return out

/-- `q`, from `h : p`, where both are the same once `(Erased.mk x).out` is `x`. -/
partial def sameBare (p q h : Expr) : MetaM (Option Expr) := do
  -- One step from `e` to its bare form: what comes out, and the proof of `e = that`.
  let step (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let some r := e.find? fun x => x.isAppOfArity ``Erased.out 2 && x.appArg!.isAppOfArity ``Erased.mk 2 && !x.hasLooseBVars && (x.appArg!.appArg!.find? (·.isConstOf ``Erased.mk)).isNone | return none
    let .app (.app (.const _ us) α) x := r.appArg! | return none
    let f ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (e.replace fun y => if y == r then some z else none)
    unless ← isTypeCorrect f do return none
    return some (f.beta #[x], mkApp6 (mkConst ``congrArg (us ++ [1])) α (.sort 0) r x f (mkApp2 (mkConst ``Erased.out_mk us) α x))
  if p == q then return some h
  if let some (p', is) ← step p then return ← sameBare p' q (mkApp4 (mkConst ``Eq.mp [0]) p p' is h)
  let some (q', is) ← step q | return if ← withReducible (isDefEq p q) then some h else none
  let some h ← sameBare p q' h | return none
  return some (mkApp4 (mkConst ``Eq.mpr [0]) q q' is h)

/-- A proof, with the type that it should have. -/
def hinted (type h : Expr) : Expr := mkApp2 (mkConst ``id [0]) type h

/-- Numbers of two or four bytes, and letters. The compiler works with these as plain numbers. -/
def shortTypes : List Name := [``UInt16, ``UInt32, ``Char]

/-- Everything like `x.toNat` in there, for such an `x`. If one is in another one, it's the outer one. The same thing can be in there many times over, so it remembers where it has been. -/
def plainNumbers (found : Array Expr) (e : Expr) : Array Expr := ((go e).run (found, {})).run.2.1
where
  go (e : Expr) : StateT (Array Expr × ExprSet) Id Unit := do
    if (← get).2.contains e then return
    modify fun (found, been) => (found, been.insert e)
    if shortTypes.any (fun c => e.isAppOfArity (c ++ `toNat) 1) && !e.hasLooseBVars then
      modify fun (found, been) => (if found.contains e then found else found.push e, been)
    else match e with
      | .app f a => go f; go a
      | .lam _ t b _ | .forallE _ t b _ => go t; go b
      | .letE _ t v b _ => go t; go v; go b
      | .mdata _ e | .proj _ _ e => go e
      | _ => pure ()

/-- `x.toNat < 2 ^ 64`, for a `USize`. That's so for 32 bits and for 64. -/
def usizeFits? (p : Expr) : Option Expr := do
  let mkApp4 (.const ``LT.lt _) _ _ (.app (.const ``USize.toNat _) x) most := p | none
  guard (most.isAppOfArity ``HPow.hPow 6 && most.getArg! 4 == mkNatLit 2 && most.getArg! 5 == mkNatLit 64)
  return mkApp (mkConst ``Along.usize_lt) x

/-- Try to prove something small, with these facts and everything in the context. If it's `quick`, then only what `omega` can tell counts. Anything else can take a second or two when the answer is no. -/
def small? (p : Expr) (facts : Array Expr) (quick : Bool := false) : MetaM (Option Expr) := do
  let try' (p : Expr) (tactic : MetaM Syntax) : MetaM (Option Expr) := withoutModifyingMCtx do
    -- Some of them can also get lost, and then this one didn't work.
    tryCatchRuntimeEx (do
      let g ← mkFreshExprMVar p
      let (rest, _) ← Elab.runTactic g.mvarId! (← tactic)
      if rest.isEmpty then return some (← instantiateMVars g) else return none)
      fun e => if e.isInterrupt then throw e else return none
  -- Often it's about two plain numbers, or it follows from very little. Then the facts would only be in the way, and there can be many, about big things.
  if !p.hasFVar && !p.hasMVar then if let some h ← try' p `(tactic| decide) then return h
  -- What's in a register fits in a register. The rest of it can be long, and nobody has to look at that.
  if let mkApp4 (.const ``LT.lt _) _ _ (mkApp2 (.const ``BitVec.toNat _) w x) most := p then
    if most == mkApp2 (.const ``Nat.pow []) (mkNatLit 2) w || (most.isAppOfArity ``HPow.hPow 6 && most.getArg! 4 == mkNatLit 2 && most.getArg! 5 == w) then return some (mkApp2 (mkConst ``BitVec.isLt) w x)
  if let some h := usizeFits? p then return h
  -- Has somebody said just that?
  -- That there's a letter with some number says how big it is.
  let said ← facts.mapM fun h => do Core.betaReduce (← deltaExpand (← instantiateMVars (← inferType h)) fun f => f == ``UInt32.isValidChar || f == ``Nat.isValidChar)
  if let some i := said.findIdx? (· == p) then return facts[i]!
  let bare := bareGhosts p
  let near (t : Expr) : MetaM Bool := do
    if t.getAppFn != p.getAppFn || t.getAppNumArgs != p.getAppNumArgs then return false
    let t := bareGhosts t
    return t == bare || (← withoutModifyingMCtx <| withReducible <| isDefEq t bare)
  if let some i ← said.findIdxM? near then
    if let some h ← sameBare said[i]! p facts[i]! then return h
  -- What's behind the plain number of a letter doesn't matter here, only what the facts say about it. `omega` would look into it, and it can take forever to see that `'A'.val - 'a'.val` isn't the same as another one.
  let hidden := (said.push p).foldl (init := #[]) plainNumbers
  unless hidden.isEmpty do
    let h? ← withLocalDeclsDND (hidden.map fun _ => (`z, mkConst ``Nat)) fun zs => do
      let hide (t : Expr) : Expr := t.replace fun e => (hidden.findIdx? (· == e)).map (zs[·]!)
      -- What's long isn't about numbers, and a proof in there could need to know what's hidden.
      let few ← (facts.zip said).filterM fun (_, t) => do
        -- Where there's nothing to hide, there's nothing to check. That can take forever if there's a proof in there about where a letter begins.
        if (← t.numObjs) > 100 then return false else let t' := hide t; return t' == t || (← isTypeCorrect t')
      let p' := hide p
      unless ← isTypeCorrect p' do return none
      let some h ← try' (← mkForallFVars zs (← few.foldrM (fun (_, t) p => mkArrow (hide t) p) p')) `(tactic| (intros; omega)) | return none
      return some (mkAppN h (hidden ++ few.map (·.1)))
    if let some h := h? then return h
  if let some h ← try' p `(tactic| omega) then return h
  -- A function with a pool knows a lot about large things, and `omega` can get lost in there. So first with what's short.
  let short ← (facts.zip said).filterM fun (_, t) => return (← t.numObjs) ≤ 100
  if short.size < facts.size then
    if let some h ← try' (← short.foldrM (fun (_, t) p => mkArrow t p) p) `(tactic| (intros; omega)) then return some (mkAppN h (short.map (·.1)))
  if quick then return none
  let goal ← said.foldrM (fun t p => mkArrow t p) p
  let proof? ← try' goal `(tactic| (intros; small_question))
  return proof?.map (mkAppN · facts)

/-- A plain number, if that's what it is. -/
def literal? (n : Expr) : MetaM (Option Nat) := do
  if n.hasFVar || n.hasMVar then return none
  -- Lean can lose its way in `'A'.val - 'a'.val`, and then it's worked out step by step.
  match ← tryCatchRuntimeEx (whnf n) (fun ex => if ex.isInterrupt then throw ex else return n) with
  | .lit (.natVal n) => return some n
  | .const ``Nat.zero _ => return some 0
  | _ => return none

/-- Is this a number with a decimal point that's written out, like `0.1`, or a few steps with those, like `-2` or `1 / 0`? Then nobody has to wait for the chip to know which one it is. -/
partial def isPointLiteral (e : Expr) : Bool :=
  let float (α : Expr) := α.isConstOf ``Float
  !e.hasFVar && !e.hasMVar && match e.consumeMData.getAppFnArgs with
  | (``OfScientific.ofScientific, #[α, _, _, _, _]) | (``OfNat.ofNat, #[α, _, _]) | (``Inhabited.default, #[α, _]) => float α
  | (``Float.ofNat, #[n]) | (``UInt64.toFloat, #[n]) => n.nat?.isSome || n.rawNatLit?.isSome || n.isAppOf ``OfNat.ofNat
  | (``Neg.neg, #[α, _, x]) => float α && isPointLiteral x
  | (``HAdd.hAdd, #[α, β, _, _, x, y]) | (``HSub.hSub, #[α, β, _, _, x, y]) | (``HMul.hMul, #[α, β, _, _, x, y]) | (``HDiv.hDiv, #[α, β, _, _, x, y]) => float α && float β && isPointLiteral x && isPointLiteral y
  | (``Float.neg, #[x]) => isPointLiteral x
  | (``Float.add, #[x, y]) | (``Float.sub, #[x, y]) | (``Float.mul, #[x, y]) | (``Float.div, #[x, y]) => isPointLiteral x && isPointLiteral y
  | (``Float.nan, _) | (``Float.inf, _) => true
  | _ => false

/-- The bits of a `USize` or a `Float` that's written in the program, with the proof. For a `USize` that's only for numbers below 2³², because Lean's logic doesn't say how many bits it has. -/
partial def alongLiteral? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  if e.hasFVar || e.hasMVar then return none
  let type ← whnfR (← inferType e)
  if type.isConstOf ``Float then
    unless isPointLiteral e do
      let some e ← unfoldDefinition? e | return none
      return ← alongLiteral? e.headBeta
    -- Which bits those are, Lean's proof checker works out.
    let .lit (.natVal n) ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp (mkConst ``UInt64.toNat) (← plainOf e))) | return none
    return some (n, rflOf (mkConst ``UInt64) (mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit n)))
  unless type.isConstOf ``USize do return none
  let written? := match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) | (``USize.ofNat, #[n]) => some (n, none)
    | (``USize.ofBitVec, #[b]) => match b.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => some (n, none)
      | (``BitVec.ofNatLT, #[_, n, fits]) => some (n, some fits)
      | _ => none
    | _ => none
  if let some (n, fits?) := written? then
    let some n ← literal? n | return none
    unless n < 2 ^ 32 do return none
    let small := mkApp2 (mkConst (if fits?.isSome then ``Along.usize_fits else ``Along.usize_is)) (mkRawNatLit n) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit n, mkRawNatLit (2 ^ 32)]))
    return some (n, fits?.elim small (mkApp small))
  let some e ← unfoldDefinition? e | return none
  alongLiteral? e.headBeta

/-- `a < n`, for a number `n`, where it's clear from what `a` is, or where somebody has said that about the same `a`, or more. Those questions come up at every step, and `omega` would look at everything that's known,
which can be about a whole pool. -/
def clearly? (p : Expr) (facts : Array Expr) : MetaM (Option Expr) := do
  let (``LT.lt, #[.const ``Nat _, _, a, n]) := p.getAppFnArgs | return none
  let some most ← literal? n | return none
  let from_ (h : Expr) (limit : Nat) : MetaM (Option Expr) := do
    unless limit ≤ most do return none
    return some (mkAppN (mkConst ``Nat.lt_of_lt_of_le) #[a, mkRawNatLit limit, n, h, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit limit) n (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true))])
  if let (``Choice.which, #[_, _, x]) := a.getAppFnArgs then
    if let some h ← from_ (← mkAppM ``Choice.small #[x]) 256 then return h
  let same := bareGhosts a
  for h in facts do
    let t ← instantiateMVars (← inferType h)
    let (``LT.lt, #[.const ``Nat _, _, b, m]) := t.getAppFnArgs | continue
    if m.hasFVar || b.getAppFn != a.getAppFn || bareGhosts b != same then continue
    let some limit ← literal? m | continue
    unless limit ≤ most do continue
    let some h ← sameBare t (← mkLt a m) h | continue
    if let some h ← from_ h limit then return h
  return none

/-- What everybody knows about dividing and moving bits: a `Nat` doesn't get bigger from it. `omega` knows that only if the second number is written in the code. -/
def wellKnown (p : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  p.forEach fun e => do
    let .app (.app (.app (.app (.app (.app (.const f _) α) β) _) _) a) b := e | return
    if e.hasLooseBVars || !(α.isConstOf ``Nat && β.isConstOf ``Nat) then return
    let rules := match f with
      | ``HDiv.hDiv => #[``Nat.div_le_self]
      | ``HMod.hMod => #[``Nat.mod_le, ``rest_below]
      | ``HShiftRight.hShiftRight => #[``Nat.shiftRight_le]
      | ``HAnd.hAnd => #[``Nat.and_le_left, ``Nat.and_le_right]
      | _ => #[]
    found.modify (· ++ rules.map fun rule => mkApp2 (mkConst rule) a b)
  found.get

/-- `omega` can't work with `a * b`. But if there's a number that `a` can't be above, and one for `b` too, then `a * b` can't be above those two multiplied. -/
def products (p : Expr) (facts : Array Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  p.forEach fun e => do
    let mkApp6 (.const ``HMul.hMul _) α β _ _ a b := e | return
    if !e.hasLooseBVars && α.isConstOf ``Nat && β.isConstOf ``Nat && a.nat?.isNone && b.nat?.isNone then found.modify (·.push (a, b))
  let pairs ← found.get
  if pairs.isEmpty then return #[]
  let mut known := #[]
  for h in facts ++ (← getLCtx).foldl (init := #[]) fun hs d => if d.isImplementationDetail then hs else hs.push d.toExpr do
    let type ← instantiateMVars (← inferType h)
    match type.cleanupAnnotations.getAppFnArgs with
    | (``LE.le, #[.const ``Nat _, _, a, n]) => if n.nat?.isSome then known := known.push (a, n, h)
    | (``LT.lt, #[.const ``Nat _, _, a, n]) => if n.nat?.isSome then known := known.push (a, n, mkApp3 (mkConst ``Nat.le_of_lt) a n h)
    | _ => pure ()
  return pairs.filterMap fun (a, b) => do
    let (_, m, h) ← known.find? (·.1 == a)
    let (_, n, h') ← known.find? (·.1 == b)
    return mkApp6 (mkConst ``Nat.mul_le_mul) a b m n h h'

/-- The same, with what's known at this point. Answers to questions that haven't come up yet don't count. Otherwise the function would look different the
second time around. -/
def prove? (p : Expr) (quick : Bool := false) : ReadM (Option Expr) := do
  let later := (← read).trail[(← get).asked.size:].toArray.map (·.2.fvarId!)
  let p ← instantiateMVars (← known p)
  let s ← get
  -- What's known depends on the way to here and on how far along it is.
  let place := mkApp (mkAppN p (s.asked.map (·.2.2))) (mkRawNatLit s.facts.size)
  if let some proof? := s.tried[place]? then
    let lctx ← getLCtx
    -- The same part can be in a proof very often. `find?` looks at each one only once, and `hasAnyFVar` doesn't.
    unless proof?.any fun h => (h.find? fun x => x.isFVar && !lctx.contains x.fvarId!).isSome do return proof?
  let facts ← s.facts.mapM known
  let proof? ← withErasedFVars later do
    if let some h ← clearly? p facts then return some h
    let facts := facts ++ (← rulesIn #[p]).map (fun (rule, proof) => hinted rule proof)
    small? p (facts ++ (← products p facts) ++ (← wellKnown p)) quick
  unless quick && proof?.isNone do modify fun s => { s with tried := s.tried.insert place proof? }
  return proof?

/-- `n < 2 ^ 64` -/
def fitsType (n : Expr) : MetaM Expr := do mkAppM ``LT.lt #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]

/-- `n < 2 ^ 31` -/
def roomType (n : Expr) : MetaM Expr := do mkAppM ``LT.lt #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 31]]

/-! ## The same, but written another way -/

/-- `a = c`, from `a = b` and `b = c`. -/
def andThen (a b c : Expr) (h h' : Option Expr) : MetaM (Option Expr) := do
  match h, h' with
  | none, h' => return h'
  | h, none => return h
  | some h, some h' =>
    let type ← inferType c
    return some <| mkApp6 (mkConst ``Eq.trans [← getLevel type]) type a b c h h'

/-- `x : t` for `v`, and `is : old = v`. This is the same proof for `old`. -/
def forOld (old v is x t : Expr) : MetaM Expr := do
  let α ← inferType old
  let motive ← withLocalDeclD `z α fun z => do withLocalDeclD `h (← mkEq v z) fun h => do
    mkLambdaFVars #[z, h] (t.replaceFVars #[v, is] #[z, ← mkEqTrans is h])
  return mkAppN (mkConst ``Eq.rec [0, ← getLevel α]) #[α, v, motive, x, old, ← mkEqSymm is]

/-- `e` with `v` in it, where a proof in `e` may be right only because `v` is what it is. Each such proof gets `is : old = v`, so that it's right for every `v`.

`known` has what `e` itself gets a proof of, like `h` in `if h : p then … else …`, if that's about `v`. The second one of each pair is the same proof for `old`. -/
partial def forEvery (old v is : Expr) (e : Expr) (names := false) (known : Array (Expr × Expr) := #[]) : MetaM Expr := do
  let aboutKnown (e : Expr) : Bool := known.any fun (x, _) => mentions x e
  unless mentions v e || aboutKnown e do return e
  let go (e : Expr) (known := known) : MetaM Expr := forEvery old v is e names known
  match e with
  | .mdata d b => return .mdata d (← go b)
  | .proj c i s => return .proj c i (← go s)
  | .lam n t b bi => do
    let t ← go t
    withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← go (b.instantiate1 x) (← knowing_ x t))
  | .forallE n t b bi => do
    let t ← go t
    withLocalDecl n bi t fun x => do mkForallFVars #[x] (← go (b.instantiate1 x) (← knowing_ x t))
  | .letE n t w b _ =>
    if names then return ← withLetDecl n (← go t) (← go w) fun x => do mkLetFVars (usedLetOnly := false) #[x] (← go (b.instantiate1 x))
    go (b.instantiate1 w)
  | .app .. =>
    let mut f ← go e.getAppFn
    let mut type ← inferType f
    for a in e.getAppArgs do
      unless type.isForall do type ← whnf type
      let .forallE _ d b _ := type | throwError "not a function"
      let a' ← if !mentions v a && !aboutKnown a && !mentions v d then pure a
        else if ← isProp d then do
          -- What `e` gets may be just what's asked for here.
          if ← pure (known.any (·.1 == a)) <&&> do isDefEq (← inferType a) d then pure a else
          let proof := a.replaceFVars (#[v] ++ known.map (·.1)) (#[old] ++ known.map (·.2))
          if !mentions v d && !mentions is d then pure proof else
          let α ← inferType old
          let motive ← mkLambdaFVars #[v, is] d
          pure <| mkAppN (mkConst ``Eq.rec [0, ← getLevel α]) #[α, old, motive, proof, v, is]
        else if !mentions v a && !aboutKnown a then asksAbout a d
        else go a
      f := mkApp f a'
      type := b.instantiate1 a'
    return f
  | _ => return e
where
  knowing_ (x t : Expr) : MetaM (Array (Expr × Expr)) := do
    if ← pure (mentions v t) <&&> isProp t then return known.push (x, ← forOld old v is x t)
    return known
  /-- `a` is a function that asks for a proof about `old`, like one side of `match h : n with …`. From here on it gets that proof about `v`, for which `d` is the type. -/
  asksAbout (a d : Expr) : MetaM Expr := do
    let .forallE n t b bi := d | return a
    unless mentions v d do return a
    withLocalDecl n bi t fun x => do
      let x' ← if mentions v t && (← isProp t) then forOld old v is x t else pure x
      mkLambdaFVars #[x] (← asksAbout (a.beta #[x']) (b.instantiate1 x))

/-- The same, and names in `e` stay if that's right. If a proof needs to know what such a name stood for before, what it stands for goes in its place. -/
def forEveryNamed (old v is e : Expr) : MetaM Expr := do
  if (e.find? (·.isLet)).isSome then
    let named ← forEvery old v is e (names := true)
    if ← isTypeCorrect named then return named
  forEvery old v is e

/-- `body` has one open place in it, for `old`. Put `new` there, which is the same. -/
def swap (old new h body : Expr) : ReadM Found := do
  unless body.hasLooseBVars do return { val := body }
  let α ← inferType new
  let f := mkLambda `x .default α body
  let val := body.instantiate1 new
  if ← isTypeCorrect f then
    let .forallE _ _ β _ ← inferType f | throwError "not a function"
    unless β.hasLooseBVars do
      return { val := val.headBeta, same? := mkAppN (mkConst ``congrArg [← getLevel α, ← getLevel β]) #[α, β, old, new, f, h] }
  let e := body.instantiate1 old
  withLocalDeclD `v α fun v => do
    withLocalDeclD `is (← mkEq old v) fun is => do
      let there ← forEvery old v is (body.instantiate1 v)
      let β ← inferType e
      let u ← getLevel β
      let same ← mkLambdaFVars #[v, is] (mkApp3 (mkConst ``Eq [u]) β e there)
      let val := (← mkLambdaFVars #[v, is] there).beta #[new, h]
      let refl := mkApp2 (mkConst ``rfl [u]) β e
      return { val := val.headBeta, same? := mkAppN (mkConst ``Eq.rec [0, ← getLevel α]) #[α, old, same, refl, new, h] }

/-! ## What's in a type -/

/-- The type of something. `Id` is what `do` puts around it when there's nothing special about it. -/
def typeOf (e : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType e)
  if type.isAppOfArity ``Id 1 then whnfR type.appArg! else return type

def isShortType (type : Expr) : Bool := shortTypes.any type.isConstOf

def isNumberType (type : Expr) : MetaM Bool := do
  let type ← whnf type
  return type.isConstOf ``UInt8 || type.isConstOf ``UInt64 || type.isAppOf ``BitVec || type.isConstOf ``Nat || type.isConstOf ``Bool || isShortType type || isAlongType type

/-- Is this a number that a machine works out? -/
def isNumber (e : Expr) : MetaM Bool := do
  isNumberType (← typeOf e)

/-- Does this function call itself? -/
def callsItself (f : Name) : CoreM Bool := do
  let env ← getEnv
  return (Elab.Structural.eqnInfoExt.find? env f).isSome || (Elab.WF.eqnInfoExt.find? env f).isSome || (forLoop? env f).isSome

/-- Does the compiler make a call here, instead of opening the function up? -/
def isCalled (f : Name) : ReadM Bool := do
  let env ← getEnv
  -- Lean's own compiler has a reason of its own not to open this one, and here there's none.
  if f == ``Char.ofNat then return false
  return Lean.Compiler.hasNoInlineAttribute env f || ((← read).backend.callee? env f).any (·.isC) || pointSteps.contains f || pointLooks.contains f || (← callsItself f)

/-- Ways to choose that Lean itself comes with. -/
def choices : List Name := [``noted, ``twoBytes, ``fourBytes, ``ite, ``dite, ``cond, ``Nat.casesOn, ``Bool.casesOn, ``Nat.rec, ``Bool.rec, ``Min.min, ``Max.max, ``Nat.sub, ``HSub.hSub, ``Nat.pred, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Nat.shiftRight,
  ``Eq.ndrec_symm, ``Eq.ndrec, ``Eq.rec, ``ForIn.forIn, ``ForIn'.forIn', ``and, ``or, ``not, ``BEq.beq, ``bne, ``Decidable.decide, ``Bool.xor, ``Nat.ble, ``Nat.beq, ``Nat.max, ``Nat.min, ``HPow.hPow]

/-- The compiler knows these itself, so there's nothing to do in them but to work out what goes in. -/
def basics : List Name := [``HAdd.hAdd, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``Neg.neg, ``Complement.complement, ``OfNat.ofNat, ``Nat.add, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.land, ``Nat.lor,
  ``Nat.xor, ``Nat.shiftLeft, ``Nat.succ, ``Nat.toUInt64, ``Nat.toUInt8, ``Bool.toUInt64, ``Bool.toNat, ``Float.neg, ``Float.abs, ``Float.ofBits, ``Point.made]
/-- And so is everything on these types that goes from numbers to a number of the same kind, or changes the kind. -/
def basicTypes : List Name := [``BitVec, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Fin, ``Char]
def basicSteps : List String := ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "and", "or", "complement", "neg", "not", "shiftLeft", "shiftRight", "ushiftRight", "udiv", "umod", "ofNat", "ofNatLT", "toNat", "toBitVec", "toFin",
  "ofBitVec", "ofFin", "val", "setWidth", "zeroExtend", "toUInt8", "toUInt16", "toUInt32", "toUInt64", "toUSize", "ofUInt8", "size"]
def isBasic (c : Name) : Bool := basics.contains c || match c with | .str t s => if t == ``Char then s == "val" || s == "toNat" else basicTypes.contains t && basicSteps.contains s | _ => false

/-- Does this come with Lean? -/
def ofLean (env : Environment) (c : Name) : Bool := (env.getModuleIdxFor? c).any fun i => [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot

/-- Is there anything to do in this function: a call, a choice or a byte to load? The ones that the compiler knows itself don't count. -/
partial def isBusy (c : Name) : ReadM Bool := do
  if let some b := (← get).busy.find? c then return b
  let env ← getEnv
  let set (b : Bool) : ReadM Bool := do modify fun s => { s with busy := s.busy.insert c b }; return b
  -- The number of a name is there already.
  if let .str _ "_choice" := c then return ← set false
  if choices.contains c || c == ``Ptr.readIn || isMatcherCore env c then return ← set true
  if isCasesOnRecursor env c then if let some (.inductInfo info) := env.find? c.getPrefix then if info.ctors.length > 1 then return ← set true
  -- Lean has some that only have C, like `mixHash`.
  if ((← read).backend.callee? env c).any (·.isC) || c == ``Expr.mkData || c == ``Level.mkData then return ← set true
  if notYetPoints.contains c || pointWays.any (·.1 == c) then return ← set true
  if isBasic c || ofLean env c && !(env.find? c matches some (.defnInfo _)) then return ← set false
  if let .str t "ctorIdx" := c then if ← isChoice t then return ← set false
  if ← isCalled c then return ← set true
  discard <| set false
  if let some (.defnInfo d) := env.find? c then
    if ← d.value.getUsedConstants.anyM isBusy then return ← set true
  return false

/-- What this is a field of, or a field of a field. -/
def root : Expr → Expr
  | .proj _ _ e => root e
  | e => e

/-- Is this a part of a function that may ask for memory? -/
def isNew (e type : Expr) : MetaM Bool := do
  if e.isLambda || e.isSort || e.isForall then return false
  return (← whnfR type).isAppOf ``Asks

/-- Is there a permission somewhere in a value of this type? -/
def carries (e : Expr) (type? : Option Expr := none) : ReadM Bool := do
  let type ← instantiateMVars (← type?.getDM (inferType e))
  if ← Once.isGoneType type then return false
  inside type
where
  /-- A proof that comes with a value has no memory in it, but it can be long. So it's left out from the start. -/
  inside (type : Expr) : ReadM Bool := do
    match type with
    | mkApp2 (.const ``Subtype _) α _ => inside α
    | mkApp2 (.const ``Prod _) α β => return (← inside α) || (← inside β)
    | mkApp2 (.const ``Permission _) .. => return true
    | _ =>
      -- `Owns p x` is a permission too. Its type says everything that's in there by now, so nobody should write that out only to ask this.
      if (← whnfR type).isAppOf ``Permission then return true
      if let some b := (← get).carried[type]? then return b
      let b := !(← Once.atoms .copy (← known type)).isEmpty
      modify fun s => { s with carried := s.carried.insert type b }
      return b

/-- Does the machine have to do something to get this? How to add two numbers is nothing to work out, because Lean knows that already. It's something else if the function answers with such a way to do something: `last` says that this is the answer. -/
def needed (e type : Expr) (last : Bool := false) : ReadM Bool := do
  if e.isFVar || e.isMVar || e.isSort || e.isLit || e.isLambda || e.isForall then return false
  if type.isSort || type.isForall then return false
  if ← isProp type then return false
  if ← Once.isGoneType type then return false
  if ← carries e type then return true
  let busy : ReadM Bool := do return e.hasExprMVar || (← get).seen.any (mentions ·.val e) || (← e.getUsedConstants.anyM isBusy)
  let simple ← whnfR type
  let simple ← if simple.isAppOfArity ``Id 1 then whnfR simple.appArg! else pure simple
  if ← isNumberType simple then
    -- Something like `2 ^ 8` is just a number.
    if !e.hasFVar && !e.hasExprMVar && type.isConstOf ``Nat then
      let env ← getEnv
      unless ← e.getUsedConstants.anyM fun c => return !ofLean env c && (← callsItself c) do if (← literal? e).isSome then return false
    if isAlongType simple then if (← alongLiteral? e).isSome then return false
    return ← busy
  let .const c _ := simple.getAppFn | return false
  -- A name for a type of numbers, like `Expr.Data`.
  if simple.isConst && (← getEnv).find? c matches some (.defnInfo _) then if ← isNumberType (← whnf simple) then return ← busy
  if c == ``Ptr || c == ``Erased || (isClass (← getEnv) c && !last) || !(← isInductivePredicate? c) then return false
  busy
where isInductivePredicate? (c : Name) : ReadM Bool := do return (← getEnv).find? c matches some (.inductInfo _)

/-- A function can get a `LT Nat` or make one, and that says what `<` means there. It must not change what `<` means in a claim or in a proof of ours. So from here on, Lean only finds ways to do something that this project has written down. -/
def onlyOurs {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m] {α : Type} (k : m α) : m α := do
  let ours := (← (getLocalInstances : MetaM _)).filter fun i => (`LeanLean).isPrefixOf i.className
  withLCtx (← (getLCtx : MetaM _)) ours k

/-- The type of argument `i`, with Lean's mark for a loan still on it. -/
def argument : Expr → Nat → Expr
  | .forallE _ d _ _, 0 => d
  | .forallE _ _ b _, i + 1 => argument b i
  | e, _ => e

/-- An argument the way it comes in: as a loan, if it's marked `@&` and there's memory in it. -/
def comesIn (fType : Expr) (x : Expr) (i : Nat) : MetaM Expr := do
  if isMarkedBorrowed (argument fType i) && !(← Once.atoms .copy (← inferType x)).isEmpty then mkAppM ``Lent.mk #[x] else return x

/-- Does this function work for every size of address? Then that size is its first argument, `{bits : Nat}`. The code is for one size, so it's not a number that
comes in when the function is called. Everywhere else in here, a function's arguments are the ones after that. -/
def anySize (f : Name) : CoreM Bool := do
  let .forallE `bits d _ .implicit := (← getConstInfo f).type | return false
  return d.isConstOf ``Nat

/-- The function, at the size of this computer. -/
def itself (f : Name) : CoreM Expr := return if ← anySize f then sized f else mkConst f

/-- The type of `itself f`. -/
def typeAt (f : Name) : CoreM Expr := do
  let type := (← getConstInfo f).type
  return if ← anySize f then type.bindingBody!.instantiate1 boxBits else type

/-- All the arguments that Lean sees, and only the ones after the size. -/
def withSize (f : Name) (args : Array Expr) : CoreM (Array Expr) := return if ← anySize f then #[boxBits] ++ args else args
def afterSize (f : Name) (args : Array Expr) : CoreM (Array Expr) := return if ← anySize f then args[1:].toArray else args

/-- The arguments that are there when the program runs, each with its place. Proofs aren't, and neither is something that's only there for the proof. -/
def realArgs (args : Array Expr) : MetaM (Array (Expr × Nat)) := args.zipIdx.filterM fun (x, _) => do
  let type ← instantiateMVars (← inferType x)
  return !(type.isAppOfArity ``Erased 1 || type.isAppOf ``Lib || (← isProp type) || (← isWorld type))

/-- `(a, (b, c))` -/
def together : List Expr → MetaM Expr
  | [] => throwError "So far a function needs at least one argument."
  | [x] => return x
  | x :: xs => do
    let y ← together xs
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (← inferType x) (← inferType y) x y

/-- The two parts of a pair. -/
def pair? (v : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnfR (← inferType v)
  let some (α, β) := type.app2? ``Prod | return none
  match v.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => return some (a, b)
  | _ => return some (mkApp3 (mkConst ``Prod.fst type.getAppFn.constLevels!) α β v, mkApp3 (mkConst ``Prod.snd type.getAppFn.constLevels!) α β v)

/-- An address in a register can have zeros in front. If it's as wide as the register, there are none, and it's the address itself. -/
def sameWidth (x : Expr) : MetaM Expr := do
  let (``BitVec.setWidth, #[m, k, a]) := x.getAppFnArgs | return x
  let (.lit (.natVal m), .lit (.natVal k)) := (← whnf m, ← whnf k) | return x
  return if m == k then a else x

def cannotPass {α : Type} (type : Expr) : MetaM α := throwError "I don't know yet how a function gets or gives back something of type{indentExpr type}"

/-- The numbers that a value is made of. -/
partial def numbers (v : Expr) : MetaM (Array Expr) := do
  if let some (a, b) ← pair? v then return (← numbers a) ++ (← numbers b)
  let some inst ← passing? (← inferType v)
    | cannotPass (← inferType v)
  let rec go (e : Expr) (out : Array Expr) : MetaM (Array Expr) := do
    match (← whnf e).getAppFnArgs with
    | (``List.nil, _) => return out
    | (``List.cons, #[_, x, xs]) =>
      let x := x.replace fun
        | mkApp2 (.const ``Lent.value _) _ (mkApp2 (.const ``Lent.mk _) _ b) => some b
        | .app (.app (.app (.app (.app (.app (.const ``At.word _) _) _) _) _) _) x => if x.isAppOfArity ``At.mk 8 then some (x.getArg! 6) else none
        | _ => none
      go xs (out.push (← sameWidth x))
    | _ => throwError "I can't tell which numbers these are:{indentExpr v}"
  go (wordsOf (← inferType v) inst v) #[]

/-- The proof that these are the numbers of `v`. It goes through the arguments one by one. If Lean's proof checker had to do that, it could start to work out one of them, and that can be a whole other function. -/
partial def numbersAre (v : Expr) : MetaM Expr := do
  if let (``Prod.mk, #[α, β, a, b]) := v.getAppFnArgs then
    let list (v : Expr) : MetaM Expr := return listOf (mkConst ``Word) (← numbers v).toList
    return mkAppN (sized ``words_pair) #[α, β, ← passing α, ← passing β, a, b, ← list a, ← list b, ← numbersAre a, ← numbersAre b]
  let type ← inferType v
  let words := wordsOf type (← passing type) v
  return mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``List [0]) (mkConst ``Word)) (listOf (mkConst ``Word) (← numbers v).toList) words) (rflOf (mkApp (mkConst ``List [0]) (mkConst ``Word)) words)

/-- The memory of several values together, if at most one of them has any: number `own?`. Also the proof of that. -/
partial def memoryOf (parts : List Expr) (own? : Option Nat) : MetaM (Expr × Expr) := do
  match parts with
  | [] => return (noPiece, rflPiece noPiece)
  | [x] =>
    let m ← memoryPiece x
    return if own?.isSome then (m, rflPiece m) else (noPiece, rflPiece noPiece)
  | x :: xs =>
    let y ← together xs
    let inst (v : Expr) := do passing (← inferType v)
    let common := #[← inferType x, ← inferType y, ← inst x, ← inst y, x, y]
    if own? == some 0 then
      let m ← memoryPiece x
      return (m, mkAppN (sized ``only_first) (common ++ #[m, rflPiece m, (← memoryOf xs none).2]))
    else
      let (m, h) ← memoryOf xs (own?.map (· - 1))
      return (m, mkAppN (sized ``not_first) (common ++ #[m, rflPiece noPiece, h]))

/-- The parts of a value that's a tuple. -/
partial def partsOf (v : Expr) : MetaM (List Expr) := do
  if let some (a, b) ← pair? v then return a :: (← partsOf b) else return [v]

/-- The proof that a value has no memory to keep, if you can tell from its type. -/
partial def noMemory? (v : Expr) : MetaM (Option Expr) := do
  let v ← whnfCore v
  if v.isAppOf ``Except.error then return some (rflPiece noPiece)
  let type ← whnfR (← inferType v)
  if type.isAppOf ``Lent then return some (rflPiece noPiece)
  if (← Once.atoms .copy type).isEmpty then return some (← memoryOf (← partsOf v) none).2
  let some (a, b) ← pair? v | return none
  let some _ ← noMemory? a | return none
  let some _ ← noMemory? b | return none
  return some (← memoryOf (← partsOf v) none).2

/-- What `whole` asks of a value: a list of conditions, and how to put their proofs together. -/
partial def wholeOf (v : Expr) : MetaM (Array Expr × (Array Expr → Expr)) := do
  let some inst ← passing? (← inferType v) | throwError "I don't know yet how a function gets something of type{indentExpr (← inferType v)}"
  go (wholeIn (← inferType v) inst v)
where
  go (p : Expr) : MetaM (Array Expr × (Array Expr → Expr)) := do
    let p := p.headBeta
    match p.getAppFnArgs with
    | (``True, _) => return (#[], fun _ => mkConst ``True.intro)
    | (``And, #[a, b]) =>
      let (as, f) ← go a
      let (bs, g) ← go b
      return (as ++ bs, fun hs => mkApp4 (mkConst ``And.intro) a b (f hs[:as.size]) (g hs[as.size:]))
    | (``Passed.whole, #[_, _, inst, v]) =>
      let (``Passed.mk, #[_, _, _, _, _, whole, _, _, _]) := (← whnf inst).getAppFnArgs | throwError "I can't tell when this fits in registers:{indentExpr p}"
      go (mkApp whole v)
    | _ =>
      let mut p := p
      repeat
        let q := p.replace fun
          | mkApp2 (.const ``Lent.value _) _ (mkApp2 (.const ``Lent.mk _) _ b) => some b
          | mkApp3 (.const ``Prod.fst _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ a _) => some a
          | mkApp3 (.const ``Prod.snd _) _ _ (mkApp4 (.const ``Prod.mk _) _ _ _ b) => some b
          | mkApp3 (.const ``WithHeap.answer _) _ _ (mkApp4 (.const ``WithHeap.mk _) _ _ a _) => some a
          | mkApp3 (.const ``WithHeap.heap _) _ _ (mkApp4 (.const ``WithHeap.mk _) _ _ _ h) => some h
          | mkApp3 (.const ``Subtype.val _) _ _ (mkApp4 (.const ``Subtype.mk _) _ _ a _) => some a
          | _ => none
        if q == p then break
        p := q
      let q := p
      -- Something that can fail asks for more if it didn't.
      if let some p' ← (do if (← matchMatcherApp? q).isSome then let p' ← whnfCore q; if p' != q then return some p'
                            let (``CanFail.good, #[_, inst, a]) := q.getAppFnArgs | return none
                            return (← projectCore? (← whnf inst) 2).map (·.beta #[a]) : MetaM (Option Expr)) then return ← go p'
      -- Two parts share no box: that's always so if one of them has none.
      if let (``Piece.Apart, #[_, a, b]) := q.getAppFnArgs then
        if let (some x, some y) := (← whose a, ← whose b) then
          if let some h ← noMemory? x then return (#[], fun _ => mkApp3 (sized ``apart_none) a b h)
          if let some h ← noMemory? y then return (#[], fun _ => mkApp3 (sized ``apart_none') a b h)
      return (#[q], fun hs => hs[0]!)
  whose (p : Expr) : MetaM (Option Expr) := do
    match p.getAppFnArgs with
    | (``Passed.memory, #[_, _, _, v]) => return some v
    | _ => return none

/-! ## Reading numbers

Each of these finds a `Num` for an expression, with a proof that it's right. What that says depends on the type:

- `word`: `n.eval xs gs = e`
- `u64`: `n.eval xs gs = e.toBitVec`
- `nat`: `n.eval xs gs = BitVec.ofNat 64 e`
- `bool`: `n.eval xs gs = if e then 1 else 0`
- `u8`: `n.eval xs gs = e.toBitVec.setWidth 64`, so there are zeros in front
- `low`: `n.low xs gs = e.toBitVec`, so only the lowest byte has to be right -/

/-- A field of a field, always written the same way. -/
partial def plainField (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  let of (c : Name) (i : Nat) (s : Expr) : MetaM Expr := do
    let s ← plainField s
    if let some e ← projectCore? s i then plainField e else return .proj c i s
  match e with
  | .proj c i s => of c i s
  | _ =>
    let some f := e.getAppFn.constName? | return e
    let some (c, params, i) ← Once.fieldOf? f | return e
    if e.getAppNumArgs = params + 1 then of c i e.appArg! else return e

/-- Are these the same number in a register? -/
def sameWord (x e : Expr) : MetaM Bool := do
  if x == e then return true
  match x.getAppFnArgs, e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, m]), (``BitVec.ofNat, #[_, n]) =>
    if m == n then return true
    if (← workedOut m) || (← workedOut n) then return false
    if shortTypes.any (fun c => n.isAppOfArity (c ++ `toNat) 1) && m.isApp && m.appFn! == n.appFn! then if (← plainField m.appArg!) == (← plainField n.appArg!) then return true
    -- For `s - 400`, Lean takes 400 steps inside of each other and gives up. Then it's another number, and somebody works it out.
    tryCatchRuntimeEx (return (← whnf m) == (← whnf n)) fun ex => if ex.isInterrupt then throw ex else return false
  | (``BitVec.setWidth, #[_, _, m]), (``BitVec.setWidth, #[_, _, n]) => return m == n
  | _, _ => return false
where
  /-- Something like `(x + y).toNat`, for numbers of two or four bytes. Looking into that takes long and finds nothing: only a variable or a field can be one of the function's own. -/
  workedOut (n : Expr) : MetaM Bool := do
    -- With one of those inside, it's the same.
    if (n.isAppOfArity ``UInt64.toNat 1 || n.isAppOfArity ``BitVec.toNat 2) && (n.find? fun x => [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].any (x.isAppOfArity · 6) && isShortType (x.getArg! 0)).isSome then return true
    unless shortTypes.any fun c => n.isAppOfArity (c ++ `toNat) 1 do return false
    let x ← whnfCore n.appArg!
    let .const f _ := x.getAppFn | return false
    -- The number of a letter that's made right here.
    if let some c := x.app1? ``Char.val then if (← whnfCore c).isAppOf ``Char.mk then return true
    return !(← getProjectionFnInfo? f).any (!·.fromClass)

/-- The same, but without looking at what it's a field of. -/
partial def bareField (e : Expr) : MetaM Expr := do
  match e with
  | .proj c i s => return .proj c i (← bareField s)
  | .mdata _ e => bareField e
  | _ =>
    let some f := e.getAppFn.constName? | return e
    let some (c, params, i) ← Once.fieldOf? f | return e
    if e.getAppNumArgs = params + 1 then return .proj c i (← bareField e.appArg!) else return e

/-- The same for a number in a register, like the address of a block. -/
def plainWord (w : Expr) : MetaM Expr := do
  match w.getAppFnArgs with
  | (``BitVec.ofNat, #[k, n]) => return mkApp2 w.getAppFn k (← plainField n)
  | (``UInt64.toBitVec, #[u]) => return mkApp w.getAppFn (← plainField u)
  | (``Buf.address, _) | (``Heap.head, _) => return ← plainField ((← unfoldDefinition? w).getD w)
  | _ => plainField w

/-- A number that the function has under another name. -/
def also? (w : Expr) : ReadM (Option (Num × Expr)) := do
  if (← get).also.isEmpty then return none
  let w ← plainWord w
  return (← get).also.find? (·.1 == w) |>.map (·.2)

/-- `n` is the number `w`, and `h` proves it. -/
def addAlso (w : Expr) (n : Num) (h : Expr) : ReadM Unit := do
  let w ← plainWord w
  modify fun s => { s with also := s.also.push (w, n, h) }

/-- The number `e`, if it came in with the argument, or if the function got it on the way. -/
def find? (e : Expr) (same : Expr → MetaM Bool) : ReadM (Option (Num × Expr)) := do
  let r ← read
  if let some n ← also? e then return some n
  if let some i ← r.words.findIdxM? fun x => same x then
    return some (.arg i, ← glue ``arg_is #[mkNatLit i, e, rflOf (mkApp (mkConst ``Option [0]) (mkConst ``Word)) (mkApp2 (mkConst ``some [0]) (mkConst ``Word) e)])
  if let some k ← (← get).gotten.findIdxM? fun g => do if g.hole?.isSome then return false else same g.word then
    return some (.got k, ← glue ``word_is #[mkNatLit k, e, rflOf (mkConst ``Value) (mkApp (mkConst ``Value.word) e)])
  return none

/-- Which thing that the function got is this a placeholder for? -/
def gotIt? (e : Expr) : ReadM (Option Nat) := do
  let e ← whnfCore e.consumeMData
  return (← get).gotten.findIdx? (·.hole? == some e)

/-- A field of something: look inside, if there's anything to see. -/
def inside? (e : Expr) : MetaM (Option Expr) := do
  let some (i, s) ← (match e with
    | .proj _ i s => pure (some (i, s))
    | _ => match e.getAppFn.constName? with
      | some f => do pure <| (← Once.fieldOf? f).bind fun (_, params, i) => if e.getAppNumArgs = params + 1 then some (i, e.appArg!) else none
      | none => pure none : MetaM (Option (Nat × Expr))) | return none
  projectCore? (← whnf s) i

/-- Ways to work with numbers. Behind their names there's nothing to see that a machine could use, so nobody opens them up. -/
def arithmetic : List Name := [``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Neg.neg, ``Complement.complement,
  ``UInt64.mul, ``UInt64.div, ``UInt64.mod, ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight, ``UInt64.neg, ``UInt64.complement,
  ``UInt8.mul, ``UInt8.div, ``UInt8.mod, ``UInt8.land, ``UInt8.lor, ``UInt8.xor, ``UInt8.shiftLeft, ``UInt8.shiftRight, ``UInt8.neg, ``UInt8.complement,
  ``UInt16.mul, ``UInt16.div, ``UInt16.mod, ``UInt16.land, ``UInt16.lor, ``UInt16.xor, ``UInt16.shiftLeft, ``UInt16.shiftRight, ``UInt16.neg, ``UInt16.complement,
  ``UInt32.mul, ``UInt32.div, ``UInt32.mod, ``UInt32.land, ``UInt32.lor, ``UInt32.xor, ``UInt32.shiftLeft, ``UInt32.shiftRight, ``UInt32.neg, ``UInt32.complement,
  ``BitVec.mul, ``BitVec.udiv, ``BitVec.umod, ``BitVec.and, ``BitVec.or, ``BitVec.xor, ``BitVec.shiftLeft, ``BitVec.ushiftRight, ``BitVec.neg, ``BitVec.not,
  ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight]

/-- What works with a `USize`, or makes one: `usizeStep?` knows these. -/
def onUSize (f : Name) : Bool := match f with | .str t s => (t == ``USize && isBasic f) || (s == "toUSize" && (t == ``Nat || isBasic f)) | _ => false

/-- Machines have no instruction for these. -/
def notYet : List Name := [``HPow.hPow, ``Nat.pow]

/-- Open up what's there, but not a field: there's nothing to see behind the name of a field. -/
partial def open? (e : Expr) : MetaM (Option Expr) := do
  if notYet.any e.isAppOf || arithmetic.any e.isAppOf then return none
  if let some e ← inside? e then return some e
  if let .const f _ := e.getAppFn then
    if let some info ← getProjectionFnInfo? f then if !info.fromClass then
      -- But if it's clear what's in there, that's it.
      let some v := e.getAppArgs[info.numParams]? | return none
      let v ← whnfCore v
      unless ← isConstructorApp v do
        let .const g _ := v.getAppFn | return none
        unless ← isProjectionFn g do return none
        return (← open? v).map fun v => mkAppN e.getAppFn (e.getAppArgs.set! info.numParams v)
      return (← projectCore? v info.i).map (mkAppN · e.getAppArgs[info.numParams + 1:])
  if let some e ← unfoldProjInst? e then return some e
  unfoldDefinition? e

/-- Lean doesn't open up a function that's marked `@[irreducible]` by itself, like the one that finds the place in a hash map. What it says is there all the same, and the kernel sees that both are the same. -/
def unlocked? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c _ := e.getAppFn | return none
  unless (← getEnv).find? c matches some (.defnInfo _) && (← getReducibilityStatus c) == .irreducible do return none
  let some e' ← delta? e | return none
  let e' := e'.headBeta
  let type ← inferType e
  let u ← getLevel type
  return some (e', mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [u]) type e e') (mkApp2 (mkConst ``rfl [u]) type e))

def onlyKnow : String := "So far I only know the function's own arguments, numbers, bytes that it loads, what other functions answer, and what you make of those with + - * / % &&& ||| ^^^ ~~~ <<< and >>>."

def wordValue (w : Expr) : Expr := mkApp (mkConst ``Value.word) w
def toBits64 (u : Expr) : Expr := mkApp (mkConst ``UInt64.toBitVec) u
def toBits8 (u : Expr) : Expr := mkApp (mkConst ``UInt8.toBitVec) u
def ofNat64 (n : Expr) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n
def wide (b : Expr) : Expr := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 8) (mkNatLit 64) b
def ofBool (b : Expr) : Expr :=
  let yes := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true)
  mkApp5 (mkConst ``ite [1]) (mkConst ``Word) yes (mkApp2 (mkConst ``instDecidableEqBool) b (mkConst ``true)) (ofNat64 (mkNatLit 1)) (ofNat64 (mkNatLit 0))

def small (e : Expr) (n : Nat) : ReadM (Num × Expr) := do
  let most := (← read).backend.limits.number
  if most ≤ n && 2 ^ 32 ≤ most && n < 2 ^ 64 then
    let (high, low) := (n / 2 ^ 32, n % 2 ^ 32)
    return (.two .or (.two .shl (.lit high) (.lit 32)) (.lit low), ← glue ``lit_two #[mkNatLit high, mkNatLit low, mkNatLit n, mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) (mkNatLit n)])
  unless n < most do oops e m!"So far I only know numbers below 18446744073709551616."
  return (.lit n, ← glue ``lit_is #[mkNatLit n])

/-- Something that the function got, as a number with 64 bits. `w` is the number. -/
def gotWord (k : Nat) (w : Expr) : ReadM (Num × Expr) := return (.got k, ← glue ``word_is #[mkNatLit k, w, rflOf (mkConst ``Value) (wordValue w)])

def addFact (h : Expr) : ReadM Unit := modify fun s => if s.facts.contains h then s else { s with facts := s.facts.push h }

def addFactOf (type h : Expr) : ReadM Unit := addFact (hinted type h)

/-- What a step gives, with placeholders for long proofs in it, and for what's only there for the proofs. Otherwise it would have everything before it in it, over and over. -/
partial def apart (e : Expr) : ReadM Expr := do
  if !(← get).long || e.isMVar || e.isFVar || e.approxDepth < 8 then return e
  if (← isProof e) || (e.isAppOf ``Erased.mk && (e.find? (·.isConstOf ``spend)).isNone) || (← inferType e).isAppOf ``Erased then
    let hole ← mkFreshExprMVar (← inferType e) .syntheticOpaque
    modify fun s => { s with holes := s.holes.push (hole, e) }
    return hole
  let some ctor ← isConstructorApp? e | return e
  unless e.getAppFn.isConstOf ctor.name do return e
  let args := e.getAppArgs
  return mkAppN e.getAppFn (args[:ctor.numParams].toArray ++ (← args[ctor.numParams:].toArray.mapM apart))

/-- What comes out of two numbers. `rule` says what that is for the type that they have in Lean. -/
def both (rule : Name) (op : Op) (a b : Num × Expr) (values : Array Expr) (more : Array Expr := #[]) : ReadM (Num × Expr) := do
  return (.two op a.1 b.1, ← glue rule (#[toExpr a.1, toExpr b.1] ++ values ++ #[a.2, b.2] ++ more))

/-- All the bits turned around. -/
def turned (rule : Name) (a : Num × Expr) (value : Expr) : ReadM (Num × Expr) := do
  return (.not a.1, ← glue rule #[toExpr a.1, value, a.2])

/-- `0 - a` -/
def taken (rule : Name) (a : Num × Expr) (value : Expr) : ReadM (Num × Expr) := return (.two .sub (.lit 0) a.1, ← glue rule #[toExpr a.1, value, a.2])

/-- `n < 64`, or a message. -/
def near (e n : Expr) : ReadM Expr := do
  let some h ← prove? (← mkAppM ``LT.lt #[n, mkNatLit 64]) | oops e "This moves bits, and I can't see that it's by less than 64."
  return h

/-- `n < 2 ^ 64`, or a message. -/
def fits (n : Expr) : ReadM Expr := do
  let some h ← prove? (← fitsType n) | oops n "I can't see that this number is below 2⁶⁴, and a register can't hold more."
  return h

/-- A structure with only one thing in it, apart from proofs: its name, and which field that is. -/
def onlyIn? (type : Expr) : MetaM (Option (Name × Nat)) := do
  if ← isNumberType type then return none
  let .const c _ := (← whnfR type).getAppFn | return none
  unless isStructure (← getEnv) c do return none
  return (← onlyField? c).map ((c, ·))

/-- Is it only a choice between names? -/
def isChoiceType (type : Expr) : MetaM Bool := do
  let some c := (← whnf type).getAppFn.constName? | return false
  isChoice c

/-- The proof of one of the conditions that aren't about C. If the claim doesn't have it yet, everything starts again with it. -/
def setting (c : Name) : ReadM Expr := do
  if let some (_, h) := (← read).trust?.bind (·.that.find? (·.1 == c)) then return h
  nowTrusts.modify fun cs => if cs.contains c then cs else cs.push c
  throw (.internal needsTrust)

/-- The proof that a `USize` has 64 bits. -/
def wide64 : ReadM Expr := setting sizeOfUSize

/-- One step on a `USize`, as the same step on a `UInt64`: the proof that both have the same bits. Most steps give the same for 32 bits and for 64, and then that's all. The others need to know which one it is. -/
def usizeStep? (v : Expr) : ReadM (Option Expr) := do
  let both (rule : Name) (a b : Expr) : ReadM (Option Expr) := return some (mkApp2 (mkConst rule) a b)
  let wide (rule : Name) (args : Array Expr) : ReadM (Option Expr) := return some (mkAppN (mkConst rule) (#[← wide64] ++ args))
  -- Once the claim has the condition anyway, there's no need to look for a way without it.
  let has := (← read).trust?.any (·.that.any (·.1 == sizeOfUSize))
  let try? (p : MetaM Expr) : ReadM (Option Expr) := do if has then return none else prove? (← p) (quick := true)
  let below (n : Expr) : ReadM (Option Expr) := try? (mkAppM ``LT.lt #[n, mkNatLit (2 ^ 32)])
  let nat (x : Expr) := mkApp (mkConst ``USize.toNat) x
  let ofType : Bool := match v.getAppFnArgs with | (``HAdd.hAdd, a) | (``HSub.hSub, a) | (``HMul.hMul, a) | (``HDiv.hDiv, a) | (``HMod.hMod, a) | (``HAnd.hAnd, a) | (``HOr.hOr, a) | (``HXor.hXor, a) | (``HShiftLeft.hShiftLeft, a)
    | (``HShiftRight.hShiftRight, a) | (``Neg.neg, a) | (``Complement.complement, a) => a[0]?.any (·.isConstOf ``USize) | _ => true
  unless ofType do return none
  match v.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) | (``USize.land, #[a, b]) => both ``Along.usize_and a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) | (``USize.lor, #[a, b]) => both ``Along.usize_or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) | (``USize.xor, #[a, b]) => both ``Along.usize_xor a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``USize.div, #[a, b]) => both ``Along.usize_div a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``USize.mod, #[a, b]) => both ``Along.usize_mod a b
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``USize.add, #[a, b]) => wide ``Along.usize_add #[a, b]
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``USize.mul, #[a, b]) => wide ``Along.usize_mul #[a, b]
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``USize.sub, #[a, b]) =>
    if let some h ← try? (mkAppM ``LE.le #[nat b, nat a]) then return some (mkApp3 (mkConst ``Along.usize_sub_small) a b h)
    wide ``Along.usize_sub #[a, b]
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) | (``USize.shiftLeft, #[a, b]) => wide ``Along.usize_shl #[a, b]
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) | (``USize.shiftRight, #[a, b]) =>
    if let some (n, is) ← alongLiteral? b then if n < 32 then
      return some (mkApp3 (mkConst ``Along.usize_shr_small) a b (mkApp4 (mkConst ``Along.usize_near) b (mkRawNatLit n) is (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit n, mkRawNatLit 32]))))
    wide ``Along.usize_shr #[a, b]
  | (``Neg.neg, #[_, _, a]) | (``USize.neg, #[a]) => wide ``Along.usize_neg #[a]
  | (``Complement.complement, #[_, _, a]) | (``USize.complement, #[a]) => wide ``Along.usize_not #[a]
  | (``USize.ofNat, #[n]) | (``Nat.toUSize, #[n]) =>
    if let some h ← below n then return some (mkApp2 (mkConst ``Along.usize_ofNat_small) n h)
    wide ``Along.usize_ofNat #[n]
  | (``USize.ofNatLT, #[n, h]) => both ``Along.usize_ofNatLT n h
  | (``UInt64.toUSize, #[x]) =>
    if let some h ← below (mkApp (mkConst ``UInt64.toNat) x) then return some (mkApp2 (mkConst ``Along.usize_of64_small) x h)
    wide ``Along.usize_of64 #[x]
  | (``UInt32.toUSize, #[x]) => return some (mkApp (mkConst ``Along.usize_of32) x)
  | (``UInt16.toUSize, #[x]) => return some (mkApp (mkConst ``Along.usize_of16) x)
  | (``UInt8.toUSize, #[x]) => return some (mkApp (mkConst ``Along.usize_of8) x)
  | _ => return none

/-- `x`, for `x.1.2`. -/
def fieldOfWhat : Expr → Expr
  | .proj _ _ e => fieldOfWhat e
  | e => e

mutual

/-- The machine's number for a value that's only a choice between names, with the proof. -/
partial def choiceNumber (v : Expr) : ReadM (Num × Expr) := do
  let n := ofNat64 (← mkAppM ``Choice.which #[v])
  if let some found ← find? n (sameWord · n) then return found
  if let (``Choice.named, #[_, _, b, _, is]) := v.getAppFnArgs then
    let (a, h) ← nat (mkApp (mkConst ``UInt8.toNat) b)
    return (a, ← glue ``which_named #[toExpr a, v.getArg! 0, v.getArg! 1, b, v.getArg! 3, is, h])
  if let some i ← literal? n.appArg! then return ← small v i
  oops v onlyKnow

/-- The bits of a `USize` or a `Float`. -/
partial def along (v : Expr) : ReadM (Num × Expr) := do
  let v ← whnfCore (← instantiateMVars v).consumeMData
  let u ← plainOf v
  if let some k ← gotIt? v then return ← gotWord k (toBits64 u)
  if let some found ← find? (toBits64 u) (sameWord · (toBits64 u)) then return found
  if let (``Along.named, #[α, inst, b, _, is]) := v.getAppFnArgs then
    let (a, h) ← u64 b
    return (a, ← glue ``along_is #[toExpr a, α, inst, v, b, mkAppN (mkConst ``Along.plain_named) #[α, inst, b, v.getArg! 3, is], h])
  if let some (n, is) ← alongLiteral? v then
    let (a, h) ← small v n
    return (a, ← glue ``along_lit #[toExpr a, u.getArg! 0, u.getArg! 1, v, mkRawNatLit n, is, h])
  -- One with a decimal point that only takes a look at the bits of another one. If those could be a pattern that isn't a number, then what comes out is the one that Lean has for that.
  let ofBits (usual : Bool) (rule : Expr → Expr) (x bits : Expr) : ReadM (Num × Expr) := do
    let (a, h) ← u64 bits
    return (if usual then usualNum a else a, ← glue (if usual then ``along_usual else ``along_is) #[toExpr a, u.getArg! 0, u.getArg! 1, v, bits, rule x, h])
  match v.getAppFnArgs with
  | (``Neg.neg, #[.const ``Float _, _, x]) | (``Float.neg, #[x]) => return ← ofBits true (mkApp (mkConst ``Point.neg_bits)) x (← mkAppM ``HXor.hXor #[← plainOf x, toExpr (0x8000000000000000 : UInt64)])
  | (``Float.abs, #[x]) => return ← ofBits false (mkApp (mkConst ``Point.abs_bits)) x (← mkAppM ``HAnd.hAnd #[← plainOf x, toExpr (0x7fffffffffffffff : UInt64)])
  | (``Point.made, #[bits, h]) => return ← ofBits false (fun _ => mkApp2 (mkConst ``Point.made_bits) bits h) bits bits
  | (``Float.ofBits, #[bits]) => return ← ofBits true (mkApp (mkConst ``Point.ofBits_bits)) bits bits
  | (``Float.ofModel, #[m]) => if let some bits ← projectCore? (← whnfCore m) 0 then return ← ofBits false (fun b => mkApp2 (mkConst ``rfl [1]) (mkConst ``UInt64) b) bits bits
  | _ => pure ()
  if let some is ← usizeStep? v then
    let some (_, _, same) := (← instantiateMVars (← inferType is)).eq? | throwError "no equation"
    let (a, h) ← u64 same
    return (a, ← glue ``along_is #[toExpr a, u.getArg! 0, u.getArg! 1, v, same, is, h])
  if let some v ← open? v then return ← along v
  oops v onlyKnow

partial def word (e : Expr) : ReadM (Num × Expr) := do
  -- A `Bool` as a number.
  if let (``ite, #[_, p, _, _, _]) := (← instantiateMVars e).consumeMData.getAppFnArgs then
    if let some (_, b, t) := p.eq? then if t.isConstOf ``true then return ← bool b
  let e ← whnfCore (← instantiateMVars e).consumeMData
  if let some k ← gotIt? e then return ← gotWord k e
  if let some n ← find? e (sameWord · e) then return n
  let e' ← sameWidth e
  if e' != e then
    let (n, h) ← word e'
    return (n, ← glue ``same_width #[toExpr n, e', h])
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``BitVec.add, #[_, a, b]) => return ← two ``add_is .add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``BitVec.sub, #[_, a, b]) => return ← two ``sub_is .sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``BitVec.mul, #[_, a, b]) => return ← two ``mul_is .mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``BitVec.udiv, #[_, a, b]) => return ← two ``div_is .div a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``BitVec.umod, #[_, a, b]) => return ← two ``mod_is .mod a b
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) | (``BitVec.and, #[_, a, b]) => return ← two ``and_is .and a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) | (``BitVec.or, #[_, a, b]) => return ← two ``or_is .or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) | (``BitVec.xor, #[_, a, b]) => return ← two ``xor_is .xor a b
  | (``Complement.complement, #[_, _, a]) | (``BitVec.not, #[_, a]) => return ← turned ``not_is (← word a) a
  | (``Neg.neg, #[_, _, a]) | (``BitVec.neg, #[_, a]) => return ← taken ``neg_is (← word a) a
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, n]) | (``BitVec.shiftLeft, #[_, a, n]) => return ← moved ``shl_is .shl a n
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, n]) | (``BitVec.ushiftRight, #[_, a, n]) => return ← moved ``shr_is .shr a n
  | (``BitVec.ofNat, #[_, n]) => return ← nat n
  | (``OfNat.ofNat, #[_, n, _]) => if let some n ← literal? n then return ← small e n
  | (``BitVec.setWidth, #[m, _, b]) =>
    if (← literal? m) == some 8 then
      let b ← whnfCore b.consumeMData
      return ← u8 (match b.getAppFnArgs with | (``UInt8.toBitVec, #[u]) => u | _ => mkApp (mkConst ``UInt8.ofBitVec) b)
  | (``UInt64.toBitVec, #[u]) => return ← u64 u
  -- The bare way to write a number, which Lean's own code has here and there.
  | (``BitVec.ofFin, #[w, v]) => if (← literal? w) == some 64 then if let (``Fin.mk, #[_, n, h]) := (← whnfCore v).getAppFnArgs then
    let (a, h') ← nat n
    return (a, ← glue ``bare_word #[toExpr a, n, h, h'])
  | (``BitVec.ofNatLT, #[w, n, h]) => if (← literal? w) == some 64 then
    let (a, h') ← nat n
    return (a, ← glue ``bare_word #[toExpr a, n, h, h'])
  | _ => pure ()
  if let some e ← inside? e then return ← word e
  -- There's nothing to see, so it's a field of the argument itself, like `b.ptr.addr`. That could be one of its numbers, like `b.address`.
  let e' ← whnf e
  -- A number that somebody worked out isn't a field. And the answers of two calls are only the same if the calls are, and that's easy to see. To compare those in depth could take forever, like with two states of a whole pool.
  let env ← getEnv
  let called (e : Expr) := (fieldOfWhat e).getAppFn.isConst
  if let some n ← find? e fun x => do
      if x.isAppOf ``BitVec.ofNat || x.isAppOf ``BitVec.setWidth || x.isAppOf ``ite then return false
      let x' ← whnf x
      if (x'.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _) then return false
      if called x' && called e' then withReducibleAndInstances (isDefEq x' e') else isDefEq x' e'
    then return n
  if let some e ← open? e then return ← word e
  oops e onlyKnow
where
  two (rule : Name) (op : Op) (a b : Expr) : ReadM (Num × Expr) := do both rule op (← word a) (← word b) #[a, b]
  moved (rule : Name) (op : Op) (a n : Expr) : ReadM (Num × Expr) := do
    -- How far can be a `Nat`, or another `BitVec`.
    let n ← match (← whnfR (← inferType n)).app1? ``BitVec with
      | some w => pure (mkApp2 (mkConst ``BitVec.toNat) w n)
      | none => pure n
    both rule op (← word a) (← nat n) #[a, n] #[← near e n]

partial def u64 (u : Expr) : ReadM (Num × Expr) := do
  let u ← whnfCore (← instantiateMVars u).consumeMData
  if let some k ← gotIt? u then return ← gotWord k (toBits64 u)
  if let some n ← find? (toBits64 u) (sameWord · (toBits64 u)) then return n
  match u.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``UInt64.add, #[a, b]) => return ← two ``add_is .add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``UInt64.sub, #[a, b]) => return ← two ``sub_is .sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``UInt64.mul, #[a, b]) => return ← two ``mul_is .mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``UInt64.div, #[a, b]) => return ← two ``div_is .div a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``UInt64.mod, #[a, b]) => return ← two ``mod_is .mod a b
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) | (``UInt64.land, #[a, b]) => return ← two ``and_is .and a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) | (``UInt64.lor, #[a, b]) => return ← two ``or_is .or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) | (``UInt64.xor, #[a, b]) => return ← two ``xor_is .xor a b
  | (``Complement.complement, #[_, _, a]) | (``UInt64.complement, #[a]) => return ← turned ``not_is (← u64 a) (toBits64 a)
  | (``Neg.neg, #[_, _, a]) | (``UInt64.neg, #[a]) => return ← taken ``neg_is (← u64 a) (toBits64 a)
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) | (``UInt64.shiftLeft, #[a, b]) => return ← both ``shl_u64 .shl (← u64 a) (← u64 b) #[a, b]
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) | (``UInt64.shiftRight, #[a, b]) => return ← both ``shr_u64 .shr (← u64 a) (← u64 b) #[a, b]
  | (``OfNat.ofNat, #[_, n, _]) => if let some n ← literal? n then return ← small u n
  | (``UInt64.ofNat, #[n]) | (``Nat.toUInt64, #[n]) => return ← nat n
  | (``UInt64.ofBitVec, #[b]) => return ← word b
  | (``Along.plain, #[_, _, v]) | (``USize.toUInt64, #[v]) | (``Float.toBits, #[v]) => return ← along v
  | (``UInt8.toUInt64, #[b]) => return ← u8 b
  | (``UInt32.toUInt64, #[b]) =>
    let (a, h) ← nat (mkApp (mkConst ``UInt32.toNat) b)
    return (a, ← glue ``u64_of_u32 #[toExpr a, b, h])
  | (``UInt16.toUInt64, #[b]) =>
    let (a, h) ← nat (mkApp (mkConst ``UInt16.toNat) b)
    return (a, ← glue ``u64_of_u16 #[toExpr a, b, h])
  | (``Bool.toUInt64, #[b]) =>
    let (a, h) ← bool b
    return (a, ← glue ``bool_u64 #[toExpr a, b, h])
  | _ => pure ()
  -- The bits of a number with a decimal point, the way Lean's own model says it.
  if let (``Float.Model.toBits, #[m]) := u.getAppFnArgs then if let some x := (match m with | .proj ``Float 0 x => some x | _ => m.app1? ``Float.toModel) then return ← along x
  if let some u ← open? u then return ← u64 u
  oops u onlyKnow
where two (rule : Name) (op : Op) (a b : Expr) : ReadM (Num × Expr) := do both rule op (← u64 a) (← u64 b) #[toBits64 a, toBits64 b]

partial def nat (n : Expr) : ReadM (Num × Expr) := do
  let n ← whnfCore (← instantiateMVars n).consumeMData
  if let some n ← also? (ofNat64 n) then return n
  if let some n' ← literal? n then return ← small n n'
  if let some k ← gotIt? n then return ← gotWord k (ofNat64 n)
  match n.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
    -- `n - 1 + 1` comes up a lot, because that's what `n + 1` in a pattern means.
    if let (``HSub.hSub, #[_, _, _, _, m, b']) := a.getAppFnArgs then
      if (← literal? b).isSome && (← literal? b) == (← literal? b') then if let some h ← prove? (← mkAppM ``LE.le #[b, m]) then
        let (x, h') ← nat m
        return (x, ← glue ``nat_back #[toExpr x, m, b, h, h'])
    return ← two ``add_nat .add a b
  | (``Nat.succ, #[a]) => return ← both ``add_nat .add (← nat a) (← small n 1) #[a, mkNatLit 1]
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Nat.sub, #[a, b]) =>
    let some h ← prove? (← mkAppM ``LE.le #[b, a]) | oops n "I can't see that this doesn't go below 0."
    return ← two ``sub_nat .sub a b #[h]
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => return ← two ``mul_nat .mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``Nat.div, #[a, b]) => return ← two ``div_nat .div a b #[← fits a, ← fits b]
  | (``HMod.hMod, #[_, _, _, _, a, b]) | (``Nat.mod, #[a, b]) => return ← two ``mod_nat .mod a b #[← fits a, ← fits b]
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) | (``Nat.land, #[a, b]) => return ← two ``and_nat .and a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) | (``Nat.lor, #[a, b]) => return ← two ``or_nat .or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) | (``Nat.xor, #[a, b]) => return ← two ``xor_nat .xor a b
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) | (``Nat.shiftLeft, #[a, b]) => return ← two ``shl_nat .shl a b #[← near n b]
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) | (``Nat.shiftRight, #[a, b]) => return ← two ``shr_nat .shr a b #[← near n b, ← fits a]
  | (.str c "ctorIdx", _) => if ← isChoice c then
    addFact (hinted (← mkAppM ``LT.lt #[n, mkNatLit 256]) (← mkAppM ``Choice.small #[n.appArg!]))
    return ← choiceNumber n.appArg!
  | (``Choice.which, #[_, _, v]) =>
    addFact (← mkAppM ``Choice.small #[v])
    return ← choiceNumber v
  | (``Bool.toNat, #[b]) =>
    addFact (mkApp (mkConst ``Bool.toNat_lt) b)
    let (a, h) ← bool b
    return (a, ← glue ``bool_nat #[toExpr a, b, h])
  | (``UInt64.toNat, #[u]) =>
    addFact (mkApp (mkConst ``UInt64.toNat_lt) u)
    let (a, h) ← u64 u
    return (a, ← glue ``nat_of_word #[toExpr a, toBits64 u, h])
  | (``USize.toNat, #[u]) =>
    addFact (mkApp (mkConst ``Along.usize_lt) u)
    let m := mkApp (mkConst ``UInt64.toNat) (← plainOf u)
    let (a, h) ← nat m
    return (a, ← glue ``nat_as #[toExpr a, n, m, mkApp (mkConst ``Along.usize_nat) u, h])
  | (``UInt8.toNat, #[u]) =>
    addFact (mkApp (mkConst ``UInt8.toNat_lt) u)
    let (a, h) ← u8 u
    return (a, ← glue ``nat_of_byte #[toExpr a, u, h])
  | (``UInt32.toNat, #[u]) =>
    addFact (mkApp (mkConst ``UInt32.toNat_lt) u)
    return ← short ``UInt32 u
  | (``UInt16.toNat, #[u]) =>
    addFact (mkApp (mkConst ``UInt16.toNat_lt) u)
    return ← short ``UInt16 u
  | (``Char.toNat, #[c]) =>
    addFact (mkApp (mkConst ``char_small) c)
    return ← short ``Char c
  | (``BitVec.toNat, #[w, b]) =>
    if let (``BitVec.ofNatLT, #[_, m, _]) := (← whnfCore b).getAppFnArgs then return ← nat m
    if (← literal? w) == some 64 then
      addFact (mkApp2 (mkConst ``BitVec.isLt) w b)
      let (a, h) ← word b
      return (a, ← glue ``nat_of_word #[toExpr a, b, h])
  | (``UInt64.size, _) => oops n "A register can't hold this number."
  | _ => pure ()
  if let some n ← inside? n then return ← nat n
  if let some n ← find? (ofNat64 n) (sameWord · (ofNat64 n)) then return n
  if let some n ← open? n then return ← nat n
  oops n onlyKnow
where two (rule : Name) (op : Op) (a b : Expr) (more : Array Expr := #[]) : ReadM (Num × Expr) := do both rule op (← nat a) (← nat b) #[a, b] more

/-- A number of two or four bytes or a letter, as a plain number. `c` is its type, and Lean's own library says what each step on it means for plain numbers. -/
partial def short (c : Name) (u : Expr) : ReadM (Num × Expr) := do
  let u ← whnfCore (← instantiateMVars u).consumeMData
  let n := mkApp (mkConst (c ++ `toNat)) u
  if let some k ← gotIt? u then return ← gotWord k (ofNat64 n)
  if let some found ← find? (ofNat64 n) (sameWord · (ofNat64 n)) then return found
  let as (m : Expr) (is : Expr) : ReadM (Num × Expr) := do
    let (a, h) ← nat m
    return (a, ← glue ``nat_as #[toExpr a, n, m, mkApp2 (mkConst ``id [0]) (← mkEq n m) is, h])
  if c == ``Char then
    if let some n' ← literal? n then return ← small n n'
    let v ← whnfCore (.proj ``Char 0 u)
    if v.isProj then if let some u ← open? u then return ← short c u else oops u onlyKnow
    let m := mkApp (mkConst ``UInt32.toNat) v
    return ← as m (← mkEqRefl m)
  let rule (s : String) : Name := .str c s
  let wide := c == ``UInt32
  let bits := if wide then 32 else 16
  let size := mkNatLit (2 ^ bits)
  -- `is : n = m`
  -- The number of a letter is the letter's own.
  let letter? := match u with
    | .proj ``Char 0 x => some x
    | _ => u.app1? ``Char.val
  if let some x := letter? then if let some v := (← whnfCore x).app2? ``Char.mk then return ← short c v.1
  if let some x := letter? then return ← as (mkApp (mkConst ``Char.toNat) x) (← mkEqRefl n)
  let via (is : Expr) : ReadM (Num × Expr) := do
    let some (_, _, m) := (← instantiateMVars (← inferType is)).eq? | throwError "no equation"
    as m is
  -- What's on top of `a` goes away, and `h` proves that the rest is `n`. `is` says that this is the number in question.
  let cut (a : Num) (thm : Name) (args : Array Expr) (is : Expr) : ReadM (Num × Expr) := do
    let up := 64 - bits
    let done := Num.two .shr (.two .shl a (.lit up)) (.lit up)
    let some (_, _, m) := (← instantiateMVars (← inferType is)).eq? | throwError "no equation"
    let h ← glue thm args
    return (done, ← glue ``nat_as #[toExpr done, n, m, mkApp2 (mkConst ``id [0]) (← mkEq n m) is, h])
  let sizeIs := mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) size
  let shortUp := mkNatLit (64 - bits)
  let upSmall ← mkDecideProof (← mkAppM ``LT.lt #[shortUp, mkNatLit 64])
  -- `is : n = m % 2 ^ 32`
  let rest (is : Expr) : ReadM (Num × Expr) := do
    let some (_, _, r) := (← instantiateMVars (← inferType is)).eq? | throwError "no equation"
    let #[_, _, _, _, m, _] := r.getAppArgs | throwError "nothing is cut off here"
    let (a, h) ← nat m
    cut a ``short_cut #[toExpr a, m, shortUp, size, h, sizeIs, upSmall] is
  let plain (x : Expr) := mkApp (mkConst (rule "toNat")) x
  let small' (x : Expr) := mkApp (mkConst (rule "toNat_lt")) x
  let less (a : Num) (x h y is : Expr) : ReadM (Num × Expr) := do
    let (b, h') ← nat (plain y)
    cut (.two .sub a b) ``short_less #[toExpr a, toExpr b, x, plain y, shortUp, size, h, h', sizeIs, upSmall, mkApp3 (mkConst ``Nat.le_of_lt) (plain y) size (small' y)] is
  let step (s : String) (args : Array Expr) : ReadM (Option (Num × Expr)) := do
    let thm (s : String) := mkAppN (mkConst (rule s!"toNat_{s}")) args
    match s, args with
    | "div", #[_, _] | "mod", #[_, _] | "xor", #[_, _] | "shiftRight", #[_, _] => return some (← via (thm s))
    | "land", #[_, _] => return some (← via (thm "and"))
    | "lor", #[_, _] => return some (← via (thm "or"))
    | "add", #[_, _] | "mul", #[_, _] | "shiftLeft", #[_, _] => return some (← rest (thm s))
    | "sub", #[x, y] =>
      let (a, h) ← nat (plain x)
      return some (← less a (plain x) h y (thm s))
    | "neg", #[y] => return some (← less (.lit 0) (mkNatLit 0) (← glue ``lit_is #[mkNatLit 0]) y (thm s))
    | "complement", #[x] =>
      let (a, h) ← nat (plain x)
      return some (← cut (.not a) ``short_not #[toExpr a, plain x, shortUp, size, h, sizeIs, upSmall, small' x] (thm "not"))
    | "ofNat", #[m] => return some (← rest (← mkAppOptM (rule "toNat_ofNat'") #[some m]))
    | "ofNatLT", #[m, _] => return some (← as m (← mkEqRefl m))
    | "ofBitVec", #[b] => let m := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit (if wide then 32 else 16)) b; return some (← as m (← mkEqRefl m))
    | _, _ => return none
  let steps : List (Name × String) := [(``HAdd.hAdd, "add"), (``HSub.hSub, "sub"), (``HMul.hMul, "mul"), (``HDiv.hDiv, "div"), (``HMod.hMod, "mod"), (``HAnd.hAnd, "land"), (``HOr.hOr, "lor"), (``HXor.hXor, "xor"),
    (``HShiftLeft.hShiftLeft, "shiftLeft"), (``HShiftRight.hShiftRight, "shiftRight")]
  let (f, args) := u.getAppFnArgs
  -- What goes in is small, and that's needed to see that nothing gets too big or goes below 0.
  for x in args do if ← pure !x.hasLooseBVars <&&> isDefEq (← inferType x) (mkConst c) then addFact (mkApp (mkConst (rule "toNat_lt")) x)
  let found ← do
    if let some (_, s) := steps.find? (·.1 == f) then step s args[4:]
    else if f == ``Neg.neg then step "neg" args[2:] else if f == ``Complement.complement then step "complement" args[2:]
    else if f == (if wide then ``Nat.toUInt32 else ``Nat.toUInt16) then step "ofNat" args
    else if let .str t s := f then
      if t == c then step s args
      else if [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains t && s == (if wide then "toUInt32" else "toUInt16") then
        let is := mkAppN (mkConst (.str t s!"toNat_{s}")) args
        some <$> if t == ``UInt64 || t == ``UInt32 || t == ``USize then rest is else via is
      else pure none
    else pure none
  if let some r := found then return r
  if let some n' ← literal? n then return ← small n n'
  if let some u ← open? u then return ← short c u
  oops u onlyKnow

partial def bool (b : Expr) : ReadM (Num × Expr) := do
  let b ← whnfCore (← instantiateMVars b).consumeMData
  if b.isConstOf ``true then return (.lit 1, ← glue ``yes_is #[])
  if b.isConstOf ``false then return (.lit 0, ← glue ``no_is #[])
  if let some k ← gotIt? b then return ← gotWord k (ofBool b)
  if let some n ← find? (ofBool b) (fun x => return x == ofBool b || (← isBoolWord x b)) then return n
  if let (``boolBy, #[n, x, is]) := b.getAppFnArgs then
    let (a, h) ← u64 n
    return (a, ← glue ``bool_by #[toExpr a, n, x, is, h])
  if let some b ← open? b then return ← bool b
  oops b onlyKnow
where isBoolWord (x b : Expr) : MetaM Bool := do
  let (``ite, #[_, p, _, _, _]) := x.getAppFnArgs | return false
  let some (_, b', _) := p.eq? | return false
  return (← whnf b') == (← whnf b)

partial def u8 (b : Expr) : ReadM (Num × Expr) := do
  let b ← whnfCore (← instantiateMVars b).consumeMData
  if let some k ← gotIt? b then return (.got k, ← glue ``byte_is #[mkNatLit k, b, rflOf (mkConst ``Value) (mkApp (mkConst ``Value.byte) (toBits8 b))])
  if let some n ← find? (wide (toBits8 b)) (sameWord · (wide (toBits8 b))) then return n
  if let some n ← literal? (mkApp (mkConst ``UInt8.toNat) b) then return ← small b n
  let two (rule : Name) (op : Op) (x y : Expr) : ReadM (Num × Expr) := do both rule op (← u8 x) (← u8 y) #[x, y]
  match b.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) | (``UInt8.div, #[x, y]) => return ← two ``div_u8 .div x y
  | (``HMod.hMod, #[_, _, _, _, x, y]) | (``UInt8.mod, #[x, y]) => return ← two ``mod_u8 .mod x y
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) | (``UInt8.land, #[x, y]) => return ← two ``and_u8 .and x y
  | (``HOr.hOr, #[_, _, _, _, x, y]) | (``UInt8.lor, #[x, y]) => return ← two ``or_u8 .or x y
  | (``HXor.hXor, #[_, _, _, _, x, y]) | (``UInt8.xor, #[x, y]) => return ← two ``xor_u8 .xor x y
  | (``HShiftRight.hShiftRight, #[_, _, _, _, x, y]) | (``UInt8.shiftRight, #[x, y]) => return ← both ``shr_u8 .shr (← u8 x) (← three y) #[x, y]
  | _ => pure ()
  let (a, h) ← low b
  return (.byte a, ← glue ``cut_is #[toExpr a, b, h])

/-- `y.toNat % 8`, which is how far a `UInt8`'s bits move. -/
partial def three (y : Expr) : ReadM (Num × Expr) := do
  if let some n ← literal? (mkApp (mkConst ``UInt8.toNat) y) then
    return (.lit (n % 8), ← glue ``three_lit #[mkNatLit (n % 8), y, rflOf (mkConst ``Nat) (mkNatLit (n % 8))])
  let (a, h) ← low y
  return (.two .and a (.lit 7), ← glue ``three #[toExpr a, y, h])

partial def low (b : Expr) : ReadM (Num × Expr) := do
  let b ← whnfCore (← instantiateMVars b).consumeMData
  let clean : ReadM (Num × Expr) := do
    let (a, h) ← u8 b
    return (a, ← glue ``low_clean #[toExpr a, b, h])
  if (← gotIt? b).isSome then return ← clean
  if (← find? (wide (toBits8 b)) (sameWord · (wide (toBits8 b)))).isSome then return ← clean
  if let some n ← literal? (mkApp (mkConst ``UInt8.toNat) b) then
    return (.lit n, ← glue ``low_lit #[mkNatLit n, b, rflOf (mkConst ``Byte) (toBits8 b)])
  match b.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) | (``UInt8.add, #[x, y]) => return ← two ``low_add .add x y
  | (``HSub.hSub, #[_, _, _, _, x, y]) | (``UInt8.sub, #[x, y]) => return ← two ``low_sub .sub x y
  | (``HMul.hMul, #[_, _, _, _, x, y]) | (``UInt8.mul, #[x, y]) => return ← two ``low_mul .mul x y
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) | (``UInt8.land, #[x, y]) => return ← two ``low_and .and x y
  | (``HOr.hOr, #[_, _, _, _, x, y]) | (``UInt8.lor, #[x, y]) => return ← two ``low_or .or x y
  | (``HXor.hXor, #[_, _, _, _, x, y]) | (``UInt8.xor, #[x, y]) => return ← two ``low_xor .xor x y
  | (``Complement.complement, #[_, _, x]) | (``UInt8.complement, #[x]) => return ← turned ``low_not (← low x) x
  | (``Neg.neg, #[_, _, x]) | (``UInt8.neg, #[x]) => return ← taken ``low_neg (← low x) x
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, x, y]) | (``UInt8.shiftLeft, #[x, y]) => return ← both ``low_shl .shl (← low x) (← three y) #[x, y]
  -- For these, it takes the whole byte with zeros in front.
  | (``HDiv.hDiv, _) | (``UInt8.div, _) | (``HMod.hMod, _) | (``UInt8.mod, _) | (``HShiftRight.hShiftRight, _) | (``UInt8.shiftRight, _) => return ← clean
  | (``UInt64.toUInt8, #[u]) =>
    let (a, h) ← u64 u
    return (a, ← glue ``low_word #[toExpr a, u, h])
  | (``USize.toUInt8, #[u]) =>
    let (a, h) ← along u
    return (a, ← glue ``low_of_usize #[toExpr a, u, h])
  | (``UInt32.toUInt8, #[u]) =>
    let (a, h) ← nat (mkApp (mkConst ``UInt32.toNat) u)
    return (a, ← glue ``low_of_u32 #[toExpr a, u, h])
  | (``UInt16.toUInt8, #[u]) =>
    let (a, h) ← nat (mkApp (mkConst ``UInt16.toNat) u)
    return (a, ← glue ``low_of_u16 #[toExpr a, u, h])
  | (``UInt8.ofNat, #[n]) | (``Nat.toUInt8, #[n]) =>
    let (a, h) ← nat n
    return (a, ← glue ``low_nat #[toExpr a, n, h])
  | _ => pure ()
  if let some b ← open? b then return ← low b
  oops b onlyKnow
where two (rule : Name) (op : Op) (x y : Expr) : ReadM (Num × Expr) := do both rule op (← low x) (← low y) #[x, y]

end

/-- Read a place in memory, for a byte or for eight. `base + number` fits in one instruction, if the number is one that the chip knows there. The proof says `p.eval xs gs = e`. -/
def place (eight : Bool) (e : Expr) : ReadM (Place × Expr) := do
  -- An address has to be as wide as a register so far. Otherwise a sum of two addresses isn't the sum of the two numbers in the registers.
  unless Size.bits == 64 do oops e "So far I can only work out an address if it's as wide as a register."
  let (n, h) ← word e
  let of (p : Place) : ReadM (Place × Expr) := return (p, ← glue ``place_is #[toExpr p, e, e, h, rflOf addressType e])
  if let .two .add base (.lit i) := n then
    let limits := (← read).backend.limits
    if if eight then limits.wide i else i < limits.offset then return ← of { base, offset := some i }
  of { base := n, offset := none }

/-- Several numbers, and the proof that `ns.map (·.eval xs gs)` is the list of them. -/
def several (es : List Expr) : ReadM (List Num × Expr) := do
  match es with
  | [] => return ([], ← glue ``none_are #[])
  | e :: es =>
    let (a, h) ← word e
    let (as, hs) ← several es
    return (a :: as, ← glue ``more_are #[toExpr a, toExpr as, e, listOf (mkConst ``Word) es, h, hs])

/-! ## Questions -/

/-- This gets thrown at a question that nobody has answered yet. -/
initialize askFirst : InternalExceptionId ← registerInternalExceptionId `LeanLean.askFirst

/-- The answer to a question, and the proof: of `prop`, or of `¬ prop`. `is` says what the machine finds out: `cond.holds xs gs ↔ prop`, or `↔ ¬ prop` if
`flip` is on. -/
def ask (q : Question) (is : Expr) : ReadM (Bool × Expr) := do
  if let some (_, a) := (← get).asked.find? (·.1 == q.prop) then return a
  let n := (← get).asked.size
  let some (yes, h) := (← read).trail[n]? |
    modify ({ · with question? := some q })
    throw <| .internal askFirst
  let rule := match q.flip, yes with
    | false, true => ``goes_yes | false, false => ``goes_no | true, true => ``flip_yes | true, false => ``flip_no
  let right ← glue rule #[toExpr q.cond, q.prop, is, h]
  modify fun s => { s with asked := s.asked.push (q.prop, yes, h), events := s.events.push (.chose q.cond (yes != q.flip) right) }
  return (yes, h)

def not (p : Expr) : Expr := mkApp (mkConst ``Not) p

/-- `p ↔ q` one way or the other. The proof of `p` or `q` may say it without the reader's placeholders. -/
def across (rule : Name) (is h : Expr) : MetaM Expr := do
  let some (p, q) := (← inferType is).iff? | throwError "not an iff"
  return mkApp4 (mkConst rule) p q is h

/-- Lean's own ways to ask for a letter of a string, by going through all of them. Here's the one that only looks at a few bytes, with the proof that it's the same. -/
def letterWay? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let by_ (thm : Name) (args : Array Expr) : MetaM (Option (Expr × Expr)) := do
    let h := mkAppN (mkConst thm) args
    let some (_, _, e') := (← instantiateMVars (← inferType h)).eq? | throwError "no equation"
    return some (e', h)
  match e.getAppFnArgs with
  | (``String.Pos.Raw.get, #[s, p]) => by_ ``letterAt_is #[s, p]
  | (``String.Pos.Raw.get', #[s, p, h]) => by_ ``letterAt_is' #[s, p, h]
  | (``String.Pos.Raw.get!, #[s, p]) => by_ ``letterAt_is! #[s, p]
  | (``String.Pos.Raw.get?, #[s, p]) => by_ ``letterAt_is? #[s, p]
  | (``String.front, #[s]) => by_ ``front_is #[s]
  | (``String.front?, #[s]) => by_ ``front?_is #[s]
  | (``String.decodeChar, #[s, i, h]) => by_ ``letterAt_decodes #[s, i, h]
  | _ => return none

/-- Compare two numbers of the same type. `p` is `a = b` or `a < b`. -/
partial def compare (same : Bool) (p a b : Expr) : ReadM (Bool × Expr) := do
  let prop ← instantiateMVars (← known p)
  unless prop.hasFVar || prop.hasMVar do
    let yes ← mkDecide prop
    let v ← withAtLeastTransparency .default <| whnf yes
    if v.isConstOf ``true then return (true, ← mkDecideProof prop)
    if v.isConstOf ``false then return (false, ← mkDecideProof (not prop))
  let type ← whnfR (← inferType a)
  -- With `some` around both, it's about what's in there. And `none` is never the same as `some x`.
  if let (true, some α) := (same, type.app1? ``Option) then
    let shown (x : Expr) : ReadM Expr := do if (x.app2? ``Option.some).isSome || (x.app1? ``Option.none).isSome then return x else whnfCore x
    match (← shown a).app2? ``Option.some, (← shown b).app2? ``Option.some with
    | some (_, x), some (_, y) =>
      let (yes, h) ← compare same (← mkEq x y) x y
      -- The proof may say it without the reader's placeholders.
      let is ← instantiateMVars (← inferType h)
      let some (_, x, y) := (if yes then is else is.appArg!).eq? | throwError "no equation"
      return (yes, ← mkExpectedTypeHint (mkApp4 (mkConst (if yes then ``some_same else ``some_other)) α x y h) (if yes then prop else not prop))
    | _, _ => pure ()
  let rule (r s : Name) (x y : Num × Expr) (values : Array Expr) (more : Array Expr := #[]) := both' x y (if same then r else s) values more
  if isShortType type then
    -- They compare the way that their plain numbers do.
    let c := type.constName!
    for x in [a, b] do addFact (if c == ``Char then mkApp (mkConst ``char_small) x else mkApp (mkConst (c ++ `toNat_lt)) x)
    let (a', b') := (mkApp (mkConst (c ++ `toNat)) a, mkApp (mkConst (c ++ `toNat)) b)
    let x ← nat a'
    let y ← nat b'
    let (cond, h) ← rule ``same_nat ``below_nat x y #[a', b'] #[← fits a', ← fits b']
    let to ← if c == ``Char then mkAppOptM (if same then ``char_same else ``char_below) #[some a, some b]
      else if same then mkAppOptM (c ++ `toNat_inj) #[some a, some b] else mkAppM ``Iff.symm #[← mkAppOptM (c ++ `lt_iff_toNat_lt) #[some a, some b]]
    return ← ask { cond, prop, flip := false } (← mkAppM ``Iff.trans #[h, to])
  if type.isConstOf ``USize then
    let (cond, h) ← rule ``same_u64 ``below_u64 (← along a) (← along b) #[← plainOf a, ← plainOf b]
    return ← ask { cond, prop, flip := false } (← mkAppM ``Iff.trans #[h, mkApp2 (mkConst (if same then ``Along.usize_same else ``Along.usize_below)) a b])
  -- This is `=`, and not `==`. So it's about the bits.
  if same && type.isConstOf ``Float then
    let (cond, h) ← rule ``same_u64 ``below_u64 (← along a) (← along b) #[← plainOf a, ← plainOf b]
    return ← ask { cond, prop, flip := false } (← mkAppM ``Iff.trans #[h, mkApp2 (mkConst ``Point.same_bits) a b])
  let (cond, is) ← match type.getAppFn.constName? with
    | some ``UInt64 => rule ``same_u64 ``below_u64 (← u64 a) (← u64 b) #[a, b]
    | some ``UInt8 => rule ``same_u8 ``below_u8 (← u8 a) (← u8 b) #[a, b]
    | some ``Nat =>
      let x ← nat a
      let y ← nat b
      rule ``same_nat ``below_nat x y #[a, b] #[← fits a, ← fits b]
    | _ =>
      if ← pure same <&&> isChoiceType type then
        let (x, h) ← choiceNumber a
        let (y, h') ← choiceNumber b
        let some inst ← synthInstance? (← mkAppM ``Choice #[type]) | oops p onlyKnow
        return ← ask { cond := .same x y, prop, flip := false } (← glue ``same_choice #[toExpr x, toExpr y, type, inst, a, b, h, h'])
      unless same && (← isDefEq type (mkConst ``Word)) do oops p "So far I can only compare numbers."
      rule ``same_word ``same_word (← word a) (← word b) #[a, b]
  ask { cond, prop, flip := false } is
where
  both' (x y : Num × Expr) (rule : Name) (values more : Array Expr) : ReadM (Cond × Expr) := do
    let h ← glue rule (#[toExpr x.1, toExpr y.1] ++ values ++ #[x.2, y.2] ++ more)
    return (if same then .same x.1 y.1 else .below x.1 y.1, h)

/-! ## Going through -/

/-- The numbers and permissions in a value, for the functions below. -/
def isLiteral (b : Expr) : Option Bool := if b.isConstOf ``true then some true else if b.isConstOf ``false then some false else none
def ofYes (b : Bool) : Expr := mkConst (if b then ``true else ``false)

/-- The placeholders for permissions in something that has been worked out. -/
partial def holesIn (e : Expr) : ReadM (Array Expr) := do
  unless ← carries e do return #[]
  if e.isMVar then return #[e]
  let e ← whnfCore e
  unless ← isConstructorApp e do oops e "I can't tell what's in here."
  e.getAppArgs.flatMapM holesIn

/-- Load a byte, or eight of them if `eight` is on. `term` is how Lean says it. -/
def load (own p x piece part term : Expr) (eight : Bool) : ReadM Expr := do
  if let some i := (← get).loans.findIdx? (·.1 == own) then
    let loan := (← get).loans[i]!.2
    let there := rflOf (mkApp (mkConst ``Option [0]) (sized ``Piece)) (mkApp2 (mkConst ``some [0]) (sized ``Piece) loan)
    let there ← if ← alike piece (erased loan) then pure <| mkAppN (sized ``on_loan) #[(← read).lent, mkNatLit i, loan, there]
      else pure <| mkAppN (sized ``on_loan') #[(← read).lent, mkNatLit i, loan, piece, there, rflPiece loan]
    account (if eight then ``Ledger.lookLentWord else ``Ledger.lookLent) #[piece, there, p, x, part]
  else
    let i ← line own
    account (if eight then ``Ledger.lookWord else ``Ledger.look) #[toExpr ((← get).spot i), piece, isThere piece, p, x, part]
  let α := mkConst (if eight then ``UInt64 else ``UInt8)
  let hole ← mkFreshExprSyntheticOpaqueMVar α
  -- What's there can be a part of something long, like the ninth thing in a cell with the eight before it.
  let out ← mkAppM ``Erased.out #[← stepNamed (← known x)]
  let bits := if eight then toBits64 out else toBits8 out
  let at_ := addrOf α p
  let (to, is) ← place eight at_
  let k := (← get).gotten.size
  let value := if eight then wordValue bits else mkApp (mkConst ``Value.byte) bits
  let does ← glue (if eight then ``loadWord_does else ``load_does) #[mkNatLit k, toExpr to, at_, bits, is, rflOf (mkConst ``Value) value]
  let act := mkApp2 (sized (if eight then ``Act.gotWord else ``Act.got)) at_ bits
  addAct act
  modify fun s => { s with
    backs := s.backs.push (some (mkConst ``True.intro))
    events := s.events.push (if eight then .step (.loadWord to) act does (.loadWord bits) else .step (.load to) act does (.load bits))
    gotten := s.gotten.push { hole? := hole, word := bits, got := mkApp5 (sized ``Got.mk) value noPiece (pieces []) noPiece (mkNatLit 0) }
    holes := s.holes.push (hole, term) }
  return hole

/-- Work out `n` now, and keep it in a register: `is` proves that it's `w`, and `w` is about `term`. `looks` and `can` say what the step may look at, and why. This gives the number of the register, and a name for what's in it. -/
def keepNow (n : Num) (term : Expr) (w : Expr → Expr) (is looks can : Expr) : ReadM (Nat × Expr) := do
  let hole ← mkFreshExprSyntheticOpaqueMVar (← inferType term)
  let k := (← get).gotten.size
  account ``Ledger.call #[looks, can]
  let act := mkApp3 (sized ``Act.called) noPiece looks noPiece
  let does ← glue ``note_does #[toExpr n, mkNatLit k]
  addAct act
  let same := w hole == hole
  modify fun s => { s with
    backs := s.backs.push (some (mkApp2 (sized ``gives_empty) looks noPiece))
    events := s.events.push (.step (.note n) act does (.note (w term) is))
    gotten := s.gotten.push { hole? := if same then some hole else none, word := w term, got := mkApp5 (sized ``Got.mk) (wordValue (w term)) noPiece (pieces []) noPiece (mkNatLit 0) }
    holes := s.holes.push (hole, term) }
  return (k, hole)

/-- Work out this number now, and keep it in a register. If it's `there` already, there's nothing to do. -/
def note (w : Expr) (nothing : ReadM (Expr × Expr)) (there : Num → Bool := (· matches .arg _ | .got _)) : ReadM Expr := do
  let (n, is) ← word w
  if there n then return w
  let (looks, can) ← nothing
  return (← keepNow n w id is looks can).2

/-- Does this work with bytes, or with eight bytes at once? -/
def howMany (e α inst : Expr) (what : String) : ReadM Bool := do
  if ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) then return false
  if ← isDefEq α (mkConst ``UInt64) <&&> isDefEq inst (mkConst ``lowestFirst) then return true
  oops e m!"So far I can only {what} a single byte, or eight at once as a UInt64."

/-! ### Values in memory

A list or a type of your own comes in as a word that stands for it. When the function asks which constructor it is, the reader asks the machine, and then it knows a bit more: which other words
stand for the parts. A part gets loaded only if the function looks at it. All that has to do with bytes comes from the layout. -/

def layoutExpr : ReadM Expr := return mkConst (← read).backend.layoutName

/-- Something in `Look.lean` or `Machine/Layout.lean` about a word in a piece: they all start with the size of an address, the layout, the piece and the word. -/
def about (name : Name) (piece word : Expr) (args : Array Expr) : ReadM Expr := return mkAppN (sized name) (#[← layoutExpr, piece, word] ++ args)

def madeOf (type : Expr) : ReadM Expr := do
  let some i ← madeOf? type | oops type "I can't describe yet what a value of this type is made of."
  return i
def madeAs (type inst v : Expr) : Expr := mkApp3 (mkConst ``MadeOf.made (madeLevel type)) type inst v

/-- Is this a type whose values sit in memory, in Lean's own programs? A number isn't, and neither is something with a permission in it. -/
partial def isValueType (type : Expr) : MetaM Bool := do
  let type ← whnf type
  if ← isGoneType type then return false
  if type.isForall then return true
  let some c := type.getAppFn.constName? | return false
  unless (← getEnv).find? c matches some (.inductInfo _) do return false
  if (sizeOfNumber.any (·.1 == c)) || [``Nat, ``BitVec, ``Ptr, ``Erased, ``Lent, ``At, ``Decidable].contains c then return false
  if (alongTypes.any (·.1 == c)) || (← isChoice c) then return false
  unless (← Once.atoms .copy type).isEmpty do return false
  -- A structure with only one thing in it is that thing.
  if let some i ← onlyField? c then return ← withLocalDeclD `x type fun x => do isValueType (← inferType (.proj c i x))
  return true

/-- Argument `i` of a function with this type is lent, and it's a value in memory. -/
def isValueArg (fType x : Expr) (i : Nat) : MetaM Bool := do
  return isMarkedBorrowed (argument fType i) && (← isValueType (← inferType x))

/-- The parts of an `At`: the layout, the type and what's known about it, the value, the size of an address, the piece, the word and the proof. -/
def atParts? (x : Expr) : MetaM (Option (Array Expr)) := do
  if x.isAppOfArity ``At.mk 8 then return some x.getAppArgs
  unless x.isFVar do return none
  let type ← inferType x
  unless type.isAppOfArity ``At 5 do return none
  return some <| type.getAppArgs ++ #[``At.piece, ``At.word, ``At.is].map fun c => mkApp (mkAppN (mkConst c) type.getAppArgs) x

/-- Is this argument only lent, one way or the other? -/
def isLoan (x : Expr) : MetaM Bool := return x.isAppOf ``Lent.mk || (← atParts? x).isSome

/-- The memory that's lent with it. -/
def loanedPiece (x : Expr) : MetaM Expr := do
  if let some a ← atParts? x then return a[5]!
  memoryPiece x.appArg!

/-- The word that stands for a value, as something to hand to another function. -/
def seenAt (x : Expr) : ReadM Expr := do
  let type ← inferType x
  let inst ← madeOf type
  let L ← layoutExpr
  let make (piece word stands : Expr) := mkAppN (mkConst ``At.mk) #[L, type, inst, x, boxBits, piece, word, stands]
  if let some s := (← get).seen.find? (·.val == x) then return make s.piece s.word s.stands
  -- A constructor without parts is always there, and it takes no memory.
  if let some (ctor, _) ← constructorApp'? x then
    if (← rolesInCell ctor.name).all (· == .gone) then
      let some (_, piece) := (← get).loans[0]? | oops x "So far I can only hand this over if the function was lent something."
      let layout := (← read).backend.layout
      let word := ofNat64 (mkNatLit (layout.bare ctor.cidx).toNat)
      return make piece word (← about ``Stands.bare piece word #[mkNatLit ctor.cidx, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit ctor.cidx, mkNatLit 256]), rflOf (mkConst ``Word) word])
  oops x "This makes a new value, and that takes new memory. So far a function that answers with a number can only look at values."

/-- The same as `comesIn`, for an argument of another function. -/
def comesInHere (fType x : Expr) (i : Nat) : ReadM Expr := do
  if ← isValueArg fType x i then seenAt x else comesIn fType x i

/-- All the arguments of a function as its claim has them: after its own ones, it wants to know where each value is. -/
def withPlaces (fType : Expr) (args : Array Expr) : ReadM (Array Expr) := do
  return args ++ (← (← realArgs args).filterMapM fun (x, i) => do if ← isValueArg fType x i then some <$> seenAt x else return none)

/-- The address `offset` boxes after the start of the cell that `word` stands for. -/
def placeIn (word : Expr) (offset : Nat) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) boxBits word, mkApp2 (mkConst ``BitVec.ofNat) boxBits (mkNatLit offset)]

/-- Load one box or eight at this address. `x` is what's there, and `there` proves it. This gives the number that it has in the list of all that the function got. -/
def loadPart (loan : Nat) (piece at_ x there : Expr) (eight : Bool) (hole? : Option Expr := none) : ReadM Nat := do
  let α := mkConst (if eight then ``UInt64 else ``UInt8)
  let p := mkApp3 (mkConst ``Ptr.mk) α boxBits at_
  let isLent := rflOf (mkApp (mkConst ``Option [0]) (sized ``Piece)) (mkApp2 (mkConst ``some [0]) (sized ``Piece) piece)
  account (if eight then ``Ledger.seeWord else ``Ledger.seeByte) #[mkNatLit loan, piece, isLent, p, x, there]
  let bits := if eight then x.appArg! else toBits8 x
  let (to, is) ← place eight at_
  let k := (← get).gotten.size
  let value := if eight then wordValue bits else mkApp (mkConst ``Value.byte) bits
  let does ← glue (if eight then ``loadWord_does else ``load_does) #[mkNatLit k, toExpr to, at_, bits, is, rflOf (mkConst ``Value) value]
  let act := mkApp2 (sized (if eight then ``Act.gotWord else ``Act.got)) at_ bits
  addAct act
  modify fun s => { s with
    backs := s.backs.push (some (mkConst ``True.intro))
    events := s.events.push (if eight then .step (.loadWord to) act does (.loadWord bits) else .step (.load to) act does (.load bits))
    gotten := s.gotten.push { hole?, word := bits, got := mkApp5 (sized ``Got.mk) value noPiece (pieces []) noPiece (mkNatLit 0) } }
  return k

/-- A number that isn't bigger than it says: `n < 256`, for a number that takes one box. -/
def smallNumber (type x : Expr) : ReadM Expr := do
  match (← whnfR type).getAppFn.constName? with
  | some ``UInt8 => return mkApp (mkConst ``UInt8.toNat_lt) x
  | some ``Bool => return mkApp (mkConst ``bool_small) x
  | _ => mkAppM ``Choice.small #[x]

/-- The function has the number `x`: `h` proves that `a` is it, as a plain number. Now say that in the way that fits its type. -/
def haveNumber (type x : Expr) (a : Num) (h : Expr) : ReadM Unit := do
  let say (rule : Name) (key : Expr) : ReadM Unit := do addAlso key a (← glue rule #[toExpr a, x, h])
  match (← whnfR type).getAppFn.constName? with
  | some ``UInt64 => say ``u64_from (toBits64 x)
  | some ``UInt8 => say ``u8_from (wide (toBits8 x))
  | some ``Bool => say ``bool_from (ofBool x)
  | some ``Nat => addAlso (ofNat64 x) a h
  | some ``BitVec => say ``word_from x
  | some ``UInt32 | some ``UInt16 | some ``Char => addAlso (ofNat64 (← numberIn type x)) a h
  | _ => addAlso (ofNat64 (← mkAppM ``Choice.which #[x])) a h

/-- Two bytes or four as one number, the lowest one first. Each one comes with the number that the function has for it, and with the proof. -/
def joinBytes (bytes : Array (Expr × Num × Expr)) : ReadM (Num × Expr × Expr) := do
  let up (a : Num) (i : Nat) : Num := .two .or a (.two .shl bytes[i]!.2.1 (.lit (8 * i)))
  let args := bytes.map (toExpr ·.2.1) ++ bytes.map (·.1) ++ bytes.map (·.2.2)
  let whole := mkAppN (mkConst (if bytes.size == 2 then ``twoBytes else ``fourBytes)) (bytes.map (·.1))
  return ((List.range' 1 (bytes.size - 1)).foldl up bytes[0]!.2.1, ← glue (if bytes.size == 2 then ``two_there else ``four_there) args, whole)

/-- Load a part that the function hasn't looked at so far. -/
def loadWaiting (w : Waiting) : ReadM Unit := do
  modify fun s => { s with waiting := s.waiting.filter (·.hole != w.hole) }
  let layout := (← read).backend.layout
  -- The number `n` is right there, in one box or in eight.
  let number (at_ : Expr) (size : Nat) (n : Expr) (there : Expr) : ReadM Unit := do
    match size with
    | 8 =>
      let k ← loadPart w.loan w.piece at_ (mkApp (mkConst ``UInt64.ofBitVec) (ofNat64 n)) there true
      let (a, h) ← gotWord k (ofNat64 n)
      haveNumber w.type w.hole a h
    | 1 =>
      let byte := mkApp (mkConst ``UInt8.ofNat) n
      let k ← loadPart w.loan w.piece at_ byte there false
      let h ← glue ``byte_number #[mkNatLit k, n, ← smallNumber w.type w.hole, rflOf (mkConst ``Value) (mkApp (mkConst ``Value.byte) (toBits8 byte))]
      haveNumber w.type w.hole (.got k) h
    | 2 | 4 =>
      -- One box after the other, the lowest byte first. `there` says it for all of them.
      let some start := at_.appArg!.appArg!.nat? | throwError "I can't tell where this number is:{indentExpr at_}"
      let bytes ← (Array.range size).mapM fun j => do
        let byte := mkApp (mkConst ``UInt8.ofNat) (← mkAppM ``HDiv.hDiv #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit j]]])
        let k ← loadPart w.loan w.piece (← placeIn at_.appFn!.appArg!.appArg! (start + j)) byte (mkApp2 there (mkNatLit j) (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit j, mkNatLit size]))) false
        return (byte, Num.got k, ← glue ``byte_is #[mkNatLit k, byte, rflOf (mkConst ``Value) (mkApp (mkConst ``Value.byte) (toBits8 byte))])
      let (a, h, whole) ← joinBytes bytes
      let (inner, all) := if size == 2 then (``UInt16, ``two_bytes) else (``UInt32, ``four_bytes)
      -- A letter is the number that it has.
      let x := if (← whnfR w.type).isConstOf ``Char then mkApp (mkConst ``Char.val) w.hole else w.hole
      let same ← mkExpectedTypeHint (← mkCongrArg (mkConst (inner ++ `toNat)) (mkAppN (mkConst all) (#[x] ++ bytes.map (·.1) ++ bytes.map (rflOf (mkConst ``UInt8) ·.1)))) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) n (mkApp (mkConst (inner ++ `toNat)) whole))
      let is ← glue ``nat_as #[toExpr a, n, mkApp (mkConst (inner ++ `toNat)) whole, same, h]
      let (k, _) ← keepNow a (ofNat64 n) id is (pieces []) (mkApp2 (sized ``Ledger.Lends.none) (heldList (← get).tokens) (← read).lent)
      let (a, h) ← gotWord k (ofNat64 n)
      haveNumber w.type w.hole a h
    | _ => oops w.hole m!"So far I can't work with something of this type:{indentExpr w.type}"
  -- Eight boxes at `at_` have bits that stand for this `USize` or `Float`.
  let special (kind : Special) (piece at_ there : Expr) : ReadM Unit := do
    let word := mkApp2 (sized ``Piece.number) piece at_
    let k ← loadPart w.loan piece at_ (mkApp (mkConst ``UInt64.ofBitVec) word) (.proj ``And 0 there) true
    let (a, h) ← gotWord k word
    let (a, h) ← match kind with
      | .usize => pure (a, ← glue ``usize_there #[toExpr a, w.hole, word, .proj ``And 1 there, h])
      | .float => pure (usualNum a, ← glue ``float_there #[toExpr a, w.hole, word, .proj ``And 1 there, h])
    addAlso (toBits64 (← plainOf w.hole)) a h
  match w.role with
  | .gone => oops w.hole "This isn't there when the program runs."
  | .inside size => number w.place size (← numberIn w.type w.hole) w.there
  | .special kind => special kind w.piece w.place w.there
  | .linked =>
    let isPlain ← isNumber w.hole
    let choice ← if isPlain then pure false else isChoiceType w.type
    unless isPlain || choice || (← isValueType w.type) do oops w.hole "I don't know yet what something like this looks like in memory."
    if (← whnf (madeAs w.type (← madeOf w.type) w.hole)).isConstOf ``Made.other then
      if let some c := (← whnf w.type).getAppFn.constName? then if let some why ← swapped? c then oops w.hole why
      oops w.hole m!"I don't know yet what something of this type looks like in memory:{indentExpr w.type}"
    let word := mkApp2 (sized ``Piece.number) w.piece w.place
    let k ← loadPart w.loan w.piece w.place (mkApp (mkConst ``UInt64.ofBitVec) word) (.proj ``And 0 w.there) true
    let stands := .proj ``And 1 w.there
    if !(isPlain || choice) then
      modify fun s => { s with seen := s.seen.push { val := w.hole, word, stands, loan := w.loan, piece := w.piece } }
      return
    let (a, h) ← gotWord k word
    let type' ← whnf w.type
    if let some (_, kind) := alongTypes.find? (type'.isConstOf ·.1) then
      -- It has a cell of its own, with only this in it.
      let offset := layout.partAt [.special kind] 0
      let part := specialPart kind (← numberIn type' w.hole)
      let somePart := rflOf (mkApp (mkConst ``Option [0]) (partType madeType)) (mkApp2 (mkConst ``some [0]) (partType madeType) part)
      let there ← about ``Stands.special_word w.piece word #[mkNatLit 0, partOf madeType [part], stands, mkNatLit 0, toExpr kind, part.appArg!, mkNatLit offset, somePart, rflOf (mkConst ``Nat) (mkNatLit offset)]
      return ← special kind w.piece (← placeIn word offset) there
    let downTo (shift : Nat) (n is : Expr) : ReadM Unit := do
      let short ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit shift, mkNatLit 64])
      haveNumber w.type w.hole (down a shift) (mkAppN (sized ``down_is) #[word, (← read).xs, (← read).gs, toExpr a, mkNatLit shift, ofNat64 n, h, short, is])
    let some type := (← whnf w.type).getAppFn.constName? | return
    if type == ``Nat || type == ``BitVec then
      let n := if type == ``Nat then w.hole else mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) w.hole
      addFactOf (← fitsType n) (← about ``Stands.nat_fits w.piece word #[n, stands])
      downTo layout.nat.shift n (← about ``Stands.nat_in w.piece word #[n, stands])
      return
    let n ← numberIn w.type w.hole
    let size := ((sizeOfNumber.find? (·.1 == type)).map (·.2)).getD 1
    match layout.alone size with
    | some i =>
      let is := rflOf (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) (mkApp2 (mkConst ``some [0]) (mkConst ``Nat) (mkNatLit i.shift))
      downTo i.shift n (← about ``Stands.number_in w.piece word #[mkNatLit size, n, stands, mkNatLit i.shift, is])
    | none =>
      unless size == 1 || size == 8 do oops w.hole m!"So far I can't work with something of this type, if it has a cell of its own:{indentExpr w.type}"
      let offset := layout.partAt [.inside size] 0
      let isAlone := rflOf (mkApp (mkConst ``Option [0]) (mkConst ``InWord)) (mkApp (mkConst ``none [0]) (mkConst ``InWord))
      let at_ := rflOf (mkConst ``Nat) (mkNatLit offset)
      number (← placeIn word offset) size n (← about (if size == 8 then ``Stands.box_word else ``Stands.box_byte) w.piece word #[n, mkNatLit offset, stands, isAlone, at_])

/-- Something to write for a field until it's done. `term` is what it is. -/
partial def forField (type term : Expr) (role : Role) (wait : Expr → Expr → ReadM Unit) : ReadM Expr := do
  if role == .gone then return term
  let t ← whnf type
  -- A structure with only one thing in it is that thing.
  if let some c := t.getAppFn.constName? then if c != ``BitVec then if let some i ← onlyField? c then
    let some info := getStructureInfo? (← getEnv) c | oops term "I can't look into this."
    let fields ← (Array.range info.fieldNames.size).mapM fun j => do
      let field := Expr.proj c j term
      if j == i then forField (← inferType field) field role wait else return field
    return mkAppN (mkConst (getStructureCtor (← getEnv) c).name t.getAppFn.constLevels!) (t.getAppArgs ++ fields)
  let hole ← mkFreshExprSyntheticOpaqueMVar type
  modify fun s => { s with holes := s.holes.push (hole, term) }
  wait hole type
  return hole

/-- Which constructor made this value? What comes back is the value with something for each field, and the proof that it's the same. -/
def openSeen (s : Seen) : ReadM (Expr × Expr) := do
  if let some now := s.now? then return now
  let v := s.val
  let type ← whnf (← inferType v)
  let .const c us := type.getAppFn | oops v "I can't look into a value of this type yet."
  let .inductInfo info ← getConstInfo c | oops v "I can't look into a value of this type yet."
  if let some why ← swapped? c then oops v why
  let inst ← madeOf type
  if let some h := inst.getAppFn.constName? then if (← byHand? (mkConst h)).isSome then oops v m!"'{h}' says what this is made of, and somebody wrote that by hand. I can only look into a value if I worked that out myself."
  if let some i ← onlyField? c then
    -- That's the same word, for what's in it.
    let field := Expr.proj c i v
    let hole ← mkFreshExprSyntheticOpaqueMVar (← inferType field)
    let make (x : Expr) (inside : Expr) : MetaM Expr := do
      return mkAppN (mkConst info.ctors.head! us) (type.getAppArgs ++ (← (Array.range (getStructureFields (← getEnv) c).size).mapM fun j => return if j == i then inside else .proj c j x))
    let now ← make v hole
    let same ← withLocalDeclD `t type fun t => do
      let motive ← mkLambdaFVars #[t] (eqAs type t (← make t (.proj c i t)))
      let ctor := mkAppN (mkConst info.ctors.head! us) type.getAppArgs
      let minor ← forallTelescope (← inferType ctor) fun ys _ => do mkLambdaFVars ys (← mkEqRefl (mkAppN ctor ys))
      return mkAppN (mkConst (mkCasesOnName c) (.zero :: us)) (type.getAppArgs ++ #[motive, v, minor])
    modify fun r => { r with
      holes := r.holes.push (hole, field)
      seen := (r.seen.map fun s' => if s'.val == v then { s' with now? := some (now, same) } else s').push { s with val := hole, now? := none } }
    return (now, same)
  if [``Array, ``ByteArray, ``String].contains c then
    oops v m!"This does something with {if c == ``String then "a string" else if c == ``Array then "an array" else "a ByteArray"} that I don't know yet. So far I know {if c == ``String then
      "s.length, s.utf8ByteSize, s == t and the bytes, with s.getUTF8Byte and `for b in s.toUTF8`" else if c == ``Array then "xs[i], xs[i]?, xs.getD, xs.size, `for x in xs`, foldl, any, all and contains" else "b[i], b[i]?, b.size, b == c and `for x in b`"}."
  if ownWay.contains c || (← whnf (madeAs type inst v)).isConstOf ``Made.other then oops v m!"I don't know yet what something of this type looks like in memory:{indentExpr type}"
  let params := type.getAppArgs
  let layout := (← read).backend.layout
  let ctors := info.ctors.toArray
  let roles ← ctors.mapM fun ctor => rolesInCell ctor
  -- The computed fields come first, and they aren't fields of the constructor.
  let hidden ← ctors.mapM fun ctor => return (← hiddenIn ctor).size
  let bare := (Array.range ctors.size).filter fun i => roles[i]!.all (· == .gone)
  let nat := mkConst ``Nat
  let which (t : Expr) := mkApp (mkAppN (mkConst (c ++ `ctorIdx) us) params) t
  let isCtor (t : Expr) (i : Nat) := mkApp3 (mkConst ``Eq [1]) nat (which t) (mkNatLit i)
  let ctorAt (i : Nat) (fields : Array Expr) := mkAppN (mkConst ctors[i]! us) (params ++ fields)
  let fieldsOf {α : Type} (i : Nat) (k : Array Expr → MetaM α) : MetaM α := do forallTelescope (← inferType (ctorAt i #[])) fun ys _ => k ys
  let partsWith (i : Nat) (ys : Array Expr) : MetaM (Array Expr) := do
    let first ← if hidden[i]! == 0 then pure #[] else hiddenOf (ctorAt i ys)
    (roles[i]!.zip (first ++ ys)).filterMapM fun (role, y) => partFor role y
  -- `casesOn`, for something about every constructor.
  let cases (motive : Expr → MetaM Expr) (t : Expr) (k : Nat → Array Expr → MetaM Expr) : MetaM Expr := do
    let m ← withLocalDeclD `t type fun t => do mkLambdaFVars #[t] (← motive t)
    let minors ← (Array.range ctors.size).mapM fun i => fieldsOf i fun ys => do mkLambdaFVars ys (← k i ys)
    return mkAppN (mkConst (mkCasesOnName c) (.zero :: us)) (params ++ #[m, t] ++ minors)
  let which? : Nat × Option Expr ← if ctors.size == 1 then pure (0, none) else do
    -- What the type says already.
    let empty := toExpr bare.toList
    let shapedType (t : Expr) := mkApp3 (mkConst ``Shaped) (madeAs type inst t) (which t) empty
    let shaped ← cases (fun t => return shapedType t) v fun i ys => do
      let parts := partOf madeType (← partsWith i ys).toList
      let made := mkApp2 (mkConst ``Made.cell) (mkNatLit i) parts
      let there := mkApp2 (mkConst ``List.isEmpty [0]) (partType madeType) parts
      let list := mkApp (mkConst ``List [0]) (partType madeType)
      let p ← withLocalDeclD `parts list fun ps => do
        mkLambdaFVars #[ps] (mkAnd (← mkEq made (mkApp2 (mkConst ``Made.cell) (mkNatLit i) ps)) (← mkEq (mkApp2 (mkConst ``List.isEmpty [0]) (partType madeType) ps) (toExpr (bare.contains i))))
      return mkApp4 (mkConst ``Exists.intro [1]) list p parts (← mkAppM ``And.intro #[rflOf madeType made, rflOf (mkConst ``Bool) there])
    let shapedArgs := #[madeAs type inst v, which v, empty]
    let (word, wordIs) ← Command.word s.word
    let mut no : Array (Nat × Expr) := #[]
    let mut found : Option (Nat × Expr) := none
    let lt256 (i : Nat) : MetaM Expr := do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 256])
    for i in bare do
      if found.isSome then break
      let b := (layout.bare i).toNat
      unless b < (← read).backend.limits.number do oops v "This layout has a word for that which is too big for the code."
      let prop ← instantiateMVars (← known (isCtor v i))
      let is := mkAppN (sized ``is_bare) (#[← layoutExpr, s.piece, s.word, (← read).xs, (← read).gs, toExpr word, shapedArgs[0]!, shapedArgs[1]!, mkNatLit i, mkNatLit b, empty] ++
        #[wordIs, s.stands, shaped, rflTrue, ← lt256 i, rflOf (mkConst ``Word) (ofNat64 (mkNatLit b))])
      let (yes, h) ← ask { cond := .same word (.lit b), prop, flip := false } is
      if yes then found := some (i, h) else no := no.push (i, h)
    let more := (Array.range ctors.size).filter (!bare.contains ·)
    let mut left := more
    if found.isNone && more.size > 1 then
      let mut none_ := mkApp (mkConst ``not_nil) (which v)
      let mut rest : List Nat := []
      for (i, h) in no.reverse do
        none_ := mkAppN (mkConst ``not_more) #[which v, mkNatLit i, toExpr rest, h, none_]
        rest := i :: rest
      let small := mkAppN (sized ``Shaped.small) (#[← layoutExpr, s.piece, s.word] ++ shapedArgs ++ #[shaped, s.stands])
      let there := mkAppN (sized ``Compile.tag_there) (#[← layoutExpr, s.piece, s.word] ++ shapedArgs ++ #[s.stands, shaped, none_])
      let byte := mkApp (mkConst ``UInt8.ofNat) (which v)
      let k ← loadPart s.loan s.piece (← placeIn s.word layout.tagAt) byte there false
      let is ← glue ``byte_number #[mkNatLit k, which v, small, rflOf (mkConst ``Value) (mkApp (mkConst ``Value.byte) (toBits8 byte))]
      for i in more.pop do
        let prop ← instantiateMVars (← known (isCtor v i))
        let is ← glue ``is_tag #[toExpr (Num.got k), which v, mkNatLit i, small, ← lt256 i, is]
        let (yes, h) ← ask { cond := .same (.got k) (.lit i), prop, flip := false } is
        left := left.erase i
        if yes then found := some (i, h); break
        no := no.push (i, h)
    match found with
    | some (i, h) => pure (i, some h)
    | none =>
      -- It's none of the others.
      let last := left.back!
      let below ← cases (fun t => mkAppM ``LT.lt #[which t, mkNatLit ctors.size]) v fun i _ => do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit ctors.size])
      let some h ← small? (← instantiateMVars (← known (isCtor v last))) (#[← known below] ++ no.map (·.2)) | throwError "'{ctors[last]!}' should be the only one left"
      pure (last, some h)
  let (i, h?) := which?
  -- Each field, and why this is the value.
  let fields ← match h? with
    | none => pure ((Array.range (roles[i]!.size - hidden[i]!)).map fun j => Expr.proj c j v)
    | some h => fieldsOf i fun ys => ys.mapIdxM fun j y => do
      let F ← inferType y
      if ys.any (mentions · F) then throwError "So far I can't look at a constructor whose fields depend on each other, like '{ctors[i]!}'."
      return elim us params ctors[i]! (← getLevel F) (.lam `t type F .default) v h (← mkLambdaFVars ys ys[j]!)
  let same ← match h? with
    | none => cases (fun t => return eqAs type t (ctorAt i ((Array.range (roles[i]!.size - hidden[i]!)).map fun j => Expr.proj c j t))) v fun _ ys => return rflOf type (ctorAt i ys)
    | some h => do
      let motive (t : Expr) : MetaM Expr := withLocalDeclD `h (isCtor t i) fun h' => do
        let fields ← fieldsOf i fun ys => ys.mapIdxM fun j y => do
          let F ← inferType y
          return elim us params ctors[i]! (← getLevel F) (.lam `t type F .default) t h' (← mkLambdaFVars ys ys[j]!)
        mkForallFVars #[h'] (eqAs type t (ctorAt i fields))
      let m ← withLocalDeclD `t type fun t => do mkLambdaFVars #[t] (← motive t)
      let minor ← fieldsOf i fun ys => do
        withLocalDeclD `h (isCtor (ctorAt i ys) i) fun h' => mkLambdaFVars (ys.push h') (rflOf type (ctorAt i ys))
      pure (mkApp (elim us params ctors[i]! .zero m v h minor) h)
  -- The parts of the cell.
  let kinds := roles[i]!.filterMap Role.kind?
  let mut holes := #[]
  let mut j := hidden[i]!
  let mut todo : Array (Expr × Expr × Role × Nat) := #[]
  for (field, role) in fields.zip roles[i]![hidden[i]!:].toArray do
    let place := j
    unless role == .gone do j := j + 1
    let ref ← IO.mkRef #[]
    let hole ← forField (← inferType field) field role fun hole type => ref.modify (·.push (hole, type, role, place))
    todo := todo ++ (← ref.get)
    holes := holes.push hole
  let now := ctorAt i holes
  if hidden[i]! != 0 then
    todo := todo ++ (← (← hiddenOf now).mapIdxM fun k x => return (x, ← whnf (← inferType x), roles[i]![k]!, k))
  let parts := partOf madeType (← partsWith i holes).toList
  let stands := mkAppN (sized ``Stands.now) #[← layoutExpr, s.piece, s.word, type, inst, v, now, s.stands, same]
  for (hole, type, role, k) in todo do
    let offset := layout.partAt kinds.toList k
    let at_ := rflOf nat (mkNatLit offset)
    let some part := (← partsWith i holes)[k]? | throwError "no part"
    let somePart := rflOf (mkApp (mkConst ``Option [0]) (partType madeType)) (mkApp2 (mkConst ``some [0]) (partType madeType) part)
    let value := part.appArg!
    let there ← match role with
      | .linked => about ``Stands.link s.piece s.word #[mkNatLit i, parts, stands, mkNatLit k, value, mkNatLit offset, somePart, at_]
      | .inside 8 => about ``Stands.inside_word s.piece s.word #[mkNatLit i, parts, stands, mkNatLit k, value, mkNatLit offset, somePart, at_]
      | .special kind => about ``Stands.special_word s.piece s.word #[mkNatLit i, parts, stands, mkNatLit k, toExpr kind, value, mkNatLit offset, somePart, at_]
      | .inside 2 | .inside 4 => about ``Stands.inside_bytes s.piece s.word #[mkNatLit i, parts, stands, mkNatLit k, part.getArg! 1, value, mkNatLit offset, somePart, at_]
      | .inside 1 => about ``Stands.inside_byte s.piece s.word #[mkNatLit i, parts, stands, mkNatLit k, value, mkNatLit offset, somePart, at_]
      | _ => pure default
    let place ← placeIn s.word offset
    modify fun r => { r with waiting := r.waiting.push { hole, type, role, place, loan := s.loan, piece := s.piece, there } }
  -- What's inside is less deep. That's why a function that goes through a value ends.
  if (← read).loop?.isSome && info.isRec then
    let fact (deep now : Expr) : ReadM Unit := do addFactOf (mkApp3 (mkConst ``Eq [1]) nat (mkApp deep v) now) (← mkCongrArg deep same)
    if c == ``List then
      let length := mkApp (mkConst ``List.length us) params[0]!
      fact length (if h : 1 < holes.size then mkNatAdd (mkApp length holes[1]) (mkNatLit 1) else mkNatLit 0)
      -- For a list of trees, in functions that go through both, it's how deep it is that counts.
      if !(← read).mates.isEmpty then if let some d ← synthInstance? (← mkAppM ``Deep #[type]) then
        fact (mkApp2 (mkConst ``Deep.deep) type d) (← deepNow d holes)
    else if let some d ← deepOf? type then
      fact (mkApp2 (mkConst ``Deep.deep) type d) (← deepNow d holes)
  modify fun r => { r with seen := r.seen.map fun s' => if s'.val == v then { s' with now? := some (now, same) } else s' }
  return (now, same)
where
  /-- `T.ctor.elim` -/
  elim (us : List Level) (params : Array Expr) (ctor : Name) (u : Level) (motive v h minor : Expr) : Expr :=
    mkAppN (mkConst (ctor ++ `elim) (u :: us)) (params ++ #[motive, v, h, minor])

/-! Arrays, bytes and strings. How many things there are is a number near the start, and then the things come one after the other. The size gets loaded when the function asks for it, and so does
each thing. Lean's `xs[i]` comes with a proof that there is something at `i`, and that's all it takes: the machine doesn't have to ask. -/

/-- Is this the bytes of a string? Then this is the string. -/
def textOf? : Expr → Option Expr
  | .app (.const ``String.toByteArray _) s | .proj ``String 0 s => some s
  | _ => none

/-- The array or string that this is about, if the function may look at it. `Stands.now` isn't needed: nobody ever has to know more about it. -/
def rowOf (v : Expr) : ReadM Seen := do
  if let some s := (← get).seen.find? (·.val == v) then return s
  oops v "This makes a new value, and that takes new memory. So far a function that answers with a number can only look at values."

/-- The array `v`, as a row of things: the instance for what's in it, and the proof that the word stands for the row. -/
def arrayAt (s : Seen) (α v : Expr) : ReadM (Expr × Expr) := do
  let inst ← madeOf α
  let type := mkApp (mkConst ``Array [0]) α
  let whole ← madeOf type
  let row := mkApp (mkConst ``Made.array) (← mkAppOptM ``List.map #[none, none, ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (madeAs α inst x), mkApp2 (mkConst ``Array.toList [0]) α v])
  let same ← match whole.getAppFn.constName?.map (· ++ sameItems) with
    | some f => if (← getEnv).contains f then pure (mkAppN (mkConst f) (whole.getAppArgs.push v)) else pure (rflOf madeType row)
    | none => pure (rflOf madeType row)
  return (inst, ← about ``Stands.as_row s.piece s.word #[madeAs type whole v, row, s.stands, same])

def sizeThere (rule : Name) (s : Seen) (stands : Expr) (args : Array Expr) (nats : List Nat) : ReadM Expr := do
  let narrow ← mkDecideProof (← mkAppM ``And #[← mkAppM ``LE.le #[mkNatLit 3, boxBits], ← mkAppM ``LE.le #[boxBits, mkNatLit 64]])
  let nats := nats.toArray.map mkNatLit
  about rule s.piece s.word (args ++ #[stands, narrow] ++ nats ++ nats.map (rflOf (mkConst ``Nat)))

/-- How many things are in this, or how many letters: `e` is `xs.size`, `b.size`, `s.toByteArray.size` or `s.length`, about something that's there already. -/
def sizeOfRow (e : Expr) : ReadM Unit := do
  if (← also? (ofNat64 e)).isSome then return
  let rows := (← read).backend.layout.rows
  let v := e.appArg!
  -- `n` is the number that's there, and the proof `h` also says how big it can be.
  let get (s : Seen) (offset : Nat) (n h : Expr) : ReadM (Num × Expr) := do
    let k ← loadPart s.loan s.piece (← placeIn s.word offset) (mkApp (mkConst ``UInt64.ofBitVec) (ofNat64 n)) (.proj ``And 0 h) true
    gotWord k (ofNat64 n)
  let atMost (n h : Expr) : ReadM Unit := do addFactOf (← mkAppM ``LE.le #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]) (.proj ``And 1 h)
  if e.isAppOf ``String.length then
    let s ← rowOf v
    let h ← sizeThere ``Stands.letters_of_text s s.stands #[v] [rows.lettersAt]
    let (a, is) ← get s rows.lettersAt e h
    addFactOf (← fitsType e) (.proj ``And 1 h)
    addAlso (ofNat64 e) a is
  else if let some t := textOf? v then
    let s ← rowOf t
    let ends := rows.ends.length
    let h ← sizeThere ``Stands.size_of_text s s.stands #[t] [rows.sizeAt, rows.textAt, ends]
    let all := mkNatAdd e (mkNatLit ends)
    let (a, is) ← get s rows.sizeAt all h
    atMost (mkNatAdd (mkNatLit rows.textAt) all) h
    addAlso (ofNat64 e) (.two .sub a (.lit ends)) (← glue ``without_ends #[toExpr a, e, mkNatLit ends, is])
  else if e.isAppOf ``Array.size then
    let s ← rowOf v
    let α := e.getAppArgs[0]!
    let (inst, stands) ← arrayAt s α v
    let h ← sizeThere ``Stands.size_of_array s stands #[α, inst, v] [rows.sizeAt, rows.linksAt]
    let (a, is) ← get s rows.sizeAt e h
    atMost (mkNatAdd (mkNatLit rows.linksAt) (← mkAppM ``HMul.hMul #[mkNatLit 8, e])) h
    addAlso (ofNat64 e) a is
  else
    let s ← rowOf v
    let h ← sizeThere ``Stands.size_of_bytes s s.stands #[v] [rows.sizeAt, rows.bytesAt]
    let (a, is) ← get s rows.sizeAt e h
    atMost (mkNatAdd (mkNatLit rows.bytesAt) e) h
    addAlso (ofNat64 e) a is

/-- What's at place `i`: `e` is `xs[i]` for an array, for bytes or for the bytes of a string. This gives what the reader writes for it. -/
def itemOfRow (e : Expr) : ReadM Expr := do
  -- The proof that there's something can be another one, and it's still the same thing.
  let key := e.appFn!
  if let some (_, hole) := (← get).items.find? (·.1 == key) then return hole
  let rows := (← read).backend.layout.rows
  let args := e.getAppArgs
  let array := e.isAppOf ``Array.getInternal
  let (v, i, less) := if array then (args[1]!, args[2]!, args[3]!) else (args[0]!, args[1]!, args[2]!)
  let text? := if array then none else textOf? v
  let s ← rowOf (text?.getD v)
  let start := if array then rows.linksAt else if text?.isSome then rows.textAt else rows.bytesAt
  let far ← if array then mkAppM ``HShiftLeft.hShiftLeft #[i, mkNatLit 3] else pure i
  -- Where that is, and the proof that it's the right place.
  let (at_, is) ← match ← literal? far with
    | some n => do
      let place ← placeIn s.word (start + n)
      pure (place, mkApp2 (mkConst ``id [0]) (← mkEq place (mkApp3 (sized ``itemAt) s.word far (mkNatLit start))) (mkApp3 (sized ``straight_there) s.word far (mkNatLit start)))
    | none => do
      let place ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``BitVec.ofNat) boxBits far, mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) boxBits s.word], mkApp2 (mkConst ``BitVec.ofNat) boxBits (mkNatLit start)]
      pure (place, rflOf addressType place)
  let startIs := rflOf (mkConst ``Nat) (mkNatLit start)
  let hole ← if array then do
      let α := args[0]!
      let narrow ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 3, boxBits])
      let (inst, stands) ← arrayAt s α v
      let there ← about ``Stands.item_of_array s.piece s.word #[α, inst, v, stands, narrow, i, less, mkNatLit start, startIs, at_, is]
      let ref ← IO.mkRef #[]
      let hole ← forField α e .linked fun hole type => ref.modify (·.push (hole, type))
      for (hole, type) in ← ref.get do
        loadWaiting { hole, type, role := .linked, place := at_, loan := s.loan, piece := s.piece, there }
      pure hole
    else do
      let there ← about (if text?.isSome then ``Stands.byte_of_text else ``Stands.byte_of_bytes) s.piece s.word #[text?.getD v, s.stands, i, less, mkNatLit start, startIs, at_, is]
      let hole ← mkFreshExprSyntheticOpaqueMVar (mkConst ``UInt8)
      discard <| loadPart s.loan s.piece at_ e there false (some hole)
      modify fun s => { s with holes := s.holes.push (hole, e) }
      pure hole
  modify fun s => { s with items := s.items.push (key, hole) }
  return hole

/-- Which of its names is a value that's only a choice between names? -/
def openChoice (v : Expr) : ReadM (Expr × Expr) := do
  let type ← whnf (← inferType v)
  let .const c us := type.getAppFn | oops v "I can't look into a value of this type yet."
  let .inductInfo info ← getConstInfo c | oops v "I can't look into a value of this type yet."
  discard <| madeOf type
  let nat := mkConst ``Nat
  let params := type.getAppArgs
  let which (t : Expr) := mkApp (mkAppN (mkConst (c ++ `ctorIdx) us) params) t
  let isCtor (t : Expr) (i : Nat) := mkApp3 (mkConst ``Eq [1]) nat (which t) (mkNatLit i)
  let ctors := info.ctors.toArray.map fun ctor => mkAppN (mkConst ctor us) params
  let bare (i : Nat) : MetaM Expr := do instantiateMVars (← forallTelescope (← inferType ctors[i]!) fun ys _ => do
    unless ys.isEmpty do throwError "So far I can't look at a constructor with a proof in it, like '{ctors[i]!}'."
    return ctors[i]!)
  let cases (motive : Expr → MetaM Expr) (k : Nat → MetaM Expr) : MetaM Expr := do
    let m ← withLocalDeclD `t type fun t => do mkLambdaFVars #[t] (← motive t)
    return mkAppN (mkConst (mkCasesOnName c) (.zero :: us)) (params ++ #[m, v] ++ (← (Array.range ctors.size).mapM k))
  let (n, is) ← choiceNumber v
  let small ← mkAppM ``Choice.small #[v]
  let mut found : Option (Nat × Expr) := none
  let mut no := #[]
  for i in [0:ctors.size - 1] do
    let prop ← instantiateMVars (← known (isCtor v i))
    let (yes, h) ← ask { cond := .same n (.lit i), prop, flip := false } (← glue ``is_tag #[toExpr n, which v, mkNatLit i, small, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit 256]), is])
    if yes then found := some (i, h); break
    no := no.push h
  let (i, h) ← match found with
    | some it => pure it
    | none => do
      let last := ctors.size - 1
      let below ← cases (fun t => mkAppM ``LT.lt #[which t, mkNatLit ctors.size]) fun i => do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit ctors.size])
      let some h ← small? (← instantiateMVars (← known (isCtor v last))) (#[← known below] ++ no) | throwError "'{ctors[last]!}' should be the only one left"
      pure (last, h)
  let now ← bare i
  let same ← cases (fun t => return ← mkArrow (isCtor t i) (eqAs type t now)) fun j => do
    let t ← bare j
    withLocalDeclD `h (isCtor t i) fun h => do
      if j == i then mkLambdaFVars #[h] (rflOf type t) else
      let no ← mkDecideProof (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [1]) nat (mkNatLit j) (mkNatLit i)))
      mkLambdaFVars #[h] (mkApp4 (mkConst ``absurd [0]) (mkApp3 (mkConst ``Eq [1]) nat (mkNatLit j) (mkNatLit i)) (eqAs type t now) h no)
  return (now, mkApp same h)

/-! ### Several pieces of memory -/

/-- A value that's made of two, and both could have memory: what they are, and what `Passed.whole` of the value says about each of them and about both. -/
structure Two where
  first  : Expr
  second : Expr
  make   : Expr → Expr → MetaM Expr
  whole₁ : Expr → Expr
  whole₂ : Expr → Expr
  apart  : Expr → Expr

def two? (v : Expr) : MetaM (Option Two) := do
  let and (i : Nat) (e : Expr) : Expr := .proj ``And i e
  if let some (a, b) ← pair? v then
    return some { first := a, second := b, make := fun a b => mkAppM ``Prod.mk #[a, b], whole₁ := and 0, whole₂ := (and 0 <| and 1 ·), apart := (and 1 <| and 1 ·) }
  let type ← whnfR (← inferType v)
  if type.isAppOf ``WithHeap then
    let (a, b) := match (← whnfCore v).getAppFnArgs with
      | (``WithHeap.mk, #[_, _, a, b]) => (a, b)
      | _ => (answerOf type.appFn!.appArg! v, heapOf type.appFn!.appArg! v)
    return some { first := a, second := b, make := fun a b => mkAppM ``WithHeap.mk #[a, b], whole₁ := and 0, whole₂ := fun _ => mkConst ``True.intro, apart := and 1 }
  return none

/-- A line of the account, with its piece written another way. `h` proves `(Erased.mk m).out = (Erased.mk m').out`. -/
def rewriteLine (i : Nat) (m' h : Expr) : ReadM Nat := do
  let t := (← get).tokens[i]!
  account ``Ledger.as #[mkNatLit ((← get).spot i), t.piece, isThere t.piece, erased m', h]
  crossOff i
  modify fun s => { s with tokens := s.tokens.push { t with piece := erased m' } }
  return (← get).tokens.size - 1

/-- Line `i` has the memory `m`. Make sure that it says so in just that way. -/
def tidyLine (i : Nat) (m : Expr) : ReadM Nat := do
  let piece := (← get).tokens[i]!.piece
  if piece.isAppOfArity ``Erased.mk 2 then if ← alike piece.appArg! m then return i
  rewriteLine i m (← isOut m)

/-- A permission on line `i`, for a piece that Lean knows as `c`. If the line doesn't say that yet, it does now. -/
def lineFor? (i : Nat) (c : Expr) : ReadM (Option Nat) := do
  let piece := (← get).tokens[i]!.piece
  if ← alike c piece then return some i
  unless piece.isAppOfArity ``Erased.mk 2 do return none
  let m := piece.appArg!
  unless ← alike (← mkAppM ``Erased.out #[c]) m do return none
  account ``Ledger.as #[mkNatLit ((← get).spot i), piece, isThere piece, c, mkApp2 (mkConst ``Erased.out_mk [1]) (sized ``Piece) m]
  crossOff i
  modify fun s => { s with tokens := s.tokens.push { s.tokens[i]! with piece := c, live := true } }
  return some ((← get).tokens.size - 1)

/-- `Heap.Keepable b.address b.size` -/
def keepType (b : Expr) : Expr := mkApp2 (sized ``Heap.Keepable) (mkApp (sized ``Buf.address) b) (mkApp (sized ``Buf.size) b)

/-- Where a block is, and how long: only what's behind the names. -/
def homeOf (b : Expr) : ReadM (Expr × Expr) := do
  let b ← instantiateMVars (← known b)
  return (← plainField (.proj ``Buf 1 b), ← plainField (.proj ``Buf 0 b))

/-- This block can go back to the heap. -/
def addHome (b h : Expr) : ReadM Unit := do
  let (p, n) ← homeOf b
  modify fun s => { s with homes := s.homes.push (p, n, h) }
  addFactOf (← fitsType n) (mkApp3 (sized ``Heap.Keepable.small) (.proj ``Ptr 0 p) n h)

/-- The proof that a block can go back to the heap. -/
def home? (b : Expr) : ReadM (Option Expr) := do
  let (p, n) ← homeOf b
  return (← get).homes.find? (fun (p', n', _) => p == p' && n == n') |>.map (·.2.2)

/-- Line `i` has the memory of `v`. If several parts of `v` have some, make a line for each. This says which part is on which line, with the proof that it's `whole`. -/
partial def split (i : Nat) (v whole : Expr) : ReadM (Array (Expr × Nat × Expr)) := do
  if let (``Except.ok, #[_, _, a]) := (← whnfCore v).getAppFnArgs then
    -- A block that comes in the place of an error can go back to the heap.
    if (← noMemory? a).isNone then
      let block := if (← whnfR (← inferType a)).isAppOf ``Subtype then .proj ``Subtype 0 a else a
      if (← whnfR (← inferType block)).isAppOf ``Buf then
        addHome block (.proj ``And 1 whole)
        -- A new block says how long it is.
        if let (``Subtype, #[_, p]) := (← whnfR (← inferType a)).getAppFnArgs then
          if let (``Buf.New, #[_, n]) := p.eta.getAppFnArgs then
            let (_, size) ← homeOf block
            addFactOf (← mkEq size (← mkAppM ``Max.max #[n, mkNatLit 16])) (mkApp3 (sized ``Buf.New.size) n block (.proj ``Subtype 1 a))
    return ← split i a (.proj ``And 0 whole)
  let some t ← two? v | return if (← noMemory? v).isSome then #[] else #[(v, i, whole)]
  let (ma, mb) := (← memoryPiece t.first, ← memoryPiece t.second)
  match ← noMemory? t.first, ← noMemory? t.second with
  | some _, some _ => return #[]
  | none, some h =>
    let i ← rewriteLine i ma (mkApp3 (sized ``same_piece) (← mkAppM ``Piece.join #[ma, mb]) ma (mkApp3 (sized ``join_none) ma mb h))
    split i t.first (t.whole₁ whole)
  | some h, none =>
    let i ← rewriteLine i mb (mkApp3 (sized ``same_piece) (← mkAppM ``Piece.join #[ma, mb]) mb (mkApp3 (sized ``none_join) ma mb h))
    split i t.second (t.whole₂ whole)
  | none, none =>
    let piece := (← get).tokens[i]!.piece
    account ``Ledger.cut #[mkNatLit ((← get).spot i), piece, isThere piece, erased ma, mkApp2 (sized ``first_part) ma mb]
    crossOff i
    let rest ← mkAppM ``Erased.mk #[← mkAppM ``Piece.without #[← mkAppM ``Erased.out #[piece], ← mkAppM ``Erased.out #[erased ma]]]
    let unit := mkConst ``Unit
    modify fun s => { s with tokens := s.tokens ++ #[{ hole := unit, term := unit, piece := erased ma }, { hole := unit, term := unit, piece := rest }] }
    let n := (← get).tokens.size
    let j ← rewriteLine (n - 1) mb (mkApp3 (sized ``second_rest) ma mb (t.apart whole))
    return (← split (n - 2) t.first (t.whole₁ whole)) ++ (← split j t.second (t.whole₂ whole))

/-- The other way around: one line that has all the memory of `v`, which has been worked out. Also the proof of `Passed.memory v = piece.out`. -/
partial def gather? (v : Expr) : ReadM (Option (Nat × Expr)) := do
  if (← noMemory? v).isSome then return none
  let m ← memoryPiece v
  match ← two? v with
  | none =>
    let #[own] ← holesIn v | oops v "So far I can only do this with one piece of memory at a time."
    return some (← tidyLine (← line own) m, ← isOut m)
  | some t =>
    let (ma, mb) := (← memoryPiece t.first, ← memoryPiece t.second)
    let whole ← mkAppM ``Piece.join #[ma, mb]
    match ← noMemory? t.first, ← noMemory? t.second with
    | none, some h =>
      let some (i, _) ← gather? t.first | return none
      let i ← rewriteLine i m (← mkEqSymm (mkApp3 (sized ``same_piece) whole ma (mkApp3 (sized ``join_none) ma mb h)))
      return some (i, ← isOut m)
    | some h, none =>
      let some (i, _) ← gather? t.second | return none
      let i ← rewriteLine i m (← mkEqSymm (mkApp3 (sized ``same_piece) whole mb (mkApp3 (sized ``none_join) ma mb h)))
      return some (i, ← isOut m)
    | _, _ =>
      let some (i, _) ← gather? t.first | return none
      let some (j, _) ← gather? t.second | return none
      if i == j then oops v "This would have the same memory in it twice."
      let (a, b) := ((← get).tokens[i]!.piece, (← get).tokens[j]!.piece)
      account ``Ledger.join #[mkNatLit ((← get).spot i), mkNatLit ((← get).spotWithout i j), a, b, isThere a, isThere b]
      crossOff i; crossOff j
      let piece ← mkAppM ``Erased.mk #[← mkAppM ``Piece.join #[← mkAppM ``Erased.out #[a], ← mkAppM ``Erased.out #[b]]]
      modify fun s => { s with tokens := s.tokens.push { hole := mkConst ``Unit, term := mkConst ``Unit, piece } }
      let i ← rewriteLine ((← get).tokens.size - 1) m (mkApp2 (sized ``joined) ma mb)
      return some (i, ← isOut m)

/-- The proof that two values share no box: that's so if the function has both at the same time. -/
partial def apart? (a b : Expr) : ReadM (Option Expr) := do
  let (ma, mb) := (← memoryPiece a, ← memoryPiece b)
  if let some h ← noMemory? a then return some (mkApp3 (sized ``apart_none) ma mb h)
  if let some h ← noMemory? b then return some (mkApp3 (sized ``apart_none') ma mb h)
  if let some t ← two? b then
    let some h ← apart? a t.first | return none
    let some h' ← apart? a t.second | return none
    return some <| mkAppN (sized ``apart_from) #[ma, ← memoryPiece t.first, ← memoryPiece t.second, h, h']
  if let some t ← two? a then
    let some h ← apart? t.first b | return none
    let some h' ← apart? t.second b | return none
    return some <| mkAppN (sized ``apart_from') #[← memoryPiece t.first, ← memoryPiece t.second, mb, h, h']
  let #[x] ← holesIn a | return none
  let #[y] ← holesIn b | return none
  let s ← get
  let some i := s.tokens.findIdx? fun t => t.live && t.hole == x | return none
  let some j := s.tokens.findIdx? fun t => t.live && t.hole == y | return none
  if i == j then return none
  let (c, d) := (s.tokens[i]!.piece, s.tokens[j]!.piece)
  let r ← read
  return some <| mkAppN (sized ``Ledger.are_apart) #[r.start, r.lent, s.done, heldList s.tokens, s.account, mkNatLit (s.spot i), mkNatLit (s.spotWithout i j), c, d,
    isThere c, isThere d, ma, mb, ← pieceIs ma c, ← pieceIs mb d]

/-- Prove something that has to do with memory, or something small. -/
def proveMore? (p : Expr) : ReadM (Option Expr) := do
  if let (``Piece.Apart, #[_, a, b]) := p.getAppFnArgs then
    if let ((``Passed.memory, #[_, _, _, a]), (``Passed.memory, #[_, _, _, b])) := (a.getAppFnArgs, b.getAppFnArgs) then
      if let some h ← apart? a b then return some h
  if let (``Heap.Keepable, #[_, a, _]) := p.getAppFnArgs then
    if let (``Buf.address, #[_, b]) := a.getAppFnArgs then
      if let some h ← home? b then return some h
  if p.isAppOf ``Piece.Apart || p.isAppOf ``Heap.Keepable then
    -- Somebody has to have said so already.
    let p ← instantiateMVars (← known p)
    return (← findLocalDeclWithType? p).map mkFVar
  prove? p

/-- What a value says about itself: a new block comes with a proof that it can go back to the heap. -/
partial def learn (v : Expr) : ReadM Unit := do
  match v.getAppFnArgs with
  | (``Except.ok, #[_, _, a]) => learn a
  | (``WithHeap.mk, #[_, _, a, _]) => learn a
  | (``Subtype.mk, #[_, _, b, h]) =>
    let type ← whnfR (← inferType h)
    if type.isAppOfArity ``Buf.New 3 then addHome b (mkAppN (mkConst ``Buf.New.keep) (type.getAppArgs.push h))
  | _ => pure ()

/-- Which computer it's for, as Lean says it, and the proof that the compiler is right there. -/
def Backend.proof (b : Backend) (trust? : Option Trust) (lib? : Option Expr := none) : MetaM (Expr × Expr) := do
  let plain := match trust? with
    | some { real? := some real, .. } => (mkApp (mkConst b.onto) real, mkApp (mkConst b.speaksReal) real)
    | _ => (mkConst b.target, mkConst b.speaks)
  let some lib := lib? | return plain
  -- The same computer, with a text in memory.
  let all := (← whnfR (← inferType lib)).getAppArgs.push lib
  let same (field : Name) := mkEqRefl (mkApp2 (mkConst field) (mkNatLit b.bits) plain.1)
  let none_ ← mkAppM ``And.intro #[← same ``Target.text, ← same ``Target.base]
  let speaks := mkAppN (mkConst ``Speaks.with) ((← inferType plain.2).getAppArgs ++ #[plain.2, none_, mkAppN (mkConst ``Lib.base) all, mkAppN (mkConst ``Lib.text) all])
  return (mkAppN (mkConst ``Lib.on) all, speaks)

/-- How to say that it may go by this one. -/
def sayTrusting (c : Name) : ReadM MessageData := do
  let r ← read
  let asked? ← asked.get
  let all := match asked? with | some a => a.may.push c | none => #[c]
  return m!"To use it anyway, say so: compile_def {(asked?.map (·.root)).getD r.self}{r.backend.after} trusting {MessageData.joinSep (all.toList.map (m!"{·}")) " "}. Then the claim gets a condition that everyone can see."

/-- The proof that this function, which Lean leaves to C, is the same as the one in Lean that stands for it. The claim says that in front, and somebody has to ask for it. -/
def standsFor (c g : Name) : ReadM Expr := do
  if let some (_, h) := (← read).trust?.bind (·.that.find? (·.1 == c)) then return h
  if (← asked.get).any (·.may.contains c) then
    nowTrusts.modify fun cs => if cs.contains c then cs else cs.push c
    throw (.internal needsTrust)
  throwError "Lean leaves '{c}' to C, and says nothing about what comes out of it. '{g}' is the same in Lean, but nobody can prove that it is.\n{← sayTrusting c}"

/-- The function `f` with these arguments keeps its promise: the proof, and how much of the stack it needs. Also its number in the list of what gets called, what the promise says, and its code.
Code that this compiler made can stand anywhere in shared code, so then the promise is about that place. Any other code is what it is. -/
def promiseOf (f : Name) (args : Array Expr) : ReadM (Nat × Expr × Expr × Expr × Expr) := do
  let r ← read
  let some callee := r.backend.callee? (← getEnv) f |
    if pointSteps.contains f && !r.backend.names.isAnonymous then throwError "So far I can't calculate with numbers with a decimal point on {r.backend.name}."
    if pointSteps.contains f || pointLooks.contains f then throwError "The code for '{f}' comes with LeanLean.Programs.Points, so import that, or all of LeanLean."
    if ← callsItself f then throwError "'{f}' calls itself, so I can't put it right where it's used. I have to call it, and it has no machine code yet. Compile it first, with compile_def{r.backend.after}."
    throwError "'{f}' is marked @[noinline], so I have to call it, and it has no machine code yet. Compile it first, with compile_def{r.backend.after}."
  for c in callee.trusts do
    unless r.trust?.any (·.that.any (·.1 == c)) do
      if isSetting c then discard <| setting c
      let asked? ← asked.get
      if asked?.any (·.may.contains c) then
        nowTrusts.modify (·.push c)
        throw (.internal needsTrust)
      let why := if callee.isC then m!"'{c}' is C, and nobody has proved what it does." else m!"'{f}' calls '{c}'. That's C, and nobody has proved what it does."
      let why := match inLean? (← getEnv) c with | some g => m!"'{f}' goes by '{c}', and Lean leaves that to C. '{g}' is the same in Lean, but nobody can prove that it is." | none => why
      throwError "{why}\n{← sayTrusting c}"
  let that (c : Name) : Expr := ((r.trust?.map (·.that)).getD #[]).find? (·.1 == c) |>.map (·.2) |>.getD (mkConst c)
  let raw := args
  let args ← args.mapM fun a => do instantiateMVars (← known a)
  let fns := (← get).fns
  let i := (fns.findIdx? (· == f)).getD fns.size
  let (compiled, theirs) :=
    if ((parts.getState (← getEnv)).contains (f ++ r.backend.names)) then
      let begins := mkApp r.places.begins (mkNatLit i)
      (mkAppN (mkConst (f ++ r.backend.names ++ `anywhere)) #[r.places.whole, begins, mkApp2 r.places.links (mkConst (f ++ r.backend.names ++ `linked)) (mkNatLit i)],
        entryAt r.places.whole begins)
    else (mkConst (f ++ r.backend.names ++ `compiled), mkConst (f ++ r.backend.names ++ `code))
  let compiled (real : Array Expr) := mkAppN compiled (real ++ callee.trusts.map that ++ args)
  -- What's proved for our chip also holds for a real one. That's only needed if this function calls C, and the other one doesn't.
  let (proof, move?) ← match callee.isC, r.trust?.bind (·.real?) with
    | true, _ => pure (mkAppN (that f) args, none)
    | false, none => pure (compiled #[], none)
    | false, some real => if callee.trusts.all (onlyAboutLean (← getEnv)) then pure (compiled #[], some real) else pure (compiled #[real], none)
  -- What else does it want to know? About memory, it asks with the reader's own placeholders.
  let mut proof := proof
  let mut type ← inferType proof
  repeat
    let .forallE _ d b _ := type | break
    -- That there's enough stack follows from this function's own claim. It's proved at the end.
    let stack? ← match b.getAppFnArgs, d.getAppFnArgs with
      | (``Returns, #[_, _, _, _, _, _, _, _, _, n]), (``LT.lt, #[_, _, m, most]) | (``ComesFrom, #[_, _, _, _, _, _, _, _, _, n]), (``LT.lt, #[_, _, m, most]) | (``Runs, #[_, _, _, _, _, _, _, _, _, _, _, _, n]), (``LT.lt, #[_, _, m, most]) | (``RunsFrom, #[_, _, _, _, _, _, _, _, _, _, _, _, n]), (``LT.lt, #[_, _, m, most]) => do pure <| if m == n && (← literal? most) == some (2 ^ 31) then some n else none
      | _, _ => pure none
    let h ← match stack? with
      | some n => do
        let mark := mkFVar (← mkFreshFVarId)
        modify fun s => { s with rooms := s.rooms.push (mark, n, s.events.size) }
        pure mark
      | none => do
        let some h ← proveMore? (args.zip raw |>.foldl (fun d (a, b) => d.replace fun x => if x == a then some b else none) d) |
          throwError "I can't call '{f}' here. Its claim holds only if{indentExpr d}\nand I can't see why that's true."
        pure h
    proof := mkApp proof h
    type := b.instantiate1 h
  let new := type.isAppOf ``Runs || type.isAppOf ``RunsFrom
  let stack := type.getArg! (if new then 12 else 9)
  if let some real := move? then
    let b := r.backend
    proof ← mkAppM (if type.isAppOf ``ComesFrom then b.movesFrom else if type.isAppOf ``RunsFrom then b.movesNewFrom else if new then b.movesNew else b.moves) #[real, proof]
    type ← inferType proof
  if i == fns.size then modify fun s => { s with fns := s.fns.push f }
  return (i, proof, stack, type, theirs)

/-- The number of this function in the list of what gets called. If it isn't there yet, it's the next one. -/
def numberOf (f : Name) : ReadM Nat := do
  let fns := (← get).fns
  if let some i := fns.findIdx? (· == f) then return i
  modify fun s => { s with fns := s.fns.push f }
  return fns.size

/-- The function calls itself, or one that calls it back: something has to get smaller, and all its numbers have to fit in registers still. -/
def selfWith (f : Name) (l : Loop) (e : Expr) (args : Array Expr) : ReadM Self := do
  let r ← read
  let own := (r.loop?.getD l).measure.beta r.params
  let raw := args
  let args ← args.mapM fun a => do instantiateMVars (← known a)
  let some less ← prove? (← mkAppM ``LT.lt #[l.measure.beta args, own]) |
    if f == r.self then oops e m!"I can't see that this gets smaller here:{indentExpr own}"
    oops e m!"'{f}' calls '{r.self}' back, and I can't see that this gets smaller here:{indentExpr own}\nFor '{f}', it's{indentExpr (l.measure.beta args)}"
  let fits ← l.fits.mapM fun c => do proveMore? (c.replaceFVars l.params raw)
  let there? ← if f == r.self then pure none else some <$> numberOf f
  let mark : ReadM Expr := return mkFVar (← mkFreshFVarId)
  return { name := f, there?, mark := ← mark, whole := ← mark, keeps := ← mark, goes := ← mark, head := ← mark, args, less, fits }

/-- Where the code of that one starts. For the function itself, that's `l.code`. -/
def Reader.codeOf (r : Reader) (l : Loop) (me : Self) : Expr := match me.there? with
  | none => l.code
  | some i => entryAt r.places.whole (mkApp r.places.begins (mkNatLit i))

/-- All the pieces that are lent in a call, and the proof that this function can lend them. `held` is the account at that point. -/
def lending (parts : Array Expr) (held : Expr) : ReadM (Expr × Expr) := do
  let r ← read
  let mut looks : List Expr := []
  let mut can := mkApp2 (sized ``Ledger.Lends.none) held r.lent
  for x in parts.reverse do
    if let some a ← atParts? x then
      let l := a[5]!
      let some i := r.lent.listLit?.bind (·.2.idxOf? l) | oops x "I can't tell where this loan comes from."
      let first := mkAppN (sized ``Ledger.Lends.loan) #[held, r.lent, mkNatLit i, l, rflOf (mkApp (mkConst ``Option [0]) (sized ``Piece)) (mkApp2 (mkConst ``some [0]) (sized ``Piece) l)]
      can := mkAppN (sized ``Ledger.Lends.more) #[held, r.lent, pieces looks, l, first, can]
      looks := l :: looks
      continue
    let (``Lent.mk, #[_, b]) := x.getAppFnArgs | continue
    let #[own] ← holesIn b | oops b "So far I can only lend one piece of memory in one argument."
    let l ← memoryPiece b
    let first ← if let some i := (← get).loans.findIdx? (·.1 == own) then
        pure <| mkAppN (sized ``Ledger.Lends.loan) #[held, r.lent, mkNatLit i, l, rflOf (mkApp (mkConst ``Option [0]) (sized ``Piece)) (mkApp2 (mkConst ``some [0]) (sized ``Piece) l)]
      else do
        let i ← line own
        let piece := (← get).tokens[i]!.piece
        pure <| mkAppN (sized ``Ledger.Lends.line) #[held, r.lent, mkNatLit ((← get).spot i), piece, isThere piece, l, ← pieceIs l piece]
    can := mkAppN (sized ``Ledger.Lends.more) #[held, r.lent, pieces looks, l, first, can]
    looks := l :: looks
  return (pieces looks, can)

/-- `q`, if this is a `Decidable q`: yes or no, with the proof. -/
def decides? (type : Expr) : MetaM (Option Expr) := return (← whnfR type).app1? ``Decidable
/-- What `f` decides, as a `Bool`: that's `f.decided`, and `f.arm.decided` for Arm. -/
def decidedName (f chip : Name) : Name := f ++ chip ++ `decided
/-- The one that's there. For a proof it makes no difference which chip it was made for. -/
def decidedHere? (env : Environment) (f : Name) : Option Name := [decidedName f .anonymous, decidedName f `arm].find? env.contains
/-- Is the answer there already? -/
def isDecided (e : Expr) : Bool := e.isAppOfArity ``Decidable.isTrue 2 || e.isAppOfArity ``Decidable.isFalse 2

/-- Is this `#[]`, as it's written in a program? -/
def hasNoItems (e : Expr) : Bool := e.isAppOf ``Array.empty || ((e.isAppOfArity ``List.toArray 2 || e.isAppOfArity ``Array.mk 2) && e.appArg!.isAppOf ``List.nil)

/-- `xs.size = 0`, for `xs = #[]`, and the proof that it's the same. -/
def bySize? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``Eq, #[α, a, b]) := p.getAppFnArgs | return none
  let some (xs, thm) := (if hasNoItems b then some (a, ``no_items) else if hasNoItems a then some (b, ``no_items') else none) | return none
  let (``Array, #[β]) := (← whnfR α).getAppFnArgs | return none
  let us := (← whnfR α).getAppFn.constLevels!
  let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Array.size us) β xs) (mkNatLit 0)
  return some (q, mkApp2 (mkConst ``id [0]) (mkApp3 (mkConst ``Eq [1]) (.sort .zero) p q) (mkApp2 (mkConst thm us) β xs))

/-- Can only somebody's own function say if this is true, like the one that Lean makes for `a = b` in a type of your own? For numbers and strings, it's a comparison. -/
partial def asksOwn (p : Expr) (deep : Nat := 8) : MetaM Bool := do
  if deep == 0 then return false
  let p := (← instantiateMVars p).consumeMData.headBeta
  match p.getAppFnArgs with
  | (``True, _) | (``False, _) => return false
  | (``And, #[a, b]) | (``Or, #[a, b]) => return (← asksOwn a (deep - 1)) || (← asksOwn b (deep - 1))
  | (``Not, #[a]) => asksOwn a (deep - 1)
  -- For `xs = #[]` that's a comparison too: is the size 0?
  | (``Ne, #[α, a, b]) | (``Eq, #[α, a, b]) => return !(hasNoItems a || hasNoItems b) && (← ofValues α)
  | (c, args) =>
    if [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains c && args.size == 4 then
      if (← isNumberType args[0]!) || (← whnfR args[0]!).isConstOf ``Int then return false
      let some p' ← unfoldProjInst? p | return true
      return ← asksOwn p'.headBeta (deep - 1)
    let some p' ← open? p | return true
    asksOwn p' (deep - 1)
where
  ofValues (α : Expr) : MetaM Bool := do
    if (← isNumberType α) || [``String, ``ByteArray, ``Int].any (← whnfR α).isAppOf then return false
    if let some (c, i) ← onlyIn? α then return ← withLocalDeclD `x α fun x => do ofValues (← inferType (.proj c i x))
    isValueType α

mutual

/-- Work `e` out as far as it has to do with permissions, loading, choosing and calling. What comes back has the reader's placeholders for that, and no
steps left to do. `last` says that nothing comes after this: it's the function's answer. -/
partial def oneStep (e type : Expr) (last : Bool := false) : ReadM Found := do
  if (← get).called.contains (root e) then return { val := e }
  unless (← needed e type last) || (← isOpen e) do return { val := e }
  match e with
  | .letE _ _ v b _ =>
    let r ← goThrough v
    let isProof ← isProof r.val
    if isProof then addFact r.val
    match r.same? with
    | none => goThrough (b.instantiate1 (← apart r.val)) last
    | some h => next e (← swap v r.val h b) last
  | .proj c i s =>
    let r ← goThrough s
    match r.same? with
    | none => part e r.val i last
    | some h =>
      let f ← swap s r.val h (.proj c i (.bvar 0))
      follow e f last (part f.val r.val i last)
  | .app .. | .const .. =>
    let args := e.getAppArgs
    match e.getAppFn.consumeMData with
    | .lam _ _ b _ =>
      let r ← goThrough args[0]!
      let isProof ← isProof r.val
      if isProof then addFact r.val
      match r.same? with
      | none => goThrough (mkAppN (b.instantiate1 (← apart r.val)) args[1:]) last
      | some h => next e (← swap args[0]! r.val h (mkAppN b args[1:])) last
    | .letE n t v b d => goThrough (.letE n t v (mkAppN b args) d) last
    | .const f _ => known? e f args last
    | _ => oops e "I can't tell which function this is."
  | _ => oops e "I don't know what this does with its permissions."

/-- Does this decide something, and doesn't say yet what comes out? -/
partial def isOpen (e : Expr) : ReadM Bool := do
  if e.isFVar || isDecided e then return false
  let some q ← decides? (← inferType e) | return false
  asksOwn q

/-- `p` or `¬ p`, with the proof, by going through the function that decides it. -/
partial def settleBy (p inst : Expr) : ReadM (Bool × Expr) := do
  let f ← goThrough inst
  match f.val.getAppFnArgs with
  | (``Decidable.isTrue, #[_, h]) => return (true, h)
  | (``Decidable.isFalse, #[_, h]) => return (false, h)
  | (``Decidable.intro, #[_, b, h]) =>
    let (yes, h') ← settleBool b
    return (yes, mkApp4 (mkConst (if yes then ``reflects_yes else ``reflects_no)) p b h h')
  | _ => if ← asksOwn p then oops inst "I can't tell what this decides." else settle p

/-- What's asked in an `if`, with the function that decides it. -/
partial def settleIf (p inst : Expr) : ReadM (Bool × Expr) := do if ← asksOwn p then settleBy p inst else settle p

/-- A function that may ask for memory isn't worked out here, but in `ReadNew.lean`. -/
partial def goThrough (e : Expr) (last : Bool := false) : ReadM Found := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  -- Each step puts what it found in many places. If those aren't one and the same in memory, the next step goes through every copy.
  let e := if (← get).long then ShareCommon.shareCommon' e else e
  if let some w := (← get).waiting.find? (·.hole == e) then
    loadWaiting w
    return { val := e }
  let type ← instantiateMVars (← inferType e)
  if ← isNew e type then return { val := e }
  if last then if (← getLCtx).numIndices == (← read).names then (← read).mark.set (some { state := ← get, mctx := ← getMCtx, rest := e })
  oneStep e type last

/-- Go on with `f`, which is what `e` comes to so far. If that's the last thing, `oneWay` puts the two proofs together in the end. -/
partial def follow (e : Expr) (f : Found) (last : Bool) (more : ReadM Found) : ReadM Found := do
  if last then
    if let some h := f.same? then modify fun s => { s with frames := s.frames.push (e, f.val, h) }
    return ← more
  let r ← more
  return { r with same? := ← andThen e f.val r.val f.same? r.same? }

partial def next (e : Expr) (f : Found) (last : Bool) : ReadM Found :=
  follow e f last (goThrough f.val last)

/-- Work out some of the arguments first, one after the other. -/
partial def argsFirst (e : Expr) (which : Nat → Bool := fun _ => true) : ReadM Found := do
  let mut e' := e
  let mut same? : Option Expr := none
  for i in [0:e.getAppNumArgs] do
    unless which i do continue
    let args := e'.getAppArgs
    if ← isOpen args[i]! then continue
    let r ← goThrough args[i]!
    match r.same? with
    | none => e' := mkAppN e'.getAppFn (args.set! i r.val)
    | some h =>
      let f ← swap args[i]! r.val h (mkAppN e'.getAppFn (args.set! i (.bvar 0)))
      same? ← andThen e e' f.val same? f.same?
      e' := f.val
  return { val := e', same? }

/-- `field`, which is field `i` of something that has been worked out. A plain number like an address can stay as it is. -/
partial def part (field s : Expr) (i : Nat) (last : Bool) : ReadM Found := do
  let s ← whnfCore s
  if let some seen := (← get).seen.find? (·.val == s) then
    -- The bytes of a string are where the string is.
    if i == 0 && (← whnfR (← inferType s)).isConstOf ``String then return { val := mkApp (mkConst ``String.toByteArray) s }
    let some e ← projectCore? (← openSeen seen).1 i | oops s "I can't tell what's in here."
    return ← goThrough e last
  unless (← carries field) || (← isConstructorApp s) do return { val := field }
  let some e ← projectCore? s i | oops s "I can't tell what's in here."
  goThrough e last

/-- One of two ways to go on, once it's clear which. -/
partial def pick (e : Expr) (head : Nat) (rule : Name) (args : Array Expr) (way : Expr) (last : Bool) : ReadM Found := do
  let all := e.getAppArgs
  let us := e.getAppFn.constLevels!
  let old := mkAppN e.getAppFn all[:head]
  let f ← if all.size == head then pure { val := way.headBeta, same? := some (mkAppN (mkConst rule us) args) }
    else swap old way (mkAppN (mkConst rule us) args) (mkAppN (.bvar 0) all[head:])
  next e f last

/-- `p` or `¬ p`, with the proof. -/
partial def settle (p : Expr) : ReadM (Bool × Expr) := do
  let p := (← instantiateMVars p).consumeMData.headBeta
  match p.getAppFnArgs with
  | (``True, _) => return (true, mkConst ``True.intro)
  | (``False, _) => return (false, mkApp (mkConst ``id [0]) (mkConst ``False))
  | (``Not, #[q]) =>
    let (yes, h) ← settle q
    return if yes then (false, mkApp2 (mkConst ``not_not_intro) q h) else (true, h)
  | (``And, #[a, b]) =>
    let (yes, h) ← settle a
    unless yes do return (false, mkApp3 (mkConst ``and_no_left) a b h)
    let (yes, h') ← settle b
    return if yes then (true, mkApp4 (mkConst ``And.intro) a b h h') else (false, mkApp3 (mkConst ``and_no_right) a b h')
  | (``Or, #[a, b]) =>
    let (yes, h) ← settle a
    if yes then return (true, mkApp3 (mkConst ``Or.inl) a b h)
    let (yes, h') ← settle b
    return if yes then (true, mkApp3 (mkConst ``Or.inr) a b h') else (false, mkApp4 (mkConst ``or_neither) a b h h')
  | (``Ne, #[α, a, b]) => settle (not (mkApp3 (mkConst ``Eq p.getAppFn.constLevels!) α a b))
  | (``GT.gt, #[α, i, a, b]) => settle (mkApp4 (mkConst ``LT.lt p.getAppFn.constLevels!) α i b a)
  | (``GE.ge, #[α, i, a, b]) => settle (mkApp4 (mkConst ``LE.le p.getAppFn.constLevels!) α i b a)
  | (``LE.le, #[α, _, a, b]) =>
    let type ← whnfR α
    let rules? := if type.isConstOf ``Nat then some (``Nat.not_le, ``Nat.not_lt) else if type.isConstOf ``UInt64 then some (``UInt64.not_le, ``UInt64.not_lt)
      else if type.isConstOf ``USize then some (``USize.not_le, ``USize.not_lt) else if type.isConstOf ``UInt8 then some (``UInt8.not_le, ``UInt8.not_lt) else if isShortType type then let c := type.constName!; some (c ++ `not_le, c ++ `not_lt) else none
    let some (r, r') := rules? |
      if let some p' ← unfoldProjInst? p then return ← settle p'.headBeta
      oops p "So far I can only compare numbers."
    -- `a ≤ b` is the opposite of `b < a`.
    let (yes, h) ← settle (← mkAppM ``LT.lt #[b, a])
    if yes then return (false, ← across ``Iff.mpr (← mkAppOptM r #[some a, some b]) h)
    return (true, ← across ``Iff.mp (← mkAppOptM r' #[some b, some a]) h)
  | (``LT.lt, #[α, _, _, _]) =>
    -- For a type of somebody's own, like a place in a string, it's whatever they say that it means.
    if (← whnfR α).isConstOf ``Float || !(← isNumberType α) then if let some p' ← unfoldProjInst? p then return ← settle p'.headBeta
    compared false p
  | (``Eq, #[α, a, b]) =>
    if let some (q, is) ← bySize? p then
      let (yes, h) ← settle q
      return (yes, mkApp4 (mkConst (if yes then ``swap_yes else ``swap_no)) p q is h)
    if (← whnfR α).isConstOf ``Bool then
      if b.isConstOf ``true then
        let (yes, h) ← settleBool a
        return if yes then (true, h) else (false, mkApp2 (mkConst ``not_false) a h)
      let (yes, h) ← settleBool a
      let (yes', h') ← settle (mkApp3 (mkConst ``Eq [1]) α b (mkConst ``true))
      let as := mkApp3 (mkConst (if yes then ``same_bool else ``same_bool')) a b h
      let q := mkApp3 (mkConst ``Eq [1]) α b (mkConst ``true)
      return if yes then if yes' then (true, mkApp4 (mkConst ``swap_yes) p q as h') else (false, mkApp4 (mkConst ``swap_no) p q as h')
        else if yes' then (false, mkApp4 (mkConst ``swap_no) p (not q) as (mkApp2 (mkConst ``not_not_intro) q h')) else (true, mkApp4 (mkConst ``swap_yes) p (not q) as h')
    -- For strings and bytes, somebody has written a function that finds out.
    else if let some (find, rule) := (match (← whnfR α).getAppFn.constName? with
        | some ``String => some (``equalText, ``equalText_iff) | some ``ByteArray => some (``equalBytes, ``equalBytes_iff) | _ => none) then
      unless ((← read).backend.callee? (← getEnv) find).isSome do oops p "The code for this comes with LeanLean.Programs.Rows, so import that, or all of LeanLean."
      let (yes, h) ← settleBool (mkApp2 (mkConst find) a b)
      let q := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst find) a b) (mkConst ``true)
      let as := mkApp2 (mkConst rule) a b
      return if yes then (true, mkApp4 (mkConst ``swap_yes) p q as h) else (false, mkApp4 (mkConst ``swap_no) p q as (mkApp2 (mkConst ``not_false) (mkApp2 (mkConst find) a b) h))
    else if let some (c, i) ← onlyIn? α then
      -- Two of those are the same if the one thing in them is.
      let some field := (getStructureFields (← getEnv) c)[i]? | compared true p
      let get ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (← mkProjection z field)
      let q ← mkEq (get.beta #[a]) (get.beta #[b])
      let (yes, h) ← settle q
      if yes then return (true, mkApp3 (← onceBy α get) a b h)
      return (false, ← withLocalDeclD `h p fun h' => do mkLambdaFVars #[h'] (mkApp h (← mkExpectedTypeHint (← mkCongrArg get h') q)))
    else compared true p
  | _ =>
    let some p ← open? p | oops p "I can't tell how to find out if this is true."
    settle p
where
  compared (same : Bool) (p : Expr) : ReadM (Bool × Expr) := do
    let f ← argsFirst p (fun i => i + 2 ≥ p.getAppNumArgs)
    let args := f.val.getAppArgs
    let (yes, h) ← compare same f.val args[args.size - 2]! args[args.size - 1]!
    match f.same? with
    | none => return (yes, h)
    | some as => return (yes, mkApp4 (mkConst (if yes then ``swap_yes else ``swap_no)) p f.val as h)

/-- `b = true` or `b = false`, with the proof. -/
partial def settleBool (b : Expr) : ReadM (Bool × Expr) := do
  let b := (← instantiateMVars b).consumeMData.headBeta
  if let some yes := isLiteral b then return (yes, rflOf (mkConst ``Bool) b)
  match b.getAppFnArgs with
  | (``Decidable.decide, #[p, d]) =>
    let (yes, h) ← settleIf p d
    return (yes, mkApp3 (mkConst (if yes then ``decide_eq_true else ``decide_eq_false)) p d h)
  | (``and, #[x, y]) =>
    let (yes, h) ← settleBool x
    unless yes do return (false, mkApp3 (mkConst ``and_no) x y h)
    let (yes, h') ← settleBool y
    return if yes then (true, mkApp4 (mkConst ``and_yes) x y h h') else (false, mkApp3 (mkConst ``and_no') x y h')
  | (``or, #[x, y]) =>
    let (yes, h) ← settleBool x
    if yes then return (true, mkApp3 (mkConst ``or_yes) x y h)
    let (yes, h') ← settleBool y
    return if yes then (true, mkApp3 (mkConst ``or_yes') x y h') else (false, mkApp4 (mkConst ``or_no) x y h h')
  | (``Bool.not, #[x]) =>
    let (yes, h) ← settleBool x
    return (!yes, mkApp2 (mkConst (if yes then ``bang_no else ``bang_yes)) x h)
  | (``BEq.beq, #[_, _, x, y]) =>
    if ← isLawless b <||> asksOwn (← mkEq x y) then
      let some b' ← unfoldProjInst? b | oops b "I can't look into this function."
      return ← settleBool b'
    let (yes, h) ← settle (← mkEq x y)
    return (yes, ← across ``Iff.mpr (← mkAppOptM (if yes then ``beq_iff_eq else ``beq_eq_false_iff_ne) #[none, some (b.getArg! 1), none, some x, some y]) h)
  | (``Nat.ble, #[x, y]) =>
    -- `x + 1 ≤ y` is `x < y`, and `x + 1` may not fit in a register.
    let p := match x.getAppFnArgs with
      | (``Nat.succ, #[x]) => mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) x y
      | _ => mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) x y
    let (yes, h) ← settle p
    return (yes, mkApp3 (mkConst (if yes then ``ble_yes else ``ble_no)) x y h)
  | (``Nat.beq, #[x, y]) =>
    let (yes, h) ← settle (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) x y)
    return (yes, mkApp3 (mkConst (if yes then ``beq_yes else ``beq_no)) x y h)
  | (``bne, #[α, i, x, y]) =>
    if ← isLawless b <||> asksOwn (← mkEq x y) then return ← settleBool (mkApp (mkConst ``Bool.not) (mkApp4 (mkConst ``BEq.beq b.getAppFn.constLevels!) α i x y))
    let (yes, h) ← settle (← mkEq x y)
    return (!yes, ← across ``Iff.mpr (← mkAppOptM (if yes then ``bne_eq_false_iff_eq else ``bne_iff_ne) #[none, some (b.getArg! 1), none, some x, some y]) h)
  | _ =>
    let f ← goThrough b
    let (yes, h) ← if let some yes := isLiteral f.val then pure (yes, rflOf (mkConst ``Bool) f.val) else asked f.val
    return (yes, (← andThen b f.val (ofYes yes) f.same? (some h)).get!)
where
  /-- For `x == y`, Lean may not know that this is `x = y`. With `deriving BEq` on a type of names, it's a question about their numbers, and nobody has said yet that this comes to the same. Then what counts is how it's asked. -/
  isLawless (b : Expr) : ReadM Bool := do
    let (α, inst) := (b.getArg! 0, b.getArg! 1)
    return (← synthInstance? (mkApp2 (mkConst ``LawfulBEq [← getDecLevel α]) α inst)).isNone
  /-- The machine has it as 1 or 0. -/
  asked (b : Expr) : ReadM (Bool × Expr) := do
    let (n, is) ← bool b
    let prop ← instantiateMVars (← known (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true)))
    let (yes, h) ← ask { cond := .same n (.lit 0), prop, flip := true } (← glue ``is_no #[toExpr n, b, is])
    return (yes, if yes then h else mkApp2 (mkConst ``not_true) b h)

/-- A value that's known by its number has the proof with it that this is the number. That proof speaks of the whole cell that the number came from, and so of all the values that came out of it before, each with its own proof. So the value gets
a name, and what's known of it is its number. Otherwise all that speaks of it would be twice as long for each one of them. -/
partial def numberNamed (r : Found) : ReadM Found := do
  let v := r.val
  let (key, a, h) ← match v.getAppFnArgs with
    | (``boolBy, _) => do let (a, h) ← bool v; pure (ofBool, a, h)
    | (``Along.named, _) => do
      let (a, h) ← along v
      let u ← plainOf v
      pure ((fun z => toBits64 (mkApp u.appFn! z)), a, h)
    | _ => do
      let (a, h) ← choiceNumber v
      let n ← mkAppM ``Choice.which #[v]
      pure ((fun z => ofNat64 (mkApp n.appFn! z)), a, h)
  let v' ← stepNamed (← known v)
  addAlso (key v') a h
  -- The number is there, so nobody has to look into the name.
  modify fun s => { s with called := s.called.push v' }
  return { r with val := v' }

/-- What's in the pool after a store is what was in there before, with one place changed. That gets a name, because otherwise the tenth store in a row would say all ten of them. -/
partial def bytesNamed (r : Found) : ReadM Found := do
  let args := r.val.getAppArgs
  unless args.size == 3 do return r
  return { r with val := mkAppN r.val.getAppFn (args.set! 1 (← stepNamed (← known args[1]!))) }

/-- What a function with a name does. -/
partial def known? (e : Expr) (f : Name) (args : Array Expr) (last : Bool) : ReadM Found := do
  -- That's only a name for what the function still does, and its arguments are there already.
  if isRest f then if let some e' ← unfoldDefinition? e then
    modify ({ · with long := true })
    return ← goThrough e' last
  if let some e' ← default? e then return ← goThrough e' last
  -- `p + c`, for a place in a string and a letter: that's no number yet, but it says what it means.
  if let some (_, way) := pointWays.find? (·.1 == f) then
    let r ← argsFirst e
    let h := mkAppN (mkConst way) r.val.getAppArgs
    let some (_, _, val) := (← inferType h).eq? | oops e "I can't look into this function."
    return ← follow e r last (next r.val { val, same? := some h } last)
  if let some g := inLean? (← getEnv) f then
    let r ← argsFirst e
    let args := r.val.getAppArgs
    return ← follow e r last (next r.val { val := mkAppN (mkConst g) args, same? := some (mkAppN (← standsFor f g) args) } last)
  if args.size == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains f then if (← whnfR args[0]!).isConstOf ``Float then if let some e' ← unfoldProjInst? e then return ← goThrough e'.headBeta last
  if notYetPoints.contains f && ((← read).backend.callee? (← getEnv) f).isNone then
    if (← getConstInfo f) matches .opaqueInfo _ then oops e m!"'{f}' is C in Lean too, and Lean says nothing about what comes out of it. You can say what it does with a function of your own in Lean: lean_code {f} := …. Then the claim says that it goes by that."
    oops e m!"So far I can't do '{f}'. With numbers with a decimal point, I know + - * /, the square root, -x, |x|, < ≤ ==, isNaN, isFinite, isInf, minimum, maximum, toBits, ofBits, and whole numbers of up to 64 bits to decimal ones and back."
  if args.size == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].contains f then unless ← isNumberType args[2]! do if let some e' ← unfoldProjInst? e then return ← goThrough e'.headBeta last
  -- A number that Lean worked out when the value was made. It's in the cell, and it gets loaded from there.
  if let some v ← asksHidden? e then
    let put (x : Expr) := mkApp e.appFn! x
    if (← get).seen.any fun s => s.now?.any (·.1 == v) then
      let some c := v.getAppFn.constName? | oops e "I can't tell which constructor this is."
      -- By now it's been loaded.
      if (← hiddenIn c).contains f then return { val := e }
      return ← goThrough (← workedOut e) last
    let r ← goThrough v
    if let some h := r.same? then return ← next e (← swap v r.val h (put (.bvar 0))) last
    if let some s := (← get).seen.find? (·.val == r.val) then
      let (now, h) ← openSeen s
      return ← next (put r.val) (← swap r.val now h (put (.bvar 0))) last
    if let some (.ctorInfo c) := r.val.getAppFn.constName?.bind (← getEnv).find? then
      let _ := c
      return ← goThrough (← workedOut (put r.val)) last
    oops e "Lean works this out when it makes a value, and so far I can only load it from one that's there already."
  -- The rest of what Lean keeps in its own values comes from its own C.
  if f == ``byItself && args.size == 2 then return ← goThrough args[1]! last
  if f == ``Expr.mkData || f == ``Level.mkData then
    let (val, same) ← fromC e
    return ← next e { val, same? := some same } last
  if f == ``cannot then oops e "Lean itself stops the whole program when this number gets too large, so there's no answer then:"
  match f, args with
  | ``Permission.cut, #[_, c, own, a, h] =>
    let own ← permission own
    let i ← line own
    account ``Ledger.cut #[toExpr ((← get).spot i), c, isThere c, a, h]
    crossOff i
    let both := mkAppN e.getAppFn #[boxBits, c, own, a, h]
    let rest ← mkAppM ``Erased.mk #[← mkAppM ``Piece.without #[← mkAppM ``Erased.out #[c], ← mkAppM ``Erased.out #[a]]]
    return { val := ← mkAppM ``Prod.mk #[← addToken (.proj ``Prod 0 both) a, ← addToken (.proj ``Prod 1 both) rest] }
  | ``Permission.join, #[_, a, b, own, own', h] =>
    let own ← permission own
    let own' ← permission own'
    let i ← line own
    crossOff i
    let j ← line own'
    modify fun s => { s with tokens := s.tokens.modify i fun t => { t with live := true } }
    account ``Ledger.join #[toExpr ((← get).spot i), toExpr ((← get).spotWithout i j), a, b, isThere a, isThere b]
    crossOff i; crossOff j
    let piece ← mkAppM ``Erased.mk #[← mkAppM ``Piece.join #[← mkAppM ``Erased.out #[a], ← mkAppM ``Erased.out #[b]]]
    return { val := ← addToken (mkAppN e.getAppFn #[boxBits, a, b, own, own', h]) piece }
  | ``Permission.as, #[_, c, own, d, h] =>
    let own ← permission own
    let i ← line own
    account ``Ledger.as #[toExpr ((← get).spot i), c, isThere c, d, h]
    crossOff i
    return { val := ← addToken (mkAppN e.getAppFn #[boxBits, c, own, d, h]) d }
  | ``noted, #[w] =>
    let r ← goThrough w
    if let some h := r.same? then return ← next e (← swap w r.val h (mkApp (mkConst ``noted) (.bvar 0))) last
    return { val := ← note r.val do lending #[] (heldList (← get).tokens) }
  | ``twoBytes, bytes | ``fourBytes, bytes =>
    let r ← argsFirst e
    if let some h := r.same? then return ← next e { val := r.val, same? := h } last
    let (n, is, whole) ← joinBytes (← r.val.getAppArgs.mapM fun b => do return (b, ← u8 b))
    let c := if bytes.size == 2 then ``UInt16.toNat else ``UInt32.toNat
    let (looks, can) ← lending #[] (heldList (← get).tokens)
    let (k, hole) ← keepNow n whole (fun x => ofNat64 (mkApp (mkConst c) x)) is looks can
    let x := ofNat64 (mkApp (mkConst c) hole)
    let (a, h) ← gotWord k x
    addAlso x a h
    return { val := hole }
  | ``Ptr.readIn, #[_, α, inst, p, x, c, own, h] =>
    let eight ← howMany e α inst "load"
    let own ← permission own
    return { val := ← load own p x c h (mkAppN e.getAppFn #[boxBits, α, inst, p, x, c, own, h]) eight }
  | ``Ptr.write, #[_, α, inst, p, x, own, y] =>
    let eight ← howMany e α inst "store"
    let own ← permission own
    let r ← goThrough y
    if let some h := r.same? then
      return ← next e (← swap y r.val h (mkAppN e.getAppFn #[boxBits, α, inst, p, x, own, .bvar 0])) last
    let y := r.val
    let i ← line own
    let holds (v : Expr) := do mkAppM ``Erased.mk #[mkAppN (sized ``Ptr.holds) #[α, inst, p, ← mkAppM ``Erased.out #[v]]]
    account (if eight then ``Ledger.writeWord else ``Ledger.write) #[toExpr ((← get).spot i), p, ← mkAppM ``Erased.out #[x], isThere (← holds x), y]
    crossOff i
    let at_ := addrOf α p
    let bits := if eight then toBits64 y else toBits8 y
    let (to, is) ← place eight at_
    let (value, is') ← if eight then u64 y else low y
    let act := mkApp2 (sized (if eight then ``Act.putWord else ``Act.put)) at_ bits
    let does ← glue (if eight then ``storeWord_does else ``store_does) #[toExpr value, mkNatLit (← get).gotten.size, toExpr to, at_, bits, is, is']
    addAct act
    modify fun s => { s with backs := s.backs.push (some (mkConst ``True.intro)), events := s.events.push (if eight then .step (.storeWord to value) act does .storeWord else .step (.store to value) act does .store) }
    return { val := ← addToken (mkAppN e.getAppFn #[boxBits, α, inst, p, x, own, y]) (← holds (← mkAppM ``Erased.mk #[y])) }
  | ``Array.size, #[_, _] | ``ByteArray.size, #[_] | ``String.length, #[_] =>
    let r ← argsFirst e
    sizeOfRow r.val
    return r
  | ``Array.getInternal, #[_, _, _, _] | ``ByteArray.get, #[_, _, _] =>
    let r ← argsFirst e
    return { r with val := ← itemOfRow r.val }
  | ``ByteArray.get!, #[b, i] =>
    let same := mkApp2 (mkConst ``byte_or_default) b i
    return ← next e { val := (← instantiateMVars (← inferType same)).appArg!, same? := some same } last
  | ``Array.foldl, #[_, _, f, _, xs, start, stop] => if (← literal? start) == some 0 && stop.isAppOf ``Array.size && stop.appArg! == xs then
    return ← overRow e xs fun e xs => mkAppM ``foldl_is_for #[f, e.getArg! 3, xs]
  | ``Array.any, #[_, xs, p, start, stop] => if (← literal? start) == some 0 && stop.isAppOf ``Array.size && stop.appArg! == xs then
    return ← overRow e xs fun _ xs => mkAppM ``any_is_for #[p, xs]
  | ``Array.all, #[_, xs, p, start, stop] => if (← literal? start) == some 0 && stop.isAppOf ``Array.size && stop.appArg! == xs then
    return ← overRow e xs fun _ xs => mkAppM ``all_is_for #[p, xs]
  -- First the question whether there's something, and only then where.
  | ``decidableGetElem?, _ => if let some e' ← unfoldDefinition? e then return ← goThrough e'.headBeta last
  -- An address that's as wide as a register is the same number there.
  | ``BitVec.setWidth, #[m, k, x] =>
    let x' ← sameWidth (mkApp3 (mkConst ``BitVec.setWidth) m k x)
    return ← if x' == x then goThrough x last else argsFirst e
  -- Arithmetic: only the parts can have something to do in them.
  | ``HAdd.hAdd, _ | ``UInt64.toBitVec, _ | ``UInt8.toBitVec, _ | ``UInt8.toUInt64, _ | ``UInt64.toNat, _ | ``UInt8.toNat, _ | ``UInt64.toUInt8, _
  | ``BitVec.toNat, _ | ``Nat.succ, _ | ``BitVec.ofNat, _ | ``UInt64.ofNat, _ | ``UInt8.ofNat, _ | ``Nat.toUInt64, _ | ``Nat.toUInt8, _ | ``Nat.add, _ | ``UInt64.add, _
  | ``UInt32.toNat, _ | ``UInt16.toNat, _ | ``Char.toNat, _ | ``UInt32.toUInt64, _ | ``UInt32.toUInt16, _ | ``UInt32.toUInt8, _ | ``UInt16.toUInt64, _ | ``UInt16.toUInt32, _ | ``UInt16.toUInt8, _ | ``UInt8.toUInt32, _ | ``UInt8.toUInt16, _
  | ``UInt64.toUInt32, _ | ``UInt64.toUInt16, _ | ``UInt32.ofNat, _ | ``UInt16.ofNat, _ | ``Nat.toUInt32, _ | ``Nat.toUInt16, _ | ``UInt32.add, _ | ``UInt32.sub, _ | ``UInt16.add, _ | ``UInt16.sub, _
  | ``UInt8.add, _ | ``UInt64.sub, _ | ``UInt8.sub, _ | ``Bool.toUInt64, _ | ``Bool.toNat, _ | ``Choice.which, _ | ``Along.plain, _ | ``USize.toUInt64, _ | ``Float.toBits, _ | ``Float.ofBits, _ | ``Float.neg, _ | ``Float.abs, _ => return ← argsFirst e
  -- The number of a name says which one it is.
  | ``Choice.named, _ | ``Along.named, _ => return ← numberNamed (← argsFirst e (· == 2))
  | ``boolBy, _ => return ← numberNamed (← argsFirst e (· == 0))
  | ``HShiftLeft.hShiftLeft, #[α, _, _, _, _, _] | ``HShiftRight.hShiftRight, #[α, _, _, _, _, _] | ``Nat.shiftRight, #[α, _] =>
    let r ← argsFirst e
    let nat := f == ``Nat.shiftRight || (← whnfR α).isConstOf ``Nat
    unless nat || (← whnfR α).isAppOf ``BitVec do return r
    -- Bits can move by more than there are, and then nothing is left of them. A chip doesn't do that by itself. So unless it's clear that this doesn't happen, there are two ways to go on.
    let args := r.val.getAppArgs
    let (a, n) := (args[args.size - 2]!, args[args.size - 1]!)
    -- How far can be another `BitVec`.
    if let some w := (← whnfR (← inferType n)).app1? ``BitVec then return ← next e { r with val := ← mkAppM f #[a, mkApp2 (mkConst ``BitVec.toNat) w n] } last
    let lt ← mkAppM ``LT.lt #[n, mkNatLit 64]
    -- To the left, a `Nat` grows. No register can hold that, so there's nothing to choose.
    if (nat && f == ``HShiftLeft.hShiftLeft) || (← prove? lt).isSome then return r
    let (yes, h) ← settle lt
    if yes then return r
    let zero ← if nat then pure (mkNatLit 0) else mkAppOptM ``OfNat.ofNat #[← inferType a, mkRawNatLit 0, none]
    let gone ← if nat then pure (mkAppN (mkConst ``gone_nat) #[a, n, h, ← fits a]) else pure (mkAppN (mkConst (if f == ``HShiftLeft.hShiftLeft then ``gone_left else ``gone_right)) #[a, n, h])
    return { val := zero, same? := ← andThen e r.val zero r.same? (some gone) }
  | ``OfNat.ofNat, _ => return { val := e }
  -- A letter that's written in the program.
  | ``Char.ofNat, #[n] =>
    if (← literal? n).isSome then return { val := e }
    return ← next e { val := mkApp (mkConst ``letterOf) n, same? := some (mkApp (mkConst ``letterOf_is) n) } last
  | ``String.Pos.Raw.get, _ | ``String.Pos.Raw.get', _ | ``String.Pos.Raw.get!, _ | ``String.Pos.Raw.get?, _ | ``String.decodeChar, _ | ``String.front, _ | ``String.front?, _ => if let some (e', h) ← letterWay? e then
    unless ((← read).backend.callee? (← getEnv) ``letterAt).isSome do oops e "The code for this comes with LeanLean.Programs.Rows, so import that, or all of LeanLean."
    return ← next e { val := e', same? := some h } last
  | ``Char.val, #[_] => return ← argsFirst e
  | ``HSub.hSub, #[α, _, _, _, _, _] | ``Nat.sub, #[α, _] =>
    let r ← argsFirst e
    unless f == ``Nat.sub || (← whnfR α).isConstOf ``Nat do return r
    -- In Lean, a `Nat` never goes below 0. So unless it's clear that this doesn't, there are two ways to go on.
    let args := r.val.getAppArgs
    let (a, b) := (args[args.size - 2]!, args[args.size - 1]!)
    let le ← mkAppM ``LE.le #[b, a]
    if (← prove? le).isSome then return r
    let (yes, h) ← settle le
    if yes then return r
    let zero := mkNatLit 0
    return { val := zero, same? := ← andThen e r.val zero r.same? (some (mkApp3 (mkConst ``no_less) a b h)) }
  -- 2 ^ n is a 1 that moves up by n places. For other powers, there's no instruction.
  | ``HPow.hPow, #[α, _, _, _, b, n] =>
    unless (← whnfR α).isConstOf ``Nat && (← literal? b) == some 2 && (← literal? n).isNone do return ← argsFirst e
    let val := mkApp6 (mkConst ``HShiftLeft.hShiftLeft [0, 0, 0]) α α α (← synthInstance (mkApp3 (mkConst ``HShiftLeft [0, 0, 0]) α α α)) (mkNatLit 1) n
    return ← next e { val, same? := some (mkApp (mkConst ``two_pow) n) } last
  | ``and, #[x, y] =>
    let (yes, h) ← settleBool x
    unless yes do return { val := ofYes false, same? := some (mkApp3 (mkConst ``and_no) x y h) }
    return ← next e { val := y, same? := some (mkApp3 (mkConst ``and_go) x y h) } last
  | ``or, #[x, y] =>
    let (yes, h) ← settleBool x
    if yes then return { val := ofYes true, same? := some (mkApp3 (mkConst ``or_yes) x y h) }
    return ← next e { val := y, same? := some (mkApp3 (mkConst ``or_go) x y h) } last
  | ``Bool.not, _ | ``BEq.beq, _ | ``bne, _ | ``Decidable.decide, _ | ``Nat.ble, _ | ``Nat.beq, _ =>
    if (← whnfR (← inferType e)).isConstOf ``Bool then
      let (yes, h) ← settleBool e
      return { val := ofYes yes, same? := h }
  | _, _ => pure ()
  if arithmetic.contains f || onUSize f then return ← argsFirst e
  if let .str c "ctorIdx" := f then if ← isChoice c then return ← argsFirst e (· + 1 == args.size)
  let n := args.size
  if f == ``ite && n ≥ 5 then
    let (yes, h) ← settleIf args[1]! args[2]!
    return ← pick e 5 (if yes then ``ite_yes else ``ite_no) #[args[1]!, args[2]!, args[0]!, args[3]!, args[4]!, h] (if yes then args[3]! else args[4]!) last
  if f == ``dite && n ≥ 5 then
    let (yes, h) ← settleIf args[1]! args[2]!
    return ← pick e 5 (if yes then ``dite_yes else ``dite_no) #[args[1]!, args[2]!, args[0]!, args[3]!, args[4]!, h] (mkApp (if yes then args[3]! else args[4]!) h) last
  if f == ``cond && n ≥ 4 then
    let (yes, h) ← settleBool args[1]!
    return ← pick e 4 (if yes then ``cond_yes else ``cond_no) #[args[0]!, args[1]!, args[2]!, args[3]!, h] (if yes then args[2]! else args[3]!) last
  if (f == ``Eq.ndrec_symm || f == ``Eq.ndrec || f == ``Eq.rec) && n ≥ 6 then
    -- Lean puts this in when it knows more about a number than before. The value stays the same.
    let old := mkAppN e.getAppFn args[:6]
    let .lam _ _ β _ := args[2]! | oops e "I can't look into this."
    let β := (if f == ``Eq.rec then β.bindingBody! else β).headBeta
    if β.hasLooseBVars && n == 6 then if let (some p, some q) := (← decides? (← inferType args[3]!), ← decides? (← inferType e)) then
      -- Both are about the same thing, and only the proof is another one.
      let (yes, h) ← settleBy p args[3]!
      let about ← lambdaTelescope args[2]! fun zs _ => do
        let some p ← decides? ((args[2]!.beta zs)) | oops e "I can't look into this."
        mkLambdaFVars zs (if yes then p else not p)
      let h := mkAppN (mkConst f (.zero :: e.getAppFn.constLevels!.drop 1)) ((args.set! 2 about).set! 3 h)
      let val := mkApp2 (mkConst (if yes then ``Decidable.isTrue else ``Decidable.isFalse)) q h
      return { val, same? := some (← mkAppOptM ``Subsingleton.elim #[none, none, some e, some val]) }
    if β.hasLooseBVars then oops e "So far I can't match on a number when something else depends on it."
    let (m, h) := (args[3]!, args[5]!)
    let [u, v] := e.getAppFn.constLevels! | oops e "I can't look into this."
    let rule := if f == ``Eq.ndrec_symm then ``ndrec_same else if f == ``Eq.ndrec then ``ndrec_same' else ``rec_same
    let same := mkAppN (mkConst rule [v, u]) #[args[0]!, β, args[1]!, args[4]!, m, h]
    let f ← if n == 6 then pure { val := m, same? := some same } else swap old m same (mkAppN (.bvar 0) args[6:])
    return ← next e f last
  if f == ``ForIn.forIn && n ≥ 2 then if (← whnfR args[1]!).isConstOf ``Lean.Loop then
    throwError "Nobody has proved that this `while` or `repeat` ends. The claim about such a loop comes with LeanLean.Compiler.Within, so import that, or all of LeanLean."
  if f == ``ForIn'.forIn' && n == 9 then
    if (← whnfR args[1]!).isAppOf ``Array then return ← overRow e args[6]! fun e xs => mkAppM ``for_in_array #[xs, e.getArg! 7, e.getArg! 8]
    return ← next e (← forLoop e args) last
  if f == ``ForIn.forIn && n == 8 then if (← whnfR args[1]!).isConstOf ``ByteArray then
    return ← overRow e args[5]! fun e b => mkAppM ``for_in_bytes #[b, e.getArg! 6, e.getArg! 7]
  -- What it decides speaks of its arguments, so when one of those gets worked out, the question changes with it.
  if ![``ite, ``dite, ``Eq.ndrec, ``Eq.ndrec_symm, ``Eq.rec, ``Decidable.intro].contains f then if ← isOpen e then
    let m? ← matchMatcherApp? e (alsoCasesOn := true)
    let which (i : Nat) : Bool := match m? with | some m => m.params.size + 1 ≤ i && i < m.params.size + 1 + m.discrs.size | none => true
    for v in args, i in [0:args.size] do
      unless which i do continue
      if (← isProof v) || (← isOpen v) || (← inferType v).isSort then continue
      let r ← goThrough v
      if r.same?.isNone && r.val == v then continue
      let there := mkLambda `t .default (← inferType v) (← kabstract e v)
      let some h := r.same? | return ← next e { val := there.beta #[r.val] } last
      if let some f ← sameQuestion e v r.val h fun _ => return there.beta #[r.val] then return f
      return ← next e (← swap v r.val h there.bindingBody!) last
  if ← isCalled f then
    -- What decides something has code that gives a `Bool`.
    if let some q ← decides? (← inferType e) then
      let (yes, h) ← settleBool (mkAppN (mkConst (decidedName f (← read).backend.names) e.getAppFn.constLevels!) args)
      let val := mkApp2 (mkConst (if yes then ``Decidable.isTrue else ``Decidable.isFalse)) q (mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) q e h)
      return { val, same? := some (← mkAppOptM ``Subsingleton.elim #[none, none, some e, some val]) }
    let r ← argsFirst e
    return ← follow e r last do call r.val f (← afterSize f r.val.getAppArgs) last
  if privateToUserName f == `LeanLean.Permission.mk then oops e "This makes up a permission out of nothing."
  if (f == ``False.elim || f == ``False.rec) && n ≥ 2 then
    -- Nobody ever gets here, so it doesn't matter what the answer is.
    let α ← inferType e
    let zero ← if ← isNumber e then if (← whnfR α).isConstOf ``Bool then pure (mkConst ``false) else mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 0, none]
      else oops e "The function never gets here, but so far I need a number to put in this place."
    return { val := zero, same? := mkApp2 (mkConst ``False.elim [0]) (← mkEq e zero) args[1]! }
  if let some (.ctorInfo _) := (← getEnv).find? f then
    -- Is this put together again from the parts of a value that's there already? Then that's the one.
    for s in (← get).seen do if let some (now, same) := s.now? then if now == e then return { val := s.val, same? := ← mkEqSymm same }
    if f == `LeanLean.Pool.mk then return ← bytesNamed (← argsFirst e)
    return ← argsFirst e
  if let some info ← getProjectionFnInfo? f then
    if !info.fromClass && n > info.numParams then
      let k := info.numParams
      let r ← argsFirst e (· == k)
      let args := r.val.getAppArgs
      if last && n == k + 1 then return ← follow e r last (part r.val args[k]! info.i last)
      let field ← part (mkAppN e.getAppFn args[:k + 1]) args[k]! info.i false
      let there := mkAppN field.val args[k + 1:]
      let f ← match field.same? with
        | none => pure { val := there }
        | some h => swap (mkAppN e.getAppFn args[:k + 1]) field.val h (mkAppN (.bvar 0) args[k + 1:])
      let same? ← andThen e r.val f.val r.same? f.same?
      return ← if n == k + 1 then pure { val := f.val, same? } else next e { val := f.val, same? } last
  if let some e' ← unfoldProjInst? e then return ← goThrough e' last
  if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
    let from_ := m.params.size + 1
    -- A `match` on what a function decided: first it has to be clear what that was.
    for i in [from_:from_ + m.discrs.size] do
      let d := e.getArg! i
      let some p ← decides? (← inferType d) | continue
      if isDecided d then continue
      let (yes, h) ← settleIf p d
      let new := mkApp2 (mkConst (if yes then ``Decidable.isTrue else ``Decidable.isFalse)) p h
      return ← next e (← swap d new (← mkAppOptM ``Subsingleton.elim #[none, none, some d, some new]) (mkAppN e.getAppFn (args.set! i (.bvar 0)))) last
    let r ← argsFirst e fun i => from_ ≤ i && i < from_ + m.discrs.size
    let e' := r.val
    let there? ← if (← getMatcherInfo? f).isSome then
        match ← reduceMatcher? e' with | .reduced e'' => pure (some e'') | _ => pure none
      else iota? e' from_
    return ← follow e r last do
      if let some e'' := there? then goThrough e'' last
      else if (← getMatcherInfo? f).isSome then
        let some e'' ← delta? e' | oops e "I can't look into this."
        goThrough e'' last
      else
        let v := e'.getAppArgs[from_]!
        let (new, h) ← whichOne e v
        let there := mkAppN e'.getAppFn (e'.getAppArgs.set! from_ new)
        if let some f ← sameQuestion e' v new h fun _ => do
          let some e'' ← iota? there from_ | oops e "I can't look into this."
          return e'' then return { f with same? := ← andThen e e' f.val r.same? f.same? }
        let f ← swap v new h (mkAppN e'.getAppFn (e'.getAppArgs.set! from_ (.bvar 0)))
        let some e'' ← iota? f.val from_ | oops e "I can't look into this."
        next e' { f with val := e'' } last
  if let some info ← getSparseCasesOnInfo f then if n ≥ info.arity then
    -- Some of the constructors have a way of their own, and all the others go the same way.
    let at_ := info.majorPos
    let r ← argsFirst e (· == at_)
    let args := r.val.getAppArgs
    return ← follow e r last do match ← sparse? info r.val with
      | some e' => goThrough e' last
      | none => do
        let (new, h) ← whichOne e args[at_]!
        let (v, last') := (args[at_]!, info.arity - 1)
        if ← isOpen r.val then oops e "So far I can't decide something with a `match` that has a case for all the others."
        let type ← inferType v
        let .forallE _ d _ _ ← whnfR (← inferType args[last']!) | oops e "I can't look into this."
        let P := mkLambda `t .default type (d.abstract #[v])
        let β ← inferType r.val
        let F ← withLocalDeclD `t type fun t => do withLocalDeclD `other (.forallE `h (P.beta #[t]) β .default) fun o => do
          mkLambdaFVars #[t, o] (mkAppN r.val.getAppFn ((args.set! at_ t).set! last' o))
        unless ← isTypeCorrect F do oops e "So far I can't do this when a type depends on it."
        let same := mkAppN (mkConst ``same_other [← getLevel type, ← getLevel β]) #[type, β, P, F, v, new, h, args[last']!]
        let some (_, _, now) := (← inferType same).eq? | oops e "I can't look into this."
        let some e' ← sparse? info now.headBeta | oops e "I can't look into this."
        next r.val { val := e', same? := some same } last
  if notYet.contains f then oops e onlyKnow
  -- Any other function: first its arguments, then what it does with them.
  if ← callsItself f then oops e "This function calls itself, and so far I can't do that on this kind of computer."
  let r ← argsFirst e
  let some e' ← unfoldDefinition? r.val |
    if let some (e', same) ← unlocked? r.val then return ← next e { val := e', same? := ← andThen e r.val e' r.same? (some same) } last
    if ← isNumber e then oops e onlyKnow
    oops e "I can't look into this function."
  follow e r last (goThrough e' last)
where
  /-- Go on with the right case, if it's clear which one that is. `at_` is the place of what the cases are about. -/
  iota? (e : Expr) (at_ : Nat) : ReadM (Option Expr) := do
    let args := e.getAppArgs
    let v ← whnfCore args[at_]!
    let go (which : Nat) (fields : Array Expr) (all : Nat) : Option Expr := some ((mkAppN args[at_ + 1 + which]! (fields ++ args[at_ + 1 + all:])).headBeta)
    let .const c _ := (← whnf (← inferType v)).getAppFn | return none
    let some (.inductInfo info) := (← getEnv).find? c | return none
    if let some (ctor, fields) ← constructorApp'? v then return go ctor.cidx fields[ctor.numParams:] info.numCtors
    if (← get).seen.any (·.val == v) then return none
    -- There's only one way to make a structure.
    let some s := getStructureInfo? (← getEnv) c | return none
    return go 0 ((Array.range s.fieldNames.size).map fun i => .proj c i v) 1
  /-- This decides something about `v`, and `v` is `new`. What comes next decides the same about `new`. -/
  sameQuestion (e v new h : Expr) (now : Unit → ReadM Expr) : ReadM (Option Found) := do
    let some q ← decides? (← instantiateMVars (← inferType e)) | return none
    let type ← inferType v
    let C := mkLambda `t .default type (← kabstract q v)
    unless C.bindingBody!.hasLooseBVars do return none
    let (yes, h') ← settleBy (C.beta #[new]) (← now ())
    let D := if yes then C else mkLambda `t .default type (not C.bindingBody!)
    let h' := mkAppN (mkConst ``back_to [← getLevel type]) #[type, D, v, new, h, h']
    let val := mkApp2 (mkConst (if yes then ``Decidable.isTrue else ``Decidable.isFalse)) q h'
    return some { val, same? := some (← mkAppOptM ``Subsingleton.elim #[none, none, some e, some val]) }
  /-- The same for `casesOn` with only some of the constructors. -/
  sparse? (info : SparseCasesOnInfo) (e : Expr) : ReadM (Option Expr) := do
    let args := e.getAppArgs
    let some (ctor, fields) ← constructorApp'? (← whnfCore args[info.majorPos]!) | return none
    let more := args[info.arity:].toArray
    let first := info.majorPos + 1
    if let some i := info.insterestingCtors.idxOf? ctor.name then return some (mkAppN args[first + i]! (fields[ctor.numParams:].toArray ++ more)).headBeta
    let other ← mkHasNotBitProof (mkRawNatLit ctor.cidx) (← info.insterestingCtors.mapM fun c => return (← getConstInfoCtor c).cidx)
    return some (mkAppN args[info.arity - 1]! (#[other] ++ more)).headBeta
  /-- Which constructor made `v`, with the proof. This is for when there are several ways to go on. -/
  whichOne (e v : Expr) : ReadM (Expr × Expr) := do
    let type := (← whnfR (← inferType v)).getAppFn
    if type.isConstOf ``Nat then
      let (yes, h) ← settle (← mkEq v (mkNatLit 0))
      let less ← mkAppM ``HSub.hSub #[v, mkNatLit 1]
      return if yes then (mkConst ``Nat.zero, h) else (mkApp (mkConst ``Nat.succ) less, mkApp2 (mkConst ``before_it) v h)
    if type.isConstOf ``Bool then
      let (yes, h) ← settleBool v
      return (ofYes yes, h)
    if let some seen := (← get).seen.find? (·.val == v) then return ← openSeen seen
    if ← isChoiceType (← inferType v) then return ← openChoice v
    oops e "So far I can't choose between two ways to go on here."
  /-- Something that goes through the whole array `xs`. `rule` proves that it's a loop that counts. First it has to be clear which array that is, because otherwise the loop would find it out again in each turn. -/
  overRow (e xs : Expr) (rule : Expr → Expr → MetaM Expr) : ReadM Found := do
    let r ← goThrough xs
    let there ← match r.same? with
      | none => pure { val := e.replace fun x => if x == xs then some r.val else none }
      | some h => swap xs r.val h (← kabstract e xs)
    let same ← rule there.val r.val
    let some (_, _, loop) := (← inferType same).eq? | oops e "I can't look into this loop."
    follow e there last (next there.val { val := loop, same? := some same } last)
  permission (own : Expr) : ReadM Expr := do
    let r ← goThrough own
    if r.same?.isSome then oops own "So far I can't choose between two permissions here."
    return r.val

/-- `for i in [a:b] do …`, or `for i in [a:b:s] do …`. That's a call of a function that calls itself, so this makes that function and compiles it. It gets everything that the loop looks at,
and then where the loop is and what it has by now. -/
partial def forLoop (e : Expr) (args : Array Expr) : ReadM Found := do
  let r ← read
  unless (← whnfR args[0]!).isConstOf ``Id do
    let m ← whnfR args[0]!
    unless m.isLambda || m.isAppOf ``Id do oops e "So far I can only do a loop in a plain `Id.run do`."
  let range ← whnfCore args[6]!
  -- `step?` is the size of a step and the proof that it isn't 0, for a loop that doesn't go up by one.
  let (start, stop, step?, rules) ← match range.getAppFnArgs with
    | (``Std.Legacy.Range.mk, #[start, stop, step, pos]) =>
      if (← literal? step) == some 1 then pure (start, stop, none, (``for_is_turns, ``for_in_is_turns))
      else pure (start, stop, some (step, pos), (``for_is_turns_by, ``for_in_is_turns_by))
    | (``Std.Rco.mk, #[α, start, stop]) =>
      unless (← whnfR α).isConstOf ``Nat do oops e "So far a loop can only count with a Nat."
      pure (start, stop, none, (``for_is_turns', ``for_in_is_turns'))
    | _ => oops args[6]! "So far I only know loops like `for i in [a:b]`, `for i in a...b` and `for x in xs` with an array. For anything else, write a function that calls itself."
  let β := args[5]!
  let us := args[7]!
  unless (← inferType β) == .sort 1 do oops e "So far a loop can only keep simple things."
  let body ← instantiateMVars args[8]!
  -- Everything that the loop has from outside: arguments as they came in, and numbers that the function got on the way.
  let opened := (← get).opened
  let back (e : Expr) : Expr := e.replace fun x => opened.findSome? fun (o, x') => if x == o then some x' else none
  let body := back body
  let (lower, upper) := (back start, back stop)
  let steps := match step? with | none => #[] | some (step, pos) => #[step, pos]
  let given := steps.map back
  let holes := (← get).holes.filter fun (h, _) => (#[body, lower, upper] ++ given).any fun e => (e.find? (· == h)).isSome
  for (h, _) in holes do
    unless (← isNumber h) || (← get).seen.any (·.val == h) do oops e "So far a loop can't look at memory that the function changed before."
  let types ← holes.mapM fun (h, _) => do return (`x, ← inferType h)
  withLocalDeclsDND types fun xs => do
    let without (e : Expr) : Expr := e.replace fun x => holes.findIdx? (·.1 == x) |>.map (xs[·]!)
    let (body, lower, upper, given) := (without body, without lower, without upper, given.map without)
    let bodyFor ← forallBoundedTelescope (← inferType body) (some 3) fun ys _ => do
      let #[i, h, now] := ys | oops e "I can't look into this loop."
      let b := Expr.headBeta (← Core.betaReduce (body.beta ys))
      -- Does it use that `i` is in there?
      if mentions h b then return none else return some (← mkLambdaFVars #[i, now] b)
    let (rule, turn, fixed) ← match bodyFor with
      | some turn => pure (rules.1, turn, false)
      | none => do
        if (lower.hasExprMVar || upper.hasExprMVar) then oops e "So far, in a loop that knows where `i` is, the start and the end have to be known from the beginning."
        let same := mkAppN (mkConst rules.2) (#[β, lower, upper] ++ given ++ #[us, body])
        let some (_, _, rhs) := (← inferType same).eq? | oops e "I can't look into this loop."
        pure (rules.2, rhs.getArg! (3 + given.size), true)
    let nat := mkConst ``Nat
    let loopFn := if step?.isNone then if fixed then ``turnsIn else ``turns else if fixed then ``turnsInBy else ``turnsBy
    -- A step that's only known when the program runs is an argument, like the end. The proof that it isn't 0 comes along, because without it nobody can see that the loop ends.
    let asks ← given[0]?.toList.anyM fun step => return (← literal? step).isNone
    let withStep (k : Array Expr → Array Expr → ReadM (Expr × Expr)) : ReadM (Expr × Expr) := do
      let positive (step : Expr) : MetaM Expr := mkAppM ``LT.lt #[mkNatLit 0, step]
      if !asks then k given #[]
      else if fixed then withLocalDeclD `pos (← positive given[0]!) fun pos => k #[given[0]!, pos] #[pos]
      else withLocalDeclD `step nat fun step => do withLocalDeclD `pos (← positive step) fun pos => k #[step, pos] #[step, pos]
    -- What it needs, with everything that this depends on.
    let mut need := collectFVars {} (mkAppN turn ((if fixed then #[lower, upper] else #[]) ++ if fixed || !asks then given else #[]))
    let mut k := 0
    while k < need.fvarIds.size do
      need := collectFVars need (← instantiateMVars (← need.fvarIds[k]!.getType))
      k := k + 1
    let lctx ← getLCtx
    let captured := (need.fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
    let mark (x type : Expr) : ReadM Expr := do return if (← carries x) || (← isValueType type) then mkAnnotation `borrowed type else type
    let (value, type) ← withLocalDeclD `stop nat fun stopV => withStep fun byV byOwn => withLocalDeclD `i nat fun i => do
      let from_ ← if !fixed then pure (mkConst ``True) else match byV with
        | #[step, _] => do
          let away ← mkAppM ``HMod.hMod #[← mkAppM ``HSub.hSub #[i, lower], step]
          pure <| mkAnd (← mkAppM ``LE.le #[lower, i]) (← mkEq away (mkNatLit 0))
        | _ => mkAppM ``LE.le #[lower, i]
      withLocalDeclD `from_ from_ fun h => withLocalDeclD `now β fun now => do
        let own := if fixed then byOwn ++ #[i, h, now] else #[stopV] ++ byOwn ++ #[i, now]
        let value := mkAppN (mkConst loopFn) (if fixed then #[β, lower, upper] ++ byV ++ #[turn, i, h, now] else #[β, stopV] ++ byV ++ #[turn, i, now])
        let mut type ← mkForallFVars own β
        for x in captured.reverse do
          let t ← mark x (← inferType x)
          type := .forallE (← x.fvarId!.getUserName) t (type.abstract #[x]) .default
        return (← mkLambdaFVars (captured ++ own) value, type)
    let made ← match (← get).made.find? (·.1 == value) with
      | some (_, made) => pure made
      | none => do
        let mut n := 1
        let nameOf (n : Nat) := r.self ++ r.backend.names ++ .mkSimple s!"_for_{n}"
        while (← getEnv).contains (nameOf n) do n := n + 1
        let name := nameOf n
        addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
        -- What it does in one turn.
        let self := mkConst name
        let (measure, eqType, eqProof) ← forallTelescope type fun ys _ => do
          let its := (value.beta ys).getAppArgs
          let same := mkAppN (mkConst (loopFn ++ `eq_def)) its
          let some (_, _, rhs) := (← inferType same).eq? | oops e "I can't look into this loop."
          let common := ys[:captured.size].toArray
          let rhs := rhs.replace fun x =>
            if x.isAppOfArity loopFn its.size then
              let a := x.getAppArgs
              some (mkAppN self (common ++ if fixed then (if asks then #[a[4]!] else #[]) ++ a[a.size - 3:] else #[a[1]!] ++ (if asks then #[a[2]!, a[3]!] else #[]) ++ a[a.size - 2:]))
            else none
          let (last, at_) := if fixed then (its[2]!, its[its.size - 3]!) else (its[1]!, its[its.size - 2]!)
          return (← mkLambdaFVars ys (← mkAppM ``HSub.hSub #[last, at_]), ← mkForallFVars ys (← mkEq (mkAppN self ys) rhs), ← mkLambdaFVars ys same)
        let eq := name ++ `turn
        addDecl <| .thmDecl { name := eq, levelParams := [], type := eqType, value := eqProof }
        modifyEnv (forLoops.addEntry · (name, measure, eq))
        r.compile name
        modify fun s => { s with made := s.made.push (value, name) }
        pure name
    -- Back to the function: the loop is a call.
    let whole (e : Expr) : Expr := e.replaceFVars xs (holes.map (·.1))
    let forth (x : Expr) : Expr := (opened.findSome? fun (o, x') => if x == x' then some o else none).getD (whole x)
    let first := captured.map forth
    let (lower, upper) := (whole lower, whole upper)
    let given := given.map whole
    let from_ := if h : 0 < given.size then mkAppN (mkConst ``step_start) #[lower, given[0]] else mkApp (mkConst ``Nat.le_refl) lower
    let val := mkAppN (mkConst made) (first ++ if fixed then (if asks then #[steps[1]!] else #[]) ++ #[start, from_, us] else #[stop] ++ (if asks then steps else #[]) ++ #[start, us])
    let turn := whole turn
    return { val, same? := some <| mkAppN (mkConst rule) (if fixed then #[β, lower, upper] ++ given ++ #[us, whole body] else #[β, start, stop] ++ steps ++ #[us, turn]) }

/-- Call `f` with these arguments. They've been worked out already. -/
partial def call (e : Expr) (f : Name) (args : Array Expr) (last : Bool) : ReadM Found := do
  let r ← read
  let fType ← typeAt f
  for (x, _) in ← realArgs args do if (← whnf (← inferType x)) matches .sort .. | .forallE .. then
    oops e m!"'{f}' calls itself, and it works for any type or with any function. So far I can only call a function that's for one fixed type, like UInt64. Write one that's only for what you need here, and compile it first."
  let parts ← (← realArgs args).mapM fun (x, i) => comesInHere fType x i
  let owned ← (← parts.filterM fun x => return !(← isLoan x)).flatMapM holesIn
  let loop? := r.loopOf? f
  -- Is that the very last thing? Then it starts all over, and that takes no stack.
  if let some l := loop? then
    if last && f == r.self then
      let live := (← get).tokens.filter fun t => t.live && t.hole.isMVar
      let mine ← (parts.filter (·.isAppOf ``Lent.mk)).allM fun x => do
        let loans := (← get).loans
        return (← holesIn x.appArg!).all fun h => loans.any (·.1 == h)
      if mine && live.all fun t => owned.contains t.hole then
        let me ← selfWith f l e (← withPlaces fType args)
        modify fun s => { s with selves := s.selves.push me, again? := some s.selves.size }
        return { val := e }
  let came ← together parts.toList
  let inst (v : Expr) := do passing (← inferType v)
  let common := #[r.target, ← inferType came, ← inferType e, ← inst came, ← inst e]
  match loop? with
  | some l =>
    let me ← selfWith f l e (← withPlaces fType args)
    modify fun s => { s with selves := s.selves.push me }
    let stack := mkAppN l.stack me.args
    let theirs := r.codeOf l me
    let yours := mkAppN (sized ``Works.yours) (common ++ #[theirs, came, e, stack, mkConst ``False, me.mark])
    makeCall e parts came e { fn := me.there?, itself := true, theirs, promise := me.mark, stack, whole := me.whole, yours, keeps? := some me.keeps }
  | none =>
    let (i, h, stack, claim, theirs) ← promiseOf f (← withPlaces fType args)
    -- With a text in memory, that's another computer than the one that most claims are about.
    let target := claim.getArg! 1
    let all := common.set! 0 target ++ #[theirs, came, e, stack, h]
    let keeps? ← keepsOf? f h
    -- For a function that needs a text, one that doesn't can still be proved without it.
    let without (thm : Name) :=
      let part (c : Name) := mkAppN (mkConst c) (r.target.getAppArgs)
      (thm, #[target, part ``Lib.base, part ``Lib.text, rflOf (mkApp (mkConst ``List [0]) (mkConst ``Byte)) (listOf (mkConst ``Byte) [])])
    let more := r.target.isAppOf ``Lib.on && !target.isAppOf ``Lib.on
    if claim.isAppOf ``Comes then
      let whole := .proj ``And 1 (mkAppN (sized ``Comes.whole) all)
      let yours := mkAppN (sized ``Works.yours) (common ++ #[mkApp2 (mkConst ``Entry.mk) theirs (mkNatLit 0), came, e, stack, mkConst ``False, mkAppN (sized ``Comes.works) all])
      return ← makeCall e parts came e { fn := some i, theirs, promise := h, stack, whole, yours, keeps?, here? := some (``Answers.of_comes, #[target]) }
    if claim.isAppOf ``ComesFrom then
      let whole := .proj ``And 1 (mkAppN (sized ``ComesFrom.whole) all)
      let yours := mkAppN (sized ``Works.yours) (common.set! 0 target ++ #[theirs, came, e, stack, mkConst ``False, mkAppN (sized ``ComesFrom.works) all])
      let here := if more then without ``Answers.of_plain else (``Answers.of_from, #[target])
      return ← makeCall e parts came e { fn := some i, theirs, promise := h, stack, whole, yours, keeps?, here? := some here }
    let whole := .proj ``And 1 (mkAppN (sized ``Returns.whole) all)
    let yours := mkAppN (sized ``Returns.yours) all
    makeCall e parts came e { fn := some i, theirs, promise := h, stack, whole, yours, keeps?, here? := if more then some (without ``Answers.of_alone) else none }
where
  /-- The proof that `f` gives back everything, for the same arguments and the same conditions as its promise. -/
  keepsOf? (f : Name) (promise : Expr) : ReadM (Option Expr) := do
    let b := (← read).backend
    let promise := if promise.isAppOf b.moves || promise.isAppOf b.movesFrom then promise.appArg! else promise
    let anywhere := f ++ b.names ++ `anywhere
    let keeps := if promise.isAppOf anywhere then anywhere ++ `keeps else f ++ b.names ++ `keeps
    unless (← getEnv).contains keeps do return none
    return some (mkAppN (mkConst keeps) promise.getAppArgs)

/-- The other function is called with `came`, and answers `y`. -/
partial def makeCall (e : Expr) (parts : Array Expr) (came y : Expr) (c : Callee) (line? : Option Nat := none) : ReadM Found := do
  let r ← read
  let owned ← parts.zipIdx.flatMapM fun (x, i) => do if ← isLoan x then return #[] else return (← holesIn x).map (i, ·)
  -- The memory first: who gets what.
  let inst (v : Expr) := do passing (← inferType v)
  let common := #[r.target, ← inferType came, ← inferType y, ← inst came, ← inst y]
  let whole := line?.isSome || owned.size > 1
  let line? ← if line?.isSome then pure line? else match owned with
    | #[] => pure none
    | #[(i, own)] => pure (some (← tidyLine (← line own) (← memoryPiece parts[i]!)))
    | _ => do
      let some (i, _) ← gather? came | oops e "I can't tell what this function gets."
      pure (some i)
  let (gave, gaveIs) ← if !whole then memoryOf parts.toList (owned[0]?.map (·.1)) else do let m ← memoryPiece came; pure (m, rflPiece m)
  let back ← if line?.isSome then memoryPiece y else pure noPiece
  let looks ← match line? with
    | none =>
      let (looks, can) ← lending parts (heldList (← get).tokens)
      account ``Ledger.call #[looks, can]
      modify fun s => { s with backs := s.backs.push (some (mkApp2 (sized ``gives_empty) looks noPiece)) }
      pure looks
    | some i =>
      let piece := (← get).tokens[i]!.piece
      crossOff i
      let (looks, can) ← lending parts (heldList (← get).tokens)
      modify fun s => { s with tokens := s.tokens.modify i ({ · with live := true }) }
      let yours := mkAppN (sized ``yours_too) #[← inferType came, ← inst came, came, gave, back, gaveIs, c.yours]
      account ``Ledger.give #[toExpr ((← get).spot i), piece, isThere piece, gave, back, ← isOut gave, yours, looks, can]
      crossOff i
      let keeps? ← c.keeps?.mapM fun h => return mkAppN (sized ``keeps_too) #[← inferType came, ← inst came, came, gave, back, gaveIs, h]
      modify fun s => { s with backs := s.backs.push keeps?, tokens := s.tokens.push { hole := mkConst ``Unit, term := mkConst ``Unit, piece := erased back } }
      unless ← carries y do oops e "This function takes a piece of memory and doesn't give it back. So far I can't call one like that."
      pure looks
  -- Then the numbers.
  let own ← parts.toList.flatMapM fun x => return (← numbers x).toList
  let (nums, numsAre) ← several own
  let answers ← numbers y
  if answers.isEmpty && line?.isNone then oops e "This gives nothing back."
  let first := answers[0]?.getD (ofNat64 (mkNatLit 0))
  unless answers.size ≤ 2 do oops e "So far I can only call a function that answers with one number or two."
  let error? ← errorIn? y
  -- If the second number of the answer is one that the function has already, there's no need to keep it.
  let two ← match answers[1]? with
    | none => pure false
    | some w => if c.known then pure false else if error?.isSome then pure true else do
      let s ← get
      let known ← try pure ((← word w).1 matches .arg _ | .got _) catch ex => if ex.isInterrupt then throw ex else pure false
      set s
      pure !known
  let kept := if c.known || answers.isEmpty then 0 else if two then 2 else 1
  let k := (← get).gotten.size
  let place := max r.most (r.backend.limits.room r.words.size) + (← get).infos.size
  let type ← inferType y
  let isByte := (← whnfR type).isConstOf ``UInt8
  let value := if isByte then mkApp (mkConst ``Value.byte) (toBits8 y) else wordValue first
  let gotOf (value : Expr) := mkApp5 (sized ``Got.mk) value noPiece (pieces []) noPiece (mkNatLit 0)
  let got := gotOf value
  let second := gotOf (wordValue (answers[1]?.getD first))
  let info := mkAppN (sized ``Got.mk) #[value, gave, looks, back, c.stack]
  modify fun s => { s with infos := s.infos.push info }
  let word? := mkApp (mkConst ``Option [0]) (mkConst ``Word)
  let someWord (w : Expr) := mkApp2 (mkConst ``some [0]) (mkConst ``Word) w
  let α ← inferType y
  let ys := wordsOf α (← passing α) y
  let gotAt (k : Nat) := mkApp2 (sized ``gotAt) r.gs (mkNatLit k)
  -- The numbers of the answer that the function keeps are what the list says they are.
  let is (i : Nat) (answer : Option Expr) : Expr :=
    if i < kept then
      let le := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit (i + 1)) (mkNatLit kept)
      let same := rflOf word? (someWord (answer.getD first))
      -- In two steps, because `full` comes before the number. Lean's proof checker would work out the number first, and for one with a decimal point that takes forever.
      .lam `h le (if isByte then same else mkAppN (sized ``is_word) #[ys, mkNatLit i, answer.getD first, gotAt (k + i), same, rflOf (mkConst ``Value) (wordValue (answer.getD first))]) .default
    else if kept = 0 then mkApp4 (sized ``none_kept) ys (mkNatLit i) (mkNatLit i) (gotAt (k + i))
    else mkApp2 (sized ``only_one) ys (gotAt (k + i))
  let argsWords := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Num) (mkConst ``Word)
    (.lam `n (mkConst ``Num) (mkApp3 (sized ``Num.eval) r.xs r.gs (.bvar 0)) .default) (toExpr nums)
  let words ← inferType came >>= fun α => return wordsOf α common[3]! came
  let numsAre := mkApp6 (mkConst ``Eq.trans [1]) (mkApp (mkConst ``List [0]) (mkConst ``Word)) argsWords (listOf (mkConst ``Word) own) words numsAre (← numbersAre came)
  let far : Expr := match c.fn with
    | some _ => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst ``false) (mkConst ``true)
    | none => mkConst ``False
  let head := match c.itself, c.here? with
    | true, _ => #[r.target, c.theirs, far]
    -- One that somebody proved by itself is always far.
    | _, some (thm, first) => if thm == ``Answers.of_alone || thm == ``Answers.of_comes then first.push c.theirs else first ++ #[c.theirs, far]
    | _, none => #[r.target, c.theirs]
  let backIs ← if line?.isSome then pure (rflPiece back) else do pure (← memoryOf (← partsOf y) none).2
  let answered := mkAppN (sized (if c.itself then ``Answers.of_self else (c.here?.map (·.1)).getD ``Answers.of_returns)) (head ++ #[argsWords, gotAt k, gotAt (k + 1), info, toExpr kept,
    ← inferType came, type, common[3]!, common[4]!, came, y, c.promise, numsAre, is 0 answers[0]?, is 1 answers[1]?, gaveIs, rflOf (mkApp (mkConst ``List [0]) (sized ``Piece)) looks, backIs])
  let act := mkApp3 (sized ``Act.called) gave looks back
  let step := Step.call c.fn nums kept place
  let does ← glue ``call_does #[mkNatLit k, toExpr c.fn, toExpr nums, toExpr kept, mkNatLit place, info, rflOf (sized ``Got) info]
  addAct act
  modify fun s => { s with events := s.events.push (.step step act does (.call answered c.stack)) }
  let push (hole? : Option Expr) (word got : Expr) := modify fun s => { s with gotten := s.gotten.push { hole?, word, got } }
  -- What the answer is made of.
  if line?.isSome || error?.isSome then
    -- If the answer comes with a proof, its numbers get names of their own. Otherwise Lean would look for them inside the other function.
    let name (w : Expr) : ReadM (Option Expr) := do
      unless error?.isNone && (← whnfR type).isAppOf ``Subtype && (← isNumber w) do return none
      let hole ← mkFreshExprSyntheticOpaqueMVar (← inferType w)
      let field ← bareField w
      modify fun s => { s with holes := s.holes.push (hole, w), fields := s.fields.push (field, hole) }
      return some hole
    if kept > 0 then push (← name first) first got
    if two then push (← name answers[1]!) answers[1]! second
    let newest := (← get).tokens.size - 1
    let line? := line?.map fun _ => newest
    modify fun s => { s with called := s.called.push y }
    match error? with
    | none =>
      let val ← takeApart y line? c.whole
      -- A block that went in and came back can go back to the heap if it could before.
      if let (some h, #[(i, _)]) := (c.keeps?, owned) then
        if (← whnfR type).isAppOf ``Buf && (← whnfR (← inferType parts[i]!)).isAppOf ``Buf then
          if let some home ← home? parts[i]! then
            let (yours, keeps) := (mkAppN (sized ``yours_too) #[← inferType came, common[3]!, came, gave, back, gaveIs, c.yours],
              mkAppN (sized ``keeps_too) #[← inferType came, common[3]!, came, gave, back, gaveIs, h])
            addHome y (mkAppN (sized ``Heap.Keepable.of_same) #[parts[i]!, y, home, yours, keeps])
      return { val }
    | some (α, answer, withHeap) =>
      -- Did it run out of memory?
      let canFail ← synthInstance (mkApp (mkConst ``CanFail) α)
      let passed ← passing α
      let tells ← synthInstance (← tellsType α)
      let number (which : Name) : Expr := mkApp3 (mkConst ``orZero) α (mkApp2 (mkConst which) α canFail) answer
      let zero := ofNat64 (mkNatLit 0)
      let is := number ``CanFail.second
      let prop := mkApp3 (mkConst ``Eq [1]) (mkConst ``Word) is zero
      let wordIs (k : Nat) (w : Expr) : ReadM Expr := glue ``word_is #[mkNatLit k, w, rflOf (mkConst ``Value) (wordValue w)]
      let asks ← glue ``same_word #[toExpr (Num.got (k + 1)), toExpr (Num.lit 0), is, zero, ← wordIs (k + 1) is, ← glue ``lit_is #[mkNatLit 0]]
      let (yes, h) ← ask { cond := .same (.got (k + 1)) (.lit 0), prop := ← instantiateMVars (← known prop), flip := false } asks
      let wholeAnswer := if withHeap then .proj ``And 0 c.whole else c.whole
      let (now, same) ← if yes then
          let now := mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``OutOfMemory) α (mkConst ``OutOfMemory.outOfMemory)
          pure (now, mkAppN (sized ``is_error) #[α, passed, canFail, tells, answer, wholeAnswer, h])
        else do
          let v := mkApp4 (mkConst ``valueOf) α canFail answer h
          let words ← numbers v
          for (w, which, rule, j) in words.zip #[(``CanFail.first, ``valueOf_first, k), (``CanFail.second, ``valueOf_second, k + 1)] do
            let same ← mkEqTrans (← wordIs j (number which)) (mkAppN (mkConst rule) #[α, canFail, answer, h])
            addAlso w (.got j) same
          modify fun s => { s with called := s.called.push v }
          -- A number that came out of a register fits in one.
          if (← whnfR α).isConstOf ``Nat then
            let is := mkAppN (sized ``whole_is) #[← inferType answer, ← inst answer, answer, mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``OutOfMemory) α v, mkAppN (mkConst ``is_ok) #[α, canFail, answer, h], wholeAnswer]
            addFact (mkApp2 (mkConst ``id [0]) (← fitsType v) (.proj ``And 0 is))
          pure (mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``OutOfMemory) α v, mkAppN (mkConst ``is_ok) #[α, canFail, answer, h])
      let (now, same) ← if withHeap then do
          let β ← inferType answer
          pure (← mkAppM ``WithHeap.mk #[now, heapOf β y], mkAppN (sized ``with_answer) #[β, y, now, same])
        else pure (now, same)
      let line? ← line?.mapM fun i => do rewriteLine i (← memoryPiece now) (mkAppN (sized ``same_memory) #[type, common[4]!, y, now, same])
      let val ← takeApart now line? (mkAppN (sized ``whole_is) #[type, common[4]!, y, now, same, c.whole])
      return { val, same? := some same }
  let hole (y : Expr) : ReadM Expr := do
    let hole ← mkFreshExprSyntheticOpaqueMVar (← inferType y)
    modify fun s => { s with holes := s.holes.push (hole, y) }
    return hole
  if ← isNumber y then
    let h ← hole y
    push (some h) first got
    return { val := h }
  match ← pair? y with
  | some (a, b) =>
    unless answers.size = 2 && (← isNumber a) && (← isNumber b) do oops e "So far I can't use an answer like this."
    let ha ← hole a
    push (some ha) first got
    if two then
      let hb ← hole b
      push (some hb) answers[1]! second
      return { val := ← mkAppM ``Prod.mk #[ha, hb] }
    return { val := ← mkAppM ``Prod.mk #[ha, b] }
  | none =>
    push none first got
    if two then push none answers[1]! second
    modify fun s => { s with called := s.called.push y }
    return { val := y }
where
  /-- Can this answer be an error? Then the type that it has otherwise, the part that could be the error, and whether a heap comes with it. -/
  errorIn? (y : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
    let of (type e : Expr) (h : Bool) : MetaM (Option (Expr × Expr × Bool)) := do
      let type ← whnfR type
      return if type.isAppOfArity ``Except 2 && type.appFn!.appArg!.isConstOf ``OutOfMemory then some (type.appArg!, e, h) else none
    let type ← whnfR (← inferType y)
    if type.isAppOf ``WithHeap then of type.appFn!.appArg! (answerOf type.appFn!.appArg! y) true else of type y false

/-- What another function gave back, taken apart as far as there are permissions in it. Line `line?` has all of its memory. -/
partial def takeApart (y : Expr) (line? : Option Nat) (whole : Expr) : ReadM Expr := do
  let some i := line? | return y
  let parts ← split i y whole
  let rec build (v : Expr) : ReadM Expr := do
    if let some (_, i, _) := parts.find? (·.1 == v) then return ← result v i
    if let (``Except.ok, #[_, _, a]) := v.getAppFnArgs then return mkApp v.appFn! (← build a)
    if let some t ← two? v then return ← t.make (← build t.first) (← build t.second)
    -- There's no memory in here, so it's only numbers.
    modify fun s => { s with called := s.called.push v }
    return v
  build y

/-- One thing with one permission in it, on line `i`. -/
partial def result (y : Expr) (i : Nat) : ReadM Expr := do
  unless ← carries y do
    if (← get).fields.isEmpty then return y
    let y' ← bareField y
    return ((← get).fields.find? (·.1 == y')).elim y (·.2)
  let type ← whnf (← inferType y)
  if type.isAppOf ``Permission then
    let some i ← lineFor? i type.appArg! | oops y "This permission isn't for the memory that comes with the answer."
    let hole ← mkFreshExprSyntheticOpaqueMVar type
    modify fun s => { s with tokens := s.tokens.modify i ({ · with hole, term := y }), holes := s.holes.push (hole, y) }
    return hole
  let .const c us := type.getAppFn | oops y "I can't look into a value of this type yet."
  let some info := getStructureInfo? (← getEnv) c | oops y "I can't look into a value of this type yet."
  let fields ← (Array.range info.fieldNames.size).mapM fun j => result (.proj c j y) i
  return mkAppN (mkConst (getStructureCtor (← getEnv) c).name us) (type.getAppArgs ++ fields)

end

end LeanLean.Compile.Command
