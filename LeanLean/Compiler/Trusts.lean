import LeanLean.Compiler.Compile
import LeanLean.Compiler.ReadBack
import LeanLean.Compiler.Doings
import LeanLean.Machine.X86.Program

/-! # What does a claim leave to you?

`#trusts f` answers that. It reads the claim about `f`'s machine code and says everything in front of it, and it says "proved all the way down" only if there's nothing.

A claim is a sentence like "for every `x`, if this and that holds, then the code comes back with `f x`". What stands after the "if" is somebody else's job. There are three kinds of that:

1. **What some C does.** Nobody proved it, so you have to trust it.
2. **What a caller has to see to.** A number fits in a register, or a list is in memory where the caller says it is. `#trusts` knows these and says them in words.
3. **Anything else.** It's shown as it stands in the claim, because a condition that can never hold makes a claim worth nothing. `1 < 0` as a condition is enough to prove anything about any code.

**What it checks:** that the claim is about this function, this code and one of our computers, that it's about every argument, that the proof is finished and rests on Lean's own three axioms only, and that nobody wrote down by
hand what the values look like. Then it tries to prove that the numbers in the conditions and the conditions that it doesn't know can never hold together.

**What it can't check:** if there's a call that a condition allows. No program can find that out for every condition. So if it doesn't know a condition and can't prove that it never holds, it says so and leaves the rest to you.

Nobody has to trust this file to know that a claim is true. But whoever goes by what `#trusts` says, and not by the claim, goes by this file.

**To add a kind of claim or condition:** a new kind of claim is one line in `kinds`. A new condition is one function in `readers`, which says in words what the condition asks for. If the answer isn't simply `f x`, `aboutAnswer`
has to know why that's fine. Without that, nothing goes wrong: `#trusts` shows the new condition as one that it doesn't know. But `Tests/Trusts.lean` goes over all of our own claims, and the build stops there until there are words for it. -/

namespace LeanLean.Compile.Trusts
open Lean Meta Elab Command Compile.Command

-- No claim is built from anything in here. A default that nobody asked for can only end in an error or in a worse message.
set_option linter.panic false

/-! ## The claims -/

/-- A kind of claim, and what its definition calls the parts that count here. -/
structure Kind where
  /-- What the claim starts with. -/
  head   : Name
  /-- The bytes. -/
  code   : Name := `code
  /-- What comes out. -/
  answer : Name
  /-- A whole program has no computer in its claim, because it's always the one that Linux runs on. -/
  onComputer : Bool := true

/-- Every kind of claim that we have. -/
def kinds : List Kind := [
  -- A function that answers with numbers, or changes a block that it gets.
  { head := ``Returns, answer := `y },
  -- One that asks for memory itself, in `New`.
  { head := ``Runs, answer := `m },
  -- One that somebody can call from inside the text, for functions that get handed around.
  { head := ``Comes, answer := `y },
  -- Those that make values, and take them from a pool.
  { head := ``Makes, answer := `v },
  { head := ``MakesNew, answer := `m },
  { head := ``MakesAnywhere, answer := `v },
  -- One that works with references. What it does with them is a `Doing`.
  { head := ``MakesOn, answer := `t },
  { head := ``MakesOnAnywhere, answer := `t },
  -- Whole programs.
  { head := ``X86.Prints, code := `file, answer := `text, onComputer := false },
  { head := ``X86.Plays, code := `file, answer := `acts, onComputer := false }]

/-- The computers that we describe. `#trusts` says so if a claim is about another one. The last part is what `#trusts f for …` calls it. -/
def computers : List (Name × Name) := [(``X86.linux, .anonymous), (``X86.linuxOn, .anonymous), (``Arm.bare, `arm), (``Arm.bareOn, `arm)]

/-- A claim, taken apart. -/
structure Claim where
  kind : Kind
  /-- What's in front of it: the arguments and the conditions. -/
  xs   : Array Expr
  /-- What comes after all of that. -/
  said : Expr
  /-- The function that it should be about. If somebody asks about a theorem of their own, that's for them to see. -/
  f?   : Option Name
  /-- The computer that somebody asked about. -/
  computer : Computer

/-- The part of the claim that its definition calls `n`. -/
def Claim.part? (c : Claim) (n : Name) : MetaM (Option Expr) := do
  let args := c.said.getAppArgs
  forallBoundedTelescope (← getConstInfo c.kind.head).type args.size fun ps _ => do
    for p in ps, a in args do if (← p.fvarId!.getUserName) == n then return some a
    return none

/-- Is this `f.within k x`? That's what `f` comes to if there are never more than `k` calls inside of each other, and otherwise nothing. Then this is `x`. -/
def Claim.within? (c : Claim) (e : Expr) : MetaM (Option (Array Expr)) := do
  let some f := c.f? | return none
  -- One that somebody wrote by hand could be anything.
  let written := fromText.getState (← getEnv)
  unless [f, f ++ c.computer.names].any fun g => e.isAppOf (g ++ `within) && written.contains (g ++ `within) do return none
  let args := e.getAppArgs
  let some k := args[0]? | return none
  let its := args.extract 1
  return if k.isFVar && !its.contains k then some its else none

/-- With a `partial` function, a claim can't say `f x`, because Lean knows nothing about that. So it has a name for the answer, and the condition `f.within k x = some y` says which one that is. This is `x` then. -/
def Claim.named? (c : Claim) (p : Expr) : MetaM (Option (Array Expr)) := do
  let (``Eq, #[_, w, o]) := p.getAppFnArgs | return none
  let (``Option.some, #[_, y]) := o.getAppFnArgs | return none
  unless y.isFVar && some y == (← c.part? c.kind.answer) do return none
  c.within? w

/-- The arguments of the function, as they are in the claim. -/
def Claim.its (c : Claim) : MetaM (Array Expr) := do
  let some y ← c.part? c.kind.answer | return #[]
  if y.isFVar then if let some its ← c.xs.findSomeM? fun h => do c.named? (← inferType h) then return its
  -- For somebody's own theorem, it's whatever function the answer comes from.
  let some f := c.f? | return if c.kind.onComputer && y.getAppFn.isConst then y.getAppArgs else #[]
  -- What a function does with references has a name of its own, `f.does`.
  return if y.getAppFn.isConstOf f || y.getAppFn.isConstOf (f ++ c.computer.names ++ `does) then y.getAppArgs else #[]

/-! ## The conditions -/

/-- For somebody who doesn't have the file in front of them: whatever this shows from a claim has to lead Lean back to the same term, or there's an error. `lake exe leanlean` switches it on. -/
register_option trusts.readBack : Bool := { defValue := false, descr := "show nothing from a claim that Lean would read as something else" }

/-- How Lean writes it, on one line. -/
def written (e : Expr) : MetaM String := do
  let line (said : Format) : String := " ".intercalate ((said.pretty 100000).split Char.isWhitespace |>.toStringList.filter (· ≠ ""))
  if trusts.readBack.get (← getOptions) then return ← ReadBack.clearly e line
  return line (← withOptions (·.setBool `pp.proofs false) <| ppExpr (← instantiateMVars e))

/-- The same, set off from the words around it. -/
def quoted (e : Expr) : MetaM String := return s!"`{← written e}`"

/-- The number that this is, if it's written down with nothing but numbers and powers of them. -/
def numberIs? (e : Expr) : MetaM (Option Nat) := do
  let known := [``OfNat.ofNat, ``instOfNatNat, ``HPow.hPow, ``instHPow, ``instPowNat, ``instNatPowNat, ``Nat, ``Nat.pow]
  if e.hasFVar || e.hasMVar || !e.getUsedConstants.all known.contains then return none
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  let (``HPow.hPow, #[_, _, _, _, b, k]) := e.getAppFnArgs | return none
  let (some b, some k) := (b.nat? <|> b.rawNatLit?, k.nat? <|> k.rawNatLit?) | return none
  if 64 < k then return none
  let n := b ^ k
  return if Kernel.isDefEqGuarded (← getEnv) (← getLCtx) e (mkRawNatLit n) then some n else none

/-- `a < b` or `a ≤ b` for ordinary numbers, with Lean's own idea of what that means. -/
def less? (p : Expr) : Option (Expr × Expr) := match p.getAppFnArgs with
  | (``LT.lt, #[t, i, a, b]) => if t.isConstOf ``Nat && i.isConstOf ``instLTNat then some (a, b) else none
  | (``LE.le, #[t, i, a, b]) => if t.isConstOf ``Nat && i.isConstOf ``instLENat then some (a, b) else none
  | _ => none

/-- Is this a number that comes with an argument, like `n`, `b.size` or `32 * xs.length + 16`? Nothing else may be in there. So a number that hides something is none of these. -/
partial def ofArguments (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isFVar || (← numberIs? e).isSome then return true
  let .const f _ := e.getAppFn | return false
  if [``HAdd.hAdd, ``HMul.hMul, ``Max.max, ``HSub.hSub].contains f then
    let args := e.getAppArgs
    unless args[0]?.any (·.isConstOf ``Nat) do return false
    return (← ofArguments args.back!) && (← ofArguments args[args.size - 2]!)
  if [``List.length, ``Array.size, ``ByteArray.size, ``String.utf8ByteSize, ``BitVec.toNat, ``Deep.deep, ``Choice.which, ``Buf.size, ``Subtype.val,
      ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat, ``UInt64.toNat, ``Char.toNat].contains f || (← isProjectionFn f) then return ← ofArguments e.appArg!
  return false

/-- Did `compile_def` write this claim? For a function that makes values, the code is the one of a second function, `f.making`. -/
def Claim.ours (c : Claim) : MetaM Bool := do
  let some f := c.f? | return false
  let env ← getEnv
  let chip := c.computer.names
  -- For a function that nobody proved to end, there's `f.run` in between.
  return [f, f ++ `making, f ++ chip ++ `making, f ++ `run, f ++ `run ++ `making, f ++ `run ++ chip ++ `making, f ++ chip ++ `run, f ++ chip ++ `run ++ `making, f ++ chip ++ `run ++ chip ++ `making].any fun g => (c.computer.callee? env g).any (!·.isC)

/-- What a condition asks for, in words. There's none if it isn't this kind of condition. -/
abbrev Reader := Claim → Expr → MetaM (Option MessageData)

/-- All the numbers that this is the largest of, and the number itself. -/
partial def largestOf (e : Expr) : List Expr := match e.getAppFnArgs with | (``Max.max, #[_, _, a, b]) => e :: largestOf a ++ largestOf b | _ => [e]

/-- A number has to be small enough: an argument, the answer, or the stack. -/
def fits : Reader := fun c p => do
  let some (a, b) := less? p | return none
  let some most ← numberIs? b | return none
  let says (what : String) : MetaM (Option MessageData) := return some m!"{← quoted p}: {what}"
  if most == 2 ^ 31 then
    -- Somebody could hide something in a number of their own. `compile_def` works it out from the code.
    if let some stack ← c.part? `stack then if (largestOf stack).any (· == a) && ((← c.ours) || (← ofArguments a)) then return ← says "it needs less than 2 GB of stack"
  unless most == 2 ^ 64 && p.isAppOf ``LT.lt do return none
  if ← ofArguments a then return ← says s!"{← quoted a} fits in a register"
  -- The answer itself, or a part of it.
  let some y ← c.part? c.kind.answer | return none
  if a == y || (y.isApp && c.f?.any y.getAppFn.isConstOf && (a.replace fun e => if e == y then some (mkNatLit 0) else none).getUsedConstants.all fun n => [``Prod.fst, ``Prod.snd, ``Subtype.val, ``Choice.which, ``OfNat.ofNat, ``instOfNatNat, ``Nat].contains n || n == ``BitVec.toNat) then
    return ← says "the answer fits in a register"
  if c.kind.head == ``X86.Prints && (y.find? (· == a)).isSome then return ← says "the number that it prints fits in a register"
  return none

/-- Two blocks may not share a box. -/
def apart : Reader := fun _ p => do
  let (``Piece.Apart, #[_, a, b]) := p.getAppFnArgs | return none
  let whose (e : Expr) : MetaM (Option String) := do
    unless e.isAppOf ``Passed.memory do return none
    -- A number has no memory, so nobody needs to hear about it.
    let owners ← (alone e.appArg!).filterM fun x => return !(← inferType x).isConstOf ``Nat
    if owners.isEmpty || !owners.all (·.isFVar) then return none
    return some (" and ".intercalate (← owners.mapM quoted))
  let (some a, some b) := (← whose a, ← whose b) | return none
  return some m!"{a} and {b} have no box of memory in common"
where
  alone (e : Expr) : List Expr := match e with
    | .app (.app (.app (.app (.const ``Prod.mk _) _) _) a) b => alone a ++ alone b
    | e => [e]

/-- A block can go back to the heap. -/
def keepable : Reader := fun _ p => do
  let (``Heap.Keepable, #[_, a, n]) := p.getAppFnArgs | return none
  unless a.isApp && n.isApp && a.appArg! == n.appArg! && a.appArg!.isFVar && a.isAppOf ``Buf.address && n.isAppOf ``Buf.size do return none
  return some m!"the heap can take {← quoted a.appArg!} back: it has at least 16 boxes, and isn't right at the start or the end of all addresses"

/-- The pool, and who has what in it. -/
def pool : Reader := fun c p => do
  let (``LeanLean.Fine, #[_, _, counts, desk, bytes, holders]) := p.getAppFnArgs | return none
  -- It has to be about the pool that the claim is about.
  let (some desk', some P) := (← c.part? `desk, ← c.part? `P) | return none
  let itsBytes := bytes.isAppOfArity ``Erased.out 2 && bytes.appArg!.isAppOf ``Pool.bytes && bytes.appArg!.getAppArgs.contains P
  unless desk == desk' && desk.isFVar && P.isFVar && itsBytes do return none
  let mut left := holders
  let mut words : Array Expr := #[]
  let mut says := #[]
  repeat
    let (``List.cons, #[_, h, rest]) := left.getAppFnArgs | break
    left := rest
    match h.getAppFnArgs with
    | (``Holder.value, #[w, m]) =>
      -- Two values can't have the same word, so each needs one of its own.
      unless w.isFVar && !words.contains w do return none
      words := words.push w
      says := says.push s!"{← quoted w} stands for {← quoted (if m.isAppOfArity ``MadeOf.made 3 then m.appArg! else m)}"
    | (``Holder.note, #[s]) =>
      unless s.isFVar do return none
      says := says.push s!"{← quoted s} is the note on the desk about how much of the stack is left for functions that it gets"
    | (``Holder.store, #[S]) => says := says.push s!"{← quoted (if S.isAppOf ``Store.made then S.appArg! else S)} is what's in all the references that this pool has, which no other thread can get to"
    | _ => return none
  unless left.isFVar do return none
  let all := says.toList ++ [s!"everybody else in {← quoted left} has what they should"]
  return some m!"the pool at {← quoted desk} is in order, the way {← quoted counts} says: {", ".intercalate all.dropLast}{if all.length < 2 then "" else ", and "}{all.getLast!}"

/-- Does the proof about any of these new functions go by a `USize` having 64 bits? `kept` is a condition that says where their code is. -/
def goesByWide (env : Environment) (kept : Name) : Nat → Bool
  | 0 => true
  | deep + 1 => ((env.find? kept).bind (·.value?)).any fun v => v.getUsedConstants.any fun n => n.isStr && match n.getString! with
    | "code" => (env.find? (n.getPrefix ++ `promise)).any fun i => i.type.isForall && i.type.bindingDomain! == usizeIsWide
    | "kept" => goesByWide env n deep
    | _ => false

/-- The code of the functions that it makes. `compile_def` makes this condition, and it says that the code is there. -/
def codeOfNew : Reader := fun c p => do
  let (.const k _, #[lib, home]) := (p.getAppFn, p.getAppArgs) | return none
  let some f := c.f? | return none
  unless f.isPrefixOf k && (`making.kept).isSuffixOf k && home.isFVar && lib.isFVar && (← c.ours) do return none
  -- That their code does the right thing is proved on its own, in `promise`. If one of those proofs goes by a `USize` having 64 bits, then nobody gets this condition without that.
  let wide := goesByWide (← getEnv) k 100
  return some m!"{← quoted p}: the code of the functions that it makes is in memory, and ends at {← quoted home}{if wide then ". The proofs about that code are for a `USize` with 64 bits, and Lean's logic leaves open if it's 32 or 64" else ""}"

/-- What the function does with references, by the four rules in `Doing.on`. -/
def references : Reader := fun c p => do
  let (``Eq, #[_, a, b]) := p.getAppFnArgs | return none
  let (some t, some S, some S') := (← c.part? `t, ← c.part? `S, ← c.part? `S') | return none
  let (``Doing.on, #[_, _, t', s]) := a.getAppFnArgs | return none
  let (``Option.some, #[_, y]) := b.getAppFnArgs | return none
  let (``Prod.mk, #[_, _, y, s']) := y.getAppFnArgs | return none
  unless t == t' && S == s && S' == s' && y.isFVar && S.isFVar && S'.isFVar do return none
  return some m!"with {← quoted S} in the references, it answers {← quoted y} and leaves {← quoted S'} there, by the rules in `{.ofConstName ``Doing.on}`"

/-- Nobody proved that every call ends. So the claim is about the calls that do. -/
def ends : Reader := fun c p => do
  let some f := c.f? | return none
  let last := m!"Nobody proved that every call does, and the claim says nothing about one that goes on forever"
  if (← c.named? p).isSome then
    let some y ← c.part? c.kind.answer | return none
    let some (_, w, _) := p.eq? | return none
    return some m!"this call of '{f}' ends, and {← quoted y} is what comes of it. {last}. There's a partial function in it, and Lean knows nothing about what that does. So the answer is the one of '{w.getAppFn.constName!}', which is written from the same text, and not the one of '{f}'"
  let (``Eq, #[_, o, .const ``Bool.true _]) := p.getAppFnArgs | return none
  let (``Option.isSome, #[_, w]) := o.getAppFnArgs | return none
  -- It has to be about the call that the claim is about.
  unless (← c.within? w) == some (← c.its) do return none
  return some m!"this call of '{f}' ends. {last}"

/-- A `USize` has 64 bits. Nobody who calls the code can see to that, because it's the same for all of Lean. So it's said as what it is: something about Lean that its logic leaves open. -/
def wide : Reader := fun _ p => do
  unless p == usizeIsWide do return none
  return some m!"{← quoted p}: a `USize` has 64 bits, as in every Lean program on a computer like this one. Lean's logic leaves open if it's 32 or 64, so nobody can prove it, and with 32 bits the claim would say nothing"

/-- Does this say that a function which Lean leaves to C is the same as the one in Lean that stands for it? -/
def standsIn? (p : Expr) : MetaM (Option (Name × Name)) := do
  unless p.isForall do return none
  let (``Eq, #[_, a, b]) := p.getForallBody.getAppFnArgs | return none
  let (.const f _, .const g _) := (a.getAppFn, b.getAppFn) | return none
  unless inLean? (← getEnv) f == some g && p == (← sameInLean f g) do return none
  return some (f, g)

/-- That can't be proved, because Lean says nothing about the first one. -/
def standsIn : Reader := fun _ p => do
  let some (f, g) ← standsIn? p | return none
  return some m!"{← quoted p}: '{.ofConstName f}' is the same as '{.ofConstName g}'. Lean leaves the first one to C and says nothing about what comes out of it, so nobody can prove that. The second one is the same in Lean, and that's the code here"

/-- The chip has its usual setting for numbers with a decimal point. Linux starts every program with it, and only a program that asks for another one has another one. -/
def usualSetting : Reader := fun _ p => do
  let (``X86.RealChip.Points, #[real]) := p.getAppFnArgs | return none
  unless real.isFVar do return none
  return some m!"{← quoted p}: whenever somebody calls this, the chip has its usual setting for numbers with a decimal point: round to the nearest one, and keep the tiny ones. Linux starts every program with it, and by the rules for calls, every function leaves it that way"

/-- The memory that a program with pictures brings along. `Pictures.lean` works out how much it needs, and that comes after this file. -/
def enoughForPictures : Reader := fun c p => do
  let some (a, b) := less? p | return none
  unless c.kind.head == ``X86.Plays do return none
  -- It's just what `compile_program` writes: 4096 for the pool itself, what the first value takes, and what all the pictures and steps take. The words are only about those, so something else may not hide in here.
  let (``HAdd.hAdd, #[_, _, _, _, front, room]) := a.getAppFnArgs | return none
  let (``HAdd.hAdd, #[_, _, _, _, k, forFirst]) := front.getAppFnArgs | return none
  let (`LeanLean.X86.reelRoom, #[_, _, forLook, forNext, _, _]) := room.getAppFnArgs | return none
  unless k.nat? == some 4096 && [forFirst, forLook, forNext].all fun r => r.constName?.any fun n => n.isStr && n.getString! == "room" do return none
  let some n := b.nat? <|> b.rawNatLit? | return none
  return some m!"all the values that it makes fit in the {n / 2 ^ 20} MB of memory that it brings along"

/-- Every kind of condition that `#trusts` can say in words. A new kind goes in here, and the first one that knows a condition says what it is. -/
def readers : List Reader := [
  fits,
  apart, keepable,
  pool, codeOfNew,
  references,
  ends,
  wide, usualSetting, standsIn,
  enoughForPictures]

/-! ## What's in front of a claim, and isn't a condition -/

/-- These can be anything, and there's always one. So a claim that begins with one of them leaves out nothing. -/
def always : List Name := [``Buf, ``Pool, ``Heap, ``Lib, ``X86.RealChip, ``Arm.RealChip, ``ST.Internal.Void, ``List, ``BitVec]

/-- Is there always one of these? -/
partial def thereIs (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isAppOfArity ``Erased 1 then return ← thereIs type.appArg!
  if type.getAppFn.constName?.any always.contains then return true
  return (← try synthInstance? (← mkAppM ``Nonempty #[type]) catch _ => pure none).isSome

/-- What there is to say about something that isn't a condition, but that a claim starts with. If there's an `α` in front that's empty, the claim says nothing, just as with a condition that never holds. -/
def readVariable (c : Claim) (x : Expr) : MetaM (Option MessageData × Bool) := do
  let type ← whnfR (← inferType x)
  if let (``At, #[layout, _, _, v, _]) := type.getAppFnArgs then
    return (some m!"{← quoted v} is in memory where {← quoted x} says, the way {← quoted layout} puts it there", true)
  if ← thereIs type then return (none, true)
  -- The answer, where a condition says which one it is.
  if ← c.xs.anyM fun h => do
    let p ← inferType h
    return p.containsFVar x.fvarId! && ((← references c p).isSome || some x == (← c.part? c.kind.answer) && (← c.named? p).isSome) then return (none, true)
  return (none, false)

/-! ## Can it ever hold? -/

/-- **Math:** is there a proof of ¬(p₁ ∧ … ∧ pₙ)?

**English:** a yes is certain, because Lean's proof checker has looked at it, and it rests on nothing but Lean's own axioms. A no only means that nobody found a proof here in a short time. -/
def neverHold (xs hs : Array Expr) (f? : Option Name) : TermElabM Bool := do
  if hs.isEmpty then return false
  let some closed ← observing? do
    -- A condition can hide behind a name.
    let plain ← hs.mapM fun h => do
      let p ← inferType h
      let q ← if ← isProp p then whnf p else pure p
      return if q.isForall || [``False, ``Not, ``And, ``Or, ``Exists, ``Eq, ``Iff].any q.isAppOf then q else p
    let all := (← Costs.variablesOf xs (hs ++ plain)).filter (!hs.contains ·)
    withLocalDeclsDND (plain.map ((`h, ·))) fun ps => return (← mkForallFVars (all ++ ps) (mkConst ``False)) | return false
  let before ← saveState
  let answer ← tryCatchRuntimeEx (withLCtx {} {} <| withoutModifyingEnv <| Term.withoutErrToSorry <| withOptions (fun o => (maxRecDepth.set o 2000)) <| Core.withCurrHeartbeats <|
      withTheReader Core.Context ({ · with maxHeartbeats := 40000 * 1000 }) do
    -- What the function answers can matter too, like in a condition that says how large that is.
    let by_ ← if let some f := f? then `(by intros; first | contradiction | omega | (unfold $(mkIdent f):ident at *; omega) | (simp at *; done) | grind)
      else `(by intros; first | contradiction | omega | (simp at *; done) | grind)
    let e ← Term.elabTermEnsuringType by_ closed
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasSorry then return false
    let name ← mkAuxDeclName `neverHolds
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name, levelParams := [], type := closed, value := e }
    return (← collectAxioms name).all [``propext, ``Classical.choice, ``Quot.sound].contains) fun _ => pure false
  before.restore
  return answer

/-- A condition as it stands there, or something else that a claim needs one of. -/
def shown (x : Expr) : MetaM MessageData := do
  let type ← inferType x
  if ← isProp type then return ← quoted type
  return m!"there has to be something like this: `{← written x} : {← written type}`"

/-- Does the code get this argument? It can be in what goes in, or in memory where one of the words that go in leads. -/
def getsIt (c : Claim) (a : Expr) : MetaM Bool := do
  let some came ← c.part? `x | return true
  -- What's only there for the proofs is nowhere in memory, and there's nothing in the world.
  let type ← whnfR (← inferType a)
  if came.containsFVar a.fvarId! || type.isAppOf ``Erased || type.isAppOf ``ST.Internal.Void then return true
  c.xs.anyM fun y => do
    let type ← inferType y
    -- A place that goes in, for a value that it only looks at.
    if type.isAppOf ``At && type.containsFVar a.fvarId! && came.containsFVar y.fvarId! then return true
    -- A word that stands for it.
    return (type.find? fun h => h.isAppOfArity ``Holder.value 2 && h.appArg!.containsFVar a.fvarId! && h.appFn!.appArg!.isFVar && came.containsFVar h.appFn!.appArg!.fvarId!).isSome

/-! ## The command -/

/-- The claim about `f`, or the one that `f` itself is. -/
def claimOf (computer : Computer) (name : Name) : MetaM (Option (Name × Option Name)) := do
  let env ← getEnv
  let f := name ++ computer.names
  -- A whole program has a claim of its own. So far, there are only programs for x86-64.
  for part in [`compiled] ++ if computer.names.isAnonymous then [`prints, `plays] else [] do
    if env.contains (f ++ part) then return some (f ++ part, some name)
  let info ← getConstInfo name
  if ← isProp info.type then if ← forallTelescopeReducing info.type fun _ said => return kinds.any (said.isAppOf ·.head) then return some (name, none)
  return none

/-- What there is to say if a claim isn't about the answer of the function, or not about all of its arguments. A claim about something else than `f x`, like one about calls that end, says so in here. -/
def aboutAnswer (c : Claim) : MetaM (Array MessageData) := do
  let some f := c.f? | return #[]
  let some y ← c.part? c.kind.answer | throwError "I can't find the answer in this claim:{indentExpr c.said}"
  unless c.kind.onComputer do
    return #[m!"It says that the file shows this: {← quoted y}. Lean doesn't say in any proof what '{f}' itself shows, so look if that's the same"]
  let named ← c.xs.anyM fun h => return (← c.named? (← inferType h)).isSome
  unless named || y.getAppFn.isConstOf f || y.getAppFn.isConstOf (f ++ c.computer.names ++ `does) do
    return #[m!"It doesn't say that the answer is the one of '{f}'. It says that it's this one: {← quoted y}"]
  let mut says := #[]
  if [``MakesOn, ``MakesOnAnywhere].contains c.kind.head then
    let from_ ← c.xs.anyM fun h => return (← references c (← inferType h)).isSome
    unless from_ do says := says.push m!"It doesn't say that the answer comes from what '{f}' does with the references"
  let mut seen : Array Expr := #[]
  -- Some functions are for addresses of any size, and code is for one of them. That's a part of the computer.
  let bits ← c.part? `bits
  for a in ← c.its do
    if (← isProof a) || (← isClass? (← inferType a)).isSome || some a == bits then continue
    if !a.isFVar || seen.contains a then says := says.push m!"It's not about every argument, but about this one: {← quoted a}"
    else unless ← getsIt c a do says := says.push m!"It doesn't say how the code gets {← quoted a}"
    seen := seen.push a
  return says

/-- What there is to say about the computer. If somebody asks for `f`, it should be the one that they mean. -/
def aboutComputer (c : Claim) : MetaM (Array MessageData) := do
  unless c.kind.onComputer do return #[]
  let some T ← c.part? `T | throwError "I can't find the computer in this claim:{indentExpr c.said}"
  -- With functions that get handed around, there's some code in memory already. The computer is the same.
  let plain ← if T.isAppOf ``Lib.on then do pure (((← whnfR (← inferType T.appArg!)).getAppArgs[0]?).getD T) else pure T
  let mut says := #[]
  match plain.getAppFn.constName?.bind (computers.lookup ·) with
  | some names => if c.f?.isSome && names != c.computer.names then says := says.push m!"It's about another computer than {c.computer.name}: {← quoted T}"
  | none => says := says.push m!"It's about a computer that isn't one of ours: {← quoted T}"
  unless (← whnf (← mkAppM ``Target.elsewhere #[T])).isAppOf ``Option.none do says := says.push m!"On that computer, code lies outside of memory, and nobody can write to it"
  return says

/-- Is this what a bit of C should do, just the way `compile_def … trusting` says it? Then this is which one. -/
def cIn? (c : Claim) (p : Expr) : MetaM (Option Name) := do
  let some code := codeIn p | return none
  let g := c.computer.functionOf code
  let some { isC := true, stack, .. } := c.computer.callee? (← getEnv) g | return none
  let some real ← forallTelescope p fun _ said => do
    let T := said.getArg! 1
    return if T.isApp && T.appArg!.isFVar && (T.isAppOf ``X86.linuxOn || T.isAppOf ``Arm.bareOn) then some T.appArg! else none | return none
  let backend := if c.computer.names.isAnonymous then x86 else arm
  let _ : Size := ⟨backend.bits⟩
  return if Kernel.isDefEqGuarded (← getEnv) (← getLCtx) p (← conditionFor backend real g stack) then some g else none

/-- Everything that there is to say about a claim. -/
structure Reading where
  /-- The function or the theorem. -/
  subject : MessageData
  program : Bool
  /-- Why it isn't proved. -/
  unproved : Array MessageData := #[]
  /-- Axioms that aren't Lean's own. -/
  axioms  : Array Name := #[]
  /-- What can never hold. If there's something in here, the claim says nothing. -/
  never   : Array MessageData := #[]
  /-- Conditions that no reader knows. -/
  unknown : Array MessageData := #[]
  /-- The C that has to be right. -/
  codes   : Array Name := #[]
  /-- What a caller has to see to. -/
  known   : Array MessageData := #[]
  /-- Anything odd about the claim itself. -/
  notes   : Array MessageData := #[]

/-- Read a claim. `f?` is the function that it should be about. -/
def readClaim (computer : Computer) (compiled : Name) (f? : Option Name) : TermElabM Reading := do
  let info ← getConstInfo compiled
  forallTelescopeReducing info.type fun xs said => do
  let some kind := kinds.find? (said.isAppOf ·.head) | throwError "'{compiled}' isn't a claim of a kind that I know:{indentExpr said}\nIf it's a new kind, it goes into `kinds` in LeanLean/Compiler/Trusts.lean."
  let c : Claim := { kind, xs, said, f?, computer }
  let some code ← c.part? kind.code | throwError "I can't find the bytes in this claim:{indentExpr said}"
  if let some f := f? then
    let of := f ++ computer.names ++ if kind.onComputer then `code else `file
    unless code.isConstOf of do throwError "'{compiled}' isn't a claim about '{of}'."
  let mut r : Reading := { subject := m!"'{f?.getD compiled}'", program := !kind.onComputer, notes := (← aboutComputer c) ++ (← aboutAnswer c) }
  let its ← c.its
  -- These are the ones that could contradict each other.
  let mut could : Array Expr := #[]
  for x in xs do
    let type ← inferType x
    unless ← isProp type do
      if its.contains x then continue
      let (says, ok) ← readVariable c x
      if let some says := says then r := { r with known := r.known.push says }
      unless ok do
        could := could.push x
        r := { r with unknown := r.unknown.push (← shown x) }
      continue
    -- What `f` itself asks for is a part of `f`. Nobody can call it without that.
    if its.contains x then could := could.push x; continue
    if let some g ← cIn? c type then r := { r with codes := r.codes.push g }; continue
    if let some says ← readers.findSomeM? fun reader => reader c type then
      r := { r with known := r.known.push says }
      if (less? type).isSome || type == usizeIsWide || type.isAppOf ``X86.RealChip.Points || (← standsIn? type).isSome then could := could.push x
    else
      could := could.push x
      r := { r with unknown := r.unknown.push (← shown x) }
  if ← neverHold xs could f? then r := { r with never := ← could.mapM fun h => shown h }
  -- A function can answer with something like a way to add. That's what it does, and not what the claim goes by.
  if let some i ← byHandIn? info.type |>.run' (f?.elim {} NameSet.empty.insert) then
    r := { r with notes := r.notes.push m!"It goes by '{.ofConstName i}', and somebody wrote that by hand: what a value looks like, how it gets handed over, or what a sign like `<` means" }
  let axioms := (← collectAxioms compiled).filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  if info.isUnsafe then r := { r with unproved := r.unproved.push m!"its claim is marked unsafe" }
  if axioms.contains ``sorryAx then r := { r with unproved := r.unproved.push m!"somebody left the proof unfinished" }
  return { r with axioms := axioms.filter (· != ``sorryAx) }

/-- Is it worth nothing as it is? -/
def Reading.bad (r : Reading) : Bool := !r.unproved.isEmpty || !r.never.isEmpty

/-- The same in words. The worst comes first. -/
def Reading.says (r : Reading) : MessageData := Id.run do
  let list (ms : Array MessageData) : MessageData := .joinSep (ms.toList.map (m!"\n- " ++ ·)) ""
  let mut parts : Array MessageData := r.unproved.map fun why => m!"{r.subject} isn't proved: {why}."
  unless r.axioms.isEmpty do parts := parts.push m!"The proof about {r.subject} rests on this, and nobody has proved it: {.joinSep (r.axioms.toList.map .ofConstName) ", "}"
  let one := r.unknown.size == 1
  if !r.never.isEmpty then
    parts := parts.push m!"The claim about {r.subject} is worth nothing, because {if r.never.size == 1 then "this" else "all of this together"} can never hold:{list r.never}"
  else if !r.unknown.isEmpty then
    parts := parts.push m!"The claim about {r.subject} has {if one then "a condition" else "conditions"} that I don't know. If {if one then "it" else "they"} can never hold, then the claim is worth nothing:{list r.unknown}\n\
      I couldn't prove that {if one then "it never holds" else "they never hold"}. That doesn't mean that {if one then "it ever does" else "they ever do"}."
  unless r.codes.isEmpty do parts := parts.push m!"{r.subject} trusts this code to do what it should, without a proof: {.joinSep (r.codes.toList.map fun g => m!"{g}") ", "}"
  if parts.isEmpty then parts := parts.push m!"{r.subject} trusts no other code.{if r.known.isEmpty && r.notes.isEmpty then " It's proved all the way down." else ""}"
  unless r.known.isEmpty || !r.never.isEmpty do parts := parts.push m!"{if r.program then "The proof needs this:" else "The proof is about calls where this holds:"}{list r.known}"
  unless r.notes.isEmpty do parts := parts.push m!"About the claim itself:{list r.notes}"
  return .joinSep parts.toList "\n"

/-- What `#trusts` does. -/
def showTrusts (computer : Computer) (f : Syntax) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if let some { isC := true, .. } := computer.callee? (← getEnv) name then
    unless (← getEnv).contains (name ++ computer.names ++ `compiled) do return ← logInfoAt f m!"'{name}' is C itself. Nobody has proved what it does."
  let some (compiled, f?) ← liftTermElabM <| claimOf computer name | throwErrorAt f "There's no claim about the machine code of '{name}'{computer.after}."
  let r ← liftTermElabM <| withRef f <| readClaim computer compiled f?
  if r.bad then logWarningAt f r.says else logInfoAt f r.says

/-- `#trusts f` says what the claim about `f`'s machine code takes for granted, and `#trusts f for arm` does the same for Arm. It reads the claim itself:

- **C** that nobody proved, by name.
- **What a caller has to see to,** in words, like a number that has to fit in a register.
- **A condition that it doesn't know,** as it stands there. If a condition can never hold, the claim is worth nothing. `#trusts` tries to prove that and gives a warning if it can. No program can find out every time, so if it can't, that's for you to look at.
- **Anything odd about the claim itself:** a proof that isn't finished, axioms that aren't Lean's own, another computer, or a claim that's only about some arguments.

It says "proved all the way down" only if there's nothing to say. It works for whole programs from `compile_program` too, and for a theorem of your own, like `#trusts my_theorem`, if that's a claim. -/
elab (name := trustsCmd) "#trusts " f:ident : command => showTrusts x64 f

@[inherit_doc trustsCmd]
elab "#trusts " f:ident " for " &"arm" : command => showTrusts arm64 f

/-! ## What it costs

`#cost` says "proved", so it reads the claim first, just as `#trusts` does. -/

open Costs in
def showCost (c : Computer) (f : Syntax) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if let some { isC := true, .. } := c.callee? (← getEnv) name then
    logInfoAt f m!"'{name}' is C itself. Nobody has proved what it costs."
    return
  let some said ← (if (← getEnv).contains (name ++ c.names ++ `code) then liftTermElabM <| costOf? c name else pure none) | throwErrorAt f "There's no {c.name} machine code of '{name}'."
  unless ← liftTermElabM <| costHolds c name do throwErrorAt f "There's a '{name ++ c.names}.cost', but it isn't what the claim about the machine code says, so somebody wrote it by hand. Only compile_def makes one that's proved."
  let compiled := name ++ c.names ++ `compiled
  let r ← liftTermElabM <| withRef f <| readClaim c compiled (some name)
  let costs := m!"'{name}' costs {said.words}."
  if let some why := r.unproved[0]? then return ← logWarningAt f m!"{costs} That isn't proved: {why}."
  unless r.never.isEmpty do return ← logWarningAt f m!"{costs} The claim that says so is worth nothing, because it has a condition that can never hold. `#trusts` shows it."
  unless r.axioms.isEmpty do return ← logWarningAt f m!"{costs} The proof rests on this, and nobody has proved it: {.joinSep (r.axioms.toList.map .ofConstName) ", "}"
  logInfoAt f m!"{costs} {howSure (← liftTermElabM <| trustedC compiled)}."

/-- `#cost f` says what `f`'s machine code costs: how many bytes it has, how much of the stack it needs at most, and how much new memory. `#cost f for arm` does the same for Arm. It reads `f.cost`, and
`f.cost_holds` proves that. If the claim about `f` isn't worth anything, like one with an unfinished proof, it says that too. -/
elab (name := costCmd) "#cost " f:ident : command => showCost x64 f

@[inherit_doc costCmd]
elab "#cost " f:ident " for " &"arm" : command => showCost arm64 f

end LeanLean.Compile.Trusts
