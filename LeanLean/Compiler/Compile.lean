import LeanLean.Compiler.Cost
import LeanLean.Compiler.ReadNew
import LeanLean.Compiler.Quick
import LeanLean.Compiler.X86.Code
import LeanLean.Compiler.X86.Real
import LeanLean.Compiler.X86.Functions
import LeanLean.Compiler.Arm.Code
import LeanLean.Compiler.Arm.Real
import LeanLean.Compiler.Arm.Functions

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions with up to six numbers for an argument (eight on Arm), that add,
subtract and compare, multiply, divide and work with bits, load and store in memory they own, load from memory they were lent, choose with `if` and `match`, call other
functions, call themselves, and ask for new memory.

There are three parts: a small language for the middle (`Middle.lean`), a way from there to bytes, and the command here, which reads a Lean function with the help of
`Read.lean`. The way to bytes comes with one proof for every chip that has registers (`Chip.lean` and `Code.lean`), and each kind of computer says which instructions to use for the small
steps, and proves that those do what they should (`X86/Code.lean`, `X86/Numbers.lean` and `Arm/Code.lean`). Only the proofs matter for trust. If the command
reads a function wrongly, the theorem doesn't check, and there's no code.

It doesn't know what a `Buf` is. It opens up `Buf.get` and `Buf.set` like any other function, down to the steps with a permission in
`Machine/Permission.lean`. So a piece that you build yourself out of permissions works the same way.

It opens up any other function too, and puts what that does right where it's used. It makes a call instead if the function is marked with Lean's own
`@[noinline]`, if it calls itself, or if it's C. Then all that it uses is the promise that comes with the other function's code.

## Functions that call themselves

The code always comes back, so somebody has to prove that the function ends. Lean asks for that already when you write the function: something has to get smaller each time,
and `termination_by` says what. Here that's called the measure. The proof about the code goes by the same measure: if the claim holds for everything smaller, it holds for this.

- If the function calls itself as the very last thing, the code jumps back to its start. That's a loop, and it needs no more stack the second time than the first time.
- Otherwise each call takes a bit of the stack, and nobody can say how much with a single number. So the claim says it with the measure: `24 * n + 8` boxes, say. The depth
  can't be more than the measure, because that gets smaller each time. There has to be that much, so the claim has a condition that it's less than 2 GB.

## Functions that ask for memory

A function in `New` gets one more argument that you don't see in Lean: the heap. The code gets the place where the heap's first note is, in the register after its own arguments, and it
calls the heap's functions from `Programs/Heap/Code.lean`, or from `Programs/Heap/Arm.lean`. What nobody uses any more goes back as soon as possible. An answer takes two registers, and if the second one is 0, it's the error.
The claim is `Runs`. -/

namespace LeanLean.Compile

/-- So many bytes out of one large number, the lowest byte first. -/
def unpack : (count n : Nat) → List Byte
  | 0, _ => []
  | count + 1, n => BitVec.ofNat 8 n :: unpack count (n >>> 8)

/-! ## Putting functions together

`compile_def` works out the bytes of a function's own part once, with gaps for the calls, and proves that it does the right thing wherever it stands, if the functions that it calls stand further on. The code
of a function has its own part and then the part of every function that it needs, each of them once, whoever calls it. For that, only the gaps have to be filled in. -/

theorem size_append {a b : List Byte} {n k : Nat} (h : a.length = n) (more : b.length = k) : (a ++ b).length = n + k := by rw [List.length_append, h, more]

theorem put_length {P : Pieces} {s : Shape} {n : Nat} (h : hasLength (P.filled (fun _ => 0) s) n = true) (at_ : Nat) (begins : List Nat) : (P.put at_ begins s).length = n :=
  (Pieces.filled_length _ _ s).trans (hasLength_eq h)

/-- Code that nobody can put together anew, like C: it's there just as it is. -/
def Alone (code whole : List Byte) (at_ : Nat) : Prop := Sits whole code at_

theorem drop_none {code rest : List Byte} (h : code = rest) : code.drop 0 = rest := h

end LeanLean.Compile

namespace LeanLean.Compile.Command
open Lean Meta Elab Elab.Command

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

section
variable [Size]

def x86 : Backend where
  toComputer := x64
  limits     := X86.limits
  ok         := X86.pieces.ok
  reach      := X86.pieces.reach
  shape      := X86.pieces.shape
  filled     := X86.pieces.filled
  call to at_ := X86.pieces.bytes (X86.pieces.call to at_)
  even       := X86.pieces.even
  keeps      := X86.pieces.keeps
  frame      := X86.pieces.frame
  pieces     := ``X86.pieces
  target     := ``X86.linux
  speaks     := ``X86.onLinux
  real       := ``X86.RealChip
  onto       := ``X86.linuxOn
  speaksReal := ``X86.onReal
  moves      := ``X86.on_real
  movesNew   := ``X86.runs_on_real
  handed      := ``X86.handed
  handedRight := ``X86.handed_right

def arm : Backend where
  toComputer := arm64
  limits     := Arm.limits
  ok         := Arm.pieces.ok
  reach      := Arm.pieces.reach
  shape      := Arm.pieces.shape
  filled     := Arm.pieces.filled
  call to at_ := Arm.pieces.bytes (Arm.pieces.call to at_)
  even       := Arm.pieces.even
  keeps      := Arm.pieces.keeps
  frame      := Arm.pieces.frame
  pieces     := ``Arm.pieces
  target     := ``Arm.bare
  speaks     := ``Arm.onBare
  real       := ``Arm.RealChip
  onto       := ``Arm.bareOn
  speaksReal := ``Arm.onReal
  moves      := ``Arm.on_real
  movesNew   := ``Arm.runs_on_real
  handed      := ``Arm.handed
  handedRight := ``Arm.handed_right

/-- These bytes, out of one large number. -/
def inNumber (bytes : List Byte) : Expr :=
  mkApp2 (mkConst ``unpack) (mkRawNatLit bytes.length) (mkRawNatLit (bytes.foldr (fun b n => n <<< 8 ||| b.toNat) 0))

/-- One list of bytes after the other. -/
def oneAfter (a b : Expr) : Expr :=
  let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) list list list (mkApp2 (mkConst ``instHAppendOfAppend [0]) list (mkApp (mkConst ``List.instAppend [0]) (mkConst ``Byte))) a b

/-- More than 4096 bytes come out of several numbers, because going through a very large one takes long. -/
def inPieces (bytes : List Byte) : Expr :=
  if bytes.length ≤ 4096 then inNumber bytes else
    let all := bytes.toArray
    let last := (all.size - 1) / 1024
    let piece (i : Nat) := inNumber (all.extract (1024 * i) (1024 * (i + 1))).toList
    (List.range last).foldr (oneAfter <| piece ·) (piece last)

/-- A program that runs gets the bytes of `code` out of large numbers: `code.packed`. Lean turns every definition that can run into C, and a list with a thousand bytes, written out, is a megabyte of that. The switch
from one to the other is a theorem (`@[csimp]`), so nobody has to believe it. -/
def addPacked (code : Name) (bytes : List Byte) : MetaM Unit := do
  let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  let packed := code ++ `packed
  addAndCompile <| .defnDecl { name := packed, levelParams := [], type := list, value := inPieces bytes, hints := .abbrev, safety := .safe }
  let same := code ++ `eq_packed
  -- Comparing two lists at once goes as deep as they're long. For long ones, it goes byte by byte.
  let proof := if bytes.length ≤ 4096 then mkApp2 (mkConst ``Eq.refl [1]) list (mkConst code)
    else mkApp3 (mkConst ``sameBytes_eq) (mkConst code) (mkConst packed) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  addDecl <| .thmDecl { name := same, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) list (mkConst code) (mkConst packed), value := proof }
  Lean.Compiler.CSimp.add same .global

/-- Write down bytes, as a definition of their own. The proofs see the plain list, and a program that runs gets them from `addPacked`. -/
def addBytes (code : Name) (bytes : List Byte) : MetaM Unit := do
  addDecl <| .defnDecl { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := toExpr bytes, hints := .abbrev, safety := .safe }
  addPacked code bytes

/-- Give the places that a function is about a name. What the reader writes for "the function that I call is there" isn't a proof of anything, and `finish` puts the real one there. -/
def withPlacesFor {α : Type} (k : Places → MetaM α) : MetaM α := do
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  let link ← mkArrow list (← mkArrow nat (mkSort 0))
  withLocalDeclD `whole list fun whole => withLocalDeclD `at_ nat fun at_ => do
    withLocalDeclD `begins (← mkArrow nat nat) fun begins => do
      withLocalDeclD `links (← withLocalDeclD `L link fun L => withLocalDeclD `f nat fun f => mkForallFVars #[L, f] (mkApp2 L whole (mkApp begins f))) fun links => k { whole, at_, begins, links }

/-- A function and everything that it needs, each of them once, and what somebody calls comes before whoever calls it. -/
partial def inOrder (part? : Name → Option Part) (n : Name) (seen : NameSet × Array Name) : NameSet × Array Name := Id.run do
  if seen.1.contains n then return seen
  let mut (been, done) := (seen.1.insert n, seen.2)
  for o in ((part? n).map (·.others)).getD #[] do (been, done) := inOrder part? o (been, done)
  return (been, done.push n)

/-- Where everything that a function needs stands in its code: for each one, itself first, its name, its first byte and how long it is. `alone` says how long code is that nobody can put together anew. -/
def standing (part? : Name → Option Part) (alone : Name → Nat) (self : Name) : Array (Name × Nat × Nat) :=
  ((inOrder part? self ({}, #[])).2.reverse.foldl (init := (#[], 0)) fun (all, at_) n =>
    let length := ((part? n).map (·.length)).getD (alone n)
    (all.push (n, at_, length), at_ + length)).1

/-! ## One way through the function -/

/-- How a way ends. -/
inductive Finish where
  /-- With an answer: its numbers with their proofs, the line of the account that has its memory, and maybe the proof that nothing gets lost in registers. -/
  | done (answer : Array (Num × Expr)) (words : Array Expr) (line : Nat) (piece memory : Expr) (whole? : Option Expr)
  /-- By starting all over. `came` is the new argument. -/
  | again (args : List Num) (gives came : Expr) (line : Nat) (piece memory loans : Expr) (self : Nat)

/-- Everything about one way through the function. -/
structure Leaf where
  events  : Array Event
  selves  : Array Self
  rooms   : Array (Expr × Expr × Nat)
  gs      : Expr
  acts    : Expr
  /-- The same, the newest first. -/
  done    : Expr
  held    : Expr
  /-- Where in `held` the memory of the answer is, or of the next argument. -/
  spot    : Nat
  account : Expr
  /-- What the function comes to on this way, and why. -/
  value   : Expr
  same?   : Option Expr
  finish  : Finish
  /-- The proof that no box gets lost, up to the last line of the account. -/
  keeps?  : Option Expr
  /-- For a function that may ask for memory: the proofs that this is what it says, and that the heap is still where it was. -/
  goes?   : Option (Expr × Expr) := none

/-- All the ways. A question has two sides: one where it's true and one where it isn't, each with a name for the proof of that. -/
inductive Ways where
  | one (l : Leaf)
  | two (q : Question) (yes : Expr × Ways) (no : Expr × Ways)

instance : Inhabited Leaf := ⟨⟨#[], #[], #[], default, default, default, default, 0, default, default, none, .done #[] #[] 0 default default none, none, none⟩⟩

/-- The argument, taken apart as far as there are permissions in it. -/
partial def openUp (x : Expr) (put : (hole piece : Expr) → ReadM Unit) : ReadM Expr := do
  unless ← carries x do return x
  let type ← whnf (← inferType x)
  if type.isAppOf ``Permission then
    let hole ← mkFreshExprSyntheticOpaqueMVar type
    modify fun s => { s with holes := s.holes.push (hole, x) }
    put hole type.appArg!
    return hole
  let .const c us := type.getAppFn | oops x "I can't look into a value of this type yet."
  let some info := getStructureInfo? (← getEnv) c | oops x "I can't look into a value of this type yet."
  let fields ← (Array.range info.fieldNames.size).mapM fun i => openUp (.proj c i x) put
  return mkAppN (mkConst (getStructureCtor (← getEnv) c).name us) (type.getAppArgs ++ fields)

/-- The permissions that are still in something that has been worked out. -/
partial def permissions (e : Expr) : ReadM (Array Nat) := do
  unless ← carries e do return #[]
  if e.isMVar then return #[← line e]
  let e ← whnfCore e
  unless ← isConstructorApp e do oops e "I can't tell what's in here."
  e.getAppArgs.flatMapM permissions

/-- The proof that everything is on the last line of the account. -/
def lastLine (s : Reading) (value : Expr) (finish : Finish) : ReadM Expr := do
  let r ← read
  let line := match finish with | .done _ _ line .. => line | .again _ _ _ line .. => line
  let memory := match finish with | .done _ _ _ _ memory _ => memory | .again _ _ _ _ _ memory .. => memory
  let piece := s.tokens[line]!.piece
  let last ← memoryPiece <| match finish with | .done .. => value | .again _ _ came .. => came
  -- The newest one comes first, as in `done`.
  let (_, back) := (s.acts.zip s.backs).foldl (init := (listOf (sized ``Act) [], sized ``gives_nil)) fun (as, hs) (a, h) =>
    (mkApp3 (mkConst ``List.cons [0]) (sized ``Act) a as, mkAppN (sized ``gives_more) #[a, as, h.get!, hs])
  return mkAppN (sized ``Ledger.all_kept) #[r.start, r.lent, s.done, piece, s.account, back, last, memory]

/-- The arguments of the next round, the way they come in. -/
def nextParts (args : Array Expr) : ReadM (Array Expr) := do
  let r ← read
  let fType ← typeAt r.self
  let parts ← (← realArgs args[:r.own]).mapM fun (x, i) => comesInHere fType x i
  return if r.new?.isNone then parts else parts.push args.back!

/-- Take the arguments apart. If there's more than one with memory, the account starts with the memory of all of them. -/
def begin_ (parts : Array Expr) (owned : Array (Expr × Nat)) : ReadM Unit := do
  let r ← read
  let own? := owned[0]?.map (·.2)
  modify fun s => { s with tokens := #[{ hole := mkConst ``Unit, term := mkConst ``Unit, piece := erased r.start }] }
  let lines ← if owned.size > 1 || r.new?.isSome then split 0 r.came r.whole else pure #[]
  if parts.size > 1 && owned.size ≤ 1 && r.new?.isNone then
    let (m, h) ← memoryOf parts.toList own?
    let piece := erased r.start
    account ``Ledger.as #[mkNatLit 0, piece, isThere piece, erased m, mkApp3 (sized ``same_piece) r.start m h]
    crossOff 0
    modify fun s => { s with tokens := s.tokens.push { hole := mkConst ``Unit, term := mkConst ``Unit, piece := erased m } }
  let only := (← get).tokens.size - 1
  modify fun s => { s with only }
  for x in parts do
    -- A value to look at. Its memory is in the list of loans, but there's no permission for it.
    if let some a ← atParts? x then
      modify fun s => { s with loans := s.loans.push (x, a[5]!), seen := s.seen.push { val := a[3]!, word := a[6]!, stands := a[7]!, loan := s.loans.size, piece := a[5]! } }
      continue
    let (lent, x) := if x.isAppOf ``Lent.mk then (true, x.appArg!) else (false, x)
    unless ← carries x do continue
    let piece := erased (← memoryPiece x)
    let count := (← get).holes.size
    let first := (lines.find? (·.1 == x)).elim only (·.2.1)
    let opened ← openUp x fun hole c => do
      let wrong := "This permission isn't for the memory that comes with the argument."
      if lent then
        unless ← alike c piece <||> alike (← mkAppM ``Erased.out #[c]) piece.appArg! do oops x wrong
        modify fun s => { s with loans := s.loans.push (hole, piece.appArg!) }
      else
        let some i ← lineFor? first c | oops x wrong
        modify fun s => { s with tokens := s.tokens.modify i ({ · with hole, term := x }) }
    unless (← get).holes.size ≤ count + 1 do oops x "So far an argument can only have one permission in it."
    modify fun s => { s with opened := s.opened.push (opened, x), closed := 0, stand := {} }
    -- Can this block go back to the heap?
    if r.new?.isSome && !lent && (← whnfR (← inferType x)).isAppOf ``Buf then
      if let some h ← findLocalDeclWithType? (keepType x) then addHome x (mkFVar h)

/-- Go through the function once. `parts` are its arguments the way they come in, and `body` is what it does. With a mark, begin there, and not at the start. -/
def oneWay (parts : Array Expr) (body : Expr) (mark? : Option Mark := none) : ReadM Leaf := do
  let r ← read
  let owned ← parts.zipIdx.filterM fun (x, _) => return !(← isLoan x) && (← carries x)
  if mark?.isNone then begin_ parts owned
  let only := (← get).only
  let opened := (← get).opened
  let body := body.replaceFVars (opened.map (·.2)) (opened.map (·.1))
  let (found, goes?) ← match r.new? with
    | none => do
      let found ← goThrough ((mark?.map (·.rest)).getD body) (last := true)
      let same? ← (← get).frames.foldrM (init := found.same?) fun (e, now, h) same? => andThen e now found.val (some h) same?
      pure ({ found with same? }, none)
    | some m => do
      let h := r.params.back!
      let heap := h.replaceFVars (opened.map (·.2)) (opened.map (·.1))
      let β := (← whnfR (← inferType m)).appArg!
      let all := .lam `a addressType (mkApp2 (sized ``Piece.Has) r.start (.bvar 0)) .default
      let w : Walk := { all, β, m₀ := m, h₀ := h, now := m, frames := [], heap, leads := mkAppN (sized ``Asks.Leads.here) #[β, all, m, h]
                        head := mkApp2 (mkConst ``rfl [1]) (mkConst ``Word) (mkApp (sized ``Heap.head) h) }
      match ← walk (w.swapNow body r.unfolds?) with
      | .done w answer goes => pure (({ val := ← mkAppM ``WithHeap.mk #[answer, w.heap] } : Found), some (goes, w.head))
      | .again w args k => do
        -- What comes of the next round comes of this one.
        let me := (← get).selves[k]!
        let some l := r.loop? | throwError "no loop"
        let y := mkAppN l.tidy args
        let ε := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``OutOfMemory) β
        let (a, h') := (answerOf ε y, heapOf ε y)
        let came ← withHeap (← parts.zipIdx.mapM fun (_, i) => return (← nextParts args)[i]!)
        let some (i, _) ← gather? came | throwError "There's no heap here."
        let s ← get
        let m' ← memoryPiece came
        let mine := mkAppN (sized ``Ledger.mine) #[r.start, r.lent, s.done, heldList s.tokens, s.account, mkNatLit (s.spot i), s.tokens[i]!.piece, isThere s.tokens[i]!.piece,
          m', ← isOut m']
        let all' := .lam `a addressType (mkApp2 (sized ``Piece.Has) m' (.bvar 0)) .default
        let goes := mkAppN (sized ``Asks.Goes.mono) #[β, all, all', w.now, w.heap, h', a, me.goes, mine]
        modify fun s => { s with gathered? := some i }
        pure (({ val := mkAppN (← itself r.self) args } : Found), some (mkApp3 w.leads a h' goes, ← w.moveHead h' me.head))
  let kept ← if (← get).again?.isSome then pure #[] else permissions found.val
  let finish : Finish ← match (← get).again? with
    | some k =>
      let parts ← nextParts (← afterSize r.self found.val.getAppArgs)
      let holes ← parts.mapM fun x => do if x.isAppOf ``Lent.mk then holesIn x.appArg! else return #[]
      let own ← parts.zipIdx.filterM fun (x, _) => return !(← isLoan x) && (← carries x)
      let words ← parts.toList.flatMapM fun x => return (← numbers x).toList
      -- With a part of the stack for itself, the function puts all of these away first. So each one that isn't in its place already has to be a thing that it can put away.
      let L := r.backend.limits
      let there (i : Nat) : Num → Bool
        | .got _ => true
        | .arg j => j == i || (L.stay ≤ j && j < L.args)
        | _ => false
      let words ← if r.framed then words.zipIdx.mapM fun (w, i) => note w (do lending #[] (heldList (← get).tokens)) (there i) else pure words
      let (nums, gives) ← several words
      let came ← if r.new?.isSome then withHeap parts else together parts.toList
      let (line, memory) ← if let some i := (← get).gathered? then do pure (i, ← isOut (← memoryPiece came)) else if own.size > 1 then do
          let some l ← gather? came | oops found.val "I can't tell what comes next."
          pure l
        else do
          let line ← match own[0]? with
            | some (x, _) => tidyLine (← line (← holesIn x)[0]!) (← memoryPiece x)
            | none => pure only
          let (m, h) ← memoryOf parts.toList (own[0]?.map (·.2))
          pure (line, mkApp3 (sized ``is_out) (← memoryPiece came) m h)
      let mut loans := mkApp (sized ``loans_none) r.lent
      let mut looks := []
      for (hs, x) in (holes.zip parts).reverse do
        let (i, l) ← if let some a ← atParts? x then do
            let some i := (← get).loans.findIdx? (·.2 == a[5]!) | oops found.val "I can't tell where this loan comes from."
            pure (i, a[5]!)
          else do
            let some hole := hs[0]? | continue
            let some i := (← get).loans.findIdx? (·.1 == hole) | oops found.val "I can't tell where this loan comes from."
            pure (i, ← memoryPiece (x.appArg!))
        loans := mkAppN (sized ``loans_more) #[r.lent, pieces looks, l, mkNatLit i,
          rflOf (mkApp (mkConst ``Option [0]) (sized ``Piece)) (mkApp2 (mkConst ``some [0]) (sized ``Piece) l), loans]
        looks := l :: looks
      pure <| .again nums gives came line (← get).tokens[line]!.piece memory loans k
    | none =>
      let s ← get
      if s.tokens.zipIdx.any fun (t, i) => t.live && t.hole.isMVar && !kept.contains i then
        throwError "'{r.self}' forgets memory that it owns, and only a function in `New` has a heap to give that back to.\n\
          If it only looks at that, mark the argument with @&. Then it's only lent."
      let words ← numbers found.val
      let answer ← words.mapM word
      unless (0 < answer.size || (← carries found.val)) && answer.size ≤ 2 do throwError "So far I can only give back one number or two. '{r.self}' gives back {answer.size}."
      let y := found.val
      learn y
      let (conditions, all) ← wholeOf y
      let proofs ← conditions.mapM proveMore?
      let (line, memory) ← match ← gather? y with
        | some l => pure l
        | none => do
          let some h ← noMemory? y | oops y "I can't tell what's in here."
          pure (only, mkApp3 (sized ``is_out) (← memoryPiece y) noPiece h)
      pure <| .done answer words line (← get).tokens[line]!.piece memory (if proofs.all (·.isSome) then some (all (proofs.map (·.get!))) else none)
  -- It's done. Now every placeholder becomes what it stands for.
  let s ← get
  let keeps? ← if owned.isEmpty || !s.backs.all (·.isSome) then pure none else some <$> lastLine s found.val finish
  r.gs.mvarId!.assign (listOf (sized ``Got) (s.everything (max r.most (r.backend.limits.room r.words.size))).toList)
  for (hole, _) in s.holes do unless ← hole.mvarId!.isAssigned do hole.mvarId!.assign (← known hole)
  let all (e : Expr) : ReadM Expr := instantiateMVars e
  return {
    events := ← s.events.mapM fun
      | .step st act does kind => do
        let kind ← match kind with
          | .load b => pure <| .load (← all b)
          | .loadWord w => pure <| .loadWord (← all w)
          | .note w h => pure <| .note (← all w) (← all h)
          | .tidy => pure .tidy
          | .store => pure .store
          | .storeWord => pure .storeWord
          | .call a n => pure <| .call (← all a) (← all n)
        return .step st (← all act) (← all does) kind
      | .chose c yes right => return .chose c yes (← all right)
    selves := ← s.selves.mapM fun me => return { me with args := ← me.args.mapM all, less := ← all me.less, fits := ← me.fits.mapM (·.mapM all) }
    rooms := ← s.rooms.mapM fun (mark, n, i) => return (mark, ← all n, i)
    gs := ← all r.gs
    acts := ← all (listOf (sized ``Act) s.acts.toList)
    done := ← all s.done
    held := ← all (heldList s.tokens)
    spot := s.spot (match finish with | .done _ _ line .. => line | .again _ _ _ line .. => line)
    account := ← all s.account
    value := ← all found.val
    same? := ← found.same?.mapM all
    keeps? := ← keeps?.mapM all
    goes? := ← goes?.mapM fun (g, h) => return (← all g, ← all h)
    finish := ← match finish with
      | .done answer words line piece memory whole? =>
        pure <| Finish.done (← answer.mapM fun (n, h) => return (n, ← all h)) (← words.mapM all) line (← all piece) (← all memory) (← whole?.mapM all)
      | .again args gives came line piece memory loans k =>
        pure <| Finish.again args (← all gives) (← all came) line (← all piece) (← all memory) (← all loans) k }

/-- Go through the function. The first time, that's until there's a question. Then it goes on from there, once for each answer. `shared` remembers what's the same for all of them: the functions that it calls, for example. -/
partial def allWays (r : Reader) (start : Reading) (parts : Array Expr) (body : Expr) (shared : IO.Ref Reading) (mark? : Option Mark := none) : MetaM Ways := do
  if r.trail.size > 40 then throwError "This has too many questions on one way."
  if let some m := mark? then setMCtx m.mctx
  let gs ← if mark?.isSome then pure r.gs else mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``List [0]) (sized ``Got))
  let r := { r with gs, names := (← getLCtx).numIndices }
  r.mark.set none
  let start := (mark?.map (·.state)).getD start
  let old ← shared.get
  let go : ReadM (Leaf ⊕ Question) := do
    try return .inl (← oneWay parts body mark?)
    catch e =>
      if let .internal id _ := e then
        if id == askFirst then if let some q := (← get).question? then return .inr q
      throw e
  let (result, s) ← (go.run r).run { start with fns := old.fns, busy := old.busy, made := old.made, tried := old.tried, carried := old.carried }
  shared.set { start with fns := s.fns, busy := s.busy, made := s.made, tried := s.tried, carried := s.carried }
  match result with
  | .inl l => return .one l
  | .inr q =>
    let mark? := (← r.mark.get) <|> mark?
    let side (yes : Bool) := withLocalDeclD `h (if yes then q.prop else not q.prop) fun h => do
      return (h, ← allWays { r with trail := r.trail.push (yes, h) } start parts body shared mark?)
    return .two q (← side true) (← side false)

namespace Ways

partial def leaves : Ways → Array Leaf
  | one l => #[l]
  | two _ yes no => yes.2.leaves ++ no.2.leaves

/-- The tree for the middle. What happens before a question is the same on every way through it. -/
partial def tree (w : Ways) (done : Nat := 0) : Tree :=
  let l := w.leaves[0]!
  let steps (events : Array Event) (end_ : Tree) := events.foldr (init := end_) fun e t => match e with | .step s .. => .step s t | _ => t
  match w with
  | one l => steps l.events[done:] <| match l.finish with
    | .done answer .. => .done (answer.map (·.1)).toList
    | .again args .. => .again args
  | two q yes no =>
    let rest := l.events[done:].toArray
    let n := (rest.findIdx? (· matches .chose ..)).getD rest.size
    let yes := yes.2.tree (done + n + 1)
    let no := no.2.tree (done + n + 1)
    steps rest[:n] (if q.flip then .choose q.cond no yes else .choose q.cond yes no)

/-- Which things a number needs. -/
def needed : Num → List Nat → List Nat
  | .got k, l => if l.contains k then l else k :: l
  | .two _ a b, l => needed a (needed b l)
  | .byte a, l | .not a, l => needed a l
  | _, l => l

/-- Which things a step needs itself. -/
def neededBy (s : Step) (l : List Nat) : List Nat := match s with
  | .load p | .loadWord p => needed p.base l
  | .note v => needed v l
  | .store p v | .storeWord p v => needed p.base (needed v l)
  | .call _ args .. => args.foldr needed l
  | .forget _ | .save .. => l

/-- Which things are needed from this point on. -/
def neededIn : Tree → List Nat
  | .step s rest => neededBy s (neededIn rest)
  | .choose (.same a b) yes no | .choose (.below a b) yes no =>
    let l := neededIn yes
    needed a (needed b ((neededIn no).foldl (fun l k => if l.contains k then l else k :: l) l))
  | .done answer => answer.foldr needed []
  | .again args => args.foldr needed []

/-- How many steps is it until thing number `k` is needed? If that's never, it's a step more than there are. -/
def waits (k : Nat) : Tree → Nat
  | .step s rest => if (neededBy s []).contains k then 0 else waits k rest + 1
  | .choose (.same a b) yes no | .choose (.below a b) yes no => if (needed a (needed b [])).contains k then 0 else min (waits k yes) (waits k no) + 1
  | .done answer => if (answer.foldr needed []).contains k then 0 else 1
  | .again args => if (args.foldr needed []).contains k then 0 else 1

/-- The things in `l` that are still needed. Those that aren't leave a gap, and the last ones move there. -/
def packed (l : List Nat) (need : List Nat) : List Nat := Id.run do
  let mut all := l.toArray
  let mut out := []
  let mut i := 0
  while i < all.size do
    if need.contains all[i]! then
      out := all[i]! :: out
      i := i + 1
    else
      -- The last one goes here, if it's needed itself.
      while i < all.size && !need.contains all.back! do all := all.pop
      if i < all.size then
        out := all.back! :: out
        all := all.pop
        i := i + 1
  return out.reverse

/-- Forget what's not needed any more before every call, because a call has to put away everything that the function still has. And do it as soon as there are `full` things in registers. -/
partial def Tree.tidied (full : Nat) (g : Nat) (l : List Nat) (t : Tree) : Tree :=
  let need := neededIn t
  let now := match t with | .step (.call ..) _ => true | _ => full ≤ l.length
  if now && l.any (!need.contains ·) then
    let keep := packed l need
    .step (.forget keep) (go keep)
  else go l
where
  go (l : List Nat) : Tree := match t with
    | .step s rest => .step s (Tree.tidied full (s.after g) (s.live ⟨l, []⟩ g).regs rest)
    | .choose c yes no => .choose c (Tree.tidied full g l yes) (Tree.tidied full g l no)
    | t => t

/-- If the registers aren't enough even so, the function gets a part of the stack for itself, and puts things away there. Each one that it puts away stays there, and whatever needs it takes it from there.
- Before a call, that's everything that's still needed after it. A call would have to put it on the stack anyway.
- When it starts all over, it's all the new numbers.
- Before anything else, it's what's too much for `full` registers. Those that aren't needed for the longest time go first.

A place that's free again gets used again. The state counts how many there are. -/
partial def Tree.spread (full : Nat) (g : Nat) (l : List Nat) (put : Array (Option Nat)) (t : Tree) : StateM Nat Tree := do
  let need := neededIn t
  let still : List Nat := l.filter (need.contains ·)
  let away : List Nat := match t with
    | .step (.call ..) rest => let after := neededIn rest; still.filter (after.contains ·)
    | .again _ => still
    | _ => if still.length ≤ full then [] else (((still.map fun k => (waits k t, k)).toArray.qsort fun a b => decide (a.1 > b.1)).toList.take (still.length - full)).map (·.2)
  let mut put := put
  let mut saves := #[]
  for k in away do
    let at_ := (put.findIdx? fun there => !there.any (need.contains ·)).getD put.size
    put := if at_ < put.size then put.set! at_ (some k) else put.push (some k)
    saves := saves.push (Step.save k at_)
  modify (max put.size)
  let now := away.length > 0 || full ≤ l.length || (t matches .step (.call ..) _)
  let keep := if now then packed l (need.filter (!away.contains ·)) else l
  let rest ← match t with
    | .step s rest => pure <| .step s (← Tree.spread full (s.after g) (s.live ⟨keep, []⟩ g).regs put rest)
    | .choose c yes no => pure <| .choose c (← Tree.spread full g keep put yes) (← Tree.spread full g keep put no)
    | t => pure t
  return saves.foldr .step (if keep == l then rest else .step (.forget keep) rest)

/-- The same steps as in the tree, for one way: what the tree forgets or puts away, the way does too. -/
partial def along (l : Leaf) (t : Tree) : Leaf := Id.run do
  let mut t := t
  let mut events := #[]
  let mut places := #[]
  for e in l.events do
    let (more, now) := tidying t #[]
    events := events ++ more
    t := now
    places := places.push events.size
    events := events.push e
    match e, t with
    | .step .., .step _ rest => t := rest
    | .chose _ yes _, .choose _ y n => t := if yes then y else n
    | _, _ => pure ()
  events := events ++ (tidying t #[]).1
  let size := events.size
  return { l with events, rooms := l.rooms.map fun (a, b, i) => (a, b, places[i]?.getD size) }
where
  /-- These steps aren't acts, so there's nothing to prove about them. -/
  tidying (t : Tree) (out : Array Event) : Array Event × Tree := match t with
    | .step s rest => if s.isAct then (out, t) else tidying rest (out.push (.step s (mkConst ``True) (mkConst ``True) .tidy))
    | _ => (out, t)

partial def map (f : Leaf → Leaf) : Ways → Ways
  | one l => one (f l)
  | two q (h, yes) (h', no) => two q (h, map f yes) (h', map f no)

/-- Put a proof together from one for each way. -/
partial def prove (w : Ways) (goal : Expr) (leaf : Leaf → MetaM Expr) (answers : Array Expr := #[]) : MetaM Expr := do
  match w with
  -- Here all the answers on the way get their numbers at once. Going through the proof again for every question would take far longer.
  | one l => return (← leaf l).abstract answers
  | two q (h, yes) (h', no) =>
    let p := q.prop.abstract answers
    let a ← yes.prove goal leaf (answers.push h)
    let b ← no.prove goal leaf (answers.push h')
    return mkApp4 (mkConst ``Classical.byCases) p goal (.lam `h p a .default) (.lam `h (not p) b .default)

end Ways

/-! ## How much of the stack does it need? -/

/-- What a call needs. `at_` is how many things the function had in registers by then. -/
structure Need where
  at_    : Nat
  /-- The numbers that it hands over, with each thing by the register that it's in. -/
  args   : List Num
  theirs : Expr
  deriving Inhabited

/-- How much of the stack the function needs, and what that's made of. -/
structure Stack where
  /-- For each time that it's in the middle of calling itself. -/
  each  : Nat := 0
  /-- For everything else. -/
  base  : Nat := 0
  /-- Calls that need more or less, depending on what they get. -/
  other : Array (Nat × Expr) := #[]
  /-- What it may use for functions that somebody handed over, if it calls any. That covers its own calls of itself too. -/
  spare : Option Expr := none

def isSelf (loop? : Option Loop) (e : Expr) : Bool := loop?.any fun l => e.getAppFn == l.stack

def Leaf.needs (l : Leaf) (b : Backend) (F : Compile.Frame) : Array Need := Id.run do
  let mut g := 0
  let mut live := F.start
  let mut out := #[]
  for e in l.events do
    if let .step s _ _ kind := e then
      if let (.call _ args _ _, .call _ theirs) := (s, kind) then out := out.push { at_ := live.regs.length, args := args.map (·.at_ b.limits F live), theirs }
      live := s.live live g
      g := s.after g
  return out

/-- How much of the stack a call needs, if that's clear from the start. `f 32 x` always needs the same, also if `f n x` needs `80 * n + 192`. -/
def depth? (n : Expr) : MetaM (Option Nat) := do
  if let some n ← literal? n then return some n
  let n := bareGhosts n
  if n.hasFVar || n.hasMVar then return none
  let .ok (.lit (.natVal n)) := Kernel.whnf (← getEnv) {} n | return none
  return some n

/-- `spend s h`, and maybe only for the proofs -/
def spent? (e : Expr) : Option (Expr × Expr) :=
  let e := if e.isAppOfArity ``Erased.mk 2 then e.appArg! else e
  if e.isAppOfArity ``spend 2 then some (e.getArg! 0, e.getArg! 1) else none

/-- `e` with every `(Erased.mk (spend s h)).out` as `spend s h`. -/
def spentOut (e : Expr) : Expr := e.replace fun x => if x.isAppOfArity ``Erased.out 2 && (spent? x.appArg!).isSome && x.appArg!.isAppOf ``Erased.mk then some x.appArg!.appArg! else none

/-- `p`, from a proof of `spentOut p`. -/
partial def spentAgain (p h : Expr) : MetaM Expr := do
  let some r := p.find? fun x => x.isAppOfArity ``Erased.out 2 && x.appArg!.isAppOf ``Erased.mk && (spent? x.appArg!).isSome | return h
  let (α, x) := (r.getArg! 0, r.appArg!.appArg!)
  let f ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (p.replace fun y => if y == r then some z else none)
  mkAppOptM ``Eq.mpr #[some p, some (f.beta #[x]), some (mkApp6 (mkConst ``congrArg [1, 1]) α (.sort 0) r x f (mkApp2 (mkConst ``Erased.out_mk [1]) α x)), some (← spentAgain (f.beta #[x]) h)]

/-- What another function may use for the ones that it gets, if it gets any: `spend s h`, in `max m (spend s h).toNat`, or among the arguments if this function calls itself. -/
def spentIn? (loop? : Option Loop) (theirs : Expr) : Option (Expr × Expr) :=
  if isSelf loop? theirs then theirs.getAppArgs.findSome? spent? else
    let theirs := spentOut theirs
    let theirs := match theirs.getAppFnArgs with | (``Max.max, #[_, _, _, b]) => b | _ => theirs
    match theirs.getAppFnArgs with | (``BitVec.toNat, #[_, e]) => spent? e | _ => none

def stackOf (b : Backend) (loop? : Option Loop) (params : Array Expr) (F : Compile.Frame) (w : Ways) : MetaM Stack := do
  let mut s : Stack := { base := b.keeps F }
  for l in w.leaves do
    for n in l.needs b F do
      if let some (spare, _) := spentIn? loop? n.theirs then s := { s with spare := some (← mkAppM ``BitVec.toNat #[spare]) }
      else if isSelf loop? n.theirs then s := { s with each := max s.each (b.frame F n.at_ n.args 0) }
      else if let some t ← depth? n.theirs then s := { s with base := max s.base (b.frame F n.at_ n.args t) }
      else
        if loop?.isSome then throwError "It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that."
        if (collectFVars {} n.theirs).fvarIds.any fun x => !params.contains (.fvar x) then
          throwError "How much of the stack this needs depends on something that the function only finds out on the way:{indentExpr n.theirs}"
        let c := b.frame F n.at_ n.args 0
        unless s.other.contains (c, n.theirs) do s := { s with other := s.other.push (c, n.theirs) }
  return s

namespace Stack

/-- Is it always the same? -/
def isFixed (s : Stack) : Bool := s.each == 0 && s.other.isEmpty && s.spare.isNone

def plus (c : Nat) (theirs : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[mkNatLit c, theirs]

/-- The number that the claim says. `measure` is for the function's arguments. -/
def say (s : Stack) (measure : Expr) : MetaM Expr := do
  if s.each > 0 then
    if s.spare.isSome then throwError "It calls itself, and it also calls a function that somebody handed over, and so far I can't say how much of the stack that takes."
    let calls ← mkAppM ``HMul.hMul #[mkNatLit s.each, measure]
    return ← if s.base == 0 then pure calls else mkAppM ``HAdd.hAdd #[calls, mkNatLit s.base]
  let parts ← s.other.mapM fun (c, t) => plus c t
  let parts := if parts.isEmpty || s.other.all (·.1 < s.base) then parts.push (mkNatLit s.base) else parts
  let parts := parts ++ s.spare.toArray
  parts.pop.foldrM (init := parts.back!) fun a b => mkAppM ``Max.max #[a, b]

/-- `part ≤ all`, if `all` is `max a (max b …)` and `part` is one of those. -/
partial def isPart (part all : Expr) : MetaM (Option Expr) := do
  if part == all then return some (← mkAppM ``Nat.le_refl #[all])
  let (``Max.max, #[_, _, a, b]) := all.getAppFnArgs | return none
  if part == a then return some (← mkAppM ``Nat.le_max_left #[a, b])
  let some h ← isPart part b | return none
  return some (← mkAppM ``Nat.le_trans #[h, ← mkAppM ``Nat.le_max_right #[a, b]])

def leLit (a b : Expr) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b rflTrue

/-- `part ≤ all`, for a number that's written in the code and that's at most `s.base`. -/
def atLeast (s : Stack) (part all : Expr) : MetaM Expr := do
  let base := mkNatLit s.base
  let small := leLit part base
  if s.each > 0 then
    let (``HAdd.hAdd, #[_, _, _, _, calls, _]) := all.getAppFnArgs | throwError "no part"
    return mkAppN (mkConst ``Nat.le_trans) #[part, base, all, small, ← mkAppM ``Nat.le_add_left #[base, calls]]
  if let some h ← isPart base all then return mkAppN (mkConst ``Nat.le_trans) #[part, base, all, small, h]
  for (c, theirs) in s.other do
    if s.base ≤ c then
      let some h ← isPart (← plus c theirs) all | continue
      let h ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_add_right #[mkNatLit c, theirs], h]
      return mkAppN (mkConst ``Nat.le_trans) #[part, mkNatLit c, all, leLit part (mkNatLit c), h]
  throwError "no part"

/-- The function's own part of the stack is there: `keeps F ≤ all`. -/
def itsOwn (b : Backend) (s : Stack) (F : Compile.Frame) (all : Expr) : MetaM Expr :=
  if b.keeps F == 0 then return mkApp (mkConst ``Nat.zero_le) all else s.atLeast (b.of ``Pieces.keeps #[toExpr F]) all

/-- A call has enough stack: `frame F at_ args theirs ≤ all`. -/
partial def enough (b : Backend) (s : Stack) (loop? : Option Loop) (params : Array Expr) (F : Compile.Frame) (n : Need) (less? : Option Expr) (all : Expr) : MetaM Expr := do
  let frame (t : Expr) := b.of ``Pieces.frame #[toExpr F, mkNatLit n.at_, toExpr n.args, t]
  if (← literal? n.theirs).isNone && (← depth? n.theirs).isSome && bareGhosts n.theirs != n.theirs then
    let theirs := bareGhosts n.theirs
    let h ← enough b s loop? params F { n with theirs } less? all
    let some h ← sameBare (← mkAppM ``LE.le #[frame theirs, all]) (← mkAppM ``LE.le #[frame n.theirs, all]) h | throwError "I can't say this in a simpler way:{indentExpr n.theirs}"
    return h
  let common := #[toExpr F, mkNatLit n.at_, toExpr n.args]
  if let some (spare, h) := spentIn? loop? n.theirs then
    let c := b.frame F n.at_ n.args 0
    -- If it calls itself, it needs what the claim says, with less to spare.
    let itself := isSelf loop? n.theirs
    if itself && !s.other.isEmpty then throwError "It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that."
    let again (x : Expr) := do mkAppM ``Max.max #[mkNatLit s.base, ← mkAppM ``BitVec.toNat #[x]]
    let left := mkApp2 (mkConst ``spend) spare h
    let theirs ← if itself then again left else pure (spentOut n.theirs)
    let said ← if itself then again (mkApp2 (mkConst ``Erased.out [1]) (mkConst ``LeanLean.Word) (mkApp2 (mkConst ``Erased.mk [1]) (mkConst ``LeanLean.Word) left)) else pure n.theirs
    let least ← match theirs.getAppFnArgs with
      | (``Max.max, #[_, _, m, _]) => pure (← literal? m)
      | _ => pure (some 0)
    let some least := least | throwError "I don't know how much of the stack this needs:{indentExpr theirs}"
    if c > 256 || c + least > 1280 then throwError "This function needs {c + least} boxes of the stack for itself, and so far that's too much for one that calls functions that somebody handed over."
    let both ← plus c (mkNatLit least)
    let fits := if theirs.isAppOf ``Max.max then mkAppN (mkConst ``spend_le) #[spare, h, mkNatLit c, mkNatLit least, leLit (mkNatLit c) (mkNatLit 256), leLit both (mkNatLit 1280)]
      else mkAppN (mkConst ``spend_le') #[spare, h, mkNatLit c, leLit (mkNatLit c) (mkNatLit 256)]
    let some part := s.spare | throwError "no part"
    let some h ← isPart part all | throwError "no part"
    let h := mkAppN (mkConst ``Nat.le_trans) #[frame theirs, ← plus c theirs, all, b.of ``Pieces.frame_more (common ++ #[mkNatLit c, theirs, leLit (frame (mkNatLit 0)) (mkNatLit c)]),
      mkAppN (mkConst ``Nat.le_trans) #[← plus c theirs, part, all, fits, h]]
    return ← spentAgain (← mkAppM ``LE.le #[frame said, all]) h
  if let (some l, some less) := (loop?.filter fun _ => isSelf loop? n.theirs, less?) then
    return b.of ``Pieces.frame_deeper (common ++ #[mkNatLit s.each, mkNatLit s.base, l.measure.beta params, l.measure.beta n.theirs.getAppArgs, less,
      leLit (frame (mkNatLit 0)) (mkNatLit s.each)])
  if let some t ← depth? n.theirs then
    return ← s.atLeast (frame (mkNatLit t)) all
  let c := b.frame F n.at_ n.args 0
  let sum ← plus c n.theirs
  let some h ← isPart sum all | throwError "no part"
  return mkAppN (mkConst ``Nat.le_trans) #[frame n.theirs, sum, all,
    b.of ``Pieces.frame_more (common ++ #[mkNatLit c, n.theirs, leLit (frame (mkNatLit 0)) (mkNatLit c)]), h]

/-- The next time it needs no more than this time: `S' ≤ S`. -/
def noDeeper (s : Stack) (loop? : Option Loop) (params args : Array Expr) (S less : Expr) : MetaM Expr := do
  if s.each == 0 then
    if s.other.isEmpty then if let some (spare, h) := args.findSome? spent? then
      let h := mkAppN (mkConst ``spend_less) #[spare, h, mkNatLit s.base]
      return ← spentAgain (← mkAppM ``LE.le #[S.replaceFVars params args, S]) h
    if s.other.isEmpty && (s.spare.map (·.replaceFVars params args)) == s.spare then return mkApp (mkConst ``Nat.le_refl) S
    throwError "It calls itself, and it also calls a function whose stack depends on what it gets. So far I can't put a number on that."
  let some l := loop? | throwError "no loop"
  return mkAppN (mkConst ``not_deeper) #[mkNatLit s.each, mkNatLit s.base, l.measure.beta params, l.measure.beta args, less]

end Stack

/-! ## The proof -/

/-- Everything that's the same for all the ways. -/
structure Common where
  backend : Backend
  target  : Expr
  speaks  : Expr
  /-- The claim's argument, and its type and numbers. -/
  came    : Expr
  type    : Expr
  inst    : Expr
  xs      : Expr
  answer  : Expr
  answerInst : Expr
  frame   : Compile.Frame
  /-- For a function that may ask for memory: the type of its answer. -/
  new?    : Option Expr := none
  deriving Inhabited

/-- The steps on one way, and everything that's known about them: what they do, that the function gets the right things, and that there's enough stack. -/
def Leaf.steps (l : Leaf) (c : Common) (whole fns : Expr) (enough : Nat → Need → Nat → MetaM Expr) (itsOwn stack : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let F := toExpr c.frame
  let steps := l.events.filterMap fun | .step s act does kind => some (s, act, does, kind) | _ => none
  let mut before := #[]
  let mut last := 0
  let mut live := c.frame.start
  for (s, _) in steps do
    before := before.push (last, live)
    live := s.live live last
    last := s.after last
  let stepType := mkConst ``Step
  let mut ss : Expr := listOf stepType []
  let mut as : Expr := listOf (sized ``Act) []
  let mut acted := mkApp3 (sized ``nothing_more) c.xs l.gs (mkNatLit last)
  let mut gets := mkAppN (sized ``Gets.nil) #[c.xs, l.gs, c.target, whole, fns, mkNatLit last]
  let mut room := itsOwn
  let needs := l.needs c.backend c.frame
  let mut k := needs.size
  let mut selves := (l.events.filter fun | .step (.call none ..) .. => true | _ => false).size
  for i in (List.range steps.size).reverse do
    let some (s, act, does, kind) := steps[i]? | throwError "no step"
    let g := mkNatLit before[i]!.1
    if let .forget keep := s then
      acted := mkAppN (sized ``and_forget) #[c.xs, l.gs, g, toExpr keep, ss, as, acted]
      gets := mkAppN (sized ``Gets.forget) #[c.xs, l.gs, c.target, whole, fns, g, toExpr keep, ss, gets]
      ss := mkApp3 (mkConst ``List.cons [0]) stepType (toExpr s) ss
      continue
    if let .save i at_ := s then
      acted := mkAppN (sized ``and_save) #[c.xs, l.gs, g, mkNatLit i, mkNatLit at_, ss, as, acted]
      gets := mkAppN (sized ``Gets.save) #[c.xs, l.gs, c.target, whole, fns, g, mkNatLit i, mkNatLit at_, ss, gets]
      ss := mkApp3 (mkConst ``List.cons [0]) stepType (toExpr s) ss
      continue
    acted := mkAppN (sized ``and_then) #[c.xs, l.gs, g, toExpr s, ss, act, as, rflTrue, does, acted]
    match s, kind with
    | .load p, .load byte =>
      let is := rflOf (mkConst ``Value) (mkApp (mkConst ``Value.byte) byte)
      gets := mkAppN (sized ``Gets.load) #[c.xs, l.gs, c.target, whole, fns, g, toExpr p, ss, byte, is, gets]
    | .loadWord p, .loadWord w =>
      gets := mkAppN (sized ``Gets.loadWord) #[c.xs, l.gs, c.target, whole, fns, g, toExpr p, ss, w, rflOf (mkConst ``Value) (wordValue w), gets]
    | .note v, .note w same =>
      gets := mkAppN (sized ``Gets.note) #[c.xs, l.gs, toExpr v, c.target, whole, fns, g, ss, w, rflOf (mkConst ``Value) (wordValue w), same, gets]
    | .storeWord p v, _ => gets := mkAppN (sized ``Gets.storeWord) #[c.xs, l.gs, toExpr v, c.target, whole, fns, g, toExpr p, ss, gets]
    | .store p v, _ => gets := mkAppN (sized ``Gets.store) #[c.xs, l.gs, toExpr v, c.target, whole, fns, g, toExpr p, ss, gets]
    | .call f args kept info, .call answers _ =>
      gets := mkAppN (sized ``Gets.call) #[c.xs, l.gs, c.target, whole, fns, g, toExpr f, toExpr args, toExpr kept, mkNatLit info, ss, answers, gets]
      k := k - 1
      if f.isNone then selves := selves - 1
      room := c.backend.of ``Pieces.Enough.call #[F, l.gs, stack, g, toExpr before[i]!.2, toExpr f, toExpr args, toExpr kept, mkNatLit info, ss, ← enough i needs[k]! selves, room]
    | _, _ => throwError "this step isn't what it says"
    ss := mkApp3 (mkConst ``List.cons [0]) stepType (toExpr s) ss
    as := mkApp3 (mkConst ``List.cons [0]) (sized ``Act) act as
  return (ss, acted, gets, room)

/-- The answers to the questions on this way are right. Also those questions and answers. -/
def Leaf.agree (l : Leaf) (xs : Expr) : Expr × Expr × Expr := Id.run do
  let mut cs := listOf (mkConst ``Cond) []
  let mut as := listOf (mkConst ``Bool) []
  let mut proof := mkApp2 (sized ``agree_nil) xs l.gs
  for e in l.events.reverse do
    if let .chose c yes right := e then
      proof := mkAppN (sized (if yes then ``agree_yes else ``agree_no)) #[xs, l.gs, toExpr c, cs, as, right, proof]
      cs := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Cond) (toExpr c) cs
      as := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Bool) (toExpr yes) as
  return (cs, as, proof)

/-- What gets smaller each time, as a function of all the arguments. -/
def measureOf (f : Name) (info : ConstantInfo) : MetaM Expr := do
  if let some (measure, _) := forLoop? (← getEnv) f then return measure
  if let some s := Structural.eqnInfoExt.find? (← getEnv) f then
    return ← forallTelescope (← typeAt f) fun xs _ => onlyOurs do
      let x := (← withSize f xs)[s.recArgPos]!
      let some n ← sizeFor? x | throwError "'{f}' calls itself with a smaller{indentExpr (← whnf (← inferType x))}\nSo far I need a number that gets smaller. You can say which one with termination_by."
      mkLambdaFVars xs n
  forallTelescope (← typeAt f) fun xs _ => onlyOurs do
    -- Lean keeps the measure in the function's definition.
    let mut e := (info.value?.getD (mkConst f)).beta (← withSize f xs)
    for _ in [0:3] do
      if let (``WellFounded.Nat.fix, args) := e.getAppFnArgs then
        if h : 4 < args.size then
          let m ← withTransparency .default <| whnfCore (mkApp args[2]! args[4])
          return ← mkLambdaFVars xs (← tidy m)
      -- Several things, where the first one that changes gets smaller. If the others don't grow then, all of them together get smaller too.
      if let (``WellFounded.fix, args) := e.getAppFnArgs then
        if h : 5 < args.size then
          if let (``WellFoundedRelation.rel, #[_, order]) := args[2].getAppFnArgs then if let (``invImage, #[_, _, g, _]) := order.getAppFnArgs then
            let ns ← (← pairs 20 (← withTransparency .default <| whnfCore (mkApp g args[5]))).mapM (sizeFor? ·)
            if let some ns := ns.mapM id then if let some n := ns.getLast? then
                return ← mkLambdaFVars xs (← tidy (← ns.dropLast.foldrM (fun a b => mkAppM ``HAdd.hAdd #[a, b]) n))
      let some e' ← delta? e | break
      e := e'.headBeta
    throwError "'{f}' calls itself. So far I need one number that gets smaller each time, like termination_by b.size - i."
where
  /-- How big this is. For a value, that's how deep it is. -/
  sizeFor? (x : Expr) : MetaM (Option Expr) := do
    let type ← whnf (← inferType x)
    if type.isConstOf ``Nat then return some x
    if type.isAppOfArity ``List 1 then return some (← mkAppM ``List.length #[x])
    return (← deepOf? type).map fun d => mkApp3 (mkConst ``Deep.deep) type d x
  /-- What's in `(a, b, c)`. -/
  pairs : Nat → Expr → MetaM (List Expr)
    | 0, e => return [e]
    | more + 1, e => do
      let (``Prod.mk, #[_, _, a, b]) := (← whnfCore e).getAppFnArgs | return [e]
      return a :: (← pairs more b)
  tidy (m : Expr) : MetaM Expr := do
    let m ← instantiateMVars m
    Meta.transform m (post := fun e => do
      let e' := e.headBeta
      if let .proj _ i s := e' then if let some v ← projectCore? s i then return .visit v
      if let some v ← (do if e'.isApp && (← isProjectionFn (e'.getAppFn.constName?.getD .anonymous)) then unfoldDefinition? e' else pure none : MetaM (Option Expr)) then
        if let .proj _ i s := v then if let some v ← projectCore? (← whnfCore s) i then return .visit v
      return .done e')

/-- A name for the condition that a number is below 2⁶⁴. -/
def nameFor (p : Expr) (i : Nat) : MetaM Name := do
  match p.getAppFnArgs with
  | (``Piece.Apart, _) => return .mkSimple (if i == 0 then "apart" else s!"apart_{i}")
  | (``Heap.Keepable, #[_, a, _]) => if let some n ← go a 9 then return .mkSimple s!"{n}_keep"
  | _ => pure ()
  let n := p.getArg! 2
  return .mkSimple <| (← go n 9).elim s!"number_{i}_fits" (s!"{·}_fits")
where
  go (e : Expr) : Nat → MetaM (Option String)
    | 0 => return none
    | more + 1 => do
      if let .fvar x := e then return some (← x.getUserName).eraseMacroScopes.toString
      let .const f _ := e.getAppFn | return none
      unless e.isApp && (← isProjectionFn f) do return none
      return (← go e.appArg! more).map (s!"{·}_{f.getString!}")

/-- What the claim takes for granted about a C function: it does what the Lean function of that name says. -/
def conditionFor (b : Backend) (real : Expr) (f : Name) (stack : Nat) : MetaM Expr := do
  let info ← getConstInfo f
  forallTelescope info.type fun xs answer => onlyOurs do
    for (x, _) in ← realArgs xs do getReady (← inferType x)
    getReady answer
    let parts ← (← realArgs xs).mapM fun (x, i) => comesIn info.type x i
    let came ← together parts.toList
    let y := mkAppN (mkConst f) xs
    let conditions := (← wholeOf came).1 ++ (← wholeOf y).1
    let named ← conditions.zipIdx.mapM fun (c, i) => return (← nameFor c i, c)
    let claim ← mkAppM ``Returns #[mkApp (mkConst b.onto) real, mkConst (f ++ b.names ++ `code), came, y, toExpr stack]
    withLocalDeclsDND named fun hs => mkForallFVars (xs ++ hs) claim

def outOfRegisters {α : Type} (backend : Backend) (name : Name) : MetaM α := do
  throwError "'{name}' has too much to remember on the way. A part of that can go on the stack, but there's something in here that takes too many registers at once: there are only {backend.limits.room 0}, and \
    working out a number takes some of them.\n\
    Put a part of it in a function of its own, and write @[noinline] in front of that."

/-- The proof that so many numbers can be handed over: in registers alone, or also on the stack. -/
def fitsTo (b : Backend) (target xs : Expr) (count : Nat) : Expr :=
  let n := mkApp2 (mkConst ``List.length [0]) (mkConst ``Word) xs
  if count ≤ b.limits.args then mkAppN (sized ``Target.Fits.regs) #[target, n, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) n (mkNatLit b.limits.args) rflTrue]
  else mkAppN (sized ``Target.Fits.stack) #[target, n, rflTrue, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) n (mkNatLit mostArgs) rflTrue]

/-- What `compile_def` does, for a function of this name. -/
partial def compileAt (backend : Backend) (f : Ident) (trusting : Array Ident := #[]) : MetaM Unit := do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  if (backend.callee? (← getEnv) name).any (·.isC) then throwError "'{name}' is C. It has code already."
  unless info.value?.isSome do throwError "I can't look into '{name}'. If it's marked partial, nobody has proved that it ends. The claim about such a function comes with LeanLean.Compiler.Within, so import that, or all of LeanLean."
  let trusted ← trusting.mapM fun c => do
    let c' ← realizeGlobalConstNoOverloadWithInfo c
    let some { isC := true, stack, .. } := backend.callee? (← getEnv) c' | throwErrorAt c "'{c'}' isn't C, so there's nothing to trust."
    return (c', stack)
  if trusted.isEmpty then compileWith name info none
  else
    withLocalDeclD `real (mkConst backend.real) fun real => do
      let conditions ← trusted.mapM fun (c, stack) => return (Name.mkSimple s!"trust_{c.getString!}", ← conditionFor backend real c stack)
      withLocalDeclsDND conditions fun that => compileWith name info (some { real, that := (trusted.map (·.1)).zip that })
where
  /-- `made` is for a function that the reader made. That one gets the same conditions as the one that it was made for, whether it needs them or not. -/
  compileWith (name : Name) (info : ConstantInfo) (trust? : Option Trust) (made := false) : MetaM Unit := do
  -- A function that the reader makes stands on its own, so it's compiled with nothing around it but what's trusted.
  let (outside, instances) := (← getLCtx, ← getLocalInstances)
  let measure? ← if ← callsItself name then some <$> measureOf name info else pure none
  let type ← typeAt name
  forallTelescope type fun params result => onlyOurs do
  -- A function that may ask for new memory gets a heap too, after its own arguments.
  let new? := let r := (← whnfR result); if r.isAppOfArity ``Asks 2 then some r.appArg! else none
  let withHeapFor (params : Array Expr) (k : Array Expr → MetaM Unit) : MetaM Unit := if new?.isSome then withLocalDeclD `heap (sized ``Heap) fun h => k (params.push h) else k params
  let own := params
  for (x, i) in ← realArgs own do
    let α ← inferType x
    if (← whnf α).isSort then throwError "So far I can only compile functions for one fixed type, and '{← x.fvarId!.getUserName}' can be any type."
    if (← whnf α).isForall && !(← isProp α) then throwError "So far a function that answers with a number can't get another function, unless it's clear from the start which one:{indentExpr α}"
    getReady α
    if !isMarkedBorrowed (argument type i) && (← isValueType α) then if (← passing? α).isNone then
      throwError "'{← x.fvarId!.getUserName}' is a value in memory, and so far a function that answers with a number can only borrow those. Put @& in front of its type, and it promises only to look:{indentD m!"({← x.fvarId!.getUserName} : @& {α})"}"
    -- To Lean, the mark in `@& A × B` is only about the `A`.
    let d := argument type i
    if !isMarkedBorrowed d && (← isValueType d) && d.getAppArgs.any isMarkedBorrowed then
      throwError "The @& in front of '{← x.fvarId!.getUserName}' is only about the first part of its type. Put brackets around the whole type:{indentD m!"@& ({← inferType x})"}"
  getReady result
  if ← isValueType result then if (← passing? result).isNone then
    throwError "'{name}' gives back a value in memory, of type{indentExpr result}\nSo far I can only make values in an ordinary function, and not in one that asks for memory with New."
  -- For each value that it may look at, the claim says where that is.
  let values ← (← realArgs own).filterM fun (x, i) => isValueArg type x i
  let placesFor (k : Array Expr → MetaM Unit) : MetaM Unit := do
    let names ← values.mapM fun (x, _) => return Name.mkSimple s!"{(← x.fvarId!.getUserName).eraseMacroScopes}_at"
    withLocalDeclsD (names.zip values |>.map fun (n, x, _) => (n, fun _ => do
      let α ← inferType x
      let some i ← madeOf? α | throwError "I can't describe yet what a value of this type is made of:{indentExpr α}"
      return mkAppN (mkConst ``At) #[mkConst backend.layoutName, α, i, x, boxBits])) k
  placesFor fun places => do
  let params := own ++ places
  withHeapFor params fun params => do
    let measure? ← measure?.mapM fun m => mkLambdaFVars params (m.beta own)
    let ownOf (args : Array Expr) : Array Expr := args[:own.size]
    -- The arguments the way they come in, for these arguments of the claim. Proofs about the arguments are gone when the program runs.
    let comeIn (args : Array Expr) : MetaM (Array Expr) := do
      (← realArgs (ownOf args)).mapM fun (x, i) => match values.findIdx? (·.2 == i) with
        | some k => return args[own.size + k]!
        | none => comesIn type x i
    let mut parts ← comeIn params
    if new?.isSome then parts := parts.push params.back!
    if parts.isEmpty then throwError "So far I can only compile functions with an argument, and '{name}' has none."
    let came ← if new?.isSome then withHeap parts else together parts.toList
    let m := mkAppN (← itself name) own
    let answerType ← match new? with
      | some β => mkAppM ``WithHeap #[← mkAppM ``Except #[mkConst ``OutOfMemory, β], boxBits]
      | none => inferType m
    let y := m
    let instOf (v : Expr) := do
      let some inst ← passing? (← inferType v) |
        throwError "I don't know yet how a function gets or gives back something of type{indentExpr (← inferType v)}"
      return inst
    let answerInst ← match new? with
      | some β => do
        let some i ← passing? answerType |
          throwError "I don't know yet how a function can give back this or an error:{indentExpr β}\nSo far it can be a block, a number, a Bool or nothing."
        pure i
      | none => instOf y
    if let some c ← makesException? answerInst then
      throwError "'{c}' says what a value is in registers, and somebody wrote that by hand. It makes an exception with `lent` or `known`, so a part of the answer could get lost without a word about it."
    let words ← parts.flatMapM numbers
    if words.size > mostArgs then
      throwError "'{name}' gets {words.size} numbers, and so far I can only hand over {mostArgs}. A block counts as two: how long it is, and where it is."
    -- Every number has to fit in a register. Some of these conditions are always there. Others only matter if the function compares that number.
    let (always, allWhole) ← wholeOf came
    let mut fits := always
    let mut hyps : Array Expr := #[]
    for x in params do if ← isProp (← inferType x) then hyps := hyps.push (← instantiateMVars (← inferType x))
    for w in words do
      if let (``BitVec.ofNat, #[_, n]) := w.getAppFnArgs then
        let c ← fitsType n
        unless ← (fits ++ hyps).anyM (fun d => return d == c || (← withReducible (isDefEq d c))) do fits := fits.push c
    -- A block that the function got can go back to the heap only if it could come from there.
    if new?.isSome then
      for x in parts do
        if (← whnfR (← inferType x)).isAppOf ``Buf then
          let c := keepType x
          unless hyps.contains c do fits := fits.push c
    let named ← fits.zipIdx.mapM fun (c, i) => return (← nameFor c i, c)
    let lib? ← params.findM? fun x => return (← inferType x).isAppOf ``Lib
    if lib?.isSome && (trust?.isSome || new?.isSome) then throwError "So far a function that gets another function can't call C, and it can't ask for memory itself."
    let (target, speaks) ← backend.proof trust? lib?
    let program := name ++ backend.names ++ `_program
    let code := name ++ backend.names ++ `code
    let compiled := name ++ backend.names ++ `compiled
    if (← getEnv).contains code then throwError "'{name}' is compiled already."
    withLocalDeclsDND named fun fitsAre => do
    withLocalDeclD `LeanLean.tidy (← mkForallFVars params answerType) fun tidy => do
    withPlacesFor fun places => do
    let start ← memoryPiece came
    let onLoan ← (← parts.filterM (isLoan ·)).mapM (loanedPiece ·)
    let lent := pieces onLoan.toList
    let loop? := measure?.map fun measure => ({ measure, stack := mkFVar ⟨`LeanLean.stack⟩, code := codeFrom places.whole places.at_, tidy } : Loop)
    let xs := wordsOf (← inferType came) (← instOf came) came
    let compile (f : Name) : MetaM Unit := withLCtx outside instances do compileWith f (← getConstInfo f) trust? (made := true)
    stands.set {}
    let reader : Reader := { backend, places, self := name, loop?, target, trust?, params, own := own.size, came, words, xs, start, whole := allWhole fitsAre[:always.size], lent, gs := default, fits, trail := #[], compile, new? := new?.map fun _ => m, mark := ← IO.mkRef none, steps := ← IO.mkRef 0, spoken := ← IO.mkRef { root? := name ++ backend.names } }
    -- What the function does. If it calls itself, Lean knows what it does only from an equation.
    let (body, unfolds?) ← if loop?.isSome then do
        let eq? ← match forLoop? (← getEnv) name with
          | some (_, eq) => pure (some eq)
          | none => getUnfoldEqnFor? name (nonRec := true)
        let some eq := eq? | throwError "I can't look into '{name}'."
        let h := mkAppN (mkConst eq) (← withSize name own)
        let some (_, _, rhs) := (← inferType h).eq? | throwError "I can't look into '{name}'."
        pure (rhs, some h)
      else do
        let args ← withSize name own
        pure (((info.value?.map (·.beta args)).getD y), none)
    let first : Reading := { account := mkApp2 (sized ``Ledger.begin) start lent, done := listOf (sized ``Act) [] }
    let shared ← IO.mkRef first
    let reader := { reader with unfolds? }
    -- A function that has a pool calls others all the time, so there it always pays to forget what's not needed any more. For any other function that's only for when it doesn't fit.
    let pool := (← parts.anyM fun x => return ((← inferType x).find? (·.isConstOf `LeanLean.Pool)).isSome)
    let read (reader : Reader) : MetaM Ways := do
      let ways ← allWays reader first parts body shared
      -- The list of everything that it gets has so many places for things, and what other functions answer comes after those. If there are more things, it has to be longer.
      let most := ways.leaves.foldl (fun most l => max most (l.events.foldl (fun g e => match e with | .step s .. => s.after g | _ => g) 0)) 0
      if most ≤ max reader.most (backend.limits.room words.size) then return ways
      allWays { reader with most } first parts body shared
    let plain : Compile.Frame := { count := words.size }
    let holds (w : Ways) (frame : Compile.Frame) : MetaM Bool := return backend.ok { fns := List.replicate (← shared.get).fns.size default, frame, tree := w.tree }
    let allocated : MetaM (Ways × Compile.Frame) := do
      let ways ← if words.size ≤ backend.limits.args then some <$> read (if pool then { reader with most := 64 } else reader) else pure none
      if let (some ways, false) := (ways, pool) then if ← holds ways plain then return (ways, plain)
      if let some ways := ways then
        let ways ← if pool then pure ways else read { reader with most := 64 }
        let tree := ways.tree
        for full in (List.range (backend.limits.room words.size + 1)).reverse do
          let ways := ways.map (Ways.along · (Ways.Tree.tidied full 0 [] tree))
          if ← holds ways plain then return (ways, plain)
      if (← onlyRegisters.get) && words.size ≤ backend.limits.args then outOfRegisters backend name
      -- Now with a part of the stack for itself.
      let ways ← read { reader with most := 64, framed := true }
      let tree := ways.tree
      for full in (List.range (backend.limits.room backend.limits.stay)).reverse do
        let (tree, slots) := (Ways.Tree.spread full 0 [] #[] tree).run 0
        let frame : Compile.Frame := { count := words.size, slots := some slots }
        let ways := ways.map (Ways.along · tree)
        if ← holds ways frame then return (ways, frame)
      outOfRegisters backend name
    let (ways, frame) ← allocated
    let fns := (← shared.get).fns
    let env ← getEnv
    if let (some t, false) := (trust?, made) then
      let calls (c : Name) : Bool := fns.any fun f => f == c || (backend.callee? env f).any (·.trusts.contains c)
      if (← asked.get).isSome && !t.that.all (calls ·.1) then
        nowTrusts.set ((t.that.map (·.1)).filter calls)
        throw (.internal needsTrust)
      for (c, _) in t.that do
        unless calls c do throwError "'{name}' doesn't call '{c}', so there's nothing to trust."
    let common : Common := {
      backend, target, speaks, came, type := ← inferType came, inst := ← instOf came, xs, answer := answerType, answerInst, frame, new? }
    -- Which conditions does it need? One that it only needs to keep that same condition going isn't needed.
    let leaves := ways.leaves
    let used (x : Expr) : Bool := leaves.any fun l =>
      mentions x l.account || mentions x l.value || l.same?.any (mentions x) || l.goes?.any (mentions x ·.1) || l.selves.any (fun s => mentions x s.less) ||
      l.events.any (fun | .step _ act does kind => mentions x act || mentions x does || (match kind with | .call a n => mentions x a || mentions x n | _ => false)
                        | .chose _ _ r => mentions x r) ||
      match l.finish with
        | .done answer _ _ _ _ whole? => answer.any (mentions x ·.2) || whole?.any (mentions x)
        | .again _ gives _ _ _ _ _ _ => mentions x gives
    let mut need := fitsAre.zipIdx.map fun (x, i) => i < always.size || used x
    for _ in fitsAre do
      for i in [0:need.size] do
        if need[i]! then
          for l in leaves do
            for s in l.selves do
              match s.fits[i]! with
              | none => throwError "When '{name}' calls itself, I can't see that this still holds:{indentExpr fits[i]!}"
              | some h => for j in [0:need.size] do if mentions fitsAre[j]! h then need := need.set! j true
    let keep {α : Type} [Inhabited α] (a : Array α) : Array α := (Array.range need.size).filterMap fun i => if need[i]! then some a[i]! else none
    try
      finish name places trust? params ownOf comeIn tidy fitsAre keep always.size allWhole loop? body unfolds? ways fns common y program code compiled
    catch e =>
      setEnv env
      throw e
    addDocStringCore code s!"The {backend.name} machine code of `{name}`."
    let trusts := (trust?.map (·.that.toList.map fun (c, _) => s!"`{c}`")).getD []
    addDocStringCore compiled <| if trusts.isEmpty then
        s!"The {backend.name} machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."
      else s!"IF the C code of {", ".intercalate trusts} does what it should, then the {backend.name} machine code of `{name}` always gives the same \
        answer as `{name}`, and it's Safe. Nobody has proved that condition."

  /-- More bytes than this get written down in pieces, because Lean's proof checker can't go that deep. -/
  long : Nat := 4096
  append (a b : Expr) : Expr := oneAfter a b

  /-- Some bytes with a name, for the claims and the proofs, and the same ones for a program that runs. Many of them get pieces. -/
  written (name : Name) (bytes : List Byte) : MetaM (Expr × Expr) := do
    let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
    let plain (n : Name) (value : Expr) : MetaM Unit := addDecl <| .defnDecl { name := n, levelParams := [], type := list, value, hints := .abbrev, safety := .safe }
    if bytes.length ≤ long then deep <| plain name (toExpr bytes); return (mkConst name, inNumber bytes)
    let mut rest := bytes.toArray
    let mut pieces := #[]
    while rest.size > 0 do
      let piece := (name ++ `part).appendIndexAfter pieces.size
      let these := (rest[:1024]).toArray.toList
      deep <| plain piece (toExpr these)
      pieces := pieces.push (mkConst piece, inNumber these)
      rest := rest[1024:].toArray
    plain name (pieces.pop.foldr (fun p r => append p.1 r) pieces.back!.1)
    return (mkConst name, pieces.pop.foldr (fun p r => append p.2 r) pieces.back!.2)

  /-- A program is a list with all of its functions in it, one inside the other, and Lean's proof checker goes through all of that. With many functions that's deeper than Lean's usual limit. -/
  deep {α : Type} : MetaM α → MetaM α := withOptions fun o => maxRecDepth.set o (max (maxRecDepth.get o) 10000)

  /-- Lean likes to check proofs in the background. Here we wait for it, because without the proof there should be no code either. -/
  check (name compiled : Name) (type value : Expr) : MetaM Unit := do
    -- Each time that something gets a name, Lean makes new copies of the parts around it. Here the same parts become one again, and the checker needs far less memory.
    let value := ShareCommon.shareCommon' value
    try deep <| withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := compiled, levelParams := [], type, value }
    catch e => withOptions (fun o => (o.set `pp.maxSteps 2000).set `pp.deepTerms false) do throwError "The proof for '{name}' doesn't check, so there's no code for it. That's a mistake in the compiler.\n{e.toMessageData}"

  /-- Put the code of a function together: its own part, and then the part of every function that it needs, each of them once. Whoever calls a function stands in front of it.
  The proof says for each of them that it's there, from the last one to the first one. -/
  join (name self : Name) (own : Part) : MetaM Unit := do
    let env ← getEnv
    let known := parts.getState env
    let part? (n : Name) : Option Part := if n == self then some own else known.find? n
    let mut alone : NameMap Nat := {}
    for n in (inOrder part? self ({}, #[])).2 do if (part? n).isNone then alone := alone.insert n (← bytesOf (n ++ `code)).length
    let code := self ++ `code
    -- Where each of them stands.
    let stand := standing part? (fun n => (alone.find? n).getD 0) self
    let nodes := stand.map (·.1)
    let mut places : NameMap Nat := {}
    let mut total := 0
    for (n, at_, length) in stand do
      unless length % backend.even = 0 do throwError "Nothing can stand after the code of '{n}': it's {length} bytes long."
      places := places.insert n at_
      total := total + length
    unless total < backend.reach do throwError "'{name}' is too big, with everything that it calls."
    let at_ (n : Name) : Nat := (places.find? n).getD 0
    let nat := mkConst ``Nat
    let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Byte)
    -- Each one, with its calls for this place, and how long it is.
    let begins (p : Part) : Expr := listOf nat (p.others.map fun o => mkNatLit (at_ o)).toList
    let pieces := nodes.map fun n => match part? n with
      | some p => backend.of ``Pieces.put #[mkNatLit (at_ n), begins p, mkConst (n ++ `_program ++ `shape)]
      | none => mkConst (n ++ `code)
    let sizes ← nodes.mapM fun n => match part? n with
      | some p => return (p.length, mkApp2 (mkConst (n ++ `_program ++ `size)) (mkNatLit (at_ n)) (begins p))
      | none => Costs.sizeOf (n ++ `code)
    let rests := (List.range nodes.size).map fun i => (pieces[i + 1:].toArray).foldr append nil
    -- For everybody else, the code is plain bytes. Here's the proof that it's the same.
    let packed := code ++ `packed
    addAndCompile <| .defnDecl { name := packed, levelParams := [], type := list, value := pieces.foldr append nil, hints := .abbrev, safety := .safe }
    let mut all := nil
    let mut same := mkApp2 (mkConst ``rfl [1]) list nil
    for i in (List.range nodes.size).reverse do
      let n := nodes[i]!
      let rest := rests[i]!
      let some p := part? n |
        same := mkAppN (mkConst ``Pieces.put_other) #[pieces[i]!, rest, all, same]
        all := append pieces[i]! all
        continue
      let (a, bs) := (mkNatLit (at_ n), begins p)
      let nats := mkApp2 (mkConst ``Prod [0, 0]) nat list
      let gapType := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``Option [0]) nat) nats
      let mut gaps := listOf gapType []
      same := backend.of ``Pieces.put_done #[a, bs, rest, all, same]
      for k in (List.range p.gaps.size).reverse do
        let (f, gap) := p.gaps[k]!
        let more := mkConst ((n ++ `_program ++ `more).appendIndexAfter k)
        let start : Nat := match f with | none => 0 | some f => at_ (p.others.getD f .anonymous) - at_ n
        let call := toExpr (backend.call start gap)
        let made := backend.of ``Pieces.callAt #[a, bs, toExpr f, mkNatLit gap]
        same := backend.of ``Pieces.put_gap #[a, mkNatLit gap, bs, toExpr f, call, more, rest, all, gaps, mkApp3 (mkConst ``sameBytes_eq) made call rflTrue, same]
        all := append call (append more all)
        gaps := mkApp3 (mkConst ``List.cons [0]) gapType (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``Option [0]) nat) nats (toExpr f) (mkApp4 (mkConst ``Prod.mk [0, 0]) nat list (mkNatLit gap) more)) gaps
      let first := mkConst (n ++ `_program ++ `first)
      same := backend.of ``Pieces.put_first #[a, bs, first, rest, all, gaps, same]
      all := append first all
    addDecl <| .defnDecl { name := code, levelParams := [], type := list, value := all, hints := .abbrev, safety := .safe }
    check name (code ++ `eq_packed) (mkApp3 (mkConst ``Eq [1]) list (mkConst code) (mkConst packed)) (mkApp4 (mkConst ``Eq.symm [1]) list (mkConst packed) (mkConst code) same)
    Lean.Compiler.CSimp.add (code ++ `eq_packed) .global
    let (_, _, size) := (sizes.zip pieces).foldr (init := (nil, 0, mkApp2 (mkConst ``rfl [1]) nat (mkNatLit 0)))
      fun ((k, h), p) (b, m, more) => (append p b, k + m, mkAppN (mkConst ``size_append) #[p, b, mkNatLit k, mkNatLit m, h, more])
    check name (code ++ `size) (mkApp3 (mkConst ``Eq [1]) nat (mkApp2 (mkConst ``List.length [0]) (mkConst ``Byte) (mkConst code)) (mkNatLit total))
      (mkAppN (mkConst ``Pieces.size_same) #[mkConst code, mkConst packed, mkNatLit total, mkConst (code ++ `eq_packed), size])
    let whole := mkConst code
    let linkType ← mkArrow list (← mkArrow nat (mkSort 0))
    let linkOf (n : Name) : Expr := if (part? n).isSome then mkConst (n ++ `linked) else mkApp (mkConst ``Alone) (mkConst (n ++ `code))
    let dropped (i : Nat) (a : Name) : Expr := mkApp3 (mkConst ``Eq [1]) list (codeFrom whole (mkNatLit (at_ a))) (append pieces[i]! rests[i]!)
    -- First where everybody's own bytes are, from the first one to the last one. Then that everybody has what it calls, from the last one to the first one.
    let steps := nodes.size * 2
    let rec go (k : Nat) (drops : Array Expr) (links : NameMap Expr) : MetaM Expr := do
      if k == steps then return (links.find? self).get!
      let have_ (n : Name) (type value : Expr) (k : Expr → MetaM Expr) : MetaM Expr :=
        withLocalDeclD n type fun h => do return mkApp (← mkLambdaFVars #[h] (← k h)) value
      if k < nodes.size then
        let n := nodes[k]!
        let value := if k == 0 then mkApp3 (mkConst ``drop_none) whole (append pieces[0]! rests[0]!) (mkConst (code ++ `eq_packed)) else
          mkAppN (mkConst ``Pieces.drop_next) #[whole, mkNatLit (at_ nodes[k - 1]!), mkNatLit sizes[k - 1]!.1, mkNatLit (at_ n), pieces[k - 1]!, rests[k - 1]!, drops[k - 1]!, sizes[k - 1]!.2, mkApp2 (mkConst ``rfl [1]) nat (mkNatLit (at_ n))]
        have_ `drop (dropped k n) value fun h => go (k + 1) (drops.push h) links
      else
        let i := steps - 1 - k
        let n := nodes[i]!
        let a := mkNatLit (at_ n)
        let (length, size) := sizes[i]!
        let value ← match part? n with
          | none => pure <| mkAppN (mkConst ``Pieces.sits_at) #[whole, a, mkNatLit length, pieces[i]!, rests[i]!, drops[i]!, size, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit 1) (mkNatLit length) rflTrue]
          | some p => do
            let bs := begins p
            let shape := mkConst (n ++ `_program ++ `shape)
            let st := backend.of ``Pieces.stands_at #[shape, whole, a, mkNatLit length, mkNatLit total, rests[i]!, bs, drops[i]!, size, mkConst (code ++ `size), rflTrue]
            let others := (p.others.map linkOf).toList
            let (_, _, each) := p.others.foldr (init := (([] : List Expr), ([] : List Expr), mkApp (mkConst ``Pieces.Each.nil) whole)) fun o (Ls, bs, more) =>
              (linkOf o :: Ls, mkNatLit (at_ o) :: bs, mkAppN (mkConst ``Pieces.Each.cons) #[whole, linkOf o, mkNatLit (at_ o), listOf linkType Ls, listOf nat bs, (links.find? o).get!, more])
            pure <| backend.of ``Pieces.linked_at #[shape, whole, a, bs, listOf linkType others, st, each]
        have_ `link (mkApp2 (linkOf n) whole a) value fun h => go (k + 1) drops (links.insert n h)
    check name (code ++ `linked) (mkApp2 (mkConst (self ++ `linked)) whole (mkNatLit 0)) (← go 0 #[] {})

  /-- The code, and the proof that it's right. -/
  finish (name : Name) (places : Places) (trust? : Option Trust) (params : Array Expr) (ownOf : Array Expr → Array Expr) (comeIn : Array Expr → MetaM (Array Expr)) (tidy : Expr) (fitsAre : Array Expr) (keep : ∀ {α : Type} [Inhabited α], Array α → Array α)
      (always : Nat) (allWhole : Array Expr → Expr) (loop? : Option Loop) (body : Expr) (unfolds? : Option Expr) (ways : Ways) (fns : Array Name) (c : Common) (y : Expr)
      (program code compiled : Name) : MetaM Unit := do
    let p : Whole := { fns := List.replicate fns.size default, frame := c.frame, tree := ways.tree }
    unless backend.ok p do outOfRegisters backend name
    let stack ← stackOf backend loop? params c.frame ways
    let F := toExpr c.frame
    let nat := mkConst ``Nat
    let list := mkApp (mkConst ``List [0]) (mkConst ``Byte)
    let of (part : Name) := name ++ backend.names ++ part
    -- What the function does, and its bytes with gaps for the calls.
    let define (n : Name) (type value : Expr) : MetaM Unit := deep <| addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
    let tree := mkConst (program ++ `tree)
    define (program ++ `tree) (mkConst ``Tree) (toExpr p.tree)
    let gapsShape := backend.shape p.frame p.tree
    let shape := mkConst (program ++ `shape)
    let pair (α β a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b
    let more := mkApp2 (mkConst ``Prod [0, 0]) nat list
    let gapType := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``Option [0]) nat) more
    let gapList ← gapsShape.gaps.toArray.zipIdx.mapM fun ((f, at_, bytes), i) => do
      let (b, b') ← written ((program ++ `more).appendIndexAfter i) bytes
      let gap (b : Expr) := pair (mkApp (mkConst ``Option [0]) nat) more (toExpr f) (pair nat list (mkNatLit at_) b)
      return (gap b, gap b')
    let (first, first') ← written (program ++ `first) gapsShape.first
    let shapeWith (first : Expr) (gaps : Array Expr) := mkApp2 (mkConst ``Shape.mk) first (listOf gapType gaps.toList)
    define (program ++ `shape) (mkConst ``Shape) (shapeWith first (gapList.map (·.1)))
    -- A program that runs gets the bytes out of large numbers, as in `addBytes`.
    let packed := program ++ `shape ++ `packed
    addAndCompile <| .defnDecl { name := packed, levelParams := [], type := mkConst ``Shape, value := shapeWith first' (gapList.map (·.2)), hints := .abbrev, safety := .safe }
    check name (program ++ `shape ++ `eq_packed) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Shape) shape (mkConst packed)) (mkApp2 (mkConst ``rfl [1]) (mkConst ``Shape) shape)
    Lean.Compiler.CSimp.add (program ++ `shape ++ `eq_packed) .global
    -- The only place where the checker works out the bytes.
    let shapeOf := backend.of ``Pieces.shape #[F, tree]
    check name (program ++ `shape_is) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Shape) shapeOf shape) (backend.of ``Pieces.is_shape #[F, tree, shape, rflTrue, rflTrue])
    let length := (backend.filled (fun _ => 0) gapsShape).length
    check name (program ++ `size) (← withLocalDeclD `at_ nat fun a => withLocalDeclD `begins (mkApp (mkConst ``List [0]) nat) fun b => do
        mkForallFVars #[a, b] (mkApp3 (mkConst ``Eq [1]) nat (mkApp2 (mkConst ``List.length [0]) (mkConst ``Byte) (backend.of ``Pieces.put #[a, b, shape])) (mkNatLit length)))
      (mkAppN (mkConst ``put_length) #[mkConst backend.pieces, shape, mkNatLit length, rflTrue])
    -- What it calls.
    let env ← getEnv
    let shared (f : Name) : Bool := (parts.getState env).contains (f ++ backend.names)
    let linkType ← mkArrow list (← mkArrow nat (mkSort 0))
    let others := listOf linkType (fns.map fun f => if shared f then mkConst (f ++ backend.names ++ `linked) else mkApp (mkConst ``Alone) (mkConst (f ++ backend.names ++ `code))).toList
    define (of `linked) linkType (backend.of ``Pieces.Linked #[shape, others])
    let (w, at_, begins) := (places.whole, places.at_, places.begins)
    let count := mkNatLit fns.size
    let stands := backend.of ``Pieces.Stands #[shape, w, at_, begins, count]
    withLocalDeclD `stands stands fun st => do
    withLocalDeclD `links (mkApp3 (mkConst ``Pieces.AllAt) others w begins) fun links => do
    let here := #[w, at_, begins, st, links]
    let link (i : Nat) : Expr := mkApp2 links (mkNatLit i) (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (i + 1)) (mkApp2 (mkConst ``List.length [0]) linkType others) rflTrue)
    /- The reader wrote `places.links` for that. -/
    let linking (e : Expr) : Expr := e.replace fun x => if x.getAppFn == places.links && x.getAppNumArgs == 2 then (x.appArg!.nat?).map link else none
    let fnExprs := fns.zipIdx.map fun (f, i) => mkApp (mkConst ``Fn.mk) (if shared f then codeFrom w (mkApp begins (mkNatLit i)) else mkConst (f ++ backend.names ++ `code))
    let fnsOf := listOf (mkConst ``Fn) fnExprs.toList
    let whole := codeFrom w at_
    deep <| do addDecl <| .defnDecl { name := program, levelParams := [], type := ← mkForallFVars #[w, at_, begins] (mkConst ``Whole), hints := .abbrev, safety := .safe
                                      value := ← mkLambdaFVars #[w, at_, begins] (mkAppN (mkConst ``Whole.mk) #[fnsOf, F, tree, ← withLocalDeclD `f nat fun f => do mkLambdaFVars #[f] (← mkAppM ``HSub.hSub #[mkApp begins f, at_]), whole]) }
    let P := mkAppN (mkConst program) #[w, at_, begins]
    let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true)
    let (ok, placed) := (isTrue (backend.of ``Pieces.ok #[P]), backend.of ``Pieces.Placed #[P])
    let ready := mkAppN (mkConst (program ++ `ready)) here
    let there := (fns.zip fnExprs).zipIdx.foldr (init := mkAppN (mkConst ``Pieces.sits_none) #[w, begins, count]) fun ((f, _), i) more =>
      let first := if shared f then backend.of ``Pieces.Stands.rest #[shape, w, at_, begins, count, st, mkNatLit i, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (i + 1)) count rflTrue] else link i
      mkAppN (mkConst ``Pieces.sits_more) #[w, begins, listOf (mkConst ``Fn) (fnExprs[i + 1:].toArray).toList, mkNatLit i, fnExprs[i]!.appArg!, first, more]
    check name (program ++ `ready) (← mkForallFVars here (mkApp2 (mkConst ``And) ok placed)) (← mkLambdaFVars here (mkApp4 (mkConst ``And.intro) ok placed rflTrue
      (backend.of ``Pieces.Stands.placed #[shape, w, at_, begins, fnsOf, tree, F, st, mkConst (program ++ `shape_is), there])))
    let measureAt (args : Array Expr) := (loop?.map (·.measure.beta args)).getD (mkNatLit 0)
    let stackAt (args : Array Expr) : MetaM Expr := do
      if stack.other.isEmpty && stack.spare.isNone then stack.say (measureAt args) else return (← stack.say (mkNatLit 0)).replaceFVars params args
    let S ← stackAt params
    let stackFun ← mkLambdaFVars params S
    let smallLit (n : Expr) := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkApp (mkConst ``Nat.succ) n) (mkRawNatLit (2 ^ 31)) rflTrue
    -- Does nothing in the answer get lost? If it's clear on every way, the claim doesn't need to say so.
    let (answerNeeds, answerWhole) ← if c.new?.isSome then pure (#[mkConst ``True], fun _ => mkConst ``True.intro) else wholeOf y
    let clear := answerNeeds.isEmpty || ways.leaves.all fun l => match l.finish with | .done _ _ _ _ _ whole? => whole?.isSome | .again .. => true
    -- What the type of the answer says can depend on the argument. So that's another type each time that the function calls itself, too.
    let answers (args : Array Expr) : Expr × Expr := (c.answer.replaceFVars params args, c.answerInst.replaceFVars params args)
    let wholeType (y : Expr) (args := params) := wholeIn (answers args).1 (answers args).2 y
    let W (y : Expr) (args : Array Expr) := if clear then wholeType y args else mkConst ``True
    -- And does no box get lost? That's always so, unless another function kept some and nobody knows.
    let kept := ways.leaves.all (·.keeps?.isSome)
    -- For a value to look at, the type of what comes in says which value that is. So it's another type each time that the function calls itself.
    let cameAt (args : Array Expr) : Expr × Expr := (c.type.replaceFVars params args, c.inst.replaceFVars params args)
    let keepsType (came y : Expr) (args := params) := mkAppN (sized ``Keeps) #[(cameAt args).1, (answers args).1, (cameAt args).2, (answers args).2, came, y]
    let K (came y : Expr) (args : Array Expr) := if kept then keepsType came y args else mkConst ``True
    let does (came y n : Expr) (args := params) := #[c.target, (cameAt args).1, (answers args).1, (cameAt args).2, (answers args).2, whole, came, y, n, W y args, K came y args]
    -- What it says about a function that may ask for memory: there's an answer and a heap that this comes to.
    let new? ← c.new?.mapM fun β => do
      unless clear do
        if (← whnfR β).isConstOf ``Nat then
          throwError "'{name}' gives back a number, and I can't see that it always fits in a register, so below 2^64. Ask first, with `if`, whether what goes into it is small enough."
        throwError "'{name}' gives back a block, and I can't see that it came from the heap. Only such a block can be told from an error."
      unless kept do throwError "'{name}' calls a function that nobody has proved to give back all the memory that it gets."
      let α := (← whnfR c.type).appFn!.appArg!
      return (β, α, ← passing α, ← passing β, ← synthInstance (← mkAppM ``CanFail #[β]), ← synthInstance (← tellsType β))
    let endsAt (args : Array Expr) : MetaM (Array Expr) := do
      let some (β, α, i, j, k, l) := new? | throwError "not a function in New"
      let x := (c.came.replaceFVars params args).getArg! 2
      return #[c.target, α.replaceFVars params args, β, i.replaceFVars params args, j, k, l, whole, x, mkAppN (← itself name) (ownOf args), args.back!, ← stackAt args]
    let goalAt (args : Array Expr) : MetaM Expr := do
      if new?.isNone then return mkAppN (sized ``Does) (does c.came y S)
      return mkApp2 (mkConst ``Exists [1]) c.answer (mkAppN (sized ``Asks.Ends) (← endsAt args))
    let goal ← goalAt params
    let tidyIs ← if new?.isNone then pure default else mkLambdaFVars params (mkAppN (sized ``Asks.Ends.pick) (← endsAt params))
    let y := if new?.isSome then mkAppN tidy params else y
    -- What the function answers for these arguments, and what's known about that when it calls itself.
    let answerAt (args : Array Expr) : MetaM Expr := do
      if new?.isSome then return mkAppN tidy args
      return mkAppN (← itself name) (ownOf args)
    let nextFor (me : Self) (next : Expr) : MetaM (Array Expr × Array Name) := do
      if new?.isSome then
        let ends ← endsAt me.args
        let picked := mkAppN (sized ``Asks.Ends.picked) (ends.push next)
        return (ends ++ #[← answerAt me.args, picked], #[``Asks.Ends.works, ``Asks.Ends.whole, ``Asks.Ends.keeps, ``Asks.Ends.goes, ``Asks.Ends.head])
      return ((does (← together (← comeIn me.args).toList) (← answerAt me.args) (← stackAt me.args) me.args).push next, #[``Does.works, ``Does.whole, ``Does.keeps])
    -- The proof for one way. `it` is the claim for something smaller, if the function calls itself, and `room` says that there's enough stack.
    let prove (room : Expr) (it : Option (Self → MetaM Expr)) (l : Leaf) : MetaM Expr := do
      let needs := l.needs backend c.frame
      let calls := l.selves
      let enough (_ : Nat) (n : Need) (self : Nat) := stack.enough backend loop? params c.frame n (calls[self]?.map (·.less)) S
      let (ss, acted, gets, enoughIs) ← l.steps c whole fnsOf enough (← stack.itsOwn backend c.frame S) S
      let (cs, as, agree) := l.agree c.xs
      let g := mkNatLit (l.events.foldl (fun g e => match e with | .step s .. => s.after g | _ => g) 0)
      let e : Tree := match l.finish with | .done answer .. => .done (answer.map (·.1)).toList | .again args .. => .again args
      let tree := mkApp (mkConst ``Whole.tree) P
      let there := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Tree) g (toExpr e)
      let pair (α β a b : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β a b
      let list (α : Expr) := mkApp (mkConst ``List [0]) α
      let prod (α β : Expr) := mkApp2 (mkConst ``Prod [0, 0]) α β
      let nt := prod (mkConst ``Nat) (mkConst ``Tree)
      let st := prod (list (mkConst ``Step)) nt
      let follow := rflOf (prod (list (mkConst ``Cond)) st) (pair (list (mkConst ``Cond)) st cs (pair (list (mkConst ``Step)) nt ss there))
      let takes := mkAppN (sized ``Takes.of) #[c.xs, l.gs, tree, as, cs, ss, g, toExpr e, follow, agree]
      let count := mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) (mkNatLit c.frame.count)
      let way := mkAppN (mkConst ``Pieces.Way.of)
        #[c.target, mkConst backend.pieces, c.type, c.inst, P, c.came, l.gs, S, l.acts, ss, g, toExpr e, takes, acted, gets, enoughIs, count, ready, room]
      let same? ← if new?.isSome then pure none else andThen y body l.value unfolds? l.same?
      let y := if new?.isSome then l.value else y
      -- For a function that may ask for memory, there's more to say.
      let more (y does : Expr) : MetaM Expr := do
        if new?.isNone then return does
        let ends ← endsAt params
        let some (goes, head) := l.goes? | throwError "no steps"
        let args := does.getAppArgs
        return mkApp4 (mkConst ``Exists.intro [1]) c.answer (mkAppN (sized ``Asks.Ends) ends) y (mkAppN (sized ``Asks.Ends.mk) (ends.push y ++ args[args.size - 3:].toArray ++ #[goes, head]))
      let proof ← match l.finish with
        | .done answer words _ piece memory whole? => do
          let nil := mkApp2 (sized ``none_are) c.xs l.gs
          let (_, _, gives) := (answer.zip words).foldr (init := (([] : List Num), ([] : List Expr), nil)) fun ((n, h), w) (ns, ws, rest) =>
            (n :: ns, w :: ws, mkAppN (sized ``more_are) #[c.xs, l.gs, toExpr n, toExpr ns, w, listOf (mkConst ``Word) ws, h, rest])
          let over := rflOf (mkApp (mkConst ``List [0]) (sized ``Piece)) (pieces [])
          let w := mkAppN (mkConst ``Pieces.Way.done) #[c.target, mkConst backend.pieces, c.type, c.inst, c.speaks, P, c.answer, c.answerInst, c.came, l.value, l.gs, S, l.acts, g,
            toExpr (answer.map (·.1)).toList, way, gives, l.done, l.held, l.account, rflOf (mkApp (mkConst ``List [0]) (sized ``Act)) l.acts, mkNatLit l.spot, piece, isThere piece, memory, over]
          let w := match same? with
            | none => w
            | some h => mkAppN (sized ``Works.answers) #[c.target, c.type, c.answer, c.inst, c.answerInst, whole, c.came, y, l.value, S, mkConst ``False, h, w]
          let h := if !clear then mkConst ``True.intro else match same? with
            | none => whole?.get!
            | some h => mkAppN (sized ``whole_answers) #[c.answer, c.answerInst, y, l.value, h, whole?.get!]
          let k := if !kept then mkConst ``True.intro else match same? with
            | none => l.keeps?.get!
            | some h => mkAppN (sized ``Keeps.answers) #[c.type, c.answer, c.inst, c.answerInst, c.came, y, l.value, h, l.keeps?.get!]
          more y <| mkAppN (sized ``Does.mk) (does c.came y S ++ #[w, h, k])
        | .again args gives came _ piece memory loans k => do
          let me := calls[k]!
          let some it := it | throwError "no loop"
          let (S', y') := (← stackAt me.args, ← answerAt me.args)
          let (next, parts) ← nextFor me (← it me)
          let of (i : Nat) := mkAppN (sized parts[i]!) next
          let (first, second) := (of 0, of 1)
          let less ← stack.noDeeper loop? params me.args S me.less
          let w := mkAppN (mkConst ``Pieces.Way.again) #[c.target, mkConst backend.pieces, c.type, c.inst, c.speaks, P, c.answer, (cameAt me.args).1, c.answerInst, (cameAt me.args).2, c.came, came, y', l.gs, S, S', l.acts, g,
            toExpr args, way, gives, l.done, l.held, l.account, rflOf (mkApp (mkConst ``List [0]) (sized ``Act)) l.acts, mkNatLit l.spot, piece, isThere piece, memory, loans, less, first]
          let w ← if new?.isSome then pure w else do
            let some h := same? | throwError "no equation"
            pure <| mkAppN (sized ``Works.answers) #[c.target, c.type, c.answer, c.inst, c.answerInst, whole, c.came, y, y', S, mkConst ``False, h, w]
          let h := if !clear then mkConst ``True.intro else match same? with
            | none => second
            | some h => mkAppN (sized ``whole_answers) #[c.answer, c.answerInst, y, y', h, second]
          let k := if !kept then mkConst ``True.intro else
            let k := mkAppN (sized ``Keeps.trans) #[c.type, (cameAt me.args).1, c.answer, c.inst, (cameAt me.args).2, c.answerInst, c.came, came, y', l.keeps?.get!, of 2]
            match same? with
              | none => k
              | some h => mkAppN (sized ``Keeps.answers) #[c.type, c.answer, c.inst, c.answerInst, c.came, y, y', h, k]
          let y := if new?.isSome then y' else y
          more y <| mkAppN (sized ``Does.mk) (does c.came y S ++ #[w, h, k])
      -- What had to wait until now: the claims for something smaller, and that other functions have enough stack.
      let mut marks := #[]
      let mut proofs := #[]
      for me in calls do
        if let some it := it then
          let (next, parts) ← nextFor me (← it me)
          if !clear && mentions me.whole proof then throwError "I can't see that the answer of '{name}' always fits in registers, and that matters where it calls itself."
          marks := marks ++ #[me.mark, me.whole, me.keeps, me.goes, me.head][:parts.size].toArray
          proofs := proofs ++ parts.map fun part => mkAppN (sized part) next
      for (mark, theirs, event) in l.rooms do
        let before := (l.events[:event].toArray.filter fun | .step (.call ..) .. => true | _ => false).size
        let n := needs[before]!
        let self := (needs[:before].toArray.filter fun n => isSelf loop? n.theirs).size
        let h ← enough 0 n self
        marks := marks.push mark
        proofs := proofs.push <| backend.of ``Pieces.frame_theirs #[F, mkNatLit n.at_, toExpr n.args, theirs, S, h, room]
      let proof := proof.replaceFVars marks proofs
      let proof := if let some l := loop? then proof.replaceFVar l.stack stackFun else proof
      let proof := linking proof
      -- Parts that are the same become one part in memory. That's far less for Lean to check.
      let proof := ShareCommon.shareCommon' proof
      return proof
    let its := keep fitsAre
    -- Nobody hands this function any code to go on in.
    let alone := rflOf (mkApp (mkConst ``List [0]) (mkConst ``Byte)) (listOf (mkConst ``Byte) [])
    let few := fitsTo backend c.target c.xs c.frame.count
    let result (w : Expr) := fun (room : Expr) (answerFits : Array Expr) =>
      let (a, b) := (mkAppN (sized ``Does.works) ((does c.came y S).push w), mkAppN (sized ``Does.whole) ((does c.came y S).push w))
      let wx := allWhole fitsAre[:always]
      let wy := if clear then b else answerWhole answerFits
      let both := mkApp4 (mkConst ``And.intro) (wholeIn c.type c.inst c.came) (wholeType y) wx wy
      if c.target.isAppOf ``Lib.on then mkAppN (sized ``Comes.mk) #[c.target, c.type, c.answer, c.inst, c.answerInst, whole, c.came, y, S, a, few, room, both] else
      mkAppN (sized ``Works.returns) #[c.target, c.type, c.answer, c.inst, c.answerInst, whole, c.came, y, S, mkConst ``False, a, alone, few, room, both, mkConst ``True.intro]
    let claim ← match new? with
      | none => if c.target.isAppOf ``Lib.on then mkAppM ``Comes #[c.target, whole, c.came, y, S] else mkAppM ``Returns #[c.target, whole, c.came, y, S]
      | some _ => do pure <| mkAppN (sized ``Runs) (← endsAt params)
    let conditions := (trust?.map fun t => #[t.real] ++ t.that.map (·.2)).getD #[]
    let withRoom (k : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
      if stack.isFixed then k #[] (smallLit (mkNatLit stack.base))
      else withLocalDeclD `room (← roomType S) fun h => k #[h] h
    withRoom fun rooms room => do
      let answerNamed := if clear then #[] else answerNeeds.zipIdx.map fun (p, i) => (if answerNeeds.size == 1 then `answer_fits else .mkSimple s!"answer_{i}_fits", p)
      withLocalDeclsDND answerNamed fun answerFits => do
        let all ← match loop? with
          | none => ways.prove goal (prove room none)
          | some _ => do
            -- By how big the measure is: if the claim holds for everything smaller, it holds.
            let statement (k : Expr) : MetaM Expr := do mkForallFVars params (← mkArrow (← mkEq (measureAt params) k) (← mkForallFVars (its ++ rooms) goal))
            let Pk ← withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (← statement k)
            let step ← withLocalDeclD `k (mkConst ``Nat) fun k => do
              let less (j k : Expr) := mkAppM ``LT.lt #[j, k]
              let ihType ← withLocalDeclD `j (mkConst ``Nat) fun j => do mkForallFVars #[j] (← mkArrow (← less j k) (mkApp Pk j))
              withLocalDeclD `smaller ihType fun ih => do
                withLocalDeclD `is (← mkEq (measureAt params) k) fun is => do
                  let it (me : Self) : MetaM Expr := do
                    let m' := measureAt me.args
                    let h := mkAppN (mkConst ``Nat.lt_of_lt_of_eq) #[m', measureAt params, k, me.less, is]
                    let less ← stack.noDeeper loop? params me.args S me.less
                    let S' ← stackAt me.args
                    let rooms' := if stack.isFixed then #[] else #[mkAppN (mkConst ``Nat.lt_of_le_of_lt) #[S', S, mkRawNatLit (2 ^ 31), less, room]]
                    return mkAppN ih (#[m', h] ++ me.args ++ #[mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) m'] ++ (keep me.fits).map (·.get!) ++ rooms')
                  let w ← ways.prove goal (prove room (some it))
                  -- What the function asks on the way can also be about an answer of its own.
                  let w := if new?.isSome then w.replaceFVars #[tidy] #[tidyIs] else w
                  mkLambdaFVars (#[k, ih] ++ params ++ #[is] ++ its ++ rooms) w
            let m := measureAt params
            pure <| mkAppN (mkApp3 (mkConst ``climb) Pk step m) (params ++ #[mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) m] ++ its ++ rooms)
        let before := conditions ++ params ++ its ++ rooms
        check name (program ++ `does) (← mkForallFVars (here ++ before) goal) (← instantiateMVars (← mkLambdaFVars (here ++ before) all))
        let all := mkAppN (mkConst (program ++ `does)) (here ++ before)
        -- That's so wherever it stands. The places of the others are in what `linked` says.
        let linked := mkApp2 (mkConst (of `linked)) w at_
        let wherever (l goal h : Expr) : MetaM Expr := do
          let one ← mkLambdaFVars #[begins] stands
          let two ← mkLambdaFVars #[begins] (← inferType links)
          let P ← withLocalDeclD `begins (← inferType begins) fun b => do mkLambdaFVars #[b] (mkApp2 (mkConst ``And) (one.beta #[b]) (two.beta #[b]))
          let h ← withLocalDeclD `both (P.beta #[begins]) fun both => do
            mkLambdaFVars #[begins, both] (h.replaceFVars #[st, links] #[mkApp3 (mkConst ``And.left) stands (← inferType links) both, mkApp3 (mkConst ``And.right) stands (← inferType links) both])
          return mkApp5 (mkConst ``Exists.elim [1]) (← inferType begins) P goal l h
        let (hyps, proof) ← if new?.isSome then do
            pure (before, mkAppN (sized ``Asks.Ends.runs) ((← endsAt params) ++ #[all, alone, few, room, allWhole fitsAre[:always], .lam `y c.answer (mkConst ``True.intro) .default]))
          else pure (before ++ answerFits, result all room answerFits)
        let anywhere := of `anywhere
        withLocalDeclD `linked linked fun l => do
          check name anywhere (← mkForallFVars (#[w, at_, l] ++ hyps) claim) (← instantiateMVars (← mkLambdaFVars (#[w, at_, l] ++ hyps) (← wherever l claim proof)))
        -- Now the code of its own.
        let part : Part := { length, gaps := gapsShape.gaps.toArray.map fun (f, a, _) => (f, a), others := fns.map (· ++ backend.names) }
        join name (name ++ backend.names) part
        modifyEnv (parts.addEntry · (name ++ backend.names, part))
        -- The claim is about all of it, and that's what's there from byte 0 on.
        let zero := mkNatLit 0
        let about (c : Expr) : Expr := claim.replace fun x => if x == whole then some c else none
        let P ← withLocalDeclD `code list fun c => do mkLambdaFVars #[c] (about c)
        let (from0, all0) := (codeFrom (mkConst code) zero, mkConst code)
        let isAll := mkApp3 (mkConst ``Eq [1]) list from0 all0
        let proof := mkApp6 (mkConst ``Eq.subst [1]) list P from0 all0 (mkExpectedPropHint (mkApp2 (mkConst ``rfl [1]) list all0) isAll) (mkAppN (mkConst anywhere) (#[mkConst code, zero, mkConst (code ++ `linked)] ++ hyps))
        check name compiled (← mkForallFVars hyps (about all0)) (← instantiateMVars (← mkLambdaFVars hyps proof))
        if new?.isNone && kept then
          let goal := keepsType c.came y
          let keeps ← wherever (mkConst (code ++ `linked)) goal (mkAppN (sized ``Does.keeps) ((does c.came y S).push all))
          check name (of `keeps) (← mkForallFVars hyps goal) (← instantiateMVars (← mkLambdaFVars hyps ((keeps.replaceFVars #[w, at_] #[mkConst code, zero]))))
          addDocStringCore (of `keeps) s!"`{name}` gives back all the memory that it gets."
    modifyEnv (callees.addEntry · (name ++ backend.names, { stack := stack.base, isC := false, trusts := (trust?.map (·.that.map (·.1))).getD #[] }))

end

/-- `conditionFor`, on a PC. -/
def conditionAt (real : Expr) (f : Name) (stack : Nat) : MetaM Expr :=
  let _ : Size := ⟨x86.bits⟩
  conditionFor x86 real f stack

/-- What `compile_def` does. -/
def compile (backend : Backend) (f : Ident) (trusting : Array Ident := #[]) : MetaM Unit := do
  let _ : Size := ⟨backend.bits⟩
  compileAt backend f trusting
  Costs.withCost backend.toComputer f (← realizeGlobalConstNoOverload f)

/-- `compile_def f` turns the Lean function `f` into machine code for a 64-bit PC or server with Linux. It makes these things:

- `f.code`: the bytes.
- `f.cost`: how many bytes that is, how much of the stack it needs and how much new memory, all proved in `f.cost_holds`. `#cost f` says it in words.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, changes no memory apart from what came with
  `x`, and is Safe. If the argument is marked `@&`, it's only lent, so then it changes no memory at all. If `f` calls other functions, the claim also
  says how much of the stack it needs. If `f` has several arguments, `x` is all of them together, like `(a, b)`.

If `f` answers in `New`, it may ask for memory with `Buf.new`. Then the claim is `Runs linux f.code x (f x) heap`: the code comes back with an answer, or with the error if the heap has
no room, and no memory gets lost either way. For any function that gets a block to keep there's also `f.keeps`: every box that it got is in its answer.

Some claims have conditions in front, where everyone can see them. `n_fits : n < 2 ^ 64` says that a `Nat` has to fit in a register. `room` says that there has to be
enough stack, if how much that is depends on the argument.

The code of a function that `f` uses is part of `f.code`, once, however many others in there use it too. If it's marked with Lean's own `@[noinline]`, or if it calls itself, it becomes a call, and the other function has to be
compiled first.

`compile_def f trusting g` is for a function that calls the C function `g`. Then `f.compiled` has a condition: `g`'s C code does what `g` says.

`compile_def f for arm` makes code for a 64-bit Arm, and calls it `f.arm.code` and `f.arm.compiled`. The claims are about `Arm.bare` there, and everything else is the same. The functions
that `f` calls have to be compiled for Arm too. -/
elab (name := compileDef) "compile_def " f:ident : command => liftTermElabM <| compile x86 f

@[inherit_doc compileDef]
elab (name := compileTrusting) "compile_def " f:ident &" trusting" cs:(ppSpace ident)+ : command => liftTermElabM <| compile x86 f (cs.map fun c => ⟨c.raw⟩)

@[inherit_doc compileDef]
elab "compile_def " f:ident " for " &"arm" : command => liftTermElabM <| compile arm f

@[inherit_doc compileDef]
elab (name := compileTrustingArm) "compile_def " f:ident " for " &"arm" &" trusting" cs:(ppSpace ident)+ : command => liftTermElabM <| compile arm f (cs.map fun c => ⟨c.raw⟩)

/-! ## C -/

/-- How many registers the arguments of `f` take, and how many the answer takes. -/
def registersOf (b : Backend) (f : Name) : MetaM (Nat × Nat) := do
  let _ : Size := ⟨b.bits⟩
  let info ← getConstInfo f
  forallTelescope info.type fun xs answer => onlyOurs do
    for (x, _) in ← realArgs xs do getReady (← inferType x)
    getReady answer
    let count (what : String) (e : Expr) : MetaM Nat := do
      let mut n ← mkAppM ``List.length #[← mkAppOptM ``Passed.words #[none, boxBits, none, e]]
      let mut count := 0
      repeat
        n ← withTransparency .all <| whnf n
        if let some k := n.nat? <|> n.rawNatLit? then return count + k
        let some rest := (n.app1? ``Nat.succ) <|> (match n.getAppFnArgs with | (``HAdd.hAdd, #[_, _, _, _, a, .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal 1))) _]) => some a | _ => none) |
          throwError "I can't tell how many registers {what} of '{f}' takes:{indentExpr n}"
        n := rest
        count := count + 1
      return count
    let parts ← (← realArgs xs).mapM fun (x, i) => comesIn info.type x i
    return (← if parts.isEmpty then pure 0 else do count "what goes in" (← together parts.toList), ← count "the answer" (mkAppN (mkConst f) xs))

/-- What `c_code` does. -/
def cCode (backend : Backend) (f n : Syntax) (source : TSyntax `str) (stack : Nat) : CommandElabM Unit := do
  let computer := backend.toComputer
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if (computer.callee? (← getEnv) name).isSome then throwErrorAt f "'{name}' has machine code already."
  unless stack < 2 ^ 31 do throwErrorAt n "That's more stack than a function may ask for."
  let symbol := (getExternNameFor (← getEnv) `c name).getD name.getString!
  let answer ← liftTermElabM do Meta.forallTelescopeReducing (← getConstInfo name).type fun _ type => smallInC type
  let made ← match ← compileC computer source.getString symbol answer with
    | .ok made => pure made
    | .error why => throwErrorAt source why
  -- If C takes a register that nobody fills, it calculates with whatever is in there.
  let (takes, gives) ← liftTermElabM <| withRef f <| registersOf backend name
  let numbers (n : Nat) := if n = 1 then "1 number" else s!"{n} numbers"
  unless made.takes = takes do throwErrorAt source "This C gets {numbers made.takes}, and '{name}' gets {takes}. An address counts as one, and a block as two: how long it is, and where it is."
  unless made.gives = gives do throwErrorAt source "This C answers with {numbers made.gives}, and '{name}' with {gives}."
  if mostArgs < takes then throwErrorAt source "'{name}' gets {takes} numbers, and so far I can only hand over {mostArgs}."
  if stack < made.stack then throwErrorAt n "That's too little stack. The C compiler says that one function in there takes {made.stack} boxes for itself. If it calls others, those need some too, and 8 more for each call."
  let code := name ++ computer.names ++ `code
  liftCoreM do
    addAndCompile <| .defnDecl
      { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := toExpr made.bytes
        hints := .abbrev, safety := .safe }
    addDocStringCore code s!"What a C compiler made of the C code for `{name}`. Nobody has proved that it does what `{name}` says."
  modifyEnv (callees.addEntry · (name ++ computer.names, { stack, isC := true, trusts := #[name] }))

/-- `c_code f stack n := "…"` says that this bit of C is the code for the Lean function `f`, and that it needs `n` boxes of the stack at most. It makes
`f.code`, the bytes that Lean's own C compiler turns it into. `c_code f for arm stack n := "…"` does the same for a 64-bit Arm, and makes `f.arm.code`.

Nobody proves here that the C does what `f` says. Any claim that rests on it has that as a condition.

Nobody proves `n` either. There's an error if the C compiler itself says that a function in there takes more, and the rest is your word: what several functions need together when they call each other, and up to 128
boxes below the stack pointer. All of the C's own data counts, also the parts that it never uses, because the C touches the stack on its way down. If there's less stack left than it needs, Linux stops the program.

The C gets the numbers that `f`'s argument is made of, one after the other. For a block that's `uint64_t size, uint8_t* address`. A structure in C gets as many of them as it has parts. A number can have any type in C that it fits in, like
`uint8_t` or `_Bool`: the bytes clear what C leaves in the rest of the register. Two numbers come back as a structure of two that take 8 bytes each. -/
elab (name := cCodeCmd) "c_code " f:ident &" stack " n:num " := " source:str : command => cCode x86 f n source n.getNat

@[inherit_doc cCodeCmd]
elab "c_code " f:ident " for " &"arm" &" stack " n:num " := " source:str : command => cCode arm f n source n.getNat

end LeanLean.Compile.Command
