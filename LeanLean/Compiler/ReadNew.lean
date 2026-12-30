import LeanLean.Compiler.Read

/-! # Layer 5: reading a function that asks for memory

A function in `New` is a `do` block, and Lean turns that into calls of `bind`. This goes through it one step at a time: what's to do now, what comes after that, and which heap
there is. Each time the function asks, the reader puts in a call of the heap's own function `Heap.new`, and each time it gives something back, a call of `Heap.back`.

When a block isn't mentioned any more in anything that's still to come, it goes back too. That's the only thing here that isn't in the function itself.

On the way it puts together the proof that all of this is what the function says: `Leads all m h m' h'`. Nothing here has to be trusted either. -/

namespace LeanLean.Compile.Command
open Lean Meta Elab

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

variable [Size]

/-- What's still to do when this part is done. -/
inductive Frame where
  /-- `bind`: go on with `f`. An error skips it. -/
  | bind (α β f : Expr)
  /-- `try … catch`: only an error goes there. -/
  | orElse (β f : Expr)

def Frame.plug (m : Expr) : Frame → Expr
  | bind α β f => mkApp4 (sized ``Asks.bind) α β m f
  | orElse β f => mkApp3 (sized ``Asks.orElse) β m f

def Frame.after : Frame → Expr
  | bind _ _ f | orElse _ f => f

/-- Where the reader is in a function that may ask for memory. -/
structure Walk where
  /-- Everything that there was at the start, and what the function does. -/
  all    : Expr
  /-- What the whole function answers. -/
  β      : Expr
  m₀     : Expr
  h₀     : Expr
  /-- What's to do now. -/
  now    : Expr
  /-- What comes after that, the next one first. -/
  frames : List Frame
  heap   : Expr
  /-- The proof of `Leads all m₀ h₀ (all that's left) heap`. -/
  leads  : Expr
  /-- The proof that the heap is still where it was. -/
  head   : Expr

namespace Walk

def plug (w : Walk) (m : Expr) : Expr := w.frames.foldl Frame.plug m
def left (w : Walk) : Expr := w.plug w.now

/-- What the part that's to do now answers. -/
def γ (w : Walk) : Expr := match w.frames with
  | .bind α _ _ :: _ => α
  | .orElse β _ :: _ => β
  | [] => w.β

/-- Go on: `l` proves `Leads all now heap m h`. -/
def step (w : Walk) (m h l : Expr) : Walk := Id.run do
  let mut l := l
  let mut (a, b) := (w.now, m)
  for f in w.frames do
    l := match f with
      | .bind α β f => mkAppN (sized ``Asks.Leads.bind) #[α, β, w.all, a, b, w.heap, h, f, l]
      | .orElse β f => mkAppN (sized ``Asks.Leads.orElse) #[β, w.all, a, b, w.heap, h, f, l]
    a := f.plug a
    b := f.plug b
  return { w with now := m, heap := h, leads := mkAppN (sized ``Asks.Leads.trans) #[w.β, w.all, w.m₀, w.left, b, w.h₀, w.heap, h, w.leads, l] }

/-- The same, if only what's to do now was written another way. -/
def swapNow (w : Walk) (m : Expr) (same? : Option Expr) : Walk := match same? with
  | none => { w with now := m }
  | some h => w.step m w.heap (mkAppN (sized ``Asks.Leads.same) #[w.γ, w.all, w.now, m, w.heap, h])

/-- `head` proves that the heap `h` is where the last one was. So the machine has its address already. -/
def moveHead (w : Walk) (h head : Expr) : ReadM Expr := do
  let word := mkConst ``Word
  let at_ (h : Expr) := mkApp (sized ``Heap.head) h
  let same := mkApp6 (mkConst ``Eq.trans [1]) word (at_ h) (at_ w.heap) (at_ w.h₀) head w.head
  let i := (← read).words.size - 1
  let there := mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``Option [0]) word) (mkApp2 (mkConst ``some [0]) word (at_ w.h₀))
  let it ← glue ``arg_is #[mkNatLit i, at_ w.h₀, there]
  let it := mkApp6 (mkConst ``Eq.trans [1]) word (← glue ``Num.eval #[toExpr (Num.arg i)]) (at_ w.h₀) (at_ h) it (mkApp4 (mkConst ``Eq.symm [1]) word (at_ h) (at_ w.h₀) same)
  addAlso (at_ h) (.arg i) it
  return same

end Walk

/-- `Passed.memory b`, written with `Ptr.holds`, if this is the memory of a block. -/
partial def blockIn? (m : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let m ← whnfCore (← instantiateMVars m)
  match m.getAppFnArgs with
  | (``Passed.memory, #[_, _, inst, v]) =>
    let some f ← projectCore? (← whnf inst) 1 | return none
    blockIn? (f.beta #[v])
  | (``Ptr.holds, #[_, α, _, p, x]) =>
    let α ← whnfR α
    let (``Vector, #[_, n]) := α.getAppFnArgs | return none
    return some (p, n, x)
  | (``Erased.out, #[_, x]) => if x.isAppOfArity ``Erased.mk 2 then blockIn? x.appArg! else return none
  | _ => return none

/-- The block that's on line `i` of the account. -/
def blockOn? (i : Nat) : ReadM (Option Expr) := do
  let t := (← get).tokens[i]!
  unless t.piece.isAppOfArity ``Erased.mk 2 do return none
  let some (p, n, x) ← blockIn? t.piece.appArg! | return none
  let items ← if x.isAppOfArity ``Erased.out 2 then pure x.appArg! else do pure (mkApp2 (mkConst ``Erased.mk [1]) (← inferType x) x)
  let make := sized (getStructureCtor (← getEnv) ``Buf).name
  let bare := mkAppN make #[n, p, items, mkConst ``True.intro, mkConst ``True.intro, t.hole]
  let some keep ← home? bare | return none
  let narrow ← mkDecideProof (← mkAppM ``LE.le #[boxBits, mkNatLit 64])
  let b := mkAppN make #[n, p, items, mkApp3 (sized ``Heap.Keepable.small) (addrOf (mkApp2 (mkConst ``Vector [0]) (mkConst ``UInt8) n) p) n keep, narrow, t.hole]
  return some b

/-- Call the heap to take back the block `b`. This gives the heap after that, and the proofs that it's allowed. -/
def giveBack (w : Walk) (b : Expr) : ReadM (Expr × Expr × Expr) := do
  let r ← read
  let some keep ← home? b |
    throwError "'{r.self}' gives this block to the heap, but I can't see that it came from there:{indentExpr (← known b)}\n\
      A block that went through another function has to come back whole. For your own argument, the claim says it in front."
  let some apart ← apart? w.heap b | oops b "I can't see that this isn't in the heap already."
  let e := mkApp2 (sized ``Heap.after) w.heap b
  let came ← mkAppM ``Prod.mk #[w.heap, b]
  let inst (v : Expr) := do passing (← inferType v)
  let (fn, h, stack, claim, theirs) ← promiseOf ``Heap.back #[w.heap, b, apart, keep]
  let from_ := claim.isAppOf ``ComesFrom
  let promise := mkAppN (sized (if from_ then ``Heap.after_comes else ``Heap.after_returns)) #[r.target, theirs, stack, w.heap, b, apart, keep, h]
  let common := #[r.target, ← inferType came, sized ``Heap, ← inst came, ← inst w.heap, theirs, came, e, stack, promise]
  let yours := if from_ then mkAppN (sized ``Works.yours) (common[:9].toArray ++ #[mkConst ``False, mkAppN (sized ``ComesFrom.works) common]) else mkAppN (sized ``Returns.yours) common
  let f ← makeCall e #[w.heap, b] came e { fn := some fn, theirs, promise, stack, whole := .proj ``And 1 (mkAppN (sized (if from_ then ``ComesFrom.whole else ``Returns.whole)) common)
                                           yours, keeps? := some (mkApp4 (sized ``Heap.after_keeps) w.heap b apart keep)
                                           here? := if from_ then some (``Answers.of_from, #[r.target]) else none, known := true }
  return (f.val, apart, keep)

/-- What the reader writes for the heap's own permission. -/
def heapHole (w : Walk) : ReadM Expr := return (← holesIn w.heap)[0]!

/-- Is this permission still in something that's to come? -/
def isUsed (w : Walk) (hole : Expr) : Bool :=
  let used (e : Expr) := (e.find? (· == hole)).isSome
  used w.now || w.frames.any (used ·.after)

/-- Everything that nobody will use any more goes back to the heap. `kept` are the lines that somebody still needs. -/
def forget (w : Walk) (kept : Nat → Token → Bool) : ReadM Walk := do
  let mut w := w
  for i in [0:(← get).tokens.size] do
    let t := (← get).tokens[i]!
    unless t.live && t.hole.isMVar && !kept i t do continue
    if t.hole == (← heapHole w) then continue
    let some b ← blockOn? i |
      throwError "'{(← read).self}' forgets memory that can't go back to the heap:{indentExpr (← known t.term)}\n\
        Only a whole block can do that, and only one that came from the heap."
    let s ← get
    let mine := mkAppN (sized ``Ledger.mine) #[(← read).start, (← read).lent, s.done, heldList s.tokens, s.account, mkNatLit (s.spot i), t.piece, isThere t.piece,
      ← memoryPiece b, ← pieceIs (← memoryPiece b) t.piece]
    let (h, apart, keep) ← giveBack w b
    let head ← w.moveHead h (mkAppN (sized ``Heap.after_head) #[w.heap, b, apart, keep])
    w := { w.step w.now h (mkAppN (sized ``Asks.Leads.forget) #[w.γ, w.all, w.now, w.heap, b, mine, apart, keep]) with head }
  return w

/-- `(a, h)`: the argument of a function that may ask for memory. -/
def withHeap (parts : Array Expr) : MetaM Expr := do
  mkAppM ``Prod.mk #[← if parts.size == 1 then pure (mkConst ``Unit.unit) else together parts.pop.toList, parts.back!]

/-- Call another function that may ask for memory. -/
def callNew (w : Walk) (f : Name) (args : Array Expr) : ReadM Walk := do
  let r ← read
  let e := mkAppN (← itself f) args
  let fType ← typeAt f
  let parts := (← (← realArgs args).mapM fun (x, i) => comesInHere fType x i).push w.heap
  let places ← withPlaces fType args
  let came ← withHeap parts
  let x := came.getArg! 2
  let inst (v : Expr) := do passing (← inferType v)
  let γ := w.γ
  let answer (y : Expr) := answerOf (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``OutOfMemory) γ) y
  let heap (y : Expr) := heapOf (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``OutOfMemory) γ) y
  -- What's known about it.
  let loop? := r.loopOf? f
  let (y, callee, goes, head) ← match loop? with
    | some l => do
      let me ← selfWith f l e (places.push w.heap)
      modify fun s => { s with selves := s.selves.push me }
      let y := mkAppN l.tidy (places.push w.heap)
      let stack := mkAppN l.stack me.args
      let theirs := r.codeOf l me
      let common := #[r.target, ← inferType came, ← inferType y, ← inst came, ← inst y]
      let yours := mkAppN (sized ``Works.yours) (common ++ #[theirs, came, y, stack, mkConst ``False, me.mark])
      pure (y, ({ fn := me.there?, itself := true, theirs, promise := me.mark, stack, whole := me.whole, yours, keeps? := some me.keeps } : Callee), me.goes, me.head)
    | none => do
      let (i, h, stack, claim, theirs) ← promiseOf f (places.push w.heap)
      let common := #[r.target, ← inferType x, γ, ← inst x, ← passing γ, ← synthInstance (← mkAppM ``CanFail #[γ]), ← synthInstance (← tellsType γ), theirs, x, e, w.heap, stack, h]
      let of (n : Name) : Expr := mkAppN (sized n) common
      let from_ := claim.isAppOf ``RunsFrom
      let y := mkAppN (sized (if from_ then ``RunsFrom.result else ``Runs.result)) #[r.target, ← inferType x, γ, common[3]!, common[4]!, common[5]!, common[6]!, theirs, x, e, w.heap, stack]
      let promise := of (if from_ then ``RunsFrom.comes else ``Runs.returns)
      let common := #[r.target, ← inferType came, ← inferType y, ← inst came, ← inst y, theirs, came, y, stack, promise]
      if from_ then
        let yours := mkAppN (sized ``Works.yours) (common[:9].toArray ++ #[mkConst ``False, mkAppN (sized ``ComesFrom.works) common])
        pure (y, ({ fn := some i, theirs, promise, stack, whole := .proj ``And 1 (mkAppN (sized ``ComesFrom.whole) common), yours, keeps? := some (of ``RunsFrom.keeps),
                    here? := some (``Answers.of_from, #[r.target]) } : Callee), of ``RunsFrom.goes, of ``RunsFrom.head)
      else pure (y, { fn := some i, theirs, promise, stack, whole := .proj ``And 1 (mkAppN (sized ``Returns.whole) common), yours := mkAppN (sized ``Returns.yours) common,
                      keeps? := some (of ``Runs.keeps) }, of ``Runs.goes, of ``Runs.head)
  -- What it got is part of what we have.
  let some (i, _) ← gather? came | oops e "There's no heap here."
  let s ← get
  let m ← memoryPiece came
  let mine := mkAppN (sized ``Ledger.mine) #[r.start, r.lent, s.done, heldList s.tokens, s.account, mkNatLit (s.spot i), s.tokens[i]!.piece, isThere s.tokens[i]!.piece,
    m, ← isOut m]
  let goes := mkAppN (sized ``Asks.Goes.mono) #[γ, w.all, .lam `a addressType (mkApp2 (sized ``Piece.Has) m (.bvar 0)) .default, e, w.heap, heap y, answer y, goes, mine]
  let f ← makeCall e parts came y callee (line? := some i)
  let (``WithHeap.mk, #[_, _, a, h]) := f.val.getAppFnArgs | oops e "I can't tell what this answers."
  let head ← w.moveHead h head
  return { w.step (mkApp2 (sized ``Asks.ofExcept) γ a) h (mkAppN (sized ``Asks.Leads.call) #[γ, w.all, e, w.heap, y, f.val, goes, f.same?.getD (← mkEqRefl y)]) with head }

/-- How a function that may ask for memory ends: with an answer, or by starting all over with these arguments. -/
inductive End where
  | done (w : Walk) (answer : Expr) (goes : Expr)
  | again (w : Walk) (args : Array Expr) (self : Nat)

/-- Go through all of it. -/
partial def walk (w : Walk) : ReadM End := do
  let now := (← instantiateMVars w.now).consumeMData.headBeta
  let w := { w with now }
  let args := now.getAppArgs
  let push (x : Expr) (f : Frame) : ReadM End := walk { w with now := x, frames := f :: w.frames }
  let other : ReadM End := do
    let f ← oneStep now (← instantiateMVars (← inferType now))
    if f.val == now && f.same?.isNone then oops now "I don't know what this does with memory."
    walk (w.swapNow f.val f.same?)
  match now.getAppFn.consumeMData.constName?, args with
  | some ``Asks.bind, #[_, α, β, x, f] => push x (.bind α β f)
  | some ``Asks.orElse, #[_, β, x, f] => push x (.orElse β f)
  | some ``Bind.bind, #[_, _, α, β, x, f] => push x (.bind α β f)
  | some ``Asks.done, #[_, β, a] =>
    let r ← goThrough a
    let w ← match r.same? with
      | none => pure { w with now := mkApp now.appFn! r.val }
      | some h => pure (w.swapNow (mkApp now.appFn! r.val) (← mkCongrArg now.appFn! h))
    match w.frames with
    | .bind _ _ f :: frames => walk { w with now := f.beta #[r.val], frames }
    | .orElse .. :: frames => walk { w with frames }
    | [] =>
      let kept ← (← holesIn r.val).mapM line
      let w ← forget w fun i _ => kept.contains i
      let answer := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``OutOfMemory) β r.val
      return .done w answer (mkAppN (sized ``Asks.Leads.done) #[w.β, w.all, w.m₀, w.h₀, w.heap, r.val, w.leads])
  | some ``Asks.fail, #[_, β, e] =>
    match w.frames with
    | .bind _ β _ :: frames => walk { w with now := mkApp2 (sized ``Asks.fail) β e, frames }
    | .orElse _ f :: frames => walk { w with now := f.beta #[e], frames }
    | [] =>
      let w ← forget w fun _ _ => false
      let answer := mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``OutOfMemory) β e
      return .done w answer (mkAppN (sized ``Asks.Leads.fail) #[w.β, w.all, w.m₀, w.h₀, w.heap, e, w.leads])
  | some ``Asks.ask, #[_, β, n, k] =>
    let r ← goThrough n
    if let some h := r.same? then
      let given := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``OutOfMemory) (← mkAppOptM ``Subtype #[none, some (mkApp (sized ``Buf.New) r.val)])
      let k' := .lam `r given (mkApp k (mkApp4 (sized ``Asks.recount) n r.val h (.bvar 0))) .default
      return ← walk (w.swapNow (mkApp4 now.getAppFn boxBits β r.val k') (some (mkAppN (sized ``Asks.ask_is) #[β, n, r.val, h, k])))
    let n := r.val
    let w ← forget { w with now := mkApp4 now.getAppFn boxBits β n k } fun _ t => isUsed w t.hole
    let e := mkApp2 (sized ``Heap.new) w.heap n
    let f ← call e ``Heap.new #[w.heap, n] false
    let some same := f.same? | oops now "I can't tell what the heap says."
    let (``WithHeap.mk, #[_, _, answer, h]) := f.val.getAppFnArgs | oops now "I can't tell what the heap says."
    let head ← w.moveHead h (mkApp2 (sized ``Heap.new_head) w.heap n)
    walk { w.step (k.beta #[answer]) h (mkAppN (sized ``Asks.Leads.asked) #[β, w.all, n, k, w.heap, f.val, same]) with head }
  | some ``Asks.back, #[_, β, b, k] =>
    let r ← goThrough b
    if r.same?.isSome then oops now "So far I can't choose between two blocks here."
    let w := { w with now := mkApp4 now.getAppFn boxBits β r.val k }
    let (h, apart, keep) ← giveBack w r.val
    let head ← w.moveHead h (mkAppN (sized ``Heap.after_head) #[w.heap, r.val, apart, keep])
    walk { w.step k h (mkAppN (sized ``Asks.Leads.back) #[β, w.all, r.val, k, w.heap, apart, keep]) with head }
  | some ``LeanLean.make, _ | some ``Asks.make, _ =>
    throwError "So far only a function that answers with a value in memory, like a list, can use `make`. The answer here is something else."
  | some ``ForIn.forIn, _ | some ``ForIn'.forIn', _ =>
    throwError "So far I can't do a `for` loop that asks for memory. Write a function that calls itself. A loop that asks for none can go in an `Id.run do` of its own."
  | some f, _ =>
    unless ← isCalled f do return ← other
    let r ← argsFirst now
    if let some h := r.same? then return ← walk (w.swapNow r.val (some h))
    let args ← afterSize f r.val.getAppArgs
    let w := { w with now := r.val }
    let me ← read
    let own ← (← (← realArgs args).flatMapM fun (x, _) => holesIn x).filterM (fun h => return !(← get).loans.any (·.1 == h)) >>= (·.mapM line)
    if let (some l, []) := (if f == me.self then me.loop? else none, w.frames) then
      let lent ← (← realArgs args).filterMapM fun (x, i) => do
        let y ← comesInHere (← typeAt f) x i
        return if y.isAppOf ``Lent.mk then some y.appArg! else none
      let loans := (← get).loans
      if ← lent.allM fun x => do return (← holesIn x).all fun h => loans.any (·.1 == h) then
        let w ← forget w fun i _ => own.contains i
        let places := (← withPlaces (← typeAt f) args).push w.heap
        let self ← selfWith f l r.val places
        modify fun s => { s with selves := s.selves.push self, again? := some s.selves.size }
        return .again w places ((← get).selves.size - 1)
    let w ← forget w fun i t => own.contains i || isUsed w t.hole
    walk (← callNew w f args)
  | none, _ => other

end LeanLean.Compile.Command
