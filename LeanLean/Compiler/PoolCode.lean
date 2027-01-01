import LeanLean.Runtime.RowOps
import LeanLean.Runtime.Refs
import LeanLean.Runtime.TextMade
import LeanLean.Runtime.LetterMade
import LeanLean.Runtime.LetterText
import LeanLean.Runtime.Bytes
import LeanLean.Runtime.BigMade
import LeanLean.Runtime.BigBits
import LeanLean.Runtime.BigInt
import LeanLean.Compiler.Compile

/-! # Layer 5: the pool's functions, for one way to put cells in memory

`take`, `back`, `share` and `letGo` hold for every layout that knows how to count. A machine needs numbers, so for each such layout there are functions of its own: `leanCounts.take` is `take leanCounts`, and so on.
Nothing new is said about them. They're the same functions with the layout filled in. -/

namespace LeanLean.Compile.Command

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

open Lean Meta Elab Term

/-- The functions that every pool needs, in the order in which they use each other. -/
def natFunctions : List Name := [``LeanLean.take, ``LeanLean.back, ``LeanLean.spendNote, ``LeanLean.restoreNote, ``LeanLean.share, ``LeanLean.rowSlot, ``LeanLean.letGoFrom, ``LeanLean.letGo, ``LeanLean.shareFrom, ``LeanLean.unshare, ``LeanLean.split,
  ``LeanLean.copyWords, ``LeanLean.shareRow, ``LeanLean.newRow, ``LeanLean.ownArray,
  ``LeanLean.closeArray, ``LeanLean.noArray, ``LeanLean.emptyArray, ``LeanLean.getArray, ``LeanLean.pushArray, ``LeanLean.swapIn, ``LeanLean.setArray, ``LeanLean.popArray, ``LeanLean.swapLinks, ``LeanLean.swapArray,
  ``LeanLean.copyBytes, ``LeanLean.closeText, ``LeanLean.letGoBoth, ``LeanLean.ownText, ``LeanLean.sealText, ``LeanLean.pourText, ``LeanLean.appendText, ``LeanLean.putDigits, ``LeanLean.numberText, ``LeanLean.putLetter, ``LeanLean.oneText, ``LeanLean.sameBytesFrom, ``LeanLean.sameText, ``LeanLean.sixText, ``LeanLean.letterStarts, ``LeanLean.letterText, ``LeanLean.afterText,
  ``LeanLean.moveBytes, ``LeanLean.roomBytes, ``LeanLean.copyPart, ``LeanLean.ownBytes, ``LeanLean.closeBytes, ``LeanLean.noBytes, ``LeanLean.emptyBytes, ``LeanLean.pushBytes, ``LeanLean.setBytes, ``LeanLean.pourBytes, ``LeanLean.appendBytes,
  ``LeanLean.cutBytes, ``LeanLean.partBytes, ``LeanLean.textToBytes,
  ``LeanLean.countWords, ``LeanLean.readWord, ``LeanLean.closeBig, ``LeanLean.trimBig, ``LeanLean.smallBig, ``LeanLean.settleBig, ``LeanLean.finishBig, ``LeanLean.newBig, ``LeanLean.finishNat, ``LeanLean.addTurn, ``LeanLean.addFrom, ``LeanLean.subTurn, ``LeanLean.subFrom, ``LeanLean.orderFrom, ``LeanLean.orderNat, ``LeanLean.lessNat,
  ``LeanLean.sameNat, ``LeanLean.zerosFrom, ``LeanLean.rowTurn, ``LeanLean.rowFrom, ``LeanLean.mulFrom, ``LeanLean.noBig, ``LeanLean.endBig, ``LeanLean.wordNat, ``LeanLean.addInto, ``LeanLean.addBig, ``LeanLean.addNat, ``LeanLean.subInto, ``LeanLean.subBig,
  ``LeanLean.subNat, ``LeanLean.mulInto, ``LeanLean.mulBig, ``LeanLean.zeroNat, ``LeanLean.mulNat,
  ``LeanLean.copyFrom, ``LeanLean.doubleFrom, ``LeanLean.offTurn, ``LeanLean.offFrom, ``LeanLean.putBack, ``LeanLean.bitOn, ``LeanLean.bitTurn, ``LeanLean.bitsFrom, ``LeanLean.lowerFrom, ``LeanLean.shareInto, ``LeanLean.oneHalf, ``LeanLean.shareWork, ``LeanLean.shareEnd, ``LeanLean.shareBig, ``LeanLean.divNat, ``LeanLean.modNat,
  ``LeanLean.bitWord, ``LeanLean.bitWords, ``LeanLean.bitBig, ``LeanLean.bitNat, ``LeanLean.andNat, ``LeanLean.orNat, ``LeanLean.xorNat, ``LeanLean.lowWord,
  ``LeanLean.getRef, ``LeanLean.swapRef, ``LeanLean.newRef]

/-- And those that read and make an `Int` of any size. They call the ones above. -/
def intFunctions : List Name := [
  ``LeanLean.negInt, ``LeanLean.lowInt, ``LeanLean.countDigits, ``LeanLean.smallInt, ``LeanLean.orderDigits, ``LeanLean.orderBlocks, ``LeanLean.lessInt, ``LeanLean.sameInt, ``LeanLean.copyDigits, ``LeanLean.closeDigits, ``LeanLean.signBlock,
  ``LeanLean.oneWord, ``LeanLean.plainInt, ``LeanLean.belowInt, ``LeanLean.signedInt, ``LeanLean.sizeBlock, ``LeanLean.sizeInt]

def poolFunctions : List Name := natFunctions ++ intFunctions

/-- `n` as a word. The compiler only knows numbers below 2³², so a bigger one is made of two. -/
def wordIs (n : Nat) : Expr :=
  let small (n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
  if n < 2 ^ 32 then small n else
    let high := mkApp3 (mkConst ``BitVec.shiftLeft) (mkNatLit 64) (small (n / 2 ^ 32)) (mkNatLit 32)
    toExprOr high (small (n % 2 ^ 32))
where toExprOr (a b : Expr) : Expr :=
  let t := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let shl := mkApp6 (mkConst ``HShiftLeft.hShiftLeft [0, 0, 0]) t (mkConst ``Nat) t (mkApp (mkConst ``BitVec.instHShiftLeftNat) (mkNatLit 64)) (a.getArg! 1) (a.getArg! 2)
  mkApp6 (mkConst ``HOr.hOr [0, 0, 0]) t t t (mkApp2 (mkConst ``instHOrOfOrOp [0]) t (mkApp (mkConst ``BitVec.instOrOp) (mkNatLit 64))) shl b

/-- Work out a number that has nothing in it but the layout. -/
def number? (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  let type ← inferType e
  let run (n : Expr) : MetaM (Option Nat) := do
    match ← withTransparency .all (whnf n) with
    | .lit (.natVal n) => return some n
    | .const ``Nat.zero _ => return some 0
    | n => return n.nat?
  if type.isConstOf ``Nat then
    if e.isRawNatLit || e.nat?.isSome then return none
    return (← run e).map mkNatLit
  if type.isAppOfArity ``BitVec 1 || type.isConstOf ``LeanLean.Word then
    if e.isAppOfArity ``BitVec.ofNat 2 && e.appArg!.isRawNatLit then return none
    return (← run (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e)).map wordIs
  return none

/-- What comes at the end of every string in this layout, as numbers. -/
def endsOf (L : Expr) : MetaM (List Nat) := do
  let mut l ← whnf (mkApp (mkConst ``Rows.ends) (mkApp (mkConst ``Layout.rows) L))
  let mut all := []
  while l.isAppOfArity ``List.cons 3 do
    let some n := (← number? (mkApp (mkConst ``UInt8.toNat) (l.getArg! 1))).bind (fun n => n.nat? <|> n.rawNatLit?) | throwError "I can't work out what comes at the end of a string."
    all := n :: all
    l ← whnf l.appArg!
  unless l.isAppOf ``List.nil do throwError "I can't work out what comes at the end of a string."
  return all.reverse

/-- What `f` is called for the counts `c`. -/
def poolName (c f : Name) : Name := c ++ .mkSimple f.getString!

/-- Put the numbers of this layout in, and call its own functions. `size` is how many arguments of a function are the layout and its counts. -/
partial def shorter (counts : Expr) (numbers : List (Expr × Expr)) (size : Name → Nat) (e : Expr) : Expr := e.replace fun x => do
  if let some (_, n) := numbers.find? (·.1 == x) then return n
  let .const f _ := x.getAppFn | none
  guard (poolFunctions.contains f)
  let n := size f
  guard (x.getAppNumArgs ≥ n)
  guard (x.getArg! (n - 1) == counts)
  let .const c _ := counts | none
  some (mkAppN (mkConst (c ++ .mkSimple f.getString!)) (x.getAppArgs[n:].toArray.map (shorter counts numbers size)))

/-- Some numbers of the layout stand inside these small ones, so they're written out first. -/
def writtenOut (e : Expr) : MetaM Expr := deltaExpand e fun f => f == ``infoOf || f == ``backInt || f == ``rankOf || f == ``smallWord

/-- Fill in the layout and its counts. Whatever uses another one of these functions uses that one with the same layout. -/
def fillIn (c : Name) : MetaM Unit := do
  let counts := Lean.mkConst c
  let _ : Size := ⟨64⟩
  let some L := (← whnf (← inferType counts)).getAppArgs[0]? | throwError "'{c}' doesn't say how a layout counts."
  let env ← getEnv
  -- Some of them are for addresses of any size, and some only for 64 bits.
  let headFor (f : Name) : Array Expr := if (env.find? f).any (·.type.bindingDomain!.isConstOf ``Nat) then #[boxBits, L, counts] else #[L, counts]
  -- The heads of new rows are the same each time.
  let heads ← [``Counts.arrayHead, ``Counts.bytesHead, ``Counts.textHead, ``Counts.bigHead, ``Counts.sizeTop, ``Counts.belowBit, ``Counts.refHead].mapM fun h => do
    let e := mkApp2 (mkConst h) L counts
    return (e, (← number? e).getD e)
  -- And so is what comes at the end of a string.
  let ends ← endsOf L
  let limit := mkApp (mkConst ``InWord.limit) (mkApp (mkConst ``Layout.nat) L)
  let heads := heads ++ [(limit, (← number? limit).getD limit), (mkApp (mkConst ``refRoom) L, (← number? (mkApp (mkConst ``refRoom) L)).getD (mkApp (mkConst ``refRoom) L)), (mkApp (mkConst ``Layout.endSize) L, wordIs ends.length), (mkApp (mkConst ``Layout.endWord) L, wordIs (bytesWord (ends.map .ofNat)))] ++
    (← [``Layout.intHalf, ``Layout.intMask, ``Layout.intTop].mapM fun f => do let e := mkApp (mkConst f) L; return (e, (← number? e).getD e))
  let short := shorter counts heads fun f => (headFor f).size
  for f in poolFunctions do
    let name := poolName c f
    let head := headFor f
    if (← getEnv).contains name then continue
    let whole := mkAppN (mkConst f) head
    let type ← inferType whole
    let info ← getConstInfo f
    let loops ← callsItself f
    let value ← if loops then pure whole else short <$> writtenOut (info.value!.beta head)
    addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe }
    -- Nobody has to look into it to compile a call of it, and looking is slow.
    setIrreducibleAttribute name
    let .ok env := Compiler.setInlineAttribute (← getEnv) name .noinline | throwError "'{name}' can't be marked."
    setEnv env
    if loops then
      -- What it does in one turn, with the new names.
      let does := name ++ `does
      let some eq ← getUnfoldEqnFor? f (nonRec := true) | throwError "I can't look into '{f}'."
      let (type, value) ← forallTelescope type fun xs _ => do
        let same := mkAppN (mkConst eq) (head ++ xs)
        let some (_, _, rhs) := (← inferType same).eq? | throwError "I can't look into '{f}'."
        return (← mkForallFVars xs (← mkEq (mkAppN (mkConst name) xs) (short rhs)), ← mkLambdaFVars xs same)
      addDecl <| .thmDecl { name := does, levelParams := [], type, value }
      let measure := (← measureOf f).beta (if head.size == 3 then head[1:] else head)
      modifyEnv (forLoops.addEntry · (name, measure, does))

/-- What kinds of fields there are doesn't depend on what's in them. -/
def kindsOnly (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  if e.isAppOfArity ``List.map 4 && (e.getArg! 2).isConstOf ``Field.kind then
    let mut l := e.getArg! 3
    let mut kinds := #[]
    while l.isAppOfArity ``List.cons 3 do
      let k ← whnf (mkApp (mkConst ``Field.kind) (l.getArg! 1))
      kinds := kinds.push k
      l := l.appArg!
    if l.isAppOf ``List.nil then return .done (listOf (mkConst ``LeanLean.Kind) kinds.toList)
  return .continue)

/-- Open up everything that depends only on the layout and the shape, down to one store after the other. -/
partial def straighten (e : Expr) : MetaM Expr := do
  if ← (do try isProof e catch _ => return false) then return e
  let e ← kindsOnly e
  if let some n ← number? e then return n
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← straighten (b.instantiate1 x))
  | .letE _ _ v b _ => straighten (b.instantiate1 (← straighten v))
  | .mdata _ b => straighten b
  | .proj c i b => do
    let b ← straighten b
    if let some e ← projectCore? (← whnfCore b) i then return ← straighten e
    return .proj c i b
  | .app .. =>
    let f := e.getAppFn
    if f.isLambda then return ← straighten (e.headBeta)
    let .const f _ := f | return mkAppN f (← e.getAppArgs.mapM straighten)
    if [``Pool.fill, ``Pool.setTwo, ``Pool.setFour, ``Pool.cell, ``Pool.cellOf, ``Pool.box, ``Pool.text, ``Pool.putWords, ``closeText].contains f then
      let some e ← unfoldDefinition? e | throwError "I can't open up{indentExpr e}"
      return ← straighten (← whnfCore e)
    if f == ``Subtype.val || f == ``Subtype.property then
      let v ← straighten (e.getArg! 2)
      if v.isAppOfArity ``Subtype.mk 4 then return ← straighten (v.getArg! (if f == ``Subtype.val then 2 else 3))
      return mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) v
    return mkAppN e.getAppFn (← e.getAppArgs.mapM straighten)
  | _ => return e

def poolType : Expr := mkApp (mkConst ``Pool) (mkNatLit 64)
def wordType : Expr := Lean.mkConst ``LeanLean.Word
/-- What's in the references can be of any type, so that lives one level higher than the values themselves. -/
def ghostLevel (α : Expr) : List Level := if (α.find? fun e => e.isConstOf `LeanLean.Store || e.isConstOf `LeanLean.Doing.Aim || e.isConstOf `LeanLean.Doing).isSome then [2] else [1]
def ghostType (α : Expr) : Expr := mkApp (mkConst ``Erased (ghostLevel α)) α
def ghost (α v : Expr) : Expr := mkApp2 (mkConst ``Erased.mk (ghostLevel α)) α v
def ghostOut (α v : Expr) : Expr := mkApp2 (mkConst ``Erased.out (ghostLevel α)) α v
def holderType : Expr := mkConst ``Holder
def holdersType : Expr := mkApp (mkConst ``List [0]) holderType
def poolBytes (P : Expr) : Expr := ghostOut (mkApp (mkConst ``Piece) (mkNatLit 64)) (mkApp2 (mkConst ``Pool.bytes) (mkNatLit 64) P)

/-- A way to count, with everything that goes in front. -/
structure Way where
  counts : Name
  layout : Expr
  /-- Open the old cell before making a new one of the same size? That way a list that nobody else has never needs more memory. But then more has to be remembered at once. -/
  early  : Bool := true
  /-- Does the function put everything that it needs after a call into one cell? That takes the fewest registers, and some memory. -/
  packs  : Bool := false
  /-- Does the function have a part of the stack for itself, because the registers aren't enough? -/
  framed : Bool := false
  /-- The computer that it's for. Only functions that get handed around need to know. -/
  target : Expr := default
  /-- How many registers there are to work in, for a function that gets so many numbers. If it gets more than there are registers for them, it has a part of the stack for itself anyway. -/
  regs   : Nat → Nat := fun _ => 1000

def Way.C (w : Way) : Expr := mkConst w.counts
def Way.fine (w : Way) (desk P : Expr) (holders : Expr) : Expr := mkAppN (mkConst ``LeanLean.Fine) #[mkNatLit 64, w.layout, w.C, desk, poolBytes P, holders]
def Way.few (w : Way) (holders n : Expr) : Expr := mkApp4 (mkConst ``LeanLean.Few) w.layout w.C holders n
def leftOf (desk P : Expr) : Expr := mkApp3 (mkConst ``Piece.left) (mkNatLit 64) (poolBytes P) desk
def valueHolder (w m : Expr) : Expr := mkApp2 (mkConst ``Holder.value) w m
def roomHolder (a : Expr) (n : Nat) : Expr := mkApp2 (mkConst ``Holder.room) a (mkNatLit n)
def notZero (a : Expr) : Expr := mkApp3 (mkConst ``Ne [1]) wordType a (wordIs 0)
/-- `{P' // Took C desk l holders P'}` -/
def Way.took (w : Way) (desk l holders : Expr) : Expr :=
  mkApp2 (mkConst ``Subtype [1]) poolType (.lam `P' poolType (mkAppN (mkConst ``Took) #[mkNatLit 64, w.layout, w.C, desk, l, holders, .bvar 0]) .default)

def wayFor (c : Name) : MetaM Way := do
  let some L := (← whnf (← inferType (Lean.mkConst c))).getAppArgs[0]? | throwError "'{c}' doesn't say how a layout counts."
  return { counts := c, layout := L }

/-- How many boxes a cell with these parts gets. -/
def Way.room (w : Way) (kinds : List LeanLean.Kind) : MetaM Nat := do
  let some n ← number? (mkApp2 (mkConst ``Layout.room) w.layout (listOf (mkConst ``LeanLean.Kind) (kinds.map toExpr))) | throwError "I can't work out how big a cell is in '{w.counts}'."
  return n.rawNatLit?.getD (n.nat?.getD 0)

/-- Make the function that fills a cell of this shape. `none` as a constructor is for a number with a cell of its own. -/
def cellFor (way : Way) (tag? : Option Nat) (kinds : List LeanLean.Kind) : MetaM Name := do
  let name := way.counts ++ `cell ++ .mkSimple ((tag?.map toString).getD "box" ++ String.join (kinds.map fun | .linked => "l" | .inside n => toString n | .special .usize => "u" | .special .float => "f"))
  -- Two files can both need the same kind of cell. Each one gets a function of its own, so that a third file can import both.
  let name := name ++ (← getEnv).mainModule
  if (← getEnv).contains name then return name
  let kindsE := listOf (mkConst ``LeanLean.Kind) (kinds.map toExpr)
  let some head ← number? (mkApp4 (mkConst ``Counts.newHead) way.layout way.C (mkNatLit (tag?.getD 0)) kindsE) | throwError "I can't work out what's at the start of a cell in '{way.counts}'."
  let room ← way.room kinds
  let made := ghostType madeType
  let args : List (Name × Expr) := kinds.zipIdx.flatMap fun (k, i) => match k with
    | .linked => [((`w).appendIndexAfter (i + 1), wordType), ((`m).appendIndexAfter (i + 1), made)]
    | .inside 1 => [((`x).appendIndexAfter (i + 1), mkConst ``UInt8)]
    | .inside 2 => [((`x).appendIndexAfter (i + 1), mkConst ``UInt16)]
    | .inside 4 => [((`x).appendIndexAfter (i + 1), mkConst ``UInt32)]
    | .inside _ | .special _ => [((`x).appendIndexAfter (i + 1), mkConst ``UInt64)]
  withLocalDeclsDND (#[(`desk, wordType), (`a, wordType)] ++ args.toArray ++ #[(`l, ghostType (mkConst ``Nat)), (`R, ghostType holdersType), (`P, poolType)]) fun xs => do
    let (desk, a, l, R, P) := (xs[0]!, xs[1]!, xs[xs.size - 3]!, xs[xs.size - 2]!, xs[xs.size - 1]!)
    let mut fields := #[]
    let mut held := #[]
    let mut parts := #[]
    let mut i := 2
    for k in kinds do
      let x := xs[i]!
      match k with
      | .linked =>
        fields := fields.push (mkApp2 (mkConst ``Field.link) x xs[i + 1]!); i := i + 2
        held := held.push (valueHolder x (ghostOut madeType xs[i - 1]!))
        parts := parts.push (linkedPart (ghostOut madeType xs[i - 1]!))
      | .inside 1 => fields := fields.push (mkApp (mkConst ``Field.one) x); parts := parts.push (insidePart 1 (mkApp (mkConst ``UInt8.toNat) x)); i := i + 1
      | .inside 2 => fields := fields.push (mkApp (mkConst ``Field.two) x); parts := parts.push (insidePart 2 (mkApp (mkConst ``UInt16.toNat) x)); i := i + 1
      | .inside 4 => fields := fields.push (mkApp (mkConst ``Field.four) x); parts := parts.push (insidePart 4 (mkApp (mkConst ``UInt32.toNat) x)); i := i + 1
      | .special kind =>
        fields := fields.push (mkApp2 (mkConst ``Field.special) (toExpr kind) x)
        parts := parts.push (specialPart kind (mkApp (mkConst ``UInt64.toNat) (mkApp2 (mkConst ``Special.reads) (toExpr kind) x))); i := i + 1
      | .inside n =>
        unless n == 8 do throwError "So far I can't make a cell with a number of {n} boxes in it."
        fields := fields.push (mkApp (mkConst ``Field.eight) x); parts := parts.push (insidePart 8 (mkApp (mkConst ``UInt64.toNat) x)); i := i + 1
    let cons (h t : Expr) := mkApp3 (mkConst ``List.cons [0]) holderType h t
    let rest := ghostOut holdersType R
    let l' := ghostOut (mkConst ``Nat) l
    let pre := mkAnd (way.fine desk P (cons (roomHolder a room) (held.foldr cons rest))) (mkAnd (notZero a) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (leftOf desk P) l'))
    withLocalDeclD `h pre fun h => do
      let isHead := mkApp3 (mkConst ``Eq [1]) wordType head (mkApp4 (mkConst ``Counts.newHead) way.layout way.C (mkNatLit (tag?.getD 0)) kindsE)
      let fits := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp4 (mkConst ``Counts.fits) way.layout way.C (mkNatLit (tag?.getD 0)) kindsE) (mkConst ``true)
      let isHeadIs ← mkDecideProof isHead
      let (m, value) ← match tag? with
        | some i =>
          let ok := mkApp4 (mkConst ``And.intro) isHead fits isHeadIs rflTrue
          pure (cellOf i parts.toList, mkAppN (mkConst ``Pool.cellOf) #[mkNatLit 64, way.layout, way.C, desk, a, mkNatLit i, listOf (mkConst ``Field) fields.toList, head, ok, l, R, P, h])
        | none =>
          let alone ← mkEq (mkApp2 (mkConst ``Layout.alone) way.layout (mkNatLit 8)) (mkApp (mkConst ``Option.none [0]) (mkConst ``InWord))
          let ok := mkApp4 (mkConst ``And.intro) isHead (mkAnd fits alone) isHeadIs (mkApp4 (mkConst ``And.intro) fits alone rflTrue (← mkEqRefl (mkApp (mkConst ``Option.none [0]) (mkConst ``InWord))))
          pure (mkApp2 (mkConst ``Made.number) (mkNatLit 8) (mkApp (mkConst ``UInt64.toNat) xs[2]!), mkAppN (mkConst ``Pool.box) #[mkNatLit 64, way.layout, way.C, desk, a, xs[2]!, head, ok, l, R, P, h])
      let type := way.took desk l' (cons (valueHolder a m) rest)
      let value ← mkLambdaFVars (xs.push h) (← straighten value)
      addDecl <| .defnDecl { name, levelParams := [], type := ← mkForallFVars (xs.push h) type, value, hints := .abbrev, safety := .safe }
  return name

/-- Functions that these use and that have nothing to do with a layout. -/
def poolHelpers : List Name := [``LeanLean.slotFrom, ``LeanLean.slotWord, ``LeanLean.roomFrom, ``LeanLean.roomWord, ``LeanLean.biggerOf, ``LeanLean.smallerOf, ``LeanLean.powerFor, ``LeanLean.addWords, ``LeanLean.subWords, ``LeanLean.mulHigh, ``LeanLean.mulWords]

/-- Make machine code for all of them. -/
def compilePool (b : Backend) (c : Name) : MetaM Unit := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  fillIn c
  for f in poolHelpers do
    unless (← getEnv).contains (f ++ b.names ++ `code) do compile b (mkIdent f)
  for f in natFunctions do compile b (mkIdent (poolName c f))

/-- And for those that have to do with an `Int`. -/
def compileInts (b : Backend) (c : Name) : MetaM Unit := withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  for f in intFunctions do compile b (mkIdent (poolName c f))

/-- `fill_in_pool leanCounts` writes the pool's functions for this layout, but no machine code yet. -/
elab "fill_in_pool " c:ident : command => Lean.Elab.Command.liftTermElabM do fillIn (← realizeGlobalConstNoOverloadWithInfo c)

/-- `compile_pool leanCounts` makes the machine code that every function needs that makes values with this layout. -/
elab "compile_pool " c:ident : command => Lean.Elab.Command.liftTermElabM do compilePool x86 (← realizeGlobalConstNoOverloadWithInfo c)

@[inherit_doc compilePool]
elab "compile_pool " c:ident " for " &"arm" : command => Lean.Elab.Command.liftTermElabM do compilePool arm (← realizeGlobalConstNoOverloadWithInfo c)

/-- `compile_int_pool leanCounts` makes the machine code that every function needs that reads or makes an `Int` with this layout. `compile_pool` comes first. -/
elab "compile_int_pool " c:ident : command => Lean.Elab.Command.liftTermElabM do compileInts x86 (← realizeGlobalConstNoOverloadWithInfo c)

@[inherit_doc compileInts]
elab "compile_int_pool " c:ident " for " &"arm" : command => Lean.Elab.Command.liftTermElabM do compileInts arm (← realizeGlobalConstNoOverloadWithInfo c)

end LeanLean.Compile.Command
