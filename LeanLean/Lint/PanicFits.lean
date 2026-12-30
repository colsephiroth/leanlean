import LeanLean.Lint.Panic

/-! # What can fail to fit

`200 + 100` is 44 in a `UInt8`, `[1, 2].set 9 0` changes nothing, and `[1, 2, 3].zip [4]` leaves out two of the numbers. `Named.lean` has names that say so. This file knows the ones that
don't say so, when that happens, and which name to use instead. `PanicMath.lean` looks for them, and warns if Lean can't rule out that it happens.

Moving bits too far is here too: a `UInt64` has 64 of them, and `x >>> 70` moves them by only 6 places.

What isn't here, because there it's the point or nearly everybody means it: a `BitVec` and a `Fin`, which are made for wrapping around, bits that fall out when you move them with `<<<` or `>>>`,
powers, and pieces of a text. On a `BitVec`, bits never go too far: they all fall out, and that leaves 0, which is the right answer. -/

namespace LeanLean.Panic
open Lean Meta

/-- Some math that can have no answer, a search that can find nothing, or something that may not fit. -/
structure Odd where
  /-- The odd case can't happen if this holds. -/
  fine  : Lean.Expr
  /-- How this shows in the message, if the source doesn't have it on its own. -/
  shown : MessageData
  /-- When it does happen, and what comes out. This gets what to call it. -/
  say   : MessageData → MessageData
  /-- What to do about it. -/
  fix   : MessageData
  /-- A search is also fine if somebody asks about the answer later. -/
  isSearch : Bool := false

/-- How a number shows in a message. A long one would make it hard to read. -/
def short (e : Lean.Expr) (else_ : String) : MetaM MessageData := do
  if let some n := e.nat? <|> e.rawNatLit? then return m!"{n}"
  let text := (← withOptions (·.set `pp.sanitizeNames false) <| ppExpr e).pretty
  return if text.length ≤ 30 && !text.contains '\n' && !(← (collectFVars {} e).fvarIds.anyM fun x => return (← x.getUserName).hasMacroScopes) then m!"`{text}`" else else_

/-! ## Numbers with a fixed size -/

def unsigned : List Name := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]
def signed : List Name := [``Int8, ``Int16, ``Int32, ``Int64, ``ISize]

/-- What makes one of those out of a number of any size. With each: the type, and if it starts from an `Int`. -/
def makers : List (Name × Name × Bool) :=
  unsigned.flatMap (fun t => [(t ++ `ofNat, t, false), (`Nat ++ t.appendBefore "to", t, false)]) ++
    signed.flatMap (fun t => [(t ++ `ofInt, t, true), (`Int ++ t.appendBefore "to", t, true), (t ++ `ofNat, t, false), (`Nat ++ t.appendBefore "to", t, false)])

/-- What makes one of those out of another one that has more room. With each: the type that it comes from, and the new one. -/
def narrowers : List (Name × Name × Name) :=
  let pairs (ts : List Name) := (List.range ts.length).flatMap fun i => (ts.drop (i + 1)).filterMap fun from_ => ts[i]?.map fun to => (from_ ++ to.appendBefore "to", from_, to)
  -- A `USize` has 32 or 64 bits. So a `UInt64` always has room for it, and not the other way around.
  (pairs unsigned ++ pairs signed).map fun (f, from_, to) => match from_, to with
    | ``USize, ``UInt64 => (``UInt64.toUSize, to, from_)
    | ``ISize, ``Int64 => (``Int64.toISize, to, from_)
    | _, _ => (f, from_, to)

/-- What moves the bits of one of those, by the name of the function and not as `<<<` or `>>>`. With each: the type, and what comes behind `wrapping` in the name that says so. -/
def movers : List (Name × Name × String) := (unsigned ++ signed).flatMap fun t => [(t ++ `shiftLeft, t, "ShiftLeft"), (t ++ `shiftRight, t, "ShiftRight")]

/-- `UInt8` with the right word in front. -/
def a (t : Name) : MessageData := if signed.contains t then m!"an `{t}`" else m!"a `{t}`"

/-- The type of a number, if it's one with a fixed size. -/
def sized? (type : Lean.Expr) : MetaM (Option Name) := return (← whnfR type).constName?.filter fun t => unsigned.contains t || signed.contains t

/-- The number that `x` stands for, as a `Nat` or an `Int`. -/
def plainNumber (t : Name) (x : Lean.Expr) : Lean.Expr := match x.nat? with
  | some n => if signed.contains t then toExpr (n : Int) else mkNatLit n
  | none => mkApp (mkConst (t ++ if signed.contains t then `toInt else `toNat)) x

/-- How many bits does it have? For a `USize`, that's up to the computer, and this is the smallest number that it can be. -/
def bitsOf (t : Name) : Nat := match t with | ``UInt8 | ``Int8 => 8 | ``UInt16 | ``Int16 => 16 | ``UInt32 | ``Int32 | ``USize | ``ISize => 32 | _ => 64

/-- **Math:** 0 ≤ n < 2ᵇ, or -2ᵇ⁻¹ ≤ n < 2ᵇ⁻¹ with a sign. How many bits a `USize` has is up to the computer. It's 32 at least.

**English:** does this number fit in that type? -/
def fitsIn (t : Name) (n : Lean.Expr) : MetaM Lean.Expr := do
  let bits := bitsOf t
  let two (n : Nat) (type : Name) : MetaM Lean.Expr := do mkAppM ``HPow.hPow #[← mkNumeral (mkConst type) 2, mkNatLit n]
  if signed.contains t then
    let n ← if (← whnfR (← inferType n)).isConstOf ``Nat then mkAppM ``Int.ofNat #[n] else pure n
    return mkAnd (← mkAppM ``LE.le #[← mkAppM ``Neg.neg #[← two (bits - 1) ``Int], n]) (← mkAppM ``LT.lt #[n, ← two (bits - 1) ``Int])
  else mkAppM ``LT.lt #[n, ← two bits ``Nat]

/-- A plain `+`, `-`, `*` or `-x` that may not fit, a number made from one that's too big, or bits that move too far. -/
def number? (f : Name) (args : Array Lean.Expr) (itself : MessageData) : MetaM (Option Odd) := do
  let wraps (t : Name) (fine : Lean.Expr) (name : String) (more : MessageData) : Odd := {
    fine, shown := itself
    say := fun it => m!"If {it} doesn't fit in {a t}, it quietly goes on at the other end."
    fix := m!"If you want that, `{t}.wrapping{name}` says so. {more}Or prove above it that it fits." }
  let others (t : Name) (name : String) := m!"`{t}.checked{name}` gives back an `Option`, and `{t}.saturating{name}` stops at the end. "
  let math (op : Name) (name : String) (α a b : Lean.Expr) : MetaM (Option Odd) := do
    let some t ← sized? α | return none
    let fine ← if name == "Sub" && unsigned.contains t then mkAppM ``LE.le #[b, a] else fitsIn t (← mkAppM op #[plainNumber t a, plainNumber t b])
    return some (wraps t fine name (others t name))
  let move (name : String) (t? : Option Name) (by_ : Lean.Expr) : MetaM (Option Odd) := do
    let some t := t? | return none
    let bits := bitsOf t
    let isUp := t == ``USize || t == ``ISize
    let most := if isUp then 64 else bits
    let named := m!"If you want that, `{t}.wrapping{name}` says so."
    if let some n := by_.nat? then
      -- `x >>> 70` is always wrong, so there's nothing to ask for.
      if n ≥ most then return some {
        fine := mkConst ``False, shown := itself
        say := fun it => if isUp then m!"{it} quietly moves the bits by less than {n}, because {a t} has at most {most} of them."
          else m!"{it} quietly moves the bits by {n % bits}, because {a t} has only {bits} of them."
        fix := named }
    let n := plainNumber t by_
    let below ← mkAppM ``LT.lt #[n, if signed.contains t then toExpr (bits : Int) else mkNatLit bits]
    let shown ← short by_ "the number of places"
    return some {
      fine := ← if signed.contains t then do pure (mkAnd (← mkAppM ``LE.le #[toExpr (0 : Int), n]) below) else pure below
      shown := itself
      say := fun it =>
        let small := if isUp then m!" (on some computers, {bits - 1})" else m!""
        if by_.nat?.isSome then m!"If {a t} has only {bits} bits on this computer, {it} quietly moves them by less."
        else if signed.contains t then m!"If {shown} is below 0 or above {most - 1}{small}, {it} quietly moves the bits by another number of places."
        else m!"If {shown} is above {most - 1}{small}, {it} quietly starts again at 0 and moves the bits by less."
      fix := m!"{named} `{t}.checked{name}` gives back an `Option`. Or prove above it that it can't happen." }
  match f, args with
  | ``HAdd.hAdd, #[α, _, _, _, a, b] => math f "Add" α a b
  | ``HSub.hSub, #[α, _, _, _, a, b] => math f "Sub" α a b
  | ``HMul.hMul, #[α, _, _, _, a, b] => math f "Mul" α a b
  | ``HShiftLeft.hShiftLeft, #[α, _, _, _, _, b] => do move "ShiftLeft" (← sized? α) b
  | ``HShiftRight.hShiftRight, #[α, _, _, _, _, b] => do move "ShiftRight" (← sized? α) b
  | ``Neg.neg, #[α, _, a] => do
    let some t ← sized? α | return none
    -- `-5` is a number that somebody wrote.
    if signed.contains t && a.nat?.isSome then return none
    let fine ← if signed.contains t then fitsIn t (← mkAppM ``Neg.neg #[plainNumber t a]) else mkEq a (← mkNumeral α 0)
    return some (wraps t fine "Neg" m!"")
  | ``OfNat.ofNat, #[α, n, _] => do
    let (some t, some n) := (← sized? α, n.rawNatLit?) | return none
    let bits := match t with | ``UInt8 | ``Int8 => 8 | ``UInt16 | ``Int16 => 16 | ``UInt32 | ``Int32 => 32 | _ => 64
    -- `-128` is an `Int8`, and it's written with a 128.
    if n < 2 ^ bits && unsigned.contains t || n ≤ 2 ^ (bits - 1) && signed.contains t then return none
    return some {
      fine := mkConst ``False, shown := itself
      say := fun it => m!"{it} doesn't fit in {a t}, so it's quietly another number."
      fix := m!"If you want that, `{t}.ofNatWrapping` says so." }
  | _, _ => do
    if let some (_, t, name) := movers.find? (·.1 == f) then
      let #[_, by_] := args | return none
      return ← move name t by_
    if let some (_, t, isInt) := makers.find? (·.1 == f) then
      let some n := args[0]? | return none
      if n.nat?.isSome || n.rawNatLit?.isSome then
        -- Lean can work this one out.
        if ← (try Meta.withTransparency .all <| do return (← whnf (← mkDecide (← fitsIn t n))).isConstOf ``true catch _ => pure false) then return none
      let from_ := if isInt then "ofInt" else "ofNat"
      let shown ← short n "the number"
      let others := if signed.contains t && !isInt then m!"" else m!"`{t}.{from_}?` gives back an `Option`, and `{t}.{from_}Clamp` stops at the end. "
      return some { wraps t (← fitsIn t n) "" m!"" with
        say := fun it => m!"If {shown} doesn't fit in {a t}, {it} quietly starts again at the other end."
        fix := m!"If you want that, `{t}.{from_}Wrapping` says so. {others}Or prove above it that it fits." }
    if let some (_, from_, t) := narrowers.find? (·.1 == f) then
      let some x := args[0]? | return none
      return some { wraps t (← fitsIn t (plainNumber from_ x)) "" m!"" with
        say := fun it => m!"If the number doesn't fit in {a t}, {it} quietly keeps only a part of it."
        fix := m!"If you want that, `{from_}.to{t}Wrapping` says so. Or check first with an `if`." }
    return none

/-! ## Lists and arrays -/

/-- How many items are in there? -/
def length? (xs : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let type ← whnfR (← inferType xs)
  if type.isAppOf ``List then return some (← mkAppM ``List.length #[xs])
  if type.isAppOf ``Array then return some (← mkAppM ``Array.size #[xs])
  return none

/-- A change to a list that does nothing if there's no such place, or a piece of it that's shorter than somebody asked for. -/
def list? (f : Name) (args : Array Lean.Expr) (itself : MessageData) : MetaM (Option Odd) := do
  let odd (fine : MetaM Lean.Expr) (say : MessageData → MessageData) (name : Name) : MetaM (Option Odd) := return some {
    fine := ← fine, shown := itself, say
    fix := m!"If you want that, `{name}` says so. Or check first with an `if`." }
  let place (xs i : Lean.Expr) (name : Name) (atEnd := false) : MetaM (Option Odd) := do
    let some n ← length? xs | return none
    let (xs, i') := (← short xs "the list", ← short i "that")
    odd (mkAppM (if atEnd then ``LE.le else ``LT.lt) #[i, n]) (fun it => m!"If there's no place {i'} in {xs}, {it} quietly changes nothing.") name
  let some_ (xs : Lean.Expr) (name : Name) : MetaM (Option Odd) := do
    let some n ← length? xs | return none
    let xs ← short xs "the list"
    odd (mkAppM ``LT.lt #[mkNatLit 0, n]) (fun it => m!"If {xs} is empty, {it} quietly changes nothing.") name
  let enough (xs i : Lean.Expr) (name : Name) : MetaM (Option Odd) := do
    let some n ← length? xs | return none
    let xs ← short xs "the list"
    odd (mkAppM ``LE.le #[i, n]) (fun it => m!"If {xs} doesn't go that far, {it} quietly stops at the end.") name
  let same (xs ys : Lean.Expr) (name : Name) : MetaM (Option Odd) := do
    let (some n, some m) := (← length? xs, ← length? ys) | return none
    let (xs, ys) := (← short xs "the first one", ← short ys "the second one")
    odd (mkEq n m) (fun it => m!"If {xs} and {ys} aren't equally long, {it} quietly leaves out the rest of the longer one.") name
  match f, args with
  | ``List.set, #[_, xs, i, _] => place xs i `List.setIfInBounds
  | ``List.modify, #[_, xs, i, _] => place xs i `List.modifyIfInBounds
  | ``Array.modify, #[_, xs, i, _] => place xs i `Array.modifyIfInBounds
  | ``List.eraseIdx, #[_, xs, i] => place xs i `List.eraseIdxIfInBounds
  | ``List.insertIdx, #[_, xs, i, _] => place xs i `List.insertIdxIfInBounds (atEnd := true)
  | ``List.tail, #[_, xs] => some_ xs `List.tailIfAny
  | ``List.dropLast, #[_, xs] => some_ xs `List.dropLastIfAny
  | ``Array.pop, #[_, xs] => some_ xs `Array.popIfAny
  | ``List.take, #[_, n, xs] => enough xs n `List.takeAtMost
  | ``List.drop, #[_, n, xs] => enough xs n `List.dropAtMost
  | ``Array.take, #[_, xs, n] => enough xs n `Array.takeAtMost
  | ``Array.drop, #[_, xs, n] => enough xs n `Array.dropAtMost
  | ``Array.extract, #[_, xs, start, stop] => do
    let some n ← length? xs | return none
    let shown ← short xs "the array"
    odd (return mkAnd (← mkAppM ``LE.le #[start, stop]) (← mkAppM ``LE.le #[stop, n])) (fun it => m!"If {shown} doesn't have all of those places, {it} quietly gives fewer.") `Array.extractAtMost
  | ``List.zip, #[_, _, xs, ys] => same xs ys `List.zipShortest
  | ``Array.zip, #[_, _, xs, ys] => same xs ys `Array.zipShortest
  | ``List.zipWith, #[_, _, _, _, xs, ys] => same xs ys `List.zipWithShortest
  | ``Array.zipWith, #[_, _, _, _, xs, ys] => same xs ys `Array.zipWithShortest
  | _, _ => return none

/-- Is it one of these, and what would have to hold? -/
def unfit? (e : Lean.Expr) (itself : MessageData) : MetaM (Option Odd) := do
  let .const f _ := e.getAppFn | return none
  if let some odd ← number? f e.getAppArgs itself then return some odd
  list? f e.getAppArgs itself

/-- Can there be anything like that in this? A look at the names is enough for that. -/
def mayNotFit (env : Environment) (e : Lean.Expr) : Bool :=
  let lists := [``List.set, ``List.modify, ``Array.modify, ``List.eraseIdx, ``List.insertIdx, ``List.tail, ``List.dropLast, ``Array.pop, ``List.take, ``List.drop, ``Array.take, ``Array.drop,
    ``Array.extract, ``List.zip, ``Array.zip, ``List.zipWith, ``Array.zipWith]
  (e.find? fun
    | .const f _ => lists.contains f || makers.any (·.1 == f) || narrowers.any (·.1 == f) || movers.any (·.1 == f)
    | .app (.const f _) type => [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``Neg.neg, ``OfNat.ofNat].contains f &&
        type.getAppFn.constName?.any fun t => unsigned.contains t || signed.contains t || (t != ``Nat && getReducibilityStatusCore env t matches .reducible)
    | _ => false).isSome

end LeanLean.Panic
