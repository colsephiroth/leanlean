import Lean

/-! # Layer 5: the numbers that Lean keeps in its own values

Lean works these out with `Expr.mkData` and `Level.mkData`, which are only written in C. `LeansC.lean` has that C. This file says how it's asked here: with numbers that fit in registers, and with a proof that none of them
is too large, because Lean's C stops the whole program then. -/

namespace LeanLean
open Lean

/-- Is this bit of `marks` set? For the lowest one, `bit` is 1, then 2, then 4 and then 8. -/
def markIn (marks bit : UInt64) : Bool := marks &&& bit == bit

/-- `Expr.mkData`, with its four `Bool`s as the four lowest bits of `marks`. Lean keeps the range in 20 bits, and stops the whole program if it's larger. Here it's 0 then, and nobody asks for that. -/
@[irreducible] def exprData (h : UInt32) (range : Nat) (depth : UInt32) (marks : UInt64) : UInt64 :=
  if range ≤ 1048575 then Expr.mkData h range depth (markIn marks 1) (markIn marks 2) (markIn marks 4) (markIn marks 8) else 0

/-- `Level.mkData`, with its two `Bool`s as the two lowest bits of `marks`. Lean keeps the depth in 24 bits, and does the same if it's larger. -/
@[irreducible] def levelData (h : UInt64) (depth : Nat) (marks : UInt64) : UInt64 :=
  if depth ≤ 16777215 then Level.mkData h depth (markIn marks 1) (markIn marks 2) else 0

/-- `b.toUInt64` -/
@[noinline] def bitFor (b : Bool) : UInt64 := if b = true then 1 else 0
theorem bitFor_is (b : Bool) : b.toUInt64 = bitFor b := by cases b <;> rfl

/-- `x`, a number that takes many steps. It gets a function of its own if there are more numbers to remember on the way. -/
def byItself {α : Type} (x : α) : α := x

/-- What Lean's C has to know about the levels of a constant: is there an open one, and is there a parameter? -/
@[noinline] def levelMarks (us : @& List Level) : UInt64 := bitFor (us.any Level.hasMVar) <<< 2 ||| bitFor (us.any Level.hasParam) <<< 3

/-- The same as `constData`, the way that Lean's own C gets it. -/
def constSteps (name : Name) (us : List Level) : UInt64 := exprData (byItself (mixHash 5 (mixHash name.hash (hash us)))).toUInt32 0 0 (levelMarks us)

/-- The number that Lean keeps in a constant. It goes through the whole list of levels three times, so there's a lot to remember on the way, and it's a function of its own. -/
@[noinline] def constData (name : @& Name) (us : @& List Level) : UInt64 := (Expr.const name us).data

/-- `x`. When the program makes `x`, `f x` goes in its cell too, and that's `v`. The machine works out `v` first. -/
@[reducible] def withKept.{u, v} {α : Type u} {β : Type v} (x : α) (_f : α → β) (_v : β) : α := x

/-! ## What the compiler knows about them -/


/-- One bit, as a number. -/
theorem bit_of (x : UInt64) : ((x.land 1) == 1).toUInt64 = x &&& 1 := by
  show (x &&& 1 == 1).toUInt64 = x &&& 1
  have h : (x &&& 1).toNat < 2 := by rw [UInt64.toNat_and]; exact Nat.and_lt_two_pow (n := 1) _ (by decide)
  rcases (by omega : (x &&& 1).toNat = 0 ∨ (x &&& 1).toNat = 1) with h | h
  · rw [show x &&& 1 = 0 from UInt64.toNat_inj.mp h]; rfl
  · rw [show x &&& 1 = 1 from UInt64.toNat_inj.mp h]; rfl

theorem bit_or (a b : Bool) : (a || b).toUInt64 = a.toUInt64 ||| b.toUInt64 := by cases a <;> cases b <;> rfl

theorem marks_four (a b c d : Bool) :
    let m := a.toUInt64 ||| b.toUInt64 <<< 1 ||| c.toUInt64 <<< 2 ||| d.toUInt64 <<< 3
    markIn m 1 = a ∧ markIn m 2 = b ∧ markIn m 4 = c ∧ markIn m 8 = d := by cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem marks_two (a b : Bool) : let m := a.toUInt64 ||| b.toUInt64 <<< 1; markIn m 1 = a ∧ markIn m 2 = b := by cases a <;> cases b <;> decide

/-- The four marks in one number. -/
def marksOf (a b c d : UInt64) : UInt64 := a ||| b <<< 1 ||| c <<< 2 ||| d <<< 3
def marksOf₂ (a b : UInt64) : UInt64 := a ||| b <<< 1

/-! Each of these asks something. With a function of its own, the question is only there, and not once more in everything that comes after it. -/

/-- The larger one of two numbers. -/
@[noinline] def larger (a b : UInt32) : UInt32 := if a ≤ b then b else a
/-- The largest one of three. -/
@[noinline] def largest (a b c : UInt32) : UInt32 := larger (larger a b) c
/-- One less, but 0 stays 0. -/
@[noinline] def oneLess (a : UInt32) : UInt32 := if _h : a = 0 then 0 else a - 1
/-- One of two numbers. -/
@[noinline] def oneOf (yes : Bool) (a b : UInt32) : UInt32 := if yes = true then a else b

theorem larger_is (a b : UInt32) : max a.toNat b.toNat = (larger a b).toNat := by
  rw [larger]; split <;> rename_i h <;> rw [UInt32.le_iff_toNat_le] at h <;> omega
theorem oneLess_is (a : UInt32) : a.toNat - 1 = (oneLess a).toNat := by
  rw [oneLess]; split <;> rename_i h
  · subst h; rfl
  · have : a.toNat ≠ 0 := fun k => h (UInt32.toNat_inj.mp k)
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 1 ≤ _; omega))]; rfl

theorem one_more (x : UInt32) (h : x ≤ 16777214) : x.toNat + 1 = (x + 1).toNat ∧ x.toNat + 1 ≤ 16777215 := by
  have h : x.toNat ≤ 16777214 := UInt32.le_iff_toNat_le.mp h
  have : (x + 1).toNat = x.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show x.toNat + 1 < 4294967296; omega)
  exact ⟨this.symm, by omega⟩

/-- `x`, but no program can work it out: Lean itself stops there. -/
def cannot {α : Type} (x : α) : α := x

theorem mkData_expr (h : UInt32) (r : Nat) (depth : UInt32) (a b c d : Bool) (m : UInt64) (is : marksOf a.toUInt64 b.toUInt64 c.toUInt64 d.toUInt64 = m) (small : r ≤ 1048575) :
    Expr.mkData h r depth a b c d = exprData h r depth m := by
  have := marks_four a b c d; dsimp only at this; rw [marksOf] at is; rw [is] at this; rw [exprData]; exact ((ite_eq_left small).trans (by rw [this.1, this.2.1, this.2.2.1, this.2.2.2])).symm
theorem data_const (name : Name) (us : List Level) : (Expr.const name us).data = constSteps name us := by
  refine (mkData_expr _ 0 0 false false (us.any Level.hasMVar) (us.any Level.hasParam) (levelMarks us) ?_ (Nat.zero_le _)).trans ?_
  · rw [levelMarks, marksOf, ← bitFor_is, ← bitFor_is, show false.toUInt64 = 0 from rfl]
    simp
  · rfl
theorem mkData_level (h : UInt64) (r : Nat) (a b : Bool) (m : UInt64) (is : marksOf₂ a.toUInt64 b.toUInt64 = m) (small : r ≤ 16777215) :
    Level.mkData h r a b = levelData h r m := by
  have := marks_two a b; dsimp only at this; rw [marksOf₂] at is; rw [is] at this; rw [levelData]; exact ((ite_eq_left small).trans (by rw [this.1, this.2])).symm

/-- If it's not clear that the number is small enough, there's a question first. -/
theorem ask_first {α : Type} {x : α} {p : Prop} [d : Decidable p] {y : p → α} (h : ∀ q, x = y q) : x = if q : p then y q else cannot x := by
  split
  · exact h _
  · rfl

theorem range_small (c : Expr.Data) : c.looseBVarRange.toNat ≤ 1048575 := by
  show (((show UInt64 from c) >>> 44).toUInt32).toNat ≤ 1048575
  generalize (show UInt64 from c) = c
  have := UInt64.toNat_lt c
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h : c.toNat / 2 ^ (UInt64.toNat 44 % 64) < 1048576 := by
    show c.toNat / 17592186044416 < 1048576
    omega
  exact Nat.le_trans (Nat.mod_le ..) (Nat.le_of_lt_succ h)
theorem max_small {a b m : Nat} (ha : a ≤ m) (hb : b ≤ m) : max a b ≤ m := Nat.max_le.mpr ⟨ha, hb⟩
theorem sub_small {a b m : Nat} (h : a ≤ m) : a - b ≤ m := Nat.le_trans (Nat.sub_le ..) h


end LeanLean

namespace LeanLean.Compile.Command
open Lean Meta Elab

private def eqOf (type a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) type a b
private def saying (p h : Expr) : Expr := mkApp2 (mkConst ``id [0]) p h
private def numeral? (e : Expr) : Option Nat := if e.isConstOf ``Nat.zero then some 0 else e.nat? <|> e.rawNatLit?
private def leOf (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
private def addOf (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

/-- `b.toUInt64`, without a question if possible, and the proof that it's the same. -/
partial def bitOf (b : Expr) : MetaM (Expr × Expr) := do
  let whole := mkApp (mkConst ``Bool.toUInt64) b
  let u64 := mkConst ``UInt64
  if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then
    let n ← mkNumeral u64 (if b.isConstOf ``Bool.true then 1 else 0)
    return (n, saying (eqOf u64 whole n) (mkApp2 (mkConst ``rfl [1]) u64 n))
  if let (``or, #[x, y]) := b.getAppFnArgs then
    let ((x', hx), (y', hy)) := (← bitOf x, ← bitOf y)
    let or ← withLocalDeclsDND #[(`x, u64), (`y, u64)] fun xs => do mkLambdaFVars xs (← mkAppM ``HOr.hOr #[xs[0]!, xs[1]!])
    let n := or.beta #[x', y']
    return (n, saying (eqOf u64 whole n) (← mkEqTrans (mkApp2 (mkConst ``bit_or) x y) (← mkCongr (← mkCongrArg or hx) hy)))
  -- One bit of what Lean keeps, like `(c.shiftRight 40).land 1 == 1`.
  let mut e := b
  for _ in [0:6] do
    if let (``BEq.beq, #[.const ``UInt64 _, _, n, one]) := e.getAppFnArgs then
      if let (``UInt64.land, #[x, _]) := n.getAppFnArgs then if (numeral? one) == some 1 then
        let h := mkApp (mkConst ``bit_of) x
        let some (_, was, n) := (← inferType h).eq? | break
        if ← isDefEq was whole then return (n, saying (eqOf u64 whole n) h)
      break
    let some c := e.getAppFn.constName? | break
    unless (`Lean).isPrefixOf c && (Elab.Structural.eqnInfoExt.find? (← getEnv) c).isNone && (Elab.WF.eqnInfoExt.find? (← getEnv) c).isNone do break
    let some e' ← unfoldDefinition? e | break
    e := e'.headBeta
  return (mkApp (mkConst ``bitFor) b, mkApp (mkConst ``bitFor_is) b)

/-- `r`, which is a `Nat`, as a number that always fits in 32 bits, and the proof that it's the same. -/
partial def in32? (r : Expr) : MetaM (Option (Expr × Expr)) := do
  let r := r.consumeMData
  let two (f same : Name) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
    let (some (x, hx), some (y, hy)) := (← in32? a, ← in32? b) | return none
    let around ← withLocalDeclsDND #[(`a, mkConst ``Nat), (`b, mkConst ``Nat)] fun xs => do mkLambdaFVars xs (← mkAppM ``Max.max xs)
    return some (mkApp2 (mkConst f) x y, saying (eqOf (mkConst ``Nat) r (mkApp (mkConst ``UInt32.toNat) (mkApp2 (mkConst f) x y))) (← mkEqTrans (← mkCongr (← mkCongrArg around hx) hy) (mkApp2 (mkConst same) x y)))
  match r.getAppFnArgs with
  | (``UInt32.toNat, #[x]) => return some (x, mkApp2 (mkConst ``rfl [1]) (mkConst ``Nat) r)
  | (``Max.max, #[_, _, a, b]) | (``Nat.max, #[a, b]) => two ``larger ``larger_is a b
  | (``HSub.hSub, #[_, _, _, _, a, one]) => do
    unless numeral? one == some 1 do return none
    let some (x, hx) ← in32? a | return none
    let around ← withLocalDeclD `a (mkConst ``Nat) fun a => do mkLambdaFVars #[a] (← mkAppM ``HSub.hSub #[a, one])
    return some (mkApp (mkConst ``oneLess) x, saying (eqOf (mkConst ``Nat) r (mkApp (mkConst ``UInt32.toNat) (mkApp (mkConst ``oneLess) x))) (← mkEqTrans (← mkCongrArg around hx) (mkApp (mkConst ``oneLess_is) x)))
  | _ => return none

/-- The proof that `r ≤ limit`, if it's clear from how the number is made. -/
partial def isBelow? (r : Expr) (limit : Nat) : MetaM (Option Expr) := do
  let r := r.consumeMData
  if let some n := numeral? r then return ← if n ≤ limit then some <$> do mkDecideProof (← leOf r (mkNatLit limit)) else pure none
  match r.getAppFnArgs with
  | (``Max.max, #[_, _, a, b]) | (``Nat.max, #[a, b]) => do
    let (some ha, some hb) := (← isBelow? a limit, ← isBelow? b limit) | return none
    return some (mkAppN (mkConst ``max_small) #[a, b, mkNatLit limit, ha, hb])
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do
    let some ha ← isBelow? a limit | return none
    return some (mkAppN (mkConst ``sub_small) #[a, b, mkNatLit limit, ha])
  | (``UInt32.toNat, #[n]) => match n.getAppFnArgs with
    | (``Expr.Data.looseBVarRange, #[c]) => return if limit == 1048575 then some (mkApp (mkConst ``range_small) c) else none
    | _ => return none
  | _ => return none

/-- What Lean's own numbers are made of, with nothing in it that would ask a question. By definition it's the same. -/
def inSteps (e : Expr) : MetaM Expr := Meta.transform e (pre := fun e => do
  let some c := e.getAppFn.constName? | return .continue
  let args := e.getAppArgs
  let (u32, u64) := (mkConst ``UInt32, mkConst ``UInt64)
  -- Everybody else writes these with `>>>` and `&&&`.
  let op (f inst own : Name) : Expr := mkAppN (mkConst f [0, 0, 0]) (#[u64, u64, u64, mkApp2 (mkConst inst [0]) u64 (mkConst own)] ++ args)
  if c == ``UInt64.shiftRight && args.size == 2 then return .visit (op ``HShiftRight.hShiftRight ``instHShiftRightOfShiftRight ``instShiftRightUInt64)
  if c == ``UInt64.land && args.size == 2 then return .visit (op ``HAnd.hAnd ``instHAndOfAndOp ``instAndOpUInt64)
  if c == ``Max.max && args.size == 4 && args[0]! == u32 then return .visit (mkApp2 (mkConst ``larger) args[2]! args[3]!)
  if c == ``ite && args.size == 5 && args[0]! == u32 then if let some (_, b, yes) := args[1]!.eq? then if yes.isConstOf ``Bool.true then
    return .visit (mkApp3 (mkConst ``oneOf) b args[3]! args[4]!)
  if (`Lean.Expr.Data).isPrefixOf c || (`Lean.Level.Data).isPrefixOf c then if let some e' ← unfoldDefinition? e then return .visit e'.headBeta
  return .continue)

/-- `largest a b c` for `larger (larger a b) c`: one thing to do, with less to remember. -/
partial def inFewer (e : Expr) : Expr := e.replace fun e => match e.getAppFnArgs with
  | (``larger, #[ab, c]) => match ab.getAppFnArgs with
    | (``larger, #[a, b]) => some (mkApp3 (mkConst ``largest) (inFewer a) (inFewer b) (inFewer c))
    | _ => none
  | _ => none

/-- `Expr.mkData` or `Level.mkData`, the way that Lean's own C gets it here, and the proof that it's the same. If the range or the depth could be too large, there's a question first. -/
def fromC (e : Expr) : MetaM (Expr × Expr) := do
  let args := e.getAppArgs
  let expr := e.isAppOf ``Expr.mkData
  let (first, limit) := if expr then (3, 1048575) else (2, 16777215)
  let nat := mkConst ``Nat
  let α ← inferType e
  let r := args[1]!
  let bits ← args[first:].toArray.mapM bitOf
  let marks := mkConst (if expr then ``marksOf else ``marksOf₂)
  let is ← bits.foldlM (fun h (_, hb) => mkCongr h hb) (← mkEqRefl marks)
  let some m ← unfoldDefinition? (mkAppN marks (bits.map (·.1))) | throwError "I can't look into '{marks}'."
  -- With `r'` for `r`, where `is' : r = r'`.
  let same (r' is' small : Expr) : MetaM (Expr × Expr) := do
    let h := mkAppN (mkConst (if expr then ``mkData_expr else ``mkData_level)) (args ++ #[m, is, small])
    let f := mkConst (if expr then ``exprData else ``levelData)
    let with_ (r : Expr) : Expr := mkAppN f ((args[:first].toArray.set! 1 r).push m)
    let around ← withLocalDeclD `r nat fun z => do mkLambdaFVars #[z] (with_ z)
    let now := inFewer (← inSteps (with_ r'))
    -- With many things, there's a lot to remember for the hash and the marks too.
    let calls ← IO.mkRef 0
    discard <| Meta.transform now.getAppArgs[0]! (pre := fun e => do
      if e.isAppOfArity ``mixHash 2 || e.isAppOfArity ``mixHash32 2 then calls.modify (· + 1)
      return .continue)
    let now ← if (← calls.get) < 3 && (collectFVars {} now).fvarIds.size < 4 then pure now else do
      let args := now.getAppArgs
      let alone (x : Expr) : MetaM Expr := return mkApp2 (mkConst ``byItself) (← inferType x) x
      pure (mkAppN f ((args.set! 0 (← alone args[0]!)).set! (args.size - 1) (← alone args.back!)))
    let now := mkApp2 (mkConst ``byItself) (mkConst ``UInt64) now
    return (now, saying (eqOf α e now) (← mkEqTrans h (← mkCongrArg around is')))
  let itself := mkApp2 (mkConst ``rfl [1]) nat r
  if let some small ← isBelow? r limit then
    let (r', is') := match ← in32? r with | some (x, h) => (mkApp (mkConst ``UInt32.toNat) x, h) | none => (r, itself)
    return ← same r' is' small
  let (``HAdd.hAdd, #[_, _, _, _, a, one]) := r.getAppFnArgs | throwError "I can't tell how large this can get:{indentExpr r}"
  let oneMore (a : Expr) : Expr := mkAppN r.getAppFn (r.getAppArgs.set! 4 a)
  -- `x`, if `p` says that it's small enough. `more` gets the proof of `p`, and gives back one more than `a` the way that the C gets it, why it's the same, and why it's small enough.
  let asked (p : Expr) (more : Expr → MetaM (Expr × Expr × Expr)) : MetaM (Expr × Expr) := do
    let d ← synthInstance (mkApp (mkConst ``Decidable) p)
    withLocalDeclD `small p fun q => do
      let (r', is', small) ← more q
      let (now, h) ← same r' is' small
      let then_ ← mkLambdaFVars #[q] now
      let h := mkAppN (mkConst ``ask_first) #[α, e, p, d, then_, ← mkLambdaFVars #[q] h]
      return (mkAppN (mkConst ``dite [1]) #[α, p, d, then_, .lam `h (mkNot p) (mkApp2 (mkConst ``cannot) α e) .default], h)
  if !expr && numeral? one == some 1 then if let some (x, isA) ← in32? a then
    -- The depth is a number in a register, and stays there. It gets a name, because it's there more than once.
    let x ← inSteps x
    let around ← withLocalDeclD `a nat fun z => do mkLambdaFVars #[z] (oneMore z)
    let (now, h) ← asked (← leOf x (← mkNumeral (mkConst ``UInt32) 16777214)) fun q => do
      let both := mkApp2 (mkConst ``one_more) x q
      let xn := mkApp (mkConst ``UInt32.toNat) x
      let r' := mkApp (mkConst ``UInt32.toNat) (← mkAppM ``HAdd.hAdd #[x, ← mkNumeral (mkConst ``UInt32) 1])
      let first := saying (eqOf nat r (oneMore xn)) (← mkCongrArg around isA)
      let is' := saying (eqOf nat r r') (← mkEqTrans first (← mkAppM ``And.left #[both]))
      return (r', is', ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[first], ← mkAppM ``And.right #[both]])
    let now ← if x.isFVar then pure now else pure (.letE `depth (mkConst ``UInt32) x (← kabstract now x) false)
    return (now, saying (eqOf α e now) h)
  let (now, h) ← asked (← leOf r (mkNatLit limit)) fun q => return (r, itself, q)
  return (now, saying (eqOf α e now) h)

end LeanLean.Compile.Command
