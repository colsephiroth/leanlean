import Leanlean.Account
import Lean

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions with one argument, that
only add, put bytes in memory they own, and never have to choose between two ways to go on.

There are three parts: a small language for the middle, a proof that covers everything in that language, and a command that
reads a Lean function. Only the proof matters for trust. If the command reads a function wrongly, the theorem doesn't check, and
there's no code.

It doesn't know what a `Buf` is. It opens up `Buf.set` like any other function, down to the steps with a permission in
`Permission.lean`. So a piece that you build yourself out of permissions works the same way.
-/

namespace Leanlean.Compile

/-! ## The middle -/

/-- A number that the code works out. -/
inductive Num where
  /-- One of the numbers that the argument is made of. -/
  | arg (i : Nat)
  | lit (n : Nat)
  | add (a b : Num)
  deriving Lean.ToExpr, Inhabited, BEq

/-- Put the lowest byte of `value` at `base`, or a bit further on. -/
structure Change where
  base   : Num
  offset : Option Nat
  value  : Num
  deriving Lean.ToExpr

/-- What's left of a function once it's taken apart: the bytes it stores, one after the other, and the first number of its
answer. The other numbers of the answer, if there are any, are those of the argument. -/
structure Program where
  changes : List Change
  answer  : Num
  deriving Lean.ToExpr

namespace Num

/-- What it means, if these are the argument's numbers. -/
def eval (xs : List Word) : Num → Word
  | arg i => xs[i]?.getD 0
  | lit n => BitVec.ofNat 64 n
  | add a b => a.eval xs + b.eval xs

/-- The register that ends up with the number, if `d` is the first free one. The argument stays where it is. -/
def reg : Num → Nat → Reg
  | arg i, _ => BitVec.ofNat 5 i
  | _, d => BitVec.ofNat 5 d

/-- The code that works the number out, using the registers from `d` on. -/
def code : Num → Nat → List Instr
  | arg _, _ => []
  | lit n, d => [.mov (BitVec.ofNat 5 d) (BitVec.ofNat 16 n)]
  | add a b, d => a.code d ++ b.code (d + 1) ++ [.add (BitVec.ofNat 5 d) (a.reg d) (b.reg (d + 1))]

/-- Can we do this with `room` free registers, for an argument of `n` numbers? -/
def ok (n : Nat) : Num → Nat → Bool
  | arg i, _ => i < n
  | lit v, room => v < 65536 && 1 ≤ room
  | add a b, room => 1 ≤ room && a.ok n room && b.ok n (room - 1)

/-- The code that puts the number in `x0`. -/
def answer : Num → List Instr
  | arg 0 => []
  | arg i => [.add 0 (BitVec.ofNat 5 i) 31]
  | lit n => [.mov 0 (BitVec.ofNat 16 n)]
  | add a b => a.code 9 ++ b.code 10 ++ [.add 0 (a.reg 9) (b.reg 10)]

end Num

namespace Change

def store (xs : List Word) (c : Change) : Store :=
  (match c.offset with | none => c.base.eval xs | some i => c.base.eval xs + BitVec.ofNat 64 i, (c.value.eval xs).setWidth 8)

def code (c : Change) : List Instr :=
  c.value.code 9 ++ c.base.code 10 ++ [.strb (c.value.reg 9) (c.base.reg 10) (BitVec.ofNat 12 (c.offset.getD 0))]

def ok (n : Nat) (c : Change) : Bool := c.value.ok n 7 && c.base.ok n 6 && c.offset.getD 0 < 4096

end Change

namespace Program

/-- The code before the final `ret`. It works in `x9` to `x15`, which Arm's rules leave free, and the answer goes to `x0`. -/
def body (p : Program) : List Instr := p.changes.flatMap Change.code ++ p.answer.answer

/-- The whole function, as bytes. -/
def bytes (p : Program) : List Byte := (p.body ++ [Instr.ret 30]).flatMap Instr.bytes

def stores (p : Program) (xs : List Word) : List Store := p.changes.map (Change.store xs)
def words (p : Program) (xs : List Word) : List Word := p.answer.eval xs :: xs.tail
def ok (p : Program) (n : Nat) : Bool := n ≤ 8 && p.changes.all (Change.ok n) && p.answer.ok n 7

end Program

/-! ## The proof -/

/-- The argument's numbers are in the first registers. -/
def Has (xs : List Word) (c : ArmCore) : Prop := ∀ i (h : i < xs.length), c.x (BitVec.ofNat 5 i) = xs[i]

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .add d _ _ | .mov d _ => d.toNat < 18
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.writes {is : List Instr} (h : ∀ i ∈ is, Quiet i) (c : ArmCore) : writes c is = [] := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih =>
    rw [Compile.writes, ih fun j hj => h j (.tail _ hj)]
    have := h i (.head _); cases i <;> first | rfl | exact this.elim

theorem small {d : Nat} (h : d < 32) : (BitVec.ofNat 5 d).toNat = d := by simp; omega

theorem get_small (c : ArmCore) {d : Nat} (h : d < 31) : c.get (BitVec.ofNat 5 d) = c.x (BitVec.ofNat 5 d) :=
  ite_eq_right fun e => by have := congrArg BitVec.toNat e; rw [small (by omega)] at this; simp at this; omega

/-- The code for a number works it out, stores nothing, and touches only its own registers. -/
theorem code_right {xs : List Word} (few : xs.length ≤ 8) (e : Num) (d room : Nat) (c : ArmCore) (lo : 9 ≤ d) (hi : d + room ≤ 16)
    (ok : e.ok xs.length room = true) (has : Has xs c) :
    (∀ i ∈ e.code d, Quiet i) ∧ e.reg d ≠ 31 ∧ (run c (e.code d)).x (e.reg d) = e.eval xs ∧
      (e.reg d).toNat ≤ d ∧
      ∀ r : Reg, r.toNat < d → (run c (e.code d)).x r = c.x r := by
  have big {d : Nat} (h : d < 31) : BitVec.ofNat 5 d ≠ 31 := fun e => by
    have := congrArg BitVec.toNat e; rw [small (by omega)] at this; simp at this; omega
  induction e generalizing d room c with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    refine ⟨nofun, big (by omega), ?_, ?_, fun _ _ => rfl⟩
    · refine (has i hi).trans ?_; simp [Num.eval, hi]
    · rw [Num.reg, small (by omega)]; omega
  | lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := small (d := d) (by omega)
    refine ⟨?_, big (by omega), ?_, by rw [Num.reg, hd]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi; cases List.mem_singleton.1 hi; show (BitVec.ofNat 5 d).toNat < 18; omega
    · refine (set_same _ _ (big (by omega))).trans ?_
      apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
    · intro r hr; exact set_other _ _ (by rintro rfl; omega)
  | add a b iha ihb =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := small (d := d) (by omega)
    obtain ⟨qa, na, va, ra, ka⟩ := iha d room c lo hi ok.1.2 has
    obtain ⟨qb, nb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (run c (a.code d)) (by omega) (by omega) ok.2
      (fun i hi => (ka _ (by rw [small (by omega)]; omega)).trans (has i hi))
    have va' : (run (run c (a.code d)) (b.code (d + 1))).x (a.reg d) = a.eval xs := by
      rw [← va]; exact kb _ (by omega)
    refine ⟨?_, big (by omega), ?_, by rw [Num.reg, hd]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (qa i) (qb i)
      · cases List.mem_singleton.1 hi; show (BitVec.ofNat 5 d).toNat < 18; omega
    · rw [Num.code, run_append, run_append]
      refine (set_same _ _ (big (by omega))).trans ?_
      rw [ArmCore.get, ArmCore.get, ite_eq_right na, ite_eq_right nb, va', vb]; rfl
    · intro r hr
      rw [Num.code, run_append, run_append]
      exact (set_other _ _ (by rintro rfl; omega)).trans ((kb r (by omega)).trans (ka r hr))

theorem change_right {xs : List Word} (few : xs.length ≤ 8) (h : Change) (c : ArmCore) (ok : h.ok xs.length = true)
    (has : Has xs c) : (∀ i ∈ h.code, Plain i) ∧ writes c h.code = [h.store xs] ∧ ∀ r : Reg, r.toNat < 9 → (run c h.code).x r = c.x r := by
  simp only [Change.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨qv, nv, vv, rv, kv⟩ := code_right few h.value 9 7 c (by omega) (by omega) ok.1.1 has
  obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few h.base 10 6 (run c (h.value.code 9)) (by omega) (by omega) ok.1.2
    (fun i hi => (kv _ (by rw [small (by omega)]; omega)).trans (has i hi))
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
    · cases List.mem_singleton.1 hi; exact nb
  · rw [Change.code, writes_append, writes_append, Quiet.writes qv, Quiet.writes qb, run_append]
    show [(_ + _, BitVec.setWidth 8 (ArmCore.get _ _))] = _
    rw [vb, ArmCore.get, ite_eq_right nv, kb _ (by omega), vv, Change.store]
    cases e : h.offset with
    | none => simp
    | some i =>
      rw [e] at ok; congr 3
      apply BitVec.eq_of_toNat_eq; simp at ok ⊢; omega
  · rw [Change.code, run_append, run_append]
    exact (kb r (by omega)).trans (kv r hr)

theorem changes_right {xs : List Word} (few : xs.length ≤ 8) (hs : List Change) (c : ArmCore)
    (ok : hs.all (Change.ok xs.length) = true) (has : Has xs c) :
    (∀ i ∈ hs.flatMap Change.code, Plain i) ∧ writes c (hs.flatMap Change.code) = hs.map (Change.store xs) ∧
      ∀ r : Reg, r.toNat < 9 → (run c (hs.flatMap Change.code)).x r = c.x r := by
  induction hs generalizing c with
  | nil => exact ⟨nofun, rfl, fun _ _ => rfl⟩
  | cons h hs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨p, w, k⟩ := change_right few h c ok.1 has
    obtain ⟨p', w', k'⟩ := ih (run c h.code) ok.2 (fun i hi => (k _ (by rw [small (by omega)]; omega)).trans (has i hi))
    rw [List.flatMap_cons]
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (p i) (p' i), ?_, fun r hr => ?_⟩
    · rw [writes_append, w, w']; rfl
    · rw [run_append]; exact (k' r hr).trans (k r hr)

theorem answer_right {xs : List Word} (few : xs.length ≤ 8) (e : Num) (c : ArmCore) (ok : e.ok xs.length 7 = true) (has : Has xs c) :
    (∀ i ∈ e.answer, Quiet i) ∧ (run c e.answer).x 0 = e.eval xs ∧
      ∀ r : Reg, 0 < r.toNat → r.toNat < 9 → (run c e.answer).x r = c.x r := by
  have zero {r : Reg} (h : 0 < r.toNat) : r ≠ 0 := by rintro rfl; exact absurd h (by decide)
  have nine : ∀ r : Reg, r = 0 → r.toNat < 18 := by rintro _ rfl; decide
  match e with
  | .arg 0 =>
    have hi : 0 < xs.length := by simpa [Num.ok] using ok
    exact ⟨nofun, (has 0 hi).trans (by simp [Num.eval, hi]), fun _ _ _ => rfl⟩
  | .arg (i + 1) =>
    have hi : i + 1 < xs.length := by simpa [Num.ok] using ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (c.set 0 (c.get _ + c.get 31)).x 0 = _
      rw [set_same c _ (by decide), get_small _ (by omega), has _ hi]; simp [Num.eval, hi, ArmCore.get]
  | .lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (c.set 0 ((BitVec.ofNat 16 n).setWidth 64)).x 0 = _
      rw [set_same c _ (by decide)]; apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
  | .add a b =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, na, va, ra, ka⟩ := code_right few a 9 7 c (by omega) (by omega) ok.1.2 has
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few b 10 6 (run c (a.code 9)) (by omega) (by omega) ok.2
      (fun i hi => (ka _ (by rw [small (by omega)]; omega)).trans (has i hi))
    refine ⟨fun i hi => ?_, ?_, fun r lo hr => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (qa i) (qb i)
      · cases List.mem_singleton.1 hi; exact nine _ rfl
    · rw [Num.answer, run_append, run_append]
      show ((run (run c (a.code 9)) (b.code 10)).set 0 (ArmCore.get _ (a.reg 9) + ArmCore.get _ (b.reg 10))).x 0 = _
      rw [set_same _ _ (by decide)]
      rw [ArmCore.get, ArmCore.get, ite_eq_right na, ite_eq_right nb, kb _ (by omega), va, vb]; rfl
    · rw [Num.answer, run_append, run_append]
      exact (set_other _ _ (zero lo)).trans ((kb r (by omega)).trans (ka r hr))

/-- **The compiler is right.** Take a program of the middle whose numbers are those of `y`, and an account of permissions that
has what the program stores, and a line in it for the memory of `y`. Then the code gives back `y`, and it's Safe. -/
theorem right (p : Program) {α β : Type} [Passed α] [Passed β] (x : α) (y : β)
    (ok : p.ok (Passed.words x).length = true) (words : Passed.words y = p.words (Passed.words x))
    {held : List (Option (Erased Piece))} (account : Account (Passed.memory x) (p.stores (Passed.words x)) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out) : Returns p.bytes x y := by
  simp only [Program.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨few, okc⟩, oka⟩ := ok
  have r := account.right
  have both : ∀ (c : ArmCore), Has (Passed.words x) c → (∀ i ∈ p.body, Plain i) ∧
      writes c p.body = p.stores (Passed.words x) ∧ Has (Passed.words y) (run c p.body) := by
    intro c has
    obtain ⟨pc, wc, kc⟩ := changes_right few p.changes c okc has
    obtain ⟨qa, va, ka⟩ := answer_right few p.answer (run c (p.changes.flatMap Change.code)) oka
      (fun i hi => (kc _ (by rw [small (by omega)]; omega)).trans (has i hi))
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (pc i) fun h => (qa i h).plain, ?_, ?_⟩
    · rw [Program.body, writes_append, wc, Quiet.writes qa]; exact List.append_nil _
    · intro i hi
      simp only [words, Program.body, run_append] at hi ⊢
      match i, hi with
      | 0, _ => exact va
      | i + 1, hi =>
        have hi' : i + 1 < (Passed.words x).length := by simp [Program.words] at hi; omega
        refine (ka _ (by rw [small (by omega)]; omega) (by rw [small (by omega)]; omega)).trans ?_
        refine (kc _ (by rw [small (by omega)]; omega)).trans ((has _ hi').trans ?_)
        simp [Program.words]
  constructor
  · rintro place back ⟨c, m⟩ call
    obtain ⟨plain, w, has⟩ := both c call.argument.words
    obtain ⟨run, back, -⟩ := straight plain call (by rw [w]; exact r.inside)
    refine ⟨_, run, back, ⟨has, ?_⟩, fun a ha => ?_, fun r lo _ => (run_plain plain c).2 r lo⟩
    · rw [memory, w]; exact r.true_ m call.argument.memory i last hi
    · rw [w]; exact put_other _ fun v hv e => ha (e ▸ r.inside v hv)
  · rintro place back ⟨c, m⟩ call
    obtain ⟨plain, w, -⟩ := both c call.argument.words
    exact (straight plain call (by rw [w]; exact r.inside)).2.2

/-! ## The command

It goes through the function the way a machine would: arguments first, then what's done with them. Every permission it meets
gets a line in the account, and every step with a permission is one rule of `Account`. Nothing here has to be trusted. -/

open Lean Meta Elab Command

/-- A permission that the reader has met. -/
structure Token where
  /-- What the reader writes for it until it's done. -/
  hole : Lean.Expr
  /-- What it is. -/
  term : Lean.Expr
  piece : Lean.Expr
  live : Bool := true
  deriving Inhabited

structure Reading where
  start   : Lean.Expr
  tokens  : Array Token := #[]
  /-- The bytes that get stored: where, and what. -/
  changes : Array (Lean.Expr × Lean.Expr) := #[]
  /-- The proof that the account is as it is: its type is `Account start changes tokens`. -/
  account : Lean.Expr
  /-- The function's argument, and the same with placeholders in it. -/
  arg     : Lean.Expr
  opened  : Lean.Expr := arg

abbrev ReadM := StateRefT Reading MetaM

/-- Put back what the placeholders stand for. -/
def known (e : Lean.Expr) : ReadM Lean.Expr := do
  let s ← get
  let e := e.replace fun x => if x == s.opened then some s.arg else none
  return s.tokens.foldr (fun t e => e.replace fun x => if x == t.hole then some t.term else none) e

def oops {α : Type} (e : Lean.Expr) (why : MessageData) : ReadM α := do
  throwError "I can't turn this into Arm code yet:{indentExpr (← known (← instantiateMVars e))}\n{why}"

def pieceType : Lean.Expr := mkApp (mkConst ``Erased [1]) (mkConst ``Piece)
def lineType : Lean.Expr := mkApp (mkConst ``Option [0]) pieceType
def someLine (piece : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``some [0]) pieceType piece

/-- `held[i]? = some (some piece)`: both sides are the same once they're worked out. -/
def isThere (piece : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``Option [0]) lineType) (mkApp2 (mkConst ``some [0]) lineType (someLine piece))

/-- One step of the account: `rule`, with the arguments that come after the account so far. -/
def step (rule : Name) (args : Array Lean.Expr) : ReadM Unit := do
  let s ← get
  let ws ← mkListLit (mkConst ``Store) (← s.changes.mapM fun (a, v) => mkAppM ``Prod.mk #[a, v]).toList
  let held ← mkListLit lineType (← s.tokens.mapM fun t => pure <|
    if t.live then someLine t.piece else mkApp (mkConst ``none [0]) pieceType).toList
  set { s with account := mkAppN (mkConst rule) (#[s.start, ws, held, s.account] ++ args) }

def addToken (term piece : Lean.Expr) : ReadM Lean.Expr := do
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Permission) piece)
  modify fun s => { s with tokens := s.tokens.push { hole, term, piece } }
  return hole

/-- Which line of the account a permission is on. It has to be there still. -/
def line (own : Lean.Expr) : ReadM Nat := do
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

/-- Is there a permission somewhere in a value of this type? -/
def carries (e : Lean.Expr) : ReadM Bool := do
  if ← Once.isGone e then return false
  return !(← Once.atoms .copy (← known (← inferType e))).isEmpty

/-- Work `e` out as far as it has to do with permissions. What comes back has the reader's placeholders for them, and no steps
left to do. -/
partial def goThrough (e : Lean.Expr) : ReadM Lean.Expr := do
  let e := (← instantiateMVars e).consumeMData
  if e.isMVar || !(← carries e) then return e
  match e with
  | .letE _ _ v b _ => goThrough (b.instantiate1 (← goThrough v))
  | .proj _ i s => part (← goThrough s) i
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
      | ``Ptr.write, #[α, inst, p, x, own, y] =>
        unless ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) do
          oops e "So far I can only store single bytes."
        let own ← goThrough own
        let i ← line own
        let holds (v : Lean.Expr) := do mkAppM ``Erased.mk #[mkAppN (mkConst ``Ptr.holds) #[α, inst, p, ← mkAppM ``Erased.out #[v]]]
        step ``Account.write #[toExpr i, p, ← mkAppM ``Erased.out #[x], isThere (← holds x), y]
        crossOff i
        modify fun s => { s with changes := s.changes.push (mkApp2 (mkConst ``Ptr.addr) α p, mkApp (mkConst ``UInt8.toBitVec) y) }
        addToken (mkAppN e.getAppFn #[α, inst, p, x, own, y]) (← holds (← mkAppM ``Erased.mk #[y]))
      | _, _ =>
        if privateToUserName f == `Leanlean.Permission.mk then oops e "This makes up a permission out of nothing."
        if let some (.ctorInfo _) := (← getEnv).find? f then return mkAppN e.getAppFn (← args.mapM goThrough)
        if let some info ← getProjectionFnInfo? f then
          if !info.fromClass && args.size > info.numParams then
            return ← goThrough (mkAppN (← part (← goThrough args[info.numParams]!) info.i) args[info.numParams + 1:])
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
  /-- One field of something that has been worked out. -/
  part (s : Lean.Expr) (i : Nat) : ReadM Lean.Expr := do
    let some e ← projectCore? (← whnfCore s) i | oops s "I can't tell what's in here."
    goThrough e

/-- The argument, taken apart as far as there are permissions in it. The first line of the account is for the one that's in
there. -/
partial def openUp (x : Lean.Expr) : ReadM Lean.Expr := do
  unless ← carries x do return x
  let type ← whnf (← inferType x)
  if type.isAppOf ``Permission then
    let start := (← get).start
    if (← get).tokens[0]!.hole.isMVar then oops x "So far an argument can only have one permission in it."
    unless ← isDefEq type.appArg! (← mkAppM ``Erased.mk #[start]) do
      oops x "This permission isn't for the memory that comes with the argument."
    let hole ← mkFreshExprSyntheticOpaqueMVar type
    modify fun s => { s with tokens := s.tokens.modify 0 ({ · with hole, term := x }) }
    return hole
  let .const c us := type.getAppFn | oops x "I can't look into a value of this type yet."
  let some info := getStructureInfo? (← getEnv) c | oops x "I can't look into a value of this type yet."
  let fields ← (Array.range info.fieldNames.size).mapM fun i => openUp (.proj c i x)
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

/-- Read how a 64-bit number is worked out. `args` are the numbers of the argument. -/
partial def number (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Num := do
  let e ← whnfCore (← instantiateMVars e).consumeMData
  if let some i := args.findIdx? (· == e) then return .arg i
  -- A field of something: look inside, if there's anything to see.
  let inside? ← match e with
    | .proj _ i s => pure (some (i, s))
    | _ => match e.getAppFn.constName? with
      | some ``UInt64.toBitVec => pure none   -- that one comes below
      | some f => pure <| (← Once.fieldOf? f).bind fun (_, params, i) => if e.getAppNumArgs = params + 1 then some (i, e.appArg!) else none
      | none => pure none
  if let some (i, s) := inside? then
    if let some e ← projectCore? (← whnf s) i then return ← number args e
  let small (n : Lean.Expr) : ReadM (Option Num) := do
    let some n ← literal? n | return none
    unless n < 65536 do oops e "So far I only know numbers below 65536."
    return some (.lit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``BitVec.add, #[_, a, b]) => return .add (← number args a) (← number args b)
  | (``BitVec.ofNat, #[_, n]) => if let some n ← small n then return n
  | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
  | (``UInt64.toBitVec, #[u]) =>
    -- The same again, one layer in.
    let u ← whnfCore u.consumeMData
    let bits (u : Lean.Expr) := mkApp (mkConst ``UInt64.toBitVec) u
    match u.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``UInt64.add, #[a, b]) => return .add (← number args (bits a)) (← number args (bits b))
    | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
    | _ => pure ()
    if let .const f _ := u.getAppFn then
      unless ← isProjectionFn f do
        if let some u ← unfoldDefinition? u then return ← number args (bits u)
    oops u "So far I only know the function's own argument, numbers and +."
  | _ => pure ()
  if let some i ← args.findIdxM? (isDefEq · e) then return .arg i
  if let some e ← unfoldDefinition? e then return ← number args e
  oops e "So far I only know the function's own argument, numbers and +."

/-- Read what gets stored: `where + number` fits in one instruction. -/
def change (args : Array Lean.Expr) (place value : Lean.Expr) : ReadM Change := do
  let some v ← literal? (mkApp2 (mkConst ``BitVec.toNat) (toExpr 8) value) | oops value "So far I can only store bytes that are known beforehand."
  match ← number args place with
  | .add base (.lit i) => if i < 4096 then return { base, offset := some i, value := .lit v }
                          else return { base := .add base (.lit i), offset := none, value := .lit v }
  | base => return { base, offset := none, value := .lit v }

/-- The numbers that a value is made of. -/
partial def numbers (v : Lean.Expr) : ReadM (Array Lean.Expr) := do
  let some inst ← synthInstance? (← mkAppM ``Passed #[← inferType v])
    | throwError "I don't know yet how a function gets or gives back something of type{indentExpr (← inferType v)}"
  let rec go (e : Lean.Expr) (out : Array Lean.Expr) : ReadM (Array Lean.Expr) := do
    match (← whnf e).getAppFnArgs with
    | (``List.nil, _) => return out
    | (``List.cons, #[_, x, xs]) => go xs (out.push x)
    | _ => oops e "I can't tell which numbers these are."
  go (mkApp3 (mkConst ``Passed.words) (← inferType v) inst v) #[]

/-- `compile_def f` turns the Lean function `f` into Arm machine code. It makes two things:

- `f.code`: the bytes.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, changes no memory apart from what came with
  `x`, and is Safe. -/
elab "compile_def " f:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  forallTelescope info.type fun xs _ => do
    -- One argument, and maybe proofs about it. Those are gone when the program runs.
    let #[x] ← xs.filterM fun x => return !(← isProp (← inferType x))
      | throwError "So far I can only compile functions with one argument, and '{name}' has type{indentExpr info.type}"
    let y := mkAppN (mkConst name) xs
    let start ← mkAppM ``Passed.memory #[x]
    let first : Token := { hole := x, term := x, piece := ← mkAppM ``Erased.mk #[start] }
    let ((p, i), s) ← (do
        let args ← numbers x
        let opened ← openUp x
        modify ({ · with opened })
        let answer ← goThrough (mkAppN (mkConst name) (xs.map fun z => if z == x then opened else z))
        let kept ← permissions answer
        let s ← get
        if s.tokens.zipIdx.any fun (t, i) => t.live && t.hole.isMVar && !kept.contains i then
          throwError "'{name}' forgets memory that it owns, and so far I can't give memory back."
        unless kept.size ≤ 1 do throwError "'{name}' gives back more than one piece of memory, and so far I can only give back one."
        let changes ← s.changes.mapM fun (a, v) => do change args (← known a) (← known v)
        let answers ← (← numbers (← known answer)).mapM (number args)
        unless answers.size = args.size && (answers.zipIdx.all fun (n, i) => i == 0 || n == .arg i) do
          throwError "So far I can only give back something as big as the argument, and only its first number may be new."
        return ({ changes := changes.toList, answer := answers[0]! }, kept[0]?.getD 0) : ReadM (Program × Nat)).run
      { start, account := mkApp (mkConst ``Account.begin) start, tokens := #[first], arg := x }
    unless p.ok 8 do throwError "'{name}' has too much to remember on the way: there are only 7 registers for that."
    let code := name ++ `code
    let compiled := name ++ `compiled
    let env ← getEnv
    try
      addAndCompile <| .defnDecl
        { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := toExpr p.bytes
          hints := .abbrev, safety := .safe }
      let piece := s.tokens[i]!.piece
      let memory ← mkEqSymm (← mkAppM ``Erased.out_mk #[← mkAppM ``Passed.memory #[y]])
      let words := mkApp2 (mkConst ``rfl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Word)) (← mkAppM ``Passed.words #[y])
      let ok := mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)
      let instOf (v : Lean.Expr) := do synthInstance (← mkAppM ``Passed #[← inferType v])
      let held ← mkListLit lineType (s.tokens.map fun t =>
        if t.live then someLine t.piece else mkApp (mkConst ``none [0]) pieceType).toList
      for t in s.tokens do if t.hole.isMVar then t.hole.mvarId!.assign t.term
      let proof ← instantiateMVars <| mkAppN (mkConst ``right) #[toExpr p, ← inferType x, ← inferType y, ← instOf x, ← instOf y,
        x, y, ok, words, held, s.account, toExpr i, piece, isThere piece, memory]
      let claim ← mkAppM ``Returns #[mkConst code, x, y]
      -- Lean likes to check proofs in the background. Here we wait for it, because without the proof there should be no code either.
      withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
        { name := compiled, levelParams := [], type := ← mkForallFVars xs claim, value := ← mkLambdaFVars xs proof }
    catch e =>
      setEnv env
      throwError "The proof for '{name}' doesn't check, so there's no code for it. That's a mistake in the compiler.\n{e.toMessageData}"
    addDocStringCore code s!"The Arm machine code of `{name}`."
    addDocStringCore compiled s!"The machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."

end Leanlean.Compile
