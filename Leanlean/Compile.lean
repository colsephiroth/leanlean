import Leanlean.Call
import Lean

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions from `UInt64` to
`UInt64` that only add.

There are three parts: a small language for the middle, a proof that covers everything in that language, and a command that
reads a Lean function. Only the proof matters for trust. If the command reads a function wrongly, the theorem doesn't check,
and there's no code.
-/

namespace Leanlean.Compile

/-! ## The middle -/

/-- What's left of a function once it's taken apart. -/
inductive Expr where
  | arg
  | add (a b : Expr)

namespace Expr

/-- What it means. -/
def eval : Expr → UInt64 → UInt64
  | arg, x => x
  | add a b, x => a.eval x + b.eval x

/-- The register that ends up with the value, if `d` is the first free one. The argument stays in `x0`. -/
def reg : Expr → Nat → Reg
  | arg, _ => 0
  | add .., d => BitVec.ofNat 5 d

/-- The code that works the value out, using the registers from `d` on. -/
def code : Expr → Nat → List Instr
  | arg, _ => []
  | add a b, d => a.code d ++ b.code (d + 1) ++ [.add (BitVec.ofNat 5 d) (a.reg d) (b.reg (d + 1))]

/-- How many registers that takes. -/
def needs : Expr → Nat
  | arg => 0
  | add a b => max 1 (max a.needs (b.needs + 1))

/-- The code before the final `ret`. It works in `x9` to `x15`, which Arm's rules leave free, and the answer goes to `x0`. -/
def body : Expr → List Instr
  | arg => []
  | add a b => a.code 9 ++ b.code 10 ++ [.add 0 (a.reg 9) (b.reg 10)]

/-- The whole function, as bytes. -/
def bytes (e : Expr) : List Byte := (e.body ++ [Instr.ret 30]).flatMap Instr.bytes

end Expr

/-! ## The proof -/

/-- An addition that leaves alone the registers it should leave alone. -/
def Plain : Instr → Prop
  | .add d _ _ => d.toNat < 18
  | .ret _ => False

abbrev run (c : ArmCore) (is : List Instr) : ArmCore := is.foldl ArmCore.exec c

theorem run_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (c : ArmCore) :
    (run c is).pc = c.pc + BitVec.ofNat 64 (4 * is.length) ∧ ∀ r : Reg, 18 ≤ r.toNat → (run c is).x r = c.x r := by
  induction is generalizing c with
  | nil => simp
  | cons i is ih =>
    obtain ⟨pc, x⟩ := ih (fun j hj => h j (.tail _ hj)) (c.exec i)
    cases i with
    | ret => exact (h _ (.head _)).elim
    | add d n m =>
      have hd : d.toNat < 18 := h _ (.head _)
      constructor
      · refine pc.trans ?_
        simp only [ArmCore.exec, List.length_cons]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp; omega
      · intro r hr
        refine (x r hr).trans ?_
        have : r ≠ d := by rintro rfl; omega
        simp only [ArmCore.exec, ArmCore.set]; split <;> simp [this]

/-- The code for a part works out its value, and touches only its own registers. -/
def Right (e : Expr) : Prop := ∀ (d : Nat) (c : ArmCore) (x : UInt64), 9 ≤ d → d + e.needs ≤ 16 → c.x 0 = x.toBitVec →
  (∀ i ∈ e.code d, Plain i) ∧ (run c (e.code d)).get (e.reg d) = (e.eval x).toBitVec ∧
    ∀ r : Reg, r.toNat < d → (run c (e.code d)).x r = c.x r

/-- Work out `a`, then `b` in the registers after it, and both values are there. -/
theorem both_right {a b : Expr} (ha : Right a) (hb : Right b) (d : Nat) (c : ArmCore) (x : UInt64) (lo : 9 ≤ d)
    (hia : d + a.needs ≤ 16) (hib : d + 1 + b.needs ≤ 16) (hx : c.x 0 = x.toBitVec) :
    (∀ i ∈ a.code d ++ b.code (d + 1), Plain i) ∧
    (run c (a.code d ++ b.code (d + 1))).get (a.reg d) = (a.eval x).toBitVec ∧
    (run c (a.code d ++ b.code (d + 1))).get (b.reg (d + 1)) = (b.eval x).toBitVec ∧
    ∀ r : Reg, r.toNat < d → (run c (a.code d ++ b.code (d + 1))).x r = c.x r := by
  obtain ⟨pa, va, ka⟩ := ha d c x lo hia hx
  obtain ⟨pb, vb, kb⟩ := hb (d + 1) (run c (a.code d)) x (by omega) hib ((ka 0 (by simp; omega)).trans hx)
  rw [run, List.foldl_append]
  refine ⟨fun i hi => (List.mem_append.1 hi).elim (pa i) (pb i), ?_, vb, fun r hr => (kb r (by omega)).trans (ka r hr)⟩
  rw [← va]; unfold ArmCore.get; split
  · rfl
  · refine kb _ ?_; cases a <;> simp [Expr.reg] <;> omega

theorem code_right (e : Expr) : Right e := by
  induction e with
  | arg => intro d c x _ _ hx; exact ⟨nofun, hx, fun _ _ => rfl⟩
  | add a b iha ihb =>
    intro d c x lo hi hx
    simp only [Expr.needs] at hi
    obtain ⟨p, va, vb, k⟩ := both_right iha ihb d c x lo (by omega) (by omega) hx
    have hd : (BitVec.ofNat 5 d).toNat = d := by simp; omega
    have ne : BitVec.ofNat 5 d ≠ (31 : Reg) := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact p i hi
      · cases List.mem_singleton.1 hi; show (BitVec.ofNat 5 d).toNat < 18; omega
    · rw [Expr.code, run, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ArmCore.exec, va, vb]
      simp only [Expr.reg, ArmCore.get, ArmCore.set, ite_eq_right ne, ite_true]
      simp [Expr.eval]
    · intro r hr
      have : r ≠ BitVec.ofNat 5 d := by rintro rfl; omega
      rw [Expr.code, run, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ArmCore.exec, ArmCore.set, ne, ite_false, this]
      exact k r hr

theorem body_right (e : Expr) (fits : e.needs ≤ 7) (c : ArmCore) (x : UInt64) (hx : c.x 0 = x.toBitVec) :
    (∀ i ∈ e.body, Plain i) ∧ (run c e.body).x 0 = (e.eval x).toBitVec := by
  cases e with
  | arg => exact ⟨nofun, hx⟩
  | add a b =>
    simp only [Expr.needs] at fits
    obtain ⟨p, va, vb, -⟩ := both_right (code_right a) (code_right b) 9 c x (by omega) (by omega) (by omega) hx
    constructor
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact p i hi
      · cases List.mem_singleton.1 hi; show (0 : Reg).toNat < 18; decide
    · rw [Expr.body, run, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ArmCore.exec, va, vb]
      simp [ArmCore.set, Expr.eval]

/-! ### From instructions to bytes in memory -/

theorem byte_of (is : List Instr) (k j : Nat) (hj : j < 4) :
    (is.flatMap Instr.bytes)[4 * k + j]? = is[k]?.bind fun i => i.bytes[j]? := by
  induction is generalizing k with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp [Instr.bytes]; omega)]; simp
    | succ k =>
      rw [List.getElem?_append_right (by simp [Instr.bytes]; omega)]
      have : 4 * (k + 1) + j - i.bytes.length = 4 * k + j := by simp [Instr.bytes]; omega
      rw [this, ih]; simp

theorem bytes_length (is : List Instr) : (is.flatMap Instr.bytes).length = 4 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [Instr.bytes]; omega

theorem in_row (place : Word) (n i : Nat) (h : i < n) : row place n (place + BitVec.ofNat 64 i) := by
  have : place + BitVec.ofNat 64 i - place = BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [row, this, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) h

/-- Memory that has the code in it gives back the instructions. -/
theorem fetch_right {is : List Instr} {m : Mem} {place : Word}
    (loaded : ∀ i (h : i < (is.flatMap Instr.bytes).length), m (place + BitVec.ofNat 64 i) = (is.flatMap Instr.bytes)[i])
    (k : Nat) (hk : k < is.length) : Instr.decode (fetch m (place + BitVec.ofNat 64 (4 * k))) = some is[k] := by
  have h (j : Nat) (hj : j < 4) :
      some (m (place + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j)) = is[k].bytes[j]? := by
    have e := byte_of is k j hj
    rw [List.getElem?_eq_getElem hk, Option.bind_some, List.getElem?_eq_getElem (by rw [bytes_length]; omega)] at e
    rw [← e, ← loaded, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [Instr.bytes, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2 h3
  rw [fetch_eq (i := is[k]) (by simpa using h0) h1 h2 h3, Instr.decode_encode]

/-! ### The whole run -/

/-- **The compiler is right.** For everything the middle can express, the code gives the right answer and is Safe. -/
theorem right (e : Expr) (fits : e.needs ≤ 7) (x : UInt64) : Returns e.bytes x (e.eval x) := by
  -- One fact holds in every state of a run. Both halves of the claim come out of it.
  suffices key : ∀ place back s, Call e.bytes place back x s → ∃ (last : ArmCore) (Good : ArmCore → Prop),
      Good s.1 ∧ (armUntil back).Reaches s (last, s.2) ∧ BackAt back (last, s.2) ∧ last.x 0 = (e.eval x).toBitVec ∧
      (∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → last.x r = s.1.x r) ∧
      ∀ c, Good c → c.pc = back ∨ ∃ c', Good c' ∧ ∀ m : Mem, (∀ a, row place e.bytes.length a → m a = s.2 a) →
        (armUntil back).step (c, m) = some ((c', m), []) by
    constructor
    · intro place back s call
      obtain ⟨last, _, _, run, done, answer, kept, _⟩ := key place back s call
      exact ⟨(last, s.2), run, done, answer, rfl, kept⟩
    · intro place back s call
      obtain ⟨_, Good, first, _, _, _, _, go⟩ := key place back s call
      have all : ∀ t, (armUntil back).Reaches s t → Good t.1 ∧ t.2 = s.2 := by
        intro t ht
        refine ht.induct (h := armUntil back) (motive := fun t => Good t.1 ∧ t.2 = s.2) ⟨first, rfl⟩ ?_
        rintro ⟨c, m⟩ t es - step ⟨good, same⟩
        rcases go c good with stop | ⟨c', good', h⟩
        · have : (armUntil back).step (c, m) = none := ite_eq_left (c := BackAt back (c, m)) stop
          rw [this] at step; cases step
        · rw [h _ fun a _ => congrFun same a] at step; cases step; exact ⟨good', same⟩
      -- At every state: either it's back, or it takes a step that changes only the core, whatever the other memory holds.
      have each : ∀ t, (armUntil back).Reaches s t →
          (BackAt back t ∧ ∀ m, (armUntil back).step (t.1, m) = none) ∨
          ∃ c', ∀ m : Mem, (∀ a, row place e.bytes.length a → t.2 a = m a) →
            (armUntil back).step (t.1, m) = some ((c', m), []) := by
        intro t ht
        obtain ⟨good, same⟩ := all t ht
        rcases go t.1 good with stop | ⟨c', _, h⟩
        · exact .inl ⟨stop, fun m => ite_eq_left (c := BackAt back (t.1, m)) stop⟩
        · exact .inr ⟨c', fun m hm => h m fun a ha => by rw [← hm a ha, same]⟩
      have noEvent : ∀ t u es, (armUntil back).Reaches s t → (armUntil back).step t = some (u, es) →
          es = [] ∧ u.2 = t.2 := by
        intro t u es ht step
        rcases each t ht with ⟨_, h⟩ | ⟨c', h⟩
        · rw [show t = (t.1, t.2) from rfl, h] at step; cases step
        · rw [show t = (t.1, t.2) from rfl, h _ fun _ _ => rfl] at step; cases step; exact ⟨rfl, rfl⟩
      refine ⟨fun _ => row place e.bytes.length, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rcases each t ht with ⟨h, _⟩ | ⟨c', h⟩
        · exact .inl h
        · exact .inr (by rw [show t = (t.1, t.2) from rfl, h _ fun _ _ => rfl]; rfl)
      · intro t ht u es step a _; rw [(noEvent t u es ht step).2]
      · rintro ⟨c, m⟩ ht ⟨_, m'⟩ ⟨rfl, same⟩
        rcases each _ ht with ⟨_, h⟩ | ⟨c', h⟩
        · exact .inl ⟨h _, h _⟩
        · exact .inr ⟨_, _, _, h _ fun _ _ => rfl, h _ same, rfl, same⟩
      · intro t u es ht step a h; obtain ⟨rfl, _⟩ := noEvent t u es ht step
        simp [Hardware.gaveAway, Hardware.touched] at h
      · intro t u es ht step a h; obtain ⟨rfl, _⟩ := noEvent t u es ht step
        exact .inl ⟨h, by simp [Hardware.gaveAway]⟩
      · intro t u es ht step a h; obtain ⟨rfl, _⟩ := noEvent t u es ht step
        simp [Hardware.given] at h
  rintro place back ⟨(c : ArmCore), m⟩ ⟨loaded, aligned, begins, argument, comeBack, outside⟩
  obtain ⟨plain, answer⟩ := body_right e fits c x argument
  have length : e.bytes.length = 4 * (e.body.length + 1) := by
    rw [Expr.bytes, bytes_length, List.length_append]; rfl
  -- The state after `k` instructions.
  let at_ (k : Nat) : ArmCore := run c (e.body.take k)
  have pc_at (k : Nat) (hk : k ≤ e.body.length) : (at_ k).pc = place + BitVec.ofNat 64 (4 * k) := by
    have := (run_plain (is := e.body.take k) (fun i hi => plain i (List.mem_of_mem_take hi)) c).1
    rw [this, List.length_take, Nat.min_eq_left hk]; exact congrArg (· + _) begins
  have step (k : Nat) (hk : k ≤ e.body.length) (m' : Mem) (same : ∀ a, row place e.bytes.length a → m' a = m a) :
      (armUntil back).step (at_ k, m') =
        some (((at_ k).exec ((e.body ++ [Instr.ret 30])[k]'(by simp; omega)), m'), []) := by
    have ne : ¬ BackAt back (at_ k, m') := fun h => outside (by
      rw [← show (at_ k).pc = back from h, pc_at k hk]; exact in_row _ _ _ (by omega))
    have ok : (at_ k).pc.toNat % 4 = 0 := by
      rw [pc_at k hk, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have dec := fetch_right (is := e.body ++ [Instr.ret 30]) (m := m') (place := place)
      (fun i h => (same _ (in_row _ _ _ h)).trans (loaded i h)) k (by simp; omega)
    rw [← pc_at k hk] at dec
    refine (ite_eq_right ne).trans ((ite_eq_left ok).trans ?_)
    rw [dec]; rfl
  have next (k : Nat) (hk : k < e.body.length) :
      (at_ k).exec ((e.body ++ [Instr.ret 30])[k]'(by simp; omega)) = at_ (k + 1) := by
    show _ = List.foldl ArmCore.exec c _
    rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.getElem_append_left hk]; rfl
  have all_run : at_ e.body.length = run c e.body := by show run c _ = _; rw [List.take_length]
  have link : (run c e.body).x 30 = back := ((run_plain plain c).2 30 (by decide)).trans comeBack
  let last : ArmCore := (at_ e.body.length).exec (.ret 30)
  have back_last : last.pc = back := by
    show (at_ e.body.length).get 30 = back
    rw [all_run]; exact (ite_eq_right (by decide)).trans link
  have reach (k : Nat) (hk : k ≤ e.body.length) : (armUntil back).Reaches (c, m) (at_ k, m) := by
    induction k with
    | zero => exact .here
    | succ k ih =>
      refine .next (ih (by omega)) (es := []) ?_
      rw [← next k (by omega)]; exact step k (by omega) m fun _ _ => rfl
  have ends (m' : Mem) (same : ∀ a, row place e.bytes.length a → m' a = m a) :
      (armUntil back).step (at_ e.body.length, m') = some ((last, m'), []) := by
    have : (e.body ++ [Instr.ret 30])[e.body.length]'(by simp) = .ret 30 := by simp
    rw [step _ (Nat.le_refl _) m' same, this]
  refine ⟨last, fun c' => (∃ k ≤ e.body.length, c' = at_ k) ∨ c' = last, .inl ⟨0, Nat.zero_le _, rfl⟩,
    .next (reach _ (Nat.le_refl _)) (ends m fun _ _ => rfl), back_last, ?_, ?_, ?_⟩
  · show (at_ e.body.length).x 0 = _; rw [all_run, answer]
  · intro r lo _; show (at_ e.body.length).x r = _; rw [all_run]; exact (run_plain plain c).2 r lo
  · rintro c' (⟨k, hk, rfl⟩ | rfl)
    · right
      by_cases h : k < e.body.length
      · exact ⟨at_ (k + 1), .inl ⟨k + 1, h, rfl⟩, fun m' same => by rw [← next k h]; exact step k hk m' same⟩
      · obtain rfl : k = e.body.length := by omega
        exact ⟨last, .inr rfl, ends⟩
    · exact .inl back_last

/-! ## The command -/

open Lean Meta Elab Command

/-- Take the body of a Lean function apart. `x` is its argument. Other functions are opened up on the way. -/
partial def read (x body : Lean.Expr) : MetaM Expr := do
  let body ← instantiateMVars body.consumeMData
  if body == x then return .arg
  if body.isAppOfArity ``HAdd.hAdd 6 then
    let a := body.getArg! 4
    let b := body.getArg! 5
    if ← isDefEq body (mkApp2 (mkConst ``UInt64.add) a b) then return .add (← read x a) (← read x b)
  if body.isAppOfArity ``UInt64.add 2 then return .add (← read x (body.getArg! 0)) (← read x (body.getArg! 1))
  if body.isLet then return ← read x (body.letBody!.instantiate1 body.letValue!)
  if body.isHeadBetaTarget then return ← read x body.headBeta
  if let .const f _ := body.getAppFn then
    unless ← isProjectionFn f do
      if let some body ← unfoldDefinition? body then return ← read x body
  throwError "I can't turn this into Arm code yet:{indentExpr body}\nSo far I only know the function's own argument and +."

/-- `compile_def f` turns the Lean function `f` into Arm machine code. It makes two things:

- `f.code`: the bytes.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, and is Safe. -/
elab "compile_def " f:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let word := mkConst ``UInt64
  let info ← getConstInfo name
  unless info.levelParams.isEmpty && (← isDefEq info.type (← mkArrow word word)) do
    throwError "So far I can only compile functions from UInt64 to UInt64, and '{name}' has type{indentExpr info.type}"
  let e ← withLocalDeclD `x word fun x => read x (mkApp (mkConst name) x)
  unless e.needs ≤ 7 do throwError "'{name}' needs {e.needs} registers for what it works out on the way, and there are 7."
  let rec quote : Expr → Lean.Expr
    | .arg => mkConst ``Expr.arg
    | .add a b => mkApp2 (mkConst ``Expr.add) (quote a) (quote b)
  let bytes := toExpr e.bytes
  let code := name ++ `code
  addAndCompile <| .defnDecl
    { name := code, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Byte), value := bytes, hints := .abbrev, safety := .safe }
  addDocStringCore code s!"The Arm machine code of `{name}`."
  let (type, proof) ← withLocalDeclD `x word fun x => do
    let claim := mkApp3 (mkConst ``Returns) (mkConst code) x (mkApp (mkConst name) x)
    let fits ← mkDecideProof (← mkAppM ``LE.le #[mkApp (mkConst ``Expr.needs) (quote e), mkNatLit 7])
    return (← mkForallFVars #[x] claim, ← mkLambdaFVars #[x] (mkApp3 (mkConst ``right) (quote e) fits x))
  let compiled := name ++ `compiled
  addDecl <| .thmDecl { name := compiled, levelParams := [], type, value := proof }
  addDocStringCore compiled s!"The machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."

end Leanlean.Compile
