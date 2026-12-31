import LeanLean.Compiler.X86.Numbers

/-! # Layer 5: what `Code.lean` needs of x86-64

Here are the instructions that x86-64 uses for each of the small things that the compiler does, and the proofs that they do them. The compiler itself, and the proof that it's right, are
in `Code.lean`. -/

namespace LeanLean.X86
open Compile

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

theorem set_plain {i : Instr} {d : Reg} (own : Own d) (able : ∀ c : Core, c.Able i) (does : ∀ c m, ∃ v, (Core.exec c m i).1.r = (c.set d v).r)
    (pc : ∀ c m, (Core.exec c m i).1.pc = c.pc + BitVec.ofNat 64 i.bytes.length) : asChip.Plain i := by
  refine ⟨able, pc, fun c m => ?_, fun c m q hq => ?_⟩ <;> obtain ⟨v, h⟩ := does c m
  · exact (congrFun h rsp).trans (set_other _ _ own.1.symm)
  · exact (congrFun h q).trans (set_other _ _ (by rintro rfl; exact own.2 hq))

abbrev numbers : Numbers where
  toChip := asChip
  limits := limits
  param  := param
  work   := work
  rank   := rank
  Own    := Own
  num d v := [.num d (BitVec.ofNat 32 v)]
  move   := copy
  low d a := [.low d a]
  not d a := copy d a ++ [.not d]
  fixed op v := with_ (op.easier v)
  two    := two
  load d b i := .load d b (BitVec.ofNat 32 i)
  store b i v := .store b (BitVec.ofNat 32 i) v
  loadWord d b i := .loadWord d b (BitVec.ofNat 32 i)
  storeWord b i v := .storeWord b (BitVec.ofNat 32 i) v
  loadSp d j := .loadWord d rsp (BitVec.ofNat 32 (8 * j))
  storeSp j q := .storeWord rsp (BitVec.ofNat 32 (8 * j)) q
  down k := .subNum rsp (BitVec.ofNat 32 (8 * k))
  up k   := .addNum rsp (BitVec.ofNat 32 (8 * k))
  level _ := True
  rank_work  := rank_work
  rank_param := rank_param
  work_own   := work_own
  param_own  := param_own
  param_ne   := param_ne
  number_le  := by decide
  num_right {d v} own small s := makes_one (quiet_one own) (congrArg (fun w => (s.1.set d w).r) (by apply BitVec.eq_of_toNat_eq; simp at small ⊢; omega))
  move_right := copy_right
  low_right own _ := makes_one (quiet_one own) rfl
  not_right own s := copy_then own s (quiet_one own) (f := fun c => ~~~ c.r _) (fun _ => rfl) fun _ h _ => by rw [h]
  inside_right := with_some
  fixed_right h small _ _ own _ s := by rw [← Op.easier_right (Nat.lt_trans small (by decide))]; exact with_right h own s
  two_right few lt near enough oa ra ob rb ne := two_right few rfl lt near enough oa ra ob rb ne
  load_right {d b i} own _ near := ⟨set_plain own (fun _ => trivial) (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near], fun c m => by
      have := short_right near
      exact ⟨(set_same ..).trans (by rw [this]), fun q hq => set_other _ _ hq⟩⟩
  store_right {b i v} _ near := ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near], fun c m => ⟨fun _ => rfl, by
      show (fun a => if a = _ + _ then _ else _) = _; rw [short_right near]⟩⟩
  loadWord_right {d b i} own _ near := ⟨set_plain own (fun _ => trivial) (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [short_right (of_decide_eq_true near)], fun c m => by
      have := short_right (of_decide_eq_true near)
      exact ⟨(set_same ..).trans (by rw [this]), fun q hq => set_other _ _ hq⟩⟩
  storeWord_right {b i v} _ near := ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [short_right (of_decide_eq_true near)], fun c m => ⟨fun _ => rfl, by
      show putWord _ (_ + _) _ = _; rw [short_right (of_decide_eq_true near)]⟩⟩
  loadSp_right {d j c} own near _ := by
    have e : (BitVec.ofNat 32 (8 * j)).signExtend 64 = BitVec.ofNat 64 (8 * j) := short_right (by omega)
    refine ⟨trivial, fun _ => id, fun a h => by rw [← e]; exact h, fun m => ⟨rfl, set_other _ _ own.1.symm, (set_same ..).trans ?_, fun q hq => set_other _ _ hq⟩⟩
    rw [e]
  storeSp_right {j q c} near _ := by
    have e : (BitVec.ofNat 32 (8 * j)).signExtend 64 = BitVec.ofNat 64 (8 * j) := short_right (by omega)
    refine ⟨trivial, fun _ => id, fun a h => by rw [← e]; exact h, fun m => ⟨rfl, rfl, fun _ => rfl, ?_⟩⟩
    show putWord m (_ + _) _ = _; rw [e]
  down_right {k c} near := by
    have e : (BitVec.ofNat 32 (8 * k)).signExtend 64 = BitVec.ofNat 64 (8 * k) := short_right (by omega)
    refine ⟨trivial, fun _ => id, fun _ => id, fun m => ⟨rfl, (set_same c rsp (c.r rsp - _)).trans (by rw [e]), fun q hq => set_other _ _ ?_⟩⟩
    rintro rfl; exact hq.elim (fun h => h.1 rfl) (by decide)
  up_right {k c} near := by
    have e : (BitVec.ofNat 32 (8 * k)).signExtend 64 = BitVec.ofNat 64 (8 * k) := short_right (by omega)
    refine ⟨trivial, fun _ => id, fun _ => id, fun m => ⟨rfl, (set_same c rsp (c.r rsp + _)).trans (by rw [e]), fun q hq => set_other _ _ ?_⟩⟩
    rintro rfl; exact hq.elim (fun h => h.1 rfl) (by decide)
  own_theirs h := h.2

/-! What `Code.lean` proves about numbers, in the words of this chip. -/

abbrev code (z n : Nat) (e : Num) (d : Nat) : List Instr := numbers.code z n e d
abbrev reg (n : Nat) (e : Num) (d : Nat) : Reg := numbers.reg n e d
abbrev Has (n w : Nat) (base : Word) (xs : List Word) (s : Core × Mem 64) : Prop := numbers.Has n w base xs s
abbrev HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : Core) : Prop := numbers.HasGot n gs g c

theorem Has.keep {n w : Nat} {base : Word} {xs : List Word} (few : n ≤ 6) {s s' : Core × Mem 64} {d : Nat} (has : Has n w base xs s) (mem : s'.2 = s.2) (same : ∀ q, rank n q ≤ d → s'.1.r q = s.1.r q) :
    Has n w base xs s' := Numbers.Has.keep (N := numbers) few has mem same
theorem HasGot.keep {n : Nat} (few : n ≤ 6) {gs : List (Got 64)} {g d : Nat} (le : g ≤ limits.room n) (le' : g ≤ d) {c c' : Core} (got : HasGot n gs g c)
    (same : ∀ q, rank n q ≤ d → c'.r q = c.r q) : HasGot n gs g c' := Numbers.HasGot.keep (N := numbers) few le le' got same
theorem rank_ne {n d : Nat} (few : n ≤ 6) (hd : d < limits.room n) {q : Reg} (hq : rank n q ≤ d) : q ≠ work n d := Numbers.rank_ne (N := numbers) few hd hq
theorem code_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 6) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem 64)
    (far : z + w ≤ 512) (at_ : s.1.r rsp + BitVec.ofNat 64 (8 * z) = base) (le : g ≤ limits.room n) (lo : g ≤ d) (hi : 0 < room → d + room ≤ limits.room n) (ok : e.ok limits n w g room = true)
    (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Peeks (row base (8 * w)) s (code z n e d) ∧ (asChip.run s (code z n e d)).1.r (reg n e d) = e.eval xs gs ∧ rank n (reg n e d) ≤ d + 1 ∧
      ∀ q, rank n q ≤ d → (asChip.run s (code z n e d)).1.r q = s.1.r q := Numbers.code_right (N := numbers) few e d room s far at_ trivial le lo hi ok has got

/-- How far something is below another place on the stack. -/
theorem deeper {sp sp' a : Word} {j k : Nat} (is : sp' = sp - BitVec.ofNat 64 k) (small : k + j ≤ 4096) (h : 0 < depth sp' a ∧ depth sp' a ≤ j) : k < depth sp a ∧ depth sp a ≤ k + j := by
  subst is
  have := sp.isLt; have := a.isLt
  simp only [depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega

/-- What a function has on the stack is above the stack pointer, so it stays as it is when something is put below. -/
theorem above_below {sp base a : Word} {z w k : Nat} (far : z + w ≤ 512) (at_ : sp + BitVec.ofNat 64 (8 * z) = base) (small : k ≤ 4096) (h : row base (8 * w) a) : ¬ (0 < depth sp a ∧ depth sp a ≤ k) := by
  subst at_
  have := sp.isLt; have := a.isLt
  simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢; omega

/-! ## Around a call -/

/-- What has to survive a call: the argument, and everything that the function got so far. Any function may use those registers for itself. There's
always an odd number of them, so `rdi` may be in there twice. That's how `rsp` ends up at a multiple of 16, as Linux wants it at a call. -/
def saved (n g : Nat) : List Reg :=
  params.take (max n 2) ++ (List.range g).map (work n) ++ if (max n 2 + g) % 2 = 0 then [rdi] else []

/-- Work out some numbers, and put each of them on the stack. Each one moves the stack pointer, so what the function has there is further away for the next one. -/
def pushes (n g : Nat) : Nat → List Num → List Instr
  | _, [] => []
  | z, a :: args => code z n a g ++ .push (reg n a g) :: pushes n g (z + 1) args

/-- Put the numbers for another function where it looks for them, if they all go in registers. With two, the second one is worked out before the first one goes to `rdi`, because it may
need what's in there. With more than two, they all go over the stack: the registers where they have to go may be in use until the last one is worked out. -/
def argCode (z n g : Nat) : List Num → List Instr
  | [] => []
  | [a] => code z n a g ++ copy rdi (reg n a g)
  | [a, b] => code z n a g ++ copy (work n g) (reg n a g) ++ code z n b (g + 1) ++ copy rsi (reg n b (g + 1)) ++ copy rdi (work n g)
  | args => pushes n g z args ++ (params.take args.length).reverse.map .pop

/-- How many of them go over the stack. -/
def spill (args : List Num) : Nat := if args.length ≤ 2 then 0 else args.length

/-- How many eights the numbers take that don't go in registers. It's always an even number of them, so `rdi` may be there once more. -/
def extra (args : List Num) : Nat := let m := args.length - 6; m + m % 2

/-- What comes before a call: save the registers, put the numbers on the stack that there are no registers for, the last one first, and get the other ones ready. -/
def before (n g : Nat) (args : List Num) : List Instr :=
  let first := saved n g ++ if (args.length - 6) % 2 = 1 then [rdi] else []
  first.map .push ++ (pushes n g first.length (args.drop 6).reverse ++ argCode (first.length + (args.length - 6)) n g (args.take 6))

/-- Put the answer in the next free registers, or as much of it as anybody needs. -/
def keep (n g kept : Nat) : List Instr := (if 2 ≤ kept then copy (work n (g + 1)) rdx else []) ++ if 1 ≤ kept then copy (work n g) rax else []

/-- What comes after a call: keep the answer, forget the numbers that were on the stack for it, and get the others back. -/
def behind (n g : Nat) (args : List Num) (kept : Nat) : List Instr :=
  keep n g kept ++ (if extra args = 0 then [] else [.addNum rsp (BitVec.ofNat 32 (8 * extra args))]) ++ (saved n g).reverse.map .pop

theorem rank_first : ∀ n ≤ 6, rank n rdi = 0 ∧ rank n rsi = 0 := by decide
theorem param_plain (i : Nat) (h : i < 6) : param i ≠ rsp := (param_own i h).1

/-- Two numbers go where a function looks for them. -/
theorem pair_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 6) {gs : List (Got 64)} {g : Nat} (a b : Num) (s : Core × Mem 64) (far : z + w ≤ 512) (at_ : s.1.r rsp + BitVec.ofNat 64 (8 * z) = base) (lt : g < limits.room n)
    (oka : a.ok limits n w g (limits.room n - g - 1) = true) (okb : b.ok limits n w g (limits.room n - g - 1) = true)
    (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Peeks (row base (8 * w)) s (argCode z n g [a, b]) ∧ (asChip.run s (argCode z n g [a, b])).1.r rdi = a.eval xs gs ∧
      (asChip.run s (argCode z n g [a, b])).1.r rsi = b.eval xs gs := by
  obtain ⟨qa, va, -, ka⟩ := code_right few a g (limits.room n - g - 1) s far at_ (by omega) (Nat.le_refl _) (by omega) oka has got
  have rg := rank_work _ few g lt
  have wp := work_own _ few g lt
  obtain ⟨r0, r1⟩ := rank_first _ few
  have wr : ∀ n ≤ 6, ∀ d < limits.room n, rsi ≠ work n d := by decide
  let s₁ := asChip.run s (code z n a g)
  obtain ⟨qc, c1, c2⟩ := copy_right (a := reg n a g) wp s₁
  let s₂ := asChip.run s₁ (copy (work n g) (reg n a g))
  have k₂ : ∀ q, rank n q ≤ g → s₂.1.r q = s.1.r q := fun q hq => (c2 q (rank_ne few lt hq)).trans (ka q hq)
  obtain ⟨qb, vb, -, kb⟩ := code_right few b (g + 1) (limits.room n - g - 1) s₂ far (by rw [show s₂.1.r rsp = _ from qc.sp.trans qa.sp]; exact at_) (by omega) (by omega) (by omega) okb (has.keep few (qc.mem.trans qa.mem) k₂) (got.keep few (by omega) (Nat.le_refl _) k₂)
  let s₃ := asChip.run s₂ (code z n b (g + 1))
  obtain ⟨qd, d1, d2⟩ := copy_right (a := reg n b (g + 1)) (by decide : Own rsi) s₃
  let s₄ := asChip.run s₃ (copy rsi (reg n b (g + 1)))
  obtain ⟨qe, e1, e2⟩ := copy_right (a := work n g) (by decide : Own rdi) s₄
  have all : asChip.run s (argCode z n g [a, b]) = asChip.run s₄ (copy rdi (work n g)) := by simp only [argCode, asChip.run_append]; rfl
  refine ⟨(((qa.append qc.peeks).append ?_).append ?_).append ?_, ?_, ?_⟩
  · rw [asChip.run_append]; exact qb
  · rw [asChip.run_append, asChip.run_append]; exact qd.peeks
  · rw [asChip.run_append, asChip.run_append, asChip.run_append]; exact qe.peeks
  · rw [all]
    refine e1.trans ((d2 _ (wr _ few g lt).symm).trans ?_)
    exact (kb _ (by omega)).trans (c1.trans va)
  · rw [all]; exact (e2 rsi (by decide)).trans (d1.trans vb)

/-- Work out some numbers, and put them on the stack one after the other. -/
theorem pushing {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (far : z + args.length + w ≤ 512)
    (at_ : s.1.r rsp + BitVec.ofNat 64 (8 * z) = base) (lt : g < limits.room n)
    (ok : args.all (·.ok limits n w g (limits.room n - g - 1)) = true) (has : Has n w base xs s) (got : HasGot n gs g s.1) :
    asChip.Goes s (pushes n g z args) ∧
    (∀ q, q ≠ rsp → rank n q ≤ g → (asChip.run s (pushes n g z args)).1.r q = s.1.r q) ∧
    (asChip.run s (pushes n g z args)).1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * args.length) ∧
    Stacked (asChip.run s (pushes n g z args)).2 (s.1.r rsp - BitVec.ofNat 64 (8 * args.length)) (args.reverse.map (·.eval xs gs)) ∧
    (∀ a, asChip.Stores s (pushes n g z args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * args.length) ∧
    ∀ a, asChip.Looks s (pushes n g z args) a → row base (8 * w) a := by
  induction args generalizing s z with
  | nil => exact ⟨trivial, fun _ _ _ => rfl, (BitVec.sub_zero _).symm, trivial, fun _ h => h.elim, fun _ h => h.elim⟩
  | cons e args ih =>
    simp only [List.length_cons] at far
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨q₁, v₁, -, k₁⟩ := code_right few e g (limits.room n - g - 1) s (z := z) (by omega) at_ (by omega) (Nat.le_refl _) (by omega) ok.1 has got
    let s₁ := asChip.run s (code z n e g)
    have sp₁ : s₁.1.r rsp = s.1.r rsp := q₁.sp
    have mem₁ : s₁.2 = s.2 := q₁.mem
    let s₂ := asChip.run s₁ [.push (reg n e g)]
    have r₂ (q : Reg) (h : q ≠ rsp) : s₂.1.r q = s₁.1.r q := set_other _ _ h
    have sp₂ : s₂.1.r rsp = s.1.r rsp - BitVec.ofNat 64 8 := (set_same s₁.1 rsp (s₁.1.r rsp - 8)).trans (by rw [sp₁]; rfl)
    have k₂ (q : Reg) (h : q ≠ rsp) (hq : rank n q ≤ g) : s₂.1.r q = s.1.r q := (r₂ q h).trans (k₁ q hq)
    have w₂ (a : Word) (h : asChip.Stores s₁ [.push (reg n e g)] a) : 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 := by
      have h : row (s₁.1.r rsp - BitVec.ofNat 64 8) 8 a := h.elim id False.elim
      rw [sp₁, row_depth (by omega) (by omega)] at h; omega
    have has₂ : Has n w base xs s₂ := has.same (fun i hi => k₂ _ (param_plain i (by omega)) (by rw [rank_param _ few i hi]; omega)) fun a ha =>
      (asChip.run_other fun h => above_below (by omega) at_ (by decide) ha (w₂ a h)).trans (congrFun mem₁ a)
    have got₂ : HasGot n gs g s₂.1 := fun k hk =>
      (k₂ _ (work_own _ few k (by omega)).1 (by rw [rank_work _ few k (by omega)]; omega)).trans (got k hk)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := ih (z := z + 1) s₂ (by omega) (by
      rw [sp₂, ← at_, show 8 * (z + 1) = 8 + 8 * z by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]) ok.2 has₂ got₂
    rw [sp₂] at sp there stores
    have parts : pushes n g z (e :: args) = code z n e g ++ ([.push (reg n e g)] ++ pushes n g (z + 1) args) := rfl
    have split : asChip.run s (pushes n g z (e :: args)) = asChip.run s₂ (pushes n g (z + 1) args) := by
      rw [parts, asChip.run_append, asChip.run_append]
    have total : s.1.r rsp - BitVec.ofNat 64 8 - BitVec.ofNat 64 (8 * args.length) = s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) := by
      rw [sub_sub, List.length_cons]; congr 2; omega
    rw [total] at sp there
    refine ⟨?_, fun q h hq => ?_, by rw [split]; exact sp, ?_, ?_, ?_⟩
    · rw [parts, asChip.goes_append]
      exact ⟨q₁.goes, ⟨trivial, rfl⟩, on⟩
    · rw [split]; exact (regs q h hq).trans (k₂ q h hq)
    · rw [split, List.reverse_cons, List.map_append, Stacked.append]
      refine ⟨there, ?_, trivial⟩
      have e' : s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) + BitVec.ofNat 64 (8 * (args.reverse.map (·.eval xs gs)).length) =
          s.1.r rsp - BitVec.ofNat 64 8 := by
        rw [sub_add _ (by simp; omega)]; congr 2; simp; omega
      rw [e']
      have put : wordAt s₂.2 (s.1.r rsp - BitVec.ofNat 64 8) = e.eval xs gs := by
        have := wordAt_putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg n e g))
        rw [v₁, sp₁] at this; exact (show wordAt (putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg n e g))) _ = _ by rw [v₁, sp₁]; exact this)
      refine (wordAt_same fun a ha => ?_).trans put
      refine asChip.run_other (s := s₂) fun h => ?_
      have h := stores a h
      have := a.isLt; have := (s.1.r rsp).isLt
      simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha h; omega
    · intro a h
      rw [parts, asChip.stores_append, asChip.stores_append] at h
      simp only [List.length_cons]
      rcases h with h | h | h
      · exact (q₁.stores _ h).elim
      · have := w₂ a h; omega
      · have := deeper rfl (by omega) (stores a h); omega
    · intro a h
      rw [parts, asChip.looks_append, asChip.looks_append] at h
      rcases h with h | h | h
      · exact q₁.looks _ h
      · exact (h.elim id id : False).elim
      · exact looks a h

theorem params_take (k : Nat) (h : k ≤ 6) : rsp ∉ params.take k ∧ (∀ q ∈ params.take k, q ∉ theirs) ∧ (params.take k).length = k := by
  have a : rsp ∉ params := by decide
  have b : ∀ q ∈ params, q ∉ theirs := by decide
  exact ⟨fun h => a (List.mem_of_mem_take h), fun q h => b q (List.mem_of_mem_take h), by simp [params]; omega⟩

private theorem arg_quiet {n w z : Nat} {base : Word} {xs : List Word} {gs : List (Got 64)} {g : Nat} {s : Core × Mem 64} {args : List Num}
    (h : asChip.Peeks (row base (8 * w)) s (argCode z n g args)) (v : ∀ i (h : i < args.length), (asChip.run s (argCode z n g args)).1.r (param i) = args[i].eval xs gs) :
    let t := asChip.run s (argCode z n g args)
    asChip.Goes s (argCode z n g args) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (argCode z n g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, asChip.Looks s (argCode z n g args) a → (0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∨ row base (8 * w) a :=
  ⟨h.goes, v, fun q hq => hq.elim (fun e => e ▸ h.sp) (h.kept q), fun _ h' => (h.stores _ h').elim, fun _ h' => .inr (h.looks _ h')⟩

/-- The code for another function's argument works it out, and changes nothing that matters to this one. On the stack it uses only the next boxes. -/
theorem arg_right {n w z : Nat} {base : Word} {xs : List Word} (few : n ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (far : z + 6 + w ≤ 512) (at_ : s.1.r rsp + BitVec.ofNat 64 (8 * z) = base) (lt : g < limits.room n)
    (few' : args.length ≤ 6) (ok : args.all (·.ok limits n w g (limits.room n - g - 1)) = true) (has : Has n w base xs s)
    (got : HasGot n gs g s.1) :
    let t := asChip.run s (argCode z n g args)
    asChip.Goes s (argCode z n g args) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (argCode z n g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, asChip.Looks s (argCode z n g args) a → (0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∨ row base (8 * w) a := by
  have quiet := @arg_quiet n w z base xs gs g s
  match args, few', ok with
  | [], _, _ => exact quiet (args := []) Chip.calm_nil.peeks nofun
  | [a], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨q, v, -, -⟩ := code_right few a g (limits.room n - g - 1) s (by omega) at_ (by omega) (Nat.le_refl _) (by omega) ok has got
    refine quiet (args := [a]) (q.append (copy_right (by decide) _).calm.peeks) fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    rw [argCode, asChip.run_append]; exact (copy_right (by decide : Own rdi) _).has.trans v
  | [a, b], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    obtain ⟨q, va, vb⟩ := pair_right few a b s (by omega) at_ lt ok.1 ok.2 has got
    refine quiet (args := [a, b]) q fun i hi => ?_
    match i, hi with
    | 0, _ => exact va
    | 1, _ => exact vb
  | a :: b :: c :: more, few', ok =>
    generalize e : a :: b :: c :: more = args at few' ok ⊢
    have three : 2 < args.length := by rw [← e]; simp
    have code_ : argCode z n g args = pushes n g z args ++ (params.take args.length).reverse.map .pop := by rw [← e]; rfl
    have sp_ : spill args = args.length := ite_eq_right (by omega)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := pushing few args s (by omega) at_ lt ok has got
    obtain ⟨nosp, noth, len⟩ := params_take args.length few'
    let s₁ := asChip.run s (pushes n g z args)
    -- Which number goes to which register.
    let v : Reg → Word := fun q => (((params.idxOf? q).bind (args[·]?)).map (·.eval xs gs)).getD 0
    have vp (i : Nat) (hi : i < args.length) : v (param i) = args[i].eval xs gs := by
      have : ∀ i < 6, params.idxOf? (param i) = some i := by decide
      simp [v, this i (by omega), List.getElem?_eq_getElem hi]
    have list : (params.take args.length).map v = args.map (·.eval xs gs) := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, len]) fun i h1 h2 => ?_
      have hi : i < args.length := by simpa using h2
      have : (params.take args.length)[i]'(by omega) = param i := by
        rw [param, List.getElem_take, List.getElem?_eq_getElem (by simp [params]; omega)]; rfl
      rw [List.getElem_map, List.getElem_map, this, vp i hi]
    obtain ⟨m₂, sp₂, r₂, o₂, l₂, w₂⟩ := pops_right (params.take args.length).reverse (by simpa using nosp) s₁ v
      (by rw [show s₁.1.r rsp = _ from sp, List.map_reverse, list, ← List.map_reverse]; exact there) (by simp only [List.length_reverse, len]; omega)
    simp only [List.length_reverse, List.mem_reverse, len] at sp₂ r₂ o₂ l₂
    rw [show s₁.1.r rsp = _ from sp] at sp₂ l₂
    have split : asChip.run s (argCode z n g args) = asChip.run s₁ ((params.take args.length).reverse.map .pop) := by rw [code_, asChip.run_append]
    have mem_param (i : Nat) (hi : i < args.length) : param i ∈ params.take args.length := by
      have : (params.take args.length)[i]'(by omega) = param i := by
        rw [param, List.getElem_take, List.getElem?_eq_getElem (by simp [params]; omega)]; rfl
      rw [← this]; exact List.getElem_mem _
    refine ⟨?_, fun i hi => ?_, fun q hq => ?_, fun a h => ?_, fun a h => ?_⟩
    · rw [code_, asChip.goes_append]
      refine ⟨on, onward_goes (fun i hi => ?_) _⟩
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi; trivial
    · rw [split, r₂ _ (mem_param i hi), vp i hi]
    · rw [split]
      rcases hq with rfl | hq
      · rw [sp₂, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact BitVec.sub_zero _
      · have : q ≠ rsp := by rintro rfl; revert hq; decide
        have r0 : ∀ n ≤ 6, ∀ q ∈ theirs, rank n q = 0 := by decide
        exact (o₂ q (fun h => noth q h hq) this).trans (regs q this (by rw [r0 _ few q hq]; omega))
    · rw [code_, asChip.stores_append] at h
      rw [sp_]; exact h.elim (stores a) fun h => (w₂ a h).elim
    · rw [code_, asChip.looks_append] at h
      rw [sp_]
      refine h.elim (fun h => .inr (looks a h)) fun h => .inl ?_
      have h := l₂ a h
      rw [row_depth (Nat.le_refl _) (by omega)] at h; omega

/-- Lean finds this by itself, but too slowly for the proofs below. -/
private instance (q : Reg) (l : List Reg) : Decidable (q ∈ l) := List.instDecidableMemOfLawfulBEq q l

theorem saved_length : ∀ n ≤ 6, ∀ g < limits.room n, (saved n g).length ≤ 13 ∧ (saved n g).length % 2 = 1 := by decide
theorem saved_not : ∀ n ≤ 6, ∀ g < limits.room n, rsp ∉ saved n g ∧ ∀ q ∈ theirs, q ∉ saved n g := by decide
theorem saved_params : ∀ n ≤ 6, ∀ g < limits.room n, ∀ i < n, param i ∈ saved n g := by decide
theorem saved_work : ∀ n ≤ 6, ∀ g < limits.room n, ∀ k < g, work n k ∈ saved n g := by decide
theorem saved_free : ∀ n ≤ 6, ∀ g < limits.room n, ∀ k < limits.room n, g ≤ k → work n k ∉ saved n g := by decide
theorem saved_facts : ∀ n ≤ 6, ∀ g < limits.room n, (saved n g).length ≤ 13 ∧ (saved n g).length % 2 = 1 ∧ rsp ∉ saved n g ∧
    (∀ q ∈ theirs, q ∉ saved n g) ∧ (∀ i < n, param i ∈ saved n g) ∧ (∀ k < g, work n k ∈ saved n g) ∧ ∀ k < limits.room n, g ≤ k → work n k ∉ saved n g := by
  intro n hn g hg
  exact ⟨(saved_length n hn g hg).1, (saved_length n hn g hg).2, (saved_not n hn g hg).1, (saved_not n hn g hg).2, saved_params n hn g hg, saved_work n hn g hg,
    saved_free n hn g hg⟩
theorem work_ne : ∀ n ≤ 6, ∀ g < limits.room n, 0 < g → work n g ≠ rax := by decide

/-- What the answer's registers held ends up where it's kept, and nothing else that matters changes. -/
theorem keep_right {n g : Nat} (few : n ≤ 6) (kept : Nat) (lt : g + kept ≤ limits.room n) (s : Core × Mem 64) :
    asChip.Calm s (keep n g kept) ∧ (1 ≤ kept → (asChip.run s (keep n g kept)).1.r (work n g) = s.1.r rax) ∧
      (2 ≤ kept → (asChip.run s (keep n g kept)).1.r (work n (g + 1)) = s.1.r rdx) ∧
      ∀ q, (1 ≤ kept → q ≠ work n g) → (2 ≤ kept → q ≠ work n (g + 1)) → (asChip.run s (keep n g kept)).1.r q = s.1.r q := by
  by_cases h₁ : 1 ≤ kept
  · have lt0 : g < limits.room n := by omega
    have wp := work_own n few g lt0
    by_cases h₂ : 2 ≤ kept
    · have lt1 : g + 1 < limits.room n := by omega
      obtain ⟨qb, b1, b2⟩ := copy_right (a := rdx) (work_own n few _ lt1) s
      obtain ⟨qc, c1, c2⟩ := copy_right (a := rax) wp (asChip.run s (copy (work n (g + 1)) rdx))
      have all : asChip.run s (keep n g kept) = asChip.run (asChip.run s (copy (work n (g + 1)) rdx)) (copy (work n g) rax) := by simp only [keep, h₁, h₂, ite_true, asChip.run_append]
      have ne : work n (g + 1) ≠ work n g := by
        intro e; have e := congrArg (rank n) e; rw [rank_work n few _ lt1, rank_work n few _ lt0] at e; omega
      refine ⟨?_, fun _ => ?_, fun _ => ?_, fun q h h' => ?_⟩
      · simp only [keep, h₁, h₂, ite_true]; exact qb.append qc
      · rw [all]; exact c1.trans (b2 _ (work_ne n few _ lt1 (by omega)).symm)
      · rw [all]; exact (c2 _ ne).trans b1
      · rw [all]; exact (c2 q (h h₁)).trans (b2 q (h' h₂))
    · have code_ : keep n g kept = copy (work n g) rax := by simp only [keep, h₁, h₂, ite_true, ite_false, List.nil_append]
      obtain ⟨qc, c1, c2⟩ := copy_right (a := rax) wp s
      rw [code_]; exact ⟨qc, fun _ => c1, fun h => absurd h h₂, fun q h _ => c2 q (h h₁)⟩
  · have h₂ : ¬ 2 ≤ kept := by omega
    have code_ : keep n g kept = [] := by simp only [keep, h₁, h₂, ite_false, List.nil_append]
    rw [code_]; exact ⟨Chip.calm_nil, fun h => absurd h h₁, fun h => absurd h h₂, fun _ _ _ => rfl⟩


/-- What has to survive a call is right below where the stack pointer was. -/
def Saved (n g : Nat) (m : Mem 64) (sp : Word) (c : Core) : Prop := Stacked m (sp - BitVec.ofNat 64 (8 * (saved n g).length)) ((saved n g).reverse.map c.r)

theorem before_right {n w : Nat} {xs : List Word} {gs : List (Got 64)} {g : Nat} {args : List Num} {s : Core × Mem 64} (few : n ≤ 6) (near : w ≤ 256) (lt : g < limits.room n)
    (few' : args.length ≤ mostArgs) (ok : args.all (·.ok limits n w g (limits.room n - g - 1)) = true) (has : Has n w (s.1.r rsp) xs s) (got : HasGot n gs g s.1) :
    let t := asChip.run s (before n g args)
    let down := 8 * ((saved n g).length + extra args)
    let over := 8 * spill (args.take 6)
    asChip.Goes s (before n g args) ∧ (∀ i (h : i < args.length), i < 6 → t.1.r (param i) = args[i].eval xs gs) ∧
      t.1.r rsp = s.1.r rsp - BitVec.ofNat 64 down ∧ (∀ q ∈ theirs, t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (before n g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ down + over) ∧
      (∀ a, asChip.Looks s (before n g args) a → (0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ down + over) ∨ row (s.1.r rsp) (8 * w) a) ∧
      Saved n g t.2 (s.1.r rsp) s.1 ∧ Stacked t.2 (t.1.r rsp) ((args.drop 6).map (·.eval xs gs)) := by
  obtain ⟨p13, -, nosp, -⟩ := saved_facts _ few g lt
  have p128 : args.length ≤ 128 := few'
  have len6 : (args.take 6).length ≤ 6 := by rw [List.length_take]; omega
  have k6 : spill (args.take 6) ≤ 6 := by rw [spill]; split <;> omega
  simp only [List.all_eq_true] at ok
  -- What has to survive, and maybe one more.
  obtain ⟨pad, hpad⟩ : ∃ pad, pad = if (args.length - 6) % 2 = 1 then [rdi] else [] := ⟨_, rfl⟩
  have padLen : pad.length = (args.length - 6) % 2 := by rw [hpad]; split <;> simp <;> omega
  have padSp : rsp ∉ pad := by rw [hpad]; split <;> decide
  obtain ⟨z, hz⟩ : ∃ z, z = (saved n g ++ pad).length := ⟨_, rfl⟩
  have zIs : z = (saved n g).length + (args.length - 6) % 2 := by rw [hz, List.length_append, padLen]
  obtain ⟨m, hm⟩ : ∃ m, m = args.length - 6 := ⟨_, rfl⟩
  have extraIs : (saved n g).length + extra args = z + m := by unfold extra; dsimp only; omega
  have moreLen : (args.drop 6).reverse.length = m := by rw [List.length_reverse, List.length_drop, hm]
  obtain ⟨r₁, sp₁, there₁, w₁, l₁⟩ := pushes_right (saved n g ++ pad) (by rw [List.mem_append]; exact fun h => h.elim nosp padSp) s (by omega)
  have code_ : before n g args = (saved n g ++ pad).map .push ++ (pushes n g z (args.drop 6).reverse ++ argCode (z + m) n g (args.take 6)) := by
    subst hz hm hpad; rfl
  rw [← hz] at sp₁ there₁ w₁
  let s₁ := asChip.run s ((saved n g ++ pad).map .push)
  have at₁ : s₁.1.r rsp + BitVec.ofNat 64 (8 * z) = s.1.r rsp := by rw [sp₁]; exact BitVec.sub_add_cancel ..
  have has₁ : Has n w (s.1.r rsp) xs s₁ := has.same (fun i hi => r₁ _ (param_plain i (by omega))) fun a ha =>
    asChip.run_other fun h => above_below (z := 0) (by omega) (BitVec.add_zero _) (by omega) ha (w₁ a h)
  have got₁ : HasGot n gs g s₁.1 := fun k hk => (r₁ _ (work_own _ few k (by omega)).1).trans (got k hk)
  -- The numbers that there are no registers for.
  obtain ⟨on₂, k₂, sp₂, there₂, w₂, l₂⟩ := pushing few (args.drop 6).reverse s₁ (by rw [moreLen]; omega) at₁ lt
    (by simp only [List.all_reverse, List.all_eq_true]; exact fun a ha => ok a (List.mem_of_mem_drop ha)) has₁ got₁
  rw [moreLen] at sp₂ there₂ w₂
  rw [List.reverse_reverse] at there₂
  let s₂ := asChip.run s₁ (pushes n g z (args.drop 6).reverse)
  have sp₂' : s₂.1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * (z + m)) := by
    refine sp₂.trans ?_
    rw [sp₁, sub_sub]; congr 2; omega
  have at₂ : s₂.1.r rsp + BitVec.ofNat 64 (8 * (z + m)) = s.1.r rsp := by rw [sp₂']; exact BitVec.sub_add_cancel ..
  have has₂ : Has n w (s.1.r rsp) xs s₂ := has₁.same (fun i hi => k₂ _ (param_plain i (by omega)) (by rw [rank_param _ few i hi]; omega)) fun a ha =>
    asChip.run_other fun h => above_below (by omega) at₁ (by omega) ha (w₂ a h)
  have got₂ : HasGot n gs g s₂.1 := fun k hk => (k₂ _ (work_own _ few k (by omega)).1 (by rw [rank_work _ few k (by omega)]; omega)).trans (got₁ k hk)
  -- And the ones that go in registers.
  obtain ⟨on₃, v₃, k₃, w₃, l₃⟩ := arg_right few (args.take 6) s₂ (by omega) at₂ lt len6 (by simp only [List.all_eq_true]; exact fun a ha => ok a (List.mem_of_mem_take ha)) has₂ got₂
  have all : asChip.run s (before n g args) = asChip.run s₂ (argCode (z + m) n g (args.take 6)) := by rw [code_, asChip.run_append, asChip.run_append]
  dsimp only
  rw [extraIs, all, code_]
  have spEnd := (k₃ rsp (.inl rfl))
  have low₂ {a : Word} (h : 0 < depth (s₁.1.r rsp) a ∧ depth (s₁.1.r rsp) a ≤ 8 * m) := deeper sp₁ (by omega) h
  have low₃ {a : Word} (h : 0 < depth (s₂.1.r rsp) a ∧ depth (s₂.1.r rsp) a ≤ 8 * spill (args.take 6)) := deeper sp₂' (by omega) h
  refine ⟨?_, fun i hi h6 => ?_, spEnd.trans sp₂', fun q hq => ?_, fun a h => ?_, fun a h => ?_, ?_, ?_⟩
  · rw [asChip.goes_append, asChip.goes_append]
    exact ⟨onward_goes (fun i hi => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi; trivial) _, on₂, on₃⟩
  · rw [v₃ i (by rw [List.length_take]; omega), List.getElem_take]
  · have ne : q ≠ rsp := by rintro rfl; revert hq; decide
    have r0 : ∀ n ≤ 6, ∀ q ∈ theirs, rank n q = 0 := by decide
    exact (k₃ q (.inr hq)).trans ((k₂ q ne (by rw [r0 _ few q hq]; omega)).trans (r₁ q ne))
  · rw [asChip.stores_append, asChip.stores_append] at h
    rcases h with h | h | h
    · have := w₁ a h; omega
    · have := low₂ (w₂ a h); omega
    · have := low₃ (w₃ a h); omega
  · rw [asChip.looks_append, asChip.looks_append] at h
    rcases h with h | h | h
    · exact (l₁ a h).elim
    · exact .inr (l₂ a h)
    · exact (l₃ a h).imp (fun h => by have := low₃ h; omega) id
  · rw [show (saved n g ++ pad).reverse.map s.1.r = pad.reverse.map s.1.r ++ (saved n g).reverse.map s.1.r by rw [List.reverse_append, List.map_append], Stacked.append] at there₁
    have there := there₁.2
    rw [List.length_map, List.length_reverse, padLen, sub_add _ (by omega), show 8 * z - 8 * ((args.length - 6) % 2) = 8 * (saved n g).length by omega] at there
    refine Stacked.same there (fun a ha => ?_) (by simp only [List.length_map, List.length_reverse]; omega)
    simp only [List.length_map, List.length_reverse] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha
    exact (asChip.run_other fun h => by have := low₃ (w₃ a h); omega).trans (asChip.run_other fun h => by have := low₂ (w₂ a h); omega)
  · rw [spEnd, show s₂.1.r rsp = _ from sp₂]
    refine Stacked.same there₂ (fun a ha => asChip.run_other fun h => ?_) (by simp only [List.length_map, List.length_drop]; omega)
    simp only [List.length_map, List.length_drop, ← hm] at ha
    rw [← sp₂] at ha
    exact above_below (z := 0) (w := m) (by omega) (BitVec.add_zero _) (by omega) ha (w₃ a h)

theorem behind_right {n g kept : Nat} {args : List Num} {s : Core × Mem 64} {sp : Word} {c : Core} (few : n ≤ 6) (lt0 : g < limits.room n) (few' : args.length ≤ mostArgs) (lt : g + kept ≤ limits.room n)
    (at_ : s.1.r rsp = sp - BitVec.ofNat 64 (8 * ((saved n g).length + extra args))) (there : Saved n g s.2 sp c) :
    let t := asChip.run s (behind n g args kept)
    asChip.Goes s (behind n g args kept) ∧ (∀ a, ¬ asChip.Stores s (behind n g args kept) a) ∧
      (∀ a, asChip.Looks s (behind n g args kept) a → 0 < depth sp a ∧ depth sp a ≤ 8 * ((saved n g).length + extra args)) ∧ t.1.r rsp = sp ∧
      (∀ i < n, t.1.r (param i) = c.r (param i)) ∧ (∀ k < g, t.1.r (work n k) = c.r (work n k)) ∧
      (1 ≤ kept → t.1.r (work n g) = s.1.r rax) ∧ (2 ≤ kept → t.1.r (work n (g + 1)) = s.1.r rdx) ∧ ∀ q ∈ theirs, t.1.r q = s.1.r q := by
  obtain ⟨p13, -, nosp, noTheirs, paramIn, workIn, workOut⟩ := saved_facts n few g lt0
  have extraLe : extra args ≤ 128 := by have : args.length ≤ 128 := few'; unfold extra; dsimp only; omega
  obtain ⟨q₁, a₁, a₁', o₁⟩ := keep_right few kept lt s
  -- Forget the numbers that were on the stack for the call.
  have forget (u : Core × Mem 64) : let is := if extra args = 0 then [] else [Instr.addNum rsp (BitVec.ofNat 32 (8 * extra args))]
      asChip.Goes u is ∧ (∀ a, ¬ asChip.Stores u is a) ∧ (∀ a, ¬ asChip.Looks u is a) ∧ (asChip.run u is).2 = u.2 ∧ (asChip.run u is).1.r rsp = u.1.r rsp + BitVec.ofNat 64 (8 * extra args) ∧
        ∀ q, q ≠ rsp → (asChip.run u is).1.r q = u.1.r q := by
    dsimp only; split
    · next h => rw [h]; exact ⟨trivial, fun _ => id, fun _ => id, rfl, (BitVec.add_zero _).symm, fun _ _ => rfl⟩
    · exact ⟨⟨⟨trivial, rfl⟩, trivial⟩, fun _ h => h.elim id id, fun _ h => h.elim id id, rfl, (set_same u.1 rsp (u.1.r rsp + _)).trans (by rw [short_right (by omega)]), fun q h => set_other _ _ h⟩
  obtain ⟨g₃, w₃, l₃, m₃, sp₃, o₃⟩ := forget (asChip.run s (keep n g kept))
  obtain ⟨up, hup⟩ : ∃ up, up = if extra args = 0 then [] else [Instr.addNum rsp (BitVec.ofNat 32 (8 * extra args))] := ⟨_, rfl⟩
  dsimp only at g₃ w₃ l₃ m₃ sp₃ o₃
  rw [← hup] at g₃ w₃ l₃ m₃ sp₃ o₃
  have code_ : behind n g args kept = keep n g kept ++ (up ++ (saved n g).reverse.map .pop) := by rw [behind, ← hup, List.append_assoc]
  let u := asChip.run (asChip.run s (keep n g kept)) up
  have sp₁ : u.1.r rsp = sp - BitVec.ofNat 64 (8 * (saved n g).length) := by
    refine sp₃.trans ?_
    rw [show (asChip.run s (keep n g kept)).1.r rsp = _ from q₁.sp.trans at_, sub_add _ (by omega)]; congr 2; omega
  have m₁ : u.2 = s.2 := m₃.trans q₁.mem
  obtain ⟨m₂, sp₂, r₂, o₂, l₂, w₂⟩ := pops_right (saved n g).reverse (by simpa using nosp) u c.r (by rw [m₁, sp₁]; exact there)
    (by simp only [List.length_reverse]; omega)
  simp only [List.length_reverse, List.mem_reverse] at sp₂ r₂ o₂ l₂
  have all : asChip.run s (behind n g args kept) = asChip.run u ((saved n g).reverse.map .pop) := by rw [code_, asChip.run_append, asChip.run_append]
  have out (k : Nat) (hk : k < limits.room n) (le : g ≤ k) : (asChip.run s (behind n g args kept)).1.r (work n k) = (asChip.run s (keep n g kept)).1.r (work n k) := by
    rw [all]; exact (o₂ _ (workOut k hk le) (work_own n few k hk).1).trans (o₃ _ (work_own n few k hk).1)
  refine ⟨?_, fun a h => ?_, fun a h => ?_, ?_, fun i hi => ?_, fun k hk => ?_, fun h => ?_, fun h => ?_, fun q hq => ?_⟩
  · rw [code_, asChip.goes_append, asChip.goes_append]; exact ⟨q₁.goes, g₃, onward_goes (by simp [Onward]) _⟩
  · rw [code_, asChip.stores_append, asChip.stores_append] at h
    exact h.elim (q₁.stores a) fun h => h.elim (w₃ a) (w₂ a)
  · rw [code_, asChip.looks_append, asChip.looks_append] at h
    refine h.elim (fun h => (q₁.looks a h).elim) fun h => h.elim (fun h => (l₃ a h).elim) fun h => ?_
    have h := l₂ a h
    rw [sp₁, row_depth (Nat.le_refl _) (by omega)] at h; omega
  · rw [all, sp₂, sp₁]; exact BitVec.sub_add_cancel ..
  · rw [all]; exact r₂ _ (paramIn i hi)
  · rw [all]; exact r₂ _ (workIn k hk)
  · rw [out g lt0 (Nat.le_refl _)]; exact a₁ h
  · rw [out (g + 1) (by omega) (by omega)]; exact a₁' h
  · have ne : q ≠ rsp := by rintro rfl; revert hq; decide
    rw [all]
    exact (o₂ q (noTheirs q hq) ne).trans ((o₃ q ne).trans (q₁.kept q hq))

abbrev around : Around numbers calls where
  before := before
  behind := behind
  down n g args := 8 * ((saved n g).length + extra args)
  over _ _ args := 8 * spill (args.take 6)
  hold n g := 8 * (saved n g).length
  Saved := Saved
  level_is _ := trivial
  down_even {n g args} few lt _ := by
    have := (saved_length _ few _ lt).2
    show (8 * ((saved n g).length + extra args) + 8) % 16 = 0; unfold extra; dsimp only; omega
  down_hold {n g args} _ _ _ := by show 8 * (saved n g).length + 8 * (args.length - 6) ≤ 8 * ((saved n g).length + extra args); unfold extra; dsimp only; omega
  down_small {n g args} few lt few' := by
    have p13 := (saved_length _ few _ lt).1
    have p128 : args.length ≤ 128 := few'
    have k6 : spill (args.take 6) ≤ 6 := by rw [spill, List.length_take]; split <;> omega
    show 8 * ((saved n g).length + extra args) + 8 * spill (args.take 6) ≤ 4096; unfold extra; dsimp only; omega
  saved_same few lt there same := Stacked.same there (fun a ha => by
    have p13 := (saved_length _ few _ lt).1
    simp only [List.length_map, List.length_reverse] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha
    exact same a (by omega) (by omega)) (by have p13 := (saved_length _ few _ lt).1; simp only [List.length_map, List.length_reverse]; omega)
  before_right few near lt few' ok has got _ := before_right few near lt few' ok has got
  behind_right few lt0 few' _ lt at_ _ there := by
    obtain ⟨a, b, c, d, e, f, g, h, i⟩ := behind_right few lt0 few' lt at_ there
    exact ⟨a, b, c, d, e, f, g, h, nofun, fun q hq _ => i q hq⟩

/-! ## Jumps -/

/-- How far it is from byte `from_` of the code to byte `to`. That can be backwards. -/
def far (to from_ : Nat) : BitVec 32 := BitVec.ofNat 32 (to + 2 ^ 32 - from_)

/-- Only the way between them counts. -/
theorem far_moved (a to from_ : Nat) : far (a + to) (a + from_ + 5) = far to (from_ + 5) := by unfold far; congr 1; omega

/-- That's where the core goes on. -/
theorem far_right (place : Word) {to from_ : Nat} (ht : to < 2 ^ 31) (hf : from_ < 2 ^ 31) :
    place + BitVec.ofNat 64 from_ + (far to from_).signExtend 64 = place + BitVec.ofNat 64 to := by
  rw [BitVec.add_assoc]; congr 1
  have fn : (far to from_).toNat = (to + 2 ^ 32 - from_) % 2 ^ 32 := BitVec.toNat_ofNat ..
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide, fn]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fn]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- If the answer is no, skip so many bytes. -/
def skip (same : Bool) (by_ : Nat) : Instr := if same then .jne (BitVec.ofNat 32 by_) else .jae (BitVec.ofNat 32 by_)

/-! ## Answering -/

/-- Put the numbers of the answer where they go: `rax`, and `rdx` for a second one. -/
def answerCode (n g : Nat) : List Num → List Instr
  | [a] => code 0 n a g ++ copy rax (reg n a g)
  | [a, .arg 1] => code 0 n a g ++ copy rax (reg n a g) ++ [.mov rdx rsi]
  | [a, .lit v] => code 0 n a g ++ copy rax (reg n a g) ++ [.num rdx (BitVec.ofNat 32 v)]
  | [a, b] => argCode 0 n g [a, b] ++ [.mov rax rdi, .mov rdx rsi]
  | _ => []

theorem both_there (s : Core × Mem 64) : (asChip.run s [.mov rax rdi, .mov rdx rsi]).1.r rax = s.1.r rdi ∧ (asChip.run s [.mov rax rdi, .mov rdx rsi]).1.r rdx = s.1.r rsi := by
  constructor <;> simp [Chip.run, Core.exec, Core.set]

theorem answer_right {n w : Nat} {xs : List Word} (few : n ≤ 6) (near : w ≤ 256) {gs : List (Got 64)} {g : Nat} (answer : List Num) (s : Core × Mem 64) (le : g ≤ limits.room n)
    (ok : answerOk limits n w g answer = true) (has : Has n w (s.1.r rsp) xs s) (got : HasGot n gs g s.1) :
    let t := asChip.run s (answerCode n g answer)
    asChip.Peeks (row (s.1.r rsp) (8 * w)) s (answerCode n g answer) ∧ ∀ i (h : i < answer.length), t.1.r (result i) = answer[i].eval xs gs := by
  have one {a : Num} (oka : a.ok limits n w g (limits.room n - g) = true) :
      asChip.Peeks (row (s.1.r rsp) (8 * w)) s (code 0 n a g ++ copy rax (reg n a g)) ∧ (asChip.run s (code 0 n a g ++ copy rax (reg n a g))).1.r rax = a.eval xs gs ∧
        (asChip.run s (code 0 n a g ++ copy rax (reg n a g))).1.r rsi = s.1.r rsi := by
    obtain ⟨q, v, -, k⟩ := code_right few a g (limits.room n - g) s (z := 0) (by omega) (BitVec.add_zero _) le (Nat.le_refl _) (by omega) oka has got
    obtain ⟨qc, c1, c2⟩ := copy_right (a := reg n a g) (by decide : Own rax) (asChip.run s (code 0 n a g))
    refine ⟨q.append qc.peeks, ?_, ?_⟩
    · rw [asChip.run_append]; exact c1.trans v
    · rw [asChip.run_append]; exact (c2 rsi (by decide)).trans (k rsi (by rw [(rank_first _ few).2]; omega))
  match answer, ok with
  | [a], ok =>
    obtain ⟨q, v, -⟩ := one ok
    refine ⟨q, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact v
  | [a, b], ok =>
    by_cases hb : b = .arg 1
    · subst hb
      simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨q, v, k⟩ := one ok.1
      refine ⟨q.append ((quiet_one (by decide : Own rdx)).calm _).peeks, fun i hi => ?_⟩
      · rw [answerCode, asChip.run_append]
        match i, hi with
        | 0, _ => exact (set_other _ _ (by decide)).trans v
        | 1, _ => exact (set_same ..).trans (k.trans (has.regs 1 ok.2))
    · by_cases hl : ∃ v, b = .lit v
      · obtain ⟨v, rfl⟩ := hl
        simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨q, w, -⟩ := one ok.1
        refine ⟨q.append ((quiet_one (by decide : Own rdx)).calm _).peeks, fun i hi => ?_⟩
        · rw [answerCode, asChip.run_append]
          match i, hi with
          | 0, _ => exact (set_other _ _ (by decide)).trans w
          | 1, _ => exact (set_same ..).trans (by have := ok.2; apply BitVec.eq_of_toNat_eq; simp [Num.eval, limits] at *; omega)
      have code_ : answerCode n g [a, b] = argCode 0 n g [a, b] ++ [.mov rax rdi, .mov rdx rsi] := by
        unfold answerCode; split <;> first | rfl | (rename_i h; simp at h; done) | (rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim) | skip
        all_goals simp_all
      have ok : g < limits.room n ∧ a.ok limits n w g (limits.room n - g - 1) = true ∧
          b.ok limits n w g (limits.room n - g - 1) = true := by
        unfold answerOk at ok
        split at ok
        · rename_i h; simp at h
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hl ⟨_, h.2⟩).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ⟨ok.1.1, ok.1.2, ok.2⟩
        · rename_i h; cases h
        · cases ok
      obtain ⟨q, va, vb⟩ := pair_right few a b s (z := 0) (by omega) (BitVec.add_zero _) ok.1 ok.2.1 ok.2.2 has got
      refine ⟨?_, fun i hi => ?_⟩
      · rw [code_]
        exact q.append (((quiet_one (i := .mov rax rdi) (by decide)).calm _).append ((quiet_one (i := .mov rdx rsi) (by decide)).calm _)).peeks
      · rw [code_, asChip.run_append]
        match i, hi with
        | 0, _ => exact (both_there _).1.trans va
        | 1, _ => exact (both_there _).2.trans vb
  | [], _ => exact ⟨Chip.calm_nil.peeks, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | _ :: _ :: _ :: _, ok => simp [answerOk] at ok

/-! ## All of it -/

/-- There's always a register to work in, because `rax` never has a number of the argument. -/
theorem room_some (n : Nat) : 0 < limits.room n := List.length_pos_of_mem (a := rax) (List.mem_filter.2 ⟨.head _, by
  have : rax ∉ params := by decide
  simpa using fun h => this (List.mem_of_mem_take h)⟩)

/-- x86-64, with all that the compiler needs of it. -/
abbrev pieces : Pieces where
  toNumbers  := numbers
  calls      := calls
  around     := around
  Compared c v w := c.flags = .ofSub v w
  compare    := .cmp
  compareWith a v := if v < 2 ^ 31 then some (.cmpNum a (BitVec.ofNat 32 v)) else none
  skip       := skip
  skipLength := 6
  jump to at_ := .jmp (far to (at_ + 5))
  call to at_ := .call (far to (at_ + 5))
  callLength := 5
  ret        := .ret
  reach      := 2 ^ 31
  answerCode := answerCode
  args_is    := rfl
  above_is   := rfl
  above_le   := by decide
  stay_le    := by decide
  stay_room n := room_some n
  args_le    := by decide
  argument_is _ _ := rfl
  result_own | 0 => by decide | _ + 1 => (by decide : Own rdx)
  few_link _ _ := nofun
  reach_le   := Nat.le_refl _
  compare_right _ _ := ⟨quiet_one trivial, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  compares_right h := by simp only [decide_eq_true_eq] at h; simp only [ite_eq_left h, Option.isSome_some]
  compareWith_right h _ _ := by
    obtain ⟨small, e⟩ := Option.ite_none_right_eq_some.1 h; cases e
    exact ⟨quiet_one trivial, fun c _ => ⟨by show Flags.ofSub _ _ = _; rw [short_right small], fun _ => rfl⟩⟩
  skip_length same _ := by cases same <;> rfl
  skip_right {same k c v w} small _ fl := by
    have add : c.pc + BitVec.ofNat 64 6 + (BitVec.ofNat 32 k).signExtend 64 = c.pc + BitVec.ofNat 64 (6 + k) := by
      rw [short_right small, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fl : c.flags = .ofSub v w := fl
    refine ⟨by cases same <;> (show _ ≠ none; rw [fl]; nofun), fun a => by cases same <;> exact ⟨id, id⟩, fun m => ?_⟩
    cases same <;> simp only [skip, Core.exec, fl, Flags.ofSub, Option.some.injEq, Bool.false_eq_true, ite_true, ite_false]
    all_goals
      refine ⟨by trivial, ?_, fun q => ?_, fun h => ?_, fun h => ?_⟩
      · split <;> rfl
      · split <;> rfl
      · simp only [h, decide_true, ite_true]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact add
  jump_right {to at_ place c} ht hf _ _ pc := ⟨trivial, fun _ => ⟨id, id⟩, fun m => ⟨rfl, rfl, fun _ => rfl, by
    have pc : c.pc = _ := pc
    show c.pc + BitVec.ofNat 64 5 + (far to (at_ + 5)).signExtend 64 = _
    rw [pc, BitVec.add_assoc place, ← BitVec.ofNat_add]; exact far_right place ht hf⟩⟩
  jump_moved a to at_ := congrArg _ (far_moved a ..)
  call_moved a to at_ := congrArg _ (far_moved a ..)
  call_length _ _ := rfl
  call_right {to at_ place c} ht hf _ _ pc := ⟨trivial, fun _ => id, fun _ h => h, fun m => by
    have pc : c.pc = _ := pc
    have next : c.pc + BitVec.ofNat 64 5 = place + BitVec.ofNat 64 (at_ + 5) := by rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨set_same c rsp (c.r rsp - 8), fun q hq _ => set_other _ _ ?_, ?_, ?_⟩
    · rintro rfl; exact hq.elim (fun h => h.1 rfl) (by decide)
    · show c.pc + BitVec.ofNat 64 5 + (far to (at_ + 5)).signExtend 64 = _
      rw [next]; exact far_right place ht hf
    · show wordAt (putWord m (c.r rsp - 8) (c.pc + BitVec.ofNat 64 5)) _ = _
      rw [show (Core.exec c m (.call (far to (at_ + 5)))).1.r rsp = c.r rsp - 8 from set_same c rsp _, wordAt_putWord]; exact next⟩
  ret_right {c m back} home := ⟨trivial, fun _ h => h, fun _ => id, home, rfl, set_same c rsp (c.r rsp + 8), fun q hq => set_other _ _ (by
    rintro rfl; exact hq.elim (fun h => h.1 rfl) (by decide))⟩
  answer_right few near _ le ok has got := answer_right few near _ _ le ok has got

end LeanLean.X86
