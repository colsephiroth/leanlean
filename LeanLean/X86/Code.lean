import LeanLean.X86.Straight
import LeanLean.Code

/-! # Layer 5: what `Code.lean` needs of x86-64

Here are the instructions that x86-64 uses for each of the small things that the compiler does, and the proofs that they do them. The compiler itself, and the proof that it's right, are
in `Code.lean`. -/

namespace LeanLean.X86
open Compile

/-! ## Registers -/

/-- The registers to work in, for an argument of `n` numbers: the ones that a function may change, apart from the argument's. There are seven of them for one or two
numbers, and three for six. -/
def free (n : Nat) : List Reg := [rax, rcx, rdx, 8, 9, 10, 11].filter fun q => q ∉ params.take n

/-- Number `d` of those. -/
def work (n d : Nat) : Reg := (free n)[d]?.getD rax

/-- An argument has at most six numbers in registers, and an answer two. `mov` has room for 32 bits. So have `load` and `store`, but there the highest bit is
for going back. -/
abbrev limits : Limits := { args := 6, number := 2 ^ 32, offset := 2 ^ 31, wide := (· < 2 ^ 31), room := fun n => (free n).length }

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work n d`. -/
def rank (n : Nat) (q : Reg) : Nat := (free n).idxOf? q |>.elim 0 (· + 1)

/-- A function may use this register for itself. -/
def Own (q : Reg) : Prop := q ≠ rsp ∧ q ∉ theirs
instance (q : Reg) : Decidable (Own q) := by unfold Own; infer_instance

theorem rank_work : ∀ n ≤ 6, ∀ d < limits.room n, rank n (work n d) = d + 1 := by decide
theorem rank_param : ∀ n ≤ 6, ∀ i < n, rank n (param i) = 0 := by decide
theorem work_own : ∀ n ≤ 6, ∀ d < limits.room n, Own (work n d) := by decide
theorem param_own : ∀ i < 6, Own (param i) := by decide
theorem param_ne : ∀ i < 6, ∀ j < 6, i ≠ j → param i ≠ param j := by decide

/-! ## Numbers -/

/-- Copy a register, unless it's the same one. -/
def copy (d s : Reg) : List Instr := if d = s then [] else [.mov d s]

/-- `add` puts the answer where its first number was, so that one is copied to the right place first. -/
def add (d a b : Reg) : List Instr := copy d a ++ [.add d b]
def sub (d a b : Reg) : List Instr := copy d a ++ [.sub d b]

/-- What it takes to be quiet, one instruction at a time. -/
theorem quiet_one {i : Instr} (h : match i with | .mov d _ | .num d _ | .add d _ | .sub d _ | .low d _ => Own d | .cmp .. => True | _ => False) : asChip.Quiet i := by
  have keep {c : Core} {d q : Reg} {v : Word} (h : Own d) (hq : q ∈ theirs) : (c.set d v).r q = c.r q := set_other _ _ (by rintro rfl; exact h.2 hq)
  have sp {c : Core} {d : Reg} {v : Word} (h : Own d) : (c.set d v).r rsp = c.r rsp := set_other _ _ h.1.symm
  cases i <;> first
    | exact h.elim
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => sp h, fun _ _ _ hq => keep h hq⟩, fun _ _ => id, fun _ _ => id⟩
    | exact ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id, fun _ _ => id⟩

theorem makes_one {i : Instr} {s : Core × Mem 64} {d : Reg} {v : Word} (q : asChip.Quiet i) (h : (s.1.exec s.2 i).1.r = (s.1.set d v).r) : asChip.Makes [i] s d v where
  quiet j hj := by cases List.mem_singleton.1 hj; exact q
  has := (congrFun h d).trans (set_same ..)
  same p hp := (congrFun h p).trans (set_other _ _ hp)

theorem copy_right {d a : Reg} (own : Own d) (s : Core × Mem 64) : asChip.Makes (copy d a) s d (s.1.r a) := by
  unfold copy; split
  · subst d; exact ⟨nofun, rfl, fun _ _ => rfl⟩
  · exact makes_one (quiet_one own) rfl

/-- First a copy, then one instruction on it. -/
theorem copy_then {d a : Reg} {i : Instr} (own : Own d) (s : Core × Mem 64) (q : asChip.Quiet i) {f : Core → Word}
    (does : ∀ t : Core × Mem 64, (t.1.exec t.2 i).1.r = (t.1.set d (f t.1)).r) {v : Word}
    (is : ∀ c : Core, c.r d = s.1.r a → (∀ p, p ≠ d → c.r p = s.1.r p) → f c = v) : asChip.Makes (copy d a ++ [i]) s d v := by
  obtain ⟨q₁, h₁, k₁⟩ := copy_right (a := a) own s
  obtain ⟨q₂, h₂, k₂⟩ := makes_one (s := asChip.run s (copy d a)) q (does _)
  refine ⟨fun j hj => (List.mem_append.1 hj).elim (q₁ j) (q₂ j), ?_, fun p hp => ?_⟩
  · rw [asChip.run_append]; exact h₂.trans (is _ h₁ k₁)
  · rw [asChip.run_append]; exact (k₂ p hp).trans (k₁ p hp)

theorem add_right {d a b : Reg} (own : Own d) (ne : b ≠ d) (s : Core × Mem 64) : asChip.Makes (add d a b) s d (s.1.r a + s.1.r b) :=
  copy_then own s (quiet_one own) (f := fun c => c.r d + c.r b) (fun _ => rfl) fun _ h k => by rw [h, k b ne]
theorem sub_right {d a b : Reg} (own : Own d) (ne : b ≠ d) (s : Core × Mem 64) : asChip.Makes (sub d a b) s d (s.1.r a - s.1.r b) :=
  copy_then own s (quiet_one own) (f := fun c => c.r d - c.r b) (fun _ => rfl) fun _ h k => by rw [h, k b ne]

theorem short_right {k : Nat} (h : k < 2 ^ 31) : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem set_plain {i : Instr} {d : Reg} (own : Own d) (does : ∀ c m, ∃ v, (Core.exec c m i).1.r = (c.set d v).r)
    (pc : ∀ c m, (Core.exec c m i).1.pc = c.pc + BitVec.ofNat 64 i.bytes.length) : asChip.Plain i := by
  refine ⟨fun _ => trivial, pc, fun c m => ?_, fun c m q hq => ?_⟩ <;> obtain ⟨v, h⟩ := does c m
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
  add    := add
  sub    := sub
  low d a := [.low d a]
  load d b i := .load d b (BitVec.ofNat 32 i)
  store b i v := .store b (BitVec.ofNat 32 i) v
  loadWord d b i := .loadWord d b (BitVec.ofNat 32 i)
  storeWord b i v := .storeWord b (BitVec.ofNat 32 i) v
  rank_work  := rank_work
  rank_param := rank_param
  work_own   := work_own
  param_own  := param_own
  param_ne   := param_ne
  number_le  := by decide
  num_right {d v} own small s := makes_one (quiet_one own) (congrArg (fun w => (s.1.set d w).r) (by apply BitVec.eq_of_toNat_eq; simp at small ⊢; omega))
  move_right := copy_right
  add_right  := add_right
  sub_right  := sub_right
  low_right own _ := makes_one (quiet_one own) rfl
  load_right {d b i} own _ near := ⟨set_plain own (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near], fun c m => by
      have := short_right near
      exact ⟨(set_same ..).trans (by rw [this]), fun q hq => set_other _ _ hq⟩⟩
  store_right {b i v} _ near := ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id,
    fun c a => by show a = _ + _ ↔ _; rw [short_right near], fun c m => ⟨fun _ => rfl, by
      show (fun a => if a = _ + _ then _ else _) = _; rw [short_right near]⟩⟩
  loadWord_right {d b i} own _ near := ⟨set_plain own (fun _ _ => ⟨_, rfl⟩) fun _ _ => rfl, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [short_right (of_decide_eq_true near)], fun c m => by
      have := short_right (of_decide_eq_true near)
      exact ⟨(set_same ..).trans (by rw [this]), fun q hq => set_other _ _ hq⟩⟩
  storeWord_right {b i v} _ near := ⟨⟨fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ => id,
    fun c a => by show row (_ + _) 8 a ↔ _; rw [short_right (of_decide_eq_true near)], fun c m => ⟨fun _ => rfl, by
      show putWord _ (_ + _) _ = _; rw [short_right (of_decide_eq_true near)]⟩⟩

/-! What `Code.lean` proves about numbers, in the words of this chip. -/

abbrev code (n : Nat) (e : Num) (d : Nat) : List Instr := numbers.code n e d
abbrev reg (n : Nat) (e : Num) (d : Nat) : Reg := numbers.reg n e d
abbrev Has (xs : List Word) (c : Core) : Prop := numbers.Has xs c
abbrev HasGot (n : Nat) (gs : List (Got 64)) (g : Nat) (c : Core) : Prop := numbers.HasGot n gs g c

theorem Has.keep {xs : List Word} (few : xs.length ≤ 6) {c c' : Core} {d : Nat} (has : Has xs c) (same : ∀ q, rank xs.length q ≤ d → c'.r q = c.r q) : Has xs c' :=
  Numbers.Has.keep (N := numbers) few has same
theorem HasGot.keep {n : Nat} (few : n ≤ 6) {gs : List (Got 64)} {g d : Nat} (le : g ≤ limits.room n) (le' : g ≤ d) {c c' : Core} (got : HasGot n gs g c)
    (same : ∀ q, rank n q ≤ d → c'.r q = c.r q) : HasGot n gs g c' := Numbers.HasGot.keep (N := numbers) few le le' got same
theorem rank_ne {n d : Nat} (few : n ≤ 6) (hd : d < limits.room n) {q : Reg} (hq : rank n q ≤ d) : q ≠ work n d := Numbers.rank_ne (N := numbers) few hd hq
theorem code_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem 64)
    (le : g ≤ limits.room xs.length) (lo : g ≤ d) (hi : 0 < room → d + room ≤ limits.room xs.length) (ok : e.ok limits xs.length g room = true)
    (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ code xs.length e d, asChip.Quiet i) ∧ (asChip.run s (code xs.length e d)).1.r (reg xs.length e d) = e.eval xs gs ∧ rank xs.length (reg xs.length e d) ≤ d + 1 ∧
      ∀ q, rank xs.length q ≤ d → (asChip.run s (code xs.length e d)).1.r q = s.1.r q := Numbers.code_right (N := numbers) few e d room s le lo hi ok has got

/-! ## Around a call -/

/-- What has to survive a call: the argument, and everything that the function got so far. Any function may use those registers for itself. There's
always an odd number of them, so `rdi` may be in there twice. That's how `rsp` ends up at a multiple of 16, as Linux wants it at a call. -/
def saved (n g : Nat) : List Reg :=
  params.take (max n 2) ++ (List.range g).map (work n) ++ if (max n 2 + g) % 2 = 0 then [rdi] else []

/-- Work out some numbers, and put each of them on the stack. -/
def pushes (n g : Nat) (args : List Num) : List Instr := args.flatMap fun a => code n a g ++ [.push (reg n a g)]

/-- Put the numbers for another function where it looks for them. With two, the second one is worked out before the first one goes to `rdi`, because it may
need what's in there. With more than two, they all go over the stack: the registers where they have to go may be in use until the last one is worked out. -/
def argCode (n g : Nat) : List Num → List Instr
  | [] => []
  | [a] => code n a g ++ copy rdi (reg n a g)
  | [a, b] => code n a g ++ copy (work n g) (reg n a g) ++ code n b (g + 1) ++ copy rsi (reg n b (g + 1)) ++ copy rdi (work n g)
  | args => pushes n g args ++ (params.take args.length).reverse.map .pop

/-- How many of them go over the stack. -/
def spill (args : List Num) : Nat := if args.length ≤ 2 then 0 else args.length

/-- What comes before a call: save the registers, and get the argument ready. -/
def before (n g : Nat) (args : List Num) : List Instr := (saved n g).map .push ++ argCode n g args

/-- Put the answer in the next free registers, or as much of it as anybody needs. -/
def keep (n g kept : Nat) : List Instr := (if 2 ≤ kept then copy (work n (g + 1)) rdx else []) ++ if 1 ≤ kept then copy (work n g) rax else []

/-- What comes after a call: keep the answer, and get the others back. -/
def behind (n g kept : Nat) : List Instr := keep n g kept ++ (saved n g).reverse.map .pop

theorem rank_first : ∀ n ≤ 6, rank n rdi = 0 ∧ rank n rsi = 0 := by decide
theorem param_plain (i : Nat) (h : i < 6) : param i ≠ rsp := (param_own i h).1

/-- Two numbers go where a function looks for them. -/
theorem two_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (a b : Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (oka : a.ok limits xs.length g (limits.room xs.length - g - 1) = true) (okb : b.ok limits xs.length g (limits.room xs.length - g - 1) = true)
    (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    (∀ i ∈ argCode xs.length g [a, b], asChip.Quiet i) ∧ (asChip.run s (argCode xs.length g [a, b])).1.r rdi = a.eval xs gs ∧
      (asChip.run s (argCode xs.length g [a, b])).1.r rsi = b.eval xs gs := by
  obtain ⟨qa, va, -, ka⟩ := code_right few a g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) oka has got
  have rg := rank_work _ few g lt
  have wp := work_own _ few g lt
  obtain ⟨r0, r1⟩ := rank_first _ few
  have wr : ∀ n ≤ 6, ∀ d < limits.room n, rsi ≠ work n d := by decide
  let s₁ := asChip.run s (code xs.length a g)
  obtain ⟨qc, c1, c2⟩ := copy_right (a := reg xs.length a g) wp s₁
  let s₂ := asChip.run s₁ (copy (work xs.length g) (reg xs.length a g))
  have k₂ : ∀ q, rank xs.length q ≤ g → s₂.1.r q = s.1.r q := fun q hq => (c2 q (rank_ne few lt hq)).trans (ka q hq)
  obtain ⟨qb, vb, -, kb⟩ := code_right few b (g + 1) (limits.room xs.length - g - 1) s₂ (by omega) (by omega) (by omega) okb (has.keep few k₂) (got.keep few (by omega) (Nat.le_refl _) k₂)
  let s₃ := asChip.run s₂ (code xs.length b (g + 1))
  obtain ⟨qd, d1, d2⟩ := copy_right (a := reg xs.length b (g + 1)) (by decide : Own rsi) s₃
  let s₄ := asChip.run s₃ (copy rsi (reg xs.length b (g + 1)))
  obtain ⟨qe, e1, e2⟩ := copy_right (a := work xs.length g) (by decide : Own rdi) s₄
  have all : asChip.run s (argCode xs.length g [a, b]) = asChip.run s₄ (copy rdi (work xs.length g)) := by simp only [argCode, asChip.run_append]; rfl
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · simp only [argCode, List.mem_append] at hi
    rcases hi with (((hi | hi) | hi) | hi) | hi
    · exact qa i hi
    · exact qc i hi
    · exact qb i hi
    · exact qd i hi
    · exact qe i hi
  · rw [all]
    refine e1.trans ((d2 _ (wr _ few g lt).symm).trans ?_)
    exact (kb _ (by omega)).trans (c1.trans va)
  · rw [all]; exact (e2 rsi (by decide)).trans (d1.trans vb)

/-- Work out some numbers, and put them on the stack one after the other. -/
theorem pushing {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (ok : args.all (·.ok limits xs.length g (limits.room xs.length - g - 1)) = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1)
    (small : 8 * args.length < 2 ^ 64) :
    asChip.Goes s (pushes xs.length g args) ∧
    (∀ q, q ≠ rsp → rank xs.length q ≤ g → (asChip.run s (pushes xs.length g args)).1.r q = s.1.r q) ∧
    (asChip.run s (pushes xs.length g args)).1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * args.length) ∧
    Stacked (asChip.run s (pushes xs.length g args)).2 (s.1.r rsp - BitVec.ofNat 64 (8 * args.length)) (args.reverse.map (·.eval xs gs)) ∧
    (∀ a, asChip.Stores s (pushes xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * args.length) ∧
    ∀ a, ¬ asChip.Looks s (pushes xs.length g args) a := by
  induction args generalizing s with
  | nil => exact ⟨trivial, fun _ _ _ => rfl, (BitVec.sub_zero _).symm, trivial, fun _ h => h.elim, fun _ => id⟩
  | cons e args ih =>
    simp only [List.length_cons] at small
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨q₁, v₁, -, k₁⟩ := code_right few e g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) ok.1 has got
    let s₁ := asChip.run s (code xs.length e g)
    have sp₁ : s₁.1.r rsp = s.1.r rsp := asChip.run_sp (fun i hi => (q₁ i hi).plain) s
    have mem₁ : s₁.2 = s.2 := asChip.quiet_mem q₁ s
    let s₂ := asChip.run s₁ [.push (reg xs.length e g)]
    have r₂ (q : Reg) (h : q ≠ rsp) : s₂.1.r q = s₁.1.r q := set_other _ _ h
    have sp₂ : s₂.1.r rsp = s.1.r rsp - BitVec.ofNat 64 8 := (set_same s₁.1 rsp (s₁.1.r rsp - 8)).trans (by rw [sp₁]; rfl)
    have k₂ (q : Reg) (h : q ≠ rsp) (hq : rank xs.length q ≤ g) : s₂.1.r q = s.1.r q := (r₂ q h).trans (k₁ q hq)
    have has₂ : Has xs s₂.1 := fun i hi => (k₂ _ (param_plain i (by omega)) (by rw [rank_param _ few i hi]; omega)).trans (has i hi)
    have got₂ : HasGot xs.length gs g s₂.1 := fun k hk =>
      (k₂ _ (work_own _ few k (by omega)).1 (by rw [rank_work _ few k (by omega)]; omega)).trans (got k hk)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := ih s₂ ok.2 has₂ got₂ (by omega)
    rw [sp₂] at sp there stores
    have split : asChip.run s (pushes xs.length g (e :: args)) = asChip.run s₂ (pushes xs.length g args) := by
      simp only [pushes, List.flatMap_cons, asChip.run_append]; rfl
    have total : s.1.r rsp - BitVec.ofNat 64 8 - BitVec.ofNat 64 (8 * args.length) = s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) := by
      rw [sub_sub, List.length_cons]; congr 2; omega
    rw [total] at sp there
    have parts : pushes xs.length g (e :: args) = code xs.length e g ++ ([.push (reg xs.length e g)] ++ pushes xs.length g args) := by
      simp [pushes]
    refine ⟨?_, fun q h hq => ?_, by rw [split]; exact sp, ?_, ?_, ?_⟩
    · rw [parts, asChip.goes_append]
      exact ⟨asChip.plain_goes (fun i hi => (q₁ i hi).plain) _, ⟨trivial, rfl⟩, on⟩
    · rw [split]; exact (regs q h hq).trans (k₂ q h hq)
    · rw [split, List.reverse_cons, List.map_append, Stacked.append]
      refine ⟨there, ?_, trivial⟩
      have e' : s.1.r rsp - BitVec.ofNat 64 (8 * (e :: args).length) + BitVec.ofNat 64 (8 * (args.reverse.map (·.eval xs gs)).length) =
          s.1.r rsp - BitVec.ofNat 64 8 := by
        rw [sub_add _ (by simp; omega)]; congr 2; simp; omega
      rw [e']
      have put : wordAt s₂.2 (s.1.r rsp - BitVec.ofNat 64 8) = e.eval xs gs := by
        have := wordAt_putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg xs.length e g))
        rw [v₁, sp₁] at this; exact (show wordAt (putWord s₁.2 (s₁.1.r rsp - 8) (s₁.1.r (reg xs.length e g))) _ = _ by rw [v₁, sp₁]; exact this)
      refine (wordAt_same fun a ha => ?_).trans put
      refine asChip.run_other (s := s₂) fun h => ?_
      have h := stores a h
      have := a.isLt; have := (s.1.r rsp).isLt
      simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha h; omega
    · intro a h
      rw [parts, asChip.stores_append, asChip.stores_append] at h
      rcases h with h | h | h
      · exact (asChip.quiet_stores q₁ _ _ h).elim
      · have h : row (s₁.1.r rsp - BitVec.ofNat 64 8) 8 a := h.elim id False.elim
        rw [sp₁, row_depth (by omega) (by omega)] at h
        simp only [List.length_cons]; omega
      · have h := stores a h
        have := a.isLt; have := (s.1.r rsp).isLt
        simp only [depth, List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
    · intro a h
      rw [parts, asChip.looks_append, asChip.looks_append] at h
      rcases h with h | h | h
      · exact asChip.quiet_looks q₁ _ _ h
      · exact h.elim id id
      · exact looks a h

theorem params_take (k : Nat) (h : k ≤ 6) : rsp ∉ params.take k ∧ (∀ q ∈ params.take k, q ∉ theirs) ∧ (params.take k).length = k := by
  have a : rsp ∉ params := by decide
  have b : ∀ q ∈ params, q ∉ theirs := by decide
  exact ⟨fun h => a (List.mem_of_mem_take h), fun q h => b q (List.mem_of_mem_take h), by simp [params]; omega⟩

private theorem arg_quiet {xs : List Word} {gs : List (Got 64)} {g : Nat} {s : Core × Mem 64} {args : List Num}
    (h : ∀ i ∈ argCode xs.length g args, asChip.Quiet i) (v : ∀ i (h : i < args.length), (asChip.run s (argCode xs.length g args)).1.r (param i) = args[i].eval xs gs) :
    let t := asChip.run s (argCode xs.length g args)
    asChip.Goes s (argCode xs.length g args) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, asChip.Looks s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args :=
  ⟨asChip.plain_goes (fun i hi => (h i hi).plain) s, v, fun q hq => hq.elim (fun e => e ▸ asChip.run_sp (fun i hi => (h i hi).plain) s) (asChip.run_kept (fun i hi => (h i hi).plain) s q), fun _ h' => (asChip.quiet_stores h _ _ h').elim,
    fun _ h' => (asChip.quiet_looks h _ _ h').elim⟩

/-- The code for another function's argument works it out, and changes nothing that matters to this one. On the stack it uses only the next boxes. -/
theorem arg_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (args : List Num) (s : Core × Mem 64) (lt : g < limits.room xs.length)
    (few' : args.length ≤ 6) (ok : args.all (·.ok limits xs.length g (limits.room xs.length - g - 1)) = true) (has : Has xs s.1)
    (got : HasGot xs.length gs g s.1) :
    let t := asChip.run s (argCode xs.length g args)
    asChip.Goes s (argCode xs.length g args) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      (∀ q, q = rsp ∨ q ∈ theirs → t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args) ∧
      ∀ a, asChip.Looks s (argCode xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * spill args := by
  have quiet := @arg_quiet xs gs g s
  match args, few', ok with
  | [], _, _ => exact quiet (args := []) nofun nofun
  | [a], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨q, v, -, -⟩ := code_right few a g (limits.room xs.length - g - 1) s (by omega) (Nat.le_refl _) (by omega) ok has got
    refine quiet (args := [a]) (fun i hi => (List.mem_append.1 hi).elim (q i) ((copy_right (by decide) s).quiet i)) fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    rw [argCode, asChip.run_append]; exact (copy_right (by decide : Own rdi) _).has.trans v
  | [a, b], _, ok =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    obtain ⟨q, va, vb⟩ := two_right few a b s lt ok.1 ok.2 has got
    refine quiet (args := [a, b]) q fun i hi => ?_
    match i, hi with
    | 0, _ => exact va
    | 1, _ => exact vb
  | a :: b :: c :: more, few', ok =>
    generalize e : a :: b :: c :: more = args at few' ok ⊢
    have three : 2 < args.length := by rw [← e]; simp
    have code_ : argCode xs.length g args = pushes xs.length g args ++ (params.take args.length).reverse.map .pop := by rw [← e]; rfl
    have sp_ : spill args = args.length := ite_eq_right (by omega)
    obtain ⟨on, regs, sp, there, stores, looks⟩ := pushing few args s lt ok has got (by omega)
    obtain ⟨nosp, noth, len⟩ := params_take args.length few'
    let s₁ := asChip.run s (pushes xs.length g args)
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
    have split : asChip.run s (argCode xs.length g args) = asChip.run s₁ ((params.take args.length).reverse.map .pop) := by rw [code_, asChip.run_append]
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
      refine h.elim (fun h => (looks a h).elim) fun h => ?_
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
    (∀ i ∈ keep n g kept, asChip.Quiet i) ∧ (1 ≤ kept → (asChip.run s (keep n g kept)).1.r (work n g) = s.1.r rax) ∧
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
      refine ⟨fun i hi => ?_, fun _ => ?_, fun _ => ?_, fun q h h' => ?_⟩
      · simp only [keep, h₁, h₂, ite_true, List.mem_append] at hi
        exact hi.elim (qb i) (qc i)
      · rw [all]; exact c1.trans (b2 _ (work_ne n few _ lt1 (by omega)).symm)
      · rw [all]; exact (c2 _ ne).trans b1
      · rw [all]; exact (c2 q (h h₁)).trans (b2 q (h' h₂))
    · have code_ : keep n g kept = copy (work n g) rax := by simp only [keep, h₁, h₂, ite_true, ite_false, List.nil_append]
      obtain ⟨qc, c1, c2⟩ := copy_right (a := rax) wp s
      rw [code_]; exact ⟨qc, fun _ => c1, fun h => absurd h h₂, fun q h _ => c2 q (h h₁)⟩
  · have h₂ : ¬ 2 ≤ kept := by omega
    have code_ : keep n g kept = [] := by simp only [keep, h₁, h₂, ite_false, List.nil_append]
    rw [code_]; exact ⟨nofun, fun h => absurd h h₁, fun h => absurd h h₂, fun _ _ _ => rfl⟩


/-- What has to survive a call is right below where the stack pointer was. -/
def Saved (n g : Nat) (m : Mem 64) (sp : Word) (c : Core) : Prop := Stacked m (sp - BitVec.ofNat 64 (8 * (saved n g).length)) ((saved n g).reverse.map c.r)

theorem before_right {xs : List Word} {gs : List (Got 64)} {g : Nat} {args : List Num} {s : Core × Mem 64} (few : xs.length ≤ 6) (lt : g < limits.room xs.length)
    (few' : args.length ≤ 6) (ok : args.all (·.ok limits xs.length g (limits.room xs.length - g - 1)) = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    let t := asChip.run s (before xs.length g args)
    asChip.Goes s (before xs.length g args) ∧ (∀ i (h : i < args.length), t.1.r (param i) = args[i].eval xs gs) ∧
      t.1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * (saved xs.length g).length) ∧ (∀ q ∈ theirs, t.1.r q = s.1.r q) ∧
      (∀ a, asChip.Stores s (before xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * (saved xs.length g).length + 8 * spill args) ∧
      (∀ a, asChip.Looks s (before xs.length g args) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * (saved xs.length g).length + 8 * spill args) ∧
      Saved xs.length g t.2 (s.1.r rsp) s.1 := by
  obtain ⟨p13, -, nosp, -⟩ := saved_facts _ few g lt
  have k6 : spill args ≤ 6 := by rw [spill]; split <;> omega
  obtain ⟨r₁, sp₁, there₁, w₁, l₁⟩ := pushes_right (saved xs.length g) nosp s (by omega)
  have has₁ : Has xs (asChip.run s ((saved xs.length g).map .push)).1 := fun i hi => (r₁ _ (param_plain i (by omega))).trans (has i hi)
  have got₁ : HasGot xs.length gs g (asChip.run s ((saved xs.length g).map .push)).1 := fun k hk =>
    (r₁ _ (work_own _ few k (by omega)).1).trans (got k hk)
  obtain ⟨on₂, v₂, k₂, w₂, l₂⟩ := arg_right few args _ lt few' ok has₁ got₁
  -- Whatever goes over the stack goes right below what's saved.
  have below {a : Word} (h : 0 < depth ((asChip.run s ((saved xs.length g).map .push)).1.r rsp) a ∧ depth ((asChip.run s ((saved xs.length g).map .push)).1.r rsp) a ≤ 8 * spill args) :
      8 * (saved xs.length g).length < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * (saved xs.length g).length + 8 * spill args := by
    rw [sp₁] at h
    have := a.isLt; have := (s.1.r rsp).isLt
    simp only [depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
  have all : asChip.run s (before xs.length g args) = asChip.run (asChip.run s ((saved xs.length g).map .push)) (argCode xs.length g args) := asChip.run_append ..
  refine ⟨(asChip.goes_append ..).2 ⟨onward_goes (by simp [Onward]) _, on₂⟩, by rw [all]; exact v₂, by rw [all]; exact (k₂ rsp (.inl rfl)).trans sp₁,
    fun q hq => by rw [all]; exact (k₂ q (.inr hq)).trans (r₁ q (by rintro rfl; revert hq; decide)), fun a h => ?_, fun a h => ?_, ?_⟩
  · rcases (asChip.stores_append ..).1 h with h | h
    · have := w₁ a h; omega
    · have := below (w₂ a h); omega
  · rcases (asChip.looks_append ..).1 h with h | h
    · exact (l₁ a h).elim
    · have := below (l₂ a h); omega
  · rw [all]
    refine Stacked.same there₁ (fun a ha => asChip.run_other fun h => ?_) (by simp only [List.length_map, List.length_reverse]; omega)
    have := below (w₂ a h)
    simp only [List.length_map, List.length_reverse] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha; omega

theorem behind_right {n g kept : Nat} {s : Core × Mem 64} {sp : Word} {c : Core} (few : n ≤ 6) (lt0 : g < limits.room n) (lt : g + kept ≤ limits.room n)
    (at_ : s.1.r rsp = sp - BitVec.ofNat 64 (8 * (saved n g).length)) (there : Saved n g s.2 sp c) :
    let t := asChip.run s (behind n g kept)
    asChip.Goes s (behind n g kept) ∧ (∀ a, ¬ asChip.Stores s (behind n g kept) a) ∧
      (∀ a, asChip.Looks s (behind n g kept) a → 0 < depth sp a ∧ depth sp a ≤ 8 * (saved n g).length) ∧ t.1.r rsp = sp ∧
      (∀ i < n, t.1.r (param i) = c.r (param i)) ∧ (∀ k < g, t.1.r (work n k) = c.r (work n k)) ∧
      (1 ≤ kept → t.1.r (work n g) = s.1.r rax) ∧ (2 ≤ kept → t.1.r (work n (g + 1)) = s.1.r rdx) ∧ ∀ q ∈ theirs, t.1.r q = s.1.r q := by
  obtain ⟨p13, -, nosp, noTheirs, paramIn, workIn, workOut⟩ := saved_facts n few g lt0
  obtain ⟨q₁, a₁, a₁', o₁⟩ := keep_right few kept lt s
  have plain := fun i hi => (q₁ i hi).plain
  have sp₁ : (asChip.run s (keep n g kept)).1.r rsp = s.1.r rsp := asChip.run_sp plain s
  have m₁ : (asChip.run s (keep n g kept)).2 = s.2 := asChip.quiet_mem q₁ s
  obtain ⟨m₂, sp₂, r₂, o₂, l₂, w₂⟩ := pops_right (saved n g).reverse (by simpa using nosp) (asChip.run s (keep n g kept)) c.r (by rw [m₁, sp₁, at_]; exact there)
    (by simp only [List.length_reverse]; omega)
  simp only [List.length_reverse, List.mem_reverse] at sp₂ r₂ o₂ l₂
  have all : asChip.run s (behind n g kept) = asChip.run (asChip.run s (keep n g kept)) ((saved n g).reverse.map .pop) := asChip.run_append ..
  have out (k : Nat) (hk : k < limits.room n) (le : g ≤ k) : (asChip.run s (behind n g kept)).1.r (work n k) = (asChip.run s (keep n g kept)).1.r (work n k) := by
    rw [all]; exact o₂ _ (workOut k hk le) (work_own n few k hk).1
  refine ⟨(asChip.goes_append ..).2 ⟨asChip.plain_goes plain _, onward_goes (by simp [Onward]) _⟩, fun a h => ((asChip.stores_append ..).1 h).elim (asChip.quiet_stores q₁ _ _) (w₂ a),
    fun a h => ?_, ?_, fun i hi => by rw [all]; exact r₂ _ (paramIn i hi), fun k hk => by rw [all]; exact r₂ _ (workIn k hk),
    fun h => (out g lt0 (Nat.le_refl _)).trans (a₁ h), fun h => (out (g + 1) (by omega) (by omega)).trans (a₁' h), fun q hq => ?_⟩
  · rcases (asChip.looks_append ..).1 h with h | h
    · exact (asChip.quiet_looks q₁ _ _ h).elim
    · have h := l₂ a h
      rw [sp₁, at_, row_depth (Nat.le_refl _) (by omega)] at h; omega
  · rw [all, sp₂, sp₁, at_, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact BitVec.sub_zero _
  · rw [all]
    exact (o₂ q (noTheirs q hq) (by rintro rfl; revert hq; decide)).trans (asChip.run_kept plain s q hq)

abbrev around : Around numbers calls where
  before := before
  behind n g _ kept := behind n g kept
  down n g _ := 8 * (saved n g).length
  over _ _ args := 8 * spill args
  Saved := Saved
  down_even few lt _ := by have := (saved_length _ few _ lt).2; show (8 * _ + 8) % 16 = 0; omega
  saved_same few lt _ there same := Stacked.same there (fun a ha => by
    have p13 := (saved_length _ few _ lt).1
    simp only [List.length_map, List.length_reverse] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha
    exact same a (by omega) (by omega)) (by have p13 := (saved_length _ few _ lt).1; simp only [List.length_map, List.length_reverse]; omega)
  before_right few lt few' ok has got _ := before_right few lt few' ok has got
  behind_right few lt0 _ _ lt at_ _ there := by
    obtain ⟨a, b, c, d, e, f, g, h, i⟩ := behind_right few lt0 lt at_ there
    exact ⟨a, b, c, d, e, f, g, h, nofun, fun q hq _ => i q hq⟩

/-! ## Jumps -/

/-- How far it is from byte `from_` of the code to byte `to`. That can be backwards. -/
def far (to from_ : Nat) : BitVec 32 := BitVec.ofNat 32 (to + 2 ^ 32 - from_)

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
  | [a] => code n a g ++ copy rax (reg n a g)
  | [a, .arg 1] => code n a g ++ copy rax (reg n a g) ++ [.mov rdx rsi]
  | [a, .lit v] => code n a g ++ copy rax (reg n a g) ++ [.num rdx (BitVec.ofNat 32 v)]
  | [a, b] => argCode n g [a, b] ++ [.mov rax rdi, .mov rdx rsi]
  | _ => []

theorem both_there (s : Core × Mem 64) : (asChip.run s [.mov rax rdi, .mov rdx rsi]).1.r rax = s.1.r rdi ∧ (asChip.run s [.mov rax rdi, .mov rdx rsi]).1.r rdx = s.1.r rsi := by
  constructor <;> simp [Chip.run, Core.exec, Core.set]

theorem answer_right {xs : List Word} (few : xs.length ≤ 6) {gs : List (Got 64)} {g : Nat} (answer : List Num) (s : Core × Mem 64) (le : g ≤ limits.room xs.length)
    (ok : answerOk limits xs.length g answer = true) (has : Has xs s.1) (got : HasGot xs.length gs g s.1) :
    let t := asChip.run s (answerCode xs.length g answer)
    (∀ i ∈ answerCode xs.length g answer, asChip.Quiet i) ∧ ∀ i (h : i < answer.length), t.1.r (result i) = answer[i].eval xs gs := by
  have one {a : Num} (oka : a.ok limits xs.length g (limits.room xs.length - g) = true) :
      (∀ i ∈ code xs.length a g ++ copy rax (reg xs.length a g), asChip.Quiet i) ∧ (asChip.run s (code xs.length a g ++ copy rax (reg xs.length a g))).1.r rax = a.eval xs gs ∧
        (asChip.run s (code xs.length a g ++ copy rax (reg xs.length a g))).1.r rsi = s.1.r rsi := by
    obtain ⟨q, v, -, k⟩ := code_right few a g (limits.room xs.length - g) s le (Nat.le_refl _) (by omega) oka has got
    obtain ⟨qc, c1, c2⟩ := copy_right (a := reg xs.length a g) (by decide : Own rax) (asChip.run s (code xs.length a g))
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (q i) (qc i), ?_, ?_⟩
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
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases List.mem_append.1 hi with hi | hi
        · exact q i hi
        · cases List.mem_singleton.1 hi; exact quiet_one (by decide : Own rdx)
      · rw [answerCode, asChip.run_append]
        match i, hi with
        | 0, _ => exact (set_other _ _ (by decide)).trans v
        | 1, _ => exact (set_same ..).trans (k.trans ((has 1 ok.2).trans (by simp [Num.eval, ok.2])))
    · by_cases hl : ∃ v, b = .lit v
      · obtain ⟨v, rfl⟩ := hl
        simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨q, w, -⟩ := one ok.1
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rcases List.mem_append.1 hi with hi | hi
          · exact q i hi
          · cases List.mem_singleton.1 hi; exact quiet_one (by decide : Own rdx)
        · rw [answerCode, asChip.run_append]
          match i, hi with
          | 0, _ => exact (set_other _ _ (by decide)).trans w
          | 1, _ => exact (set_same ..).trans (by have := ok.2; apply BitVec.eq_of_toNat_eq; simp [Num.eval, limits] at *; omega)
      have code_ : answerCode xs.length g [a, b] = argCode xs.length g [a, b] ++ [.mov rax rdi, .mov rdx rsi] := by
        unfold answerCode; split <;> first | rfl | (rename_i h; simp at h; done) | (rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim) | skip
        all_goals simp_all
      have ok : g < limits.room xs.length ∧ a.ok limits xs.length g (limits.room xs.length - g - 1) = true ∧
          b.ok limits xs.length g (limits.room xs.length - g - 1) = true := by
        unfold answerOk at ok
        split at ok
        · rename_i h; simp at h
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hb h.2).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h; exact (hl ⟨_, h.2⟩).elim
        · rename_i h; simp only [List.cons.injEq, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ok; exact ⟨ok.1.1, ok.1.2, ok.2⟩
        · cases ok
      obtain ⟨q, va, vb⟩ := two_right few a b s ok.1 ok.2.1 ok.2.2 has got
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [code_] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact q i hi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> exact quiet_one (by decide)
      · rw [code_, asChip.run_append]
        match i, hi with
        | 0, _ => exact (both_there _).1.trans va
        | 1, _ => exact (both_there _).2.trans vb
  | [], ok => simp [answerOk] at ok
  | _ :: _ :: _ :: _, ok => simp [answerOk] at ok

/-! ## All of it -/

/-- x86-64, with all that the compiler needs of it. -/
abbrev pieces : Pieces where
  toNumbers  := numbers
  calls      := calls
  around     := around
  Compared c v w := c.flags = .ofSub v w
  compare    := .cmp
  skip       := skip
  skipLength := 6
  jump to at_ := .jmp (far to (at_ + 5))
  call to at_ := .call (far to (at_ + 5))
  callLength := 5
  ret        := .ret
  reach      := 2 ^ 31
  answerCode := answerCode
  args_is    := rfl
  argument_is _ _ := rfl
  result_own | 0 => by decide | _ + 1 => (by decide : Own rdx)
  few_link _ _ := nofun
  reach_le   := Nat.le_refl _
  compare_right _ _ := ⟨quiet_one trivial, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  skip_length same _ := by cases same <;> rfl
  skip_right {same k c v w} small _ fl := by
    have add : c.pc + BitVec.ofNat 64 6 + (BitVec.ofNat 32 k).signExtend 64 = c.pc + BitVec.ofNat 64 (6 + k) := by
      rw [short_right small, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fl : c.flags = .ofSub v w := fl
    refine ⟨trivial, fun a => by cases same <;> exact ⟨id, id⟩, fun m => ?_⟩
    cases same <;> simp only [skip, Core.exec, fl, Flags.ofSub, Bool.false_eq_true, ite_true, ite_false]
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
  answer_right few le ok has got := answer_right few _ _ le ok has got

end LeanLean.X86
