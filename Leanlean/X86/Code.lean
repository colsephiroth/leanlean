import Leanlean.X86.Straight
import Leanlean.Middle

/-! # Layer 5: from the middle to x86-64 code, with the proof -/

namespace Leanlean.X86
open Compile

/-! ## The code -/

/-- A single value has at most two numbers in registers. `mov` has room for 32 bits. So have `load` and `store`, but there the highest bit is
for going back. -/
abbrev limits : Limits := { args := 2, number := 2 ^ 32, offset := 2 ^ 31, calls := true }

/-- The register of the argument's number `i`. -/
def param (i : Nat) : Reg := if i = 0 then rdi else rsi

/-- The registers to work in, from number 0 to number 6: the ones that a function may change, apart from the argument's. -/
def work (d : Nat) : Reg := [rax, rcx, rdx, 8, 9, 10, 11][d]?.getD rax

/-- The register that ends up with the number, if `work d` is the first free one. The argument stays where it is, and thing `k` that the
function got on the way is in `work k`. -/
def reg : Num → Nat → Reg
  | .arg i, _ => param i
  | .got k, _ => work k
  | _, d => work d

/-- Copy a register, unless it's the same one. -/
def copy (d s : Reg) : List Instr := if d = s then [] else [.mov d s]

/-- The code that works the number out, using the registers from `work d` on. `add` puts the answer where its first number was, so that one
is copied to the right place first. -/
def code : Num → Nat → List Instr
  | .arg _, _ | .got _, _ => []
  | .lit n, d => [.num (work d) (BitVec.ofNat 32 n)]
  | .add a b, d => code a d ++ code b (d + 1) ++ copy (work d) (reg a d) ++ [.add (work d) (reg b (d + 1))]

/-- The part of the address that goes into the instruction itself. -/
def rest (p : Place) : BitVec 32 := BitVec.ofNat 32 (p.offset.getD 0)

/-- What has to survive a call: the argument, and everything that the function got so far. Any function may use those registers for itself. There's
always an odd number of them, so `rdi` may be in there twice. That's how `rsp` ends up at a multiple of 16, as Linux wants it at a call. -/
def saved (g : Nat) : List Reg := rdi :: rsi :: ((List.range g).map work ++ if g % 2 = 0 then [rdi] else [])

/-- Put the numbers for another function where it looks for them. The second one is worked out before the first one goes to `rdi`, because it may
need what's in there. -/
def argCode (g : Nat) : List Num → List Instr
  | [] => []
  | [a] => code a g ++ copy rdi (reg a g)
  | a :: b :: _ => code a g ++ copy (work g) (reg a g) ++ code b (g + 1) ++ copy rsi (reg b (g + 1)) ++ copy rdi (work g)

/-- What comes before a call: save the registers, and get the argument ready. -/
def before (g : Nat) (args : List Num) : List Instr := (saved g).map .push ++ argCode g args

/-- And after it: put the answer in the next free register, and get the others back. -/
def behind (g : Nat) : List Instr := copy (work g) rax ++ (saved g).reverse.map .pop

/-- The code for a step that starts at byte `off` of the whole code. `start f` is the byte where function `f` starts. -/
def stepCode (start : Nat → Nat) (off g : Nat) : Step → List Instr
  | .load p => code p.base g ++ [.load (work g) (reg p.base g) (rest p)]
  | .store p v => code v g ++ code p.base (g + 1) ++ [.store (reg p.base (g + 1)) (rest p) (reg v g)]
  | .call f args => before g args ++ [.call (BitVec.ofNat 32 (start f - (off + (assemble (before g args)).length + 5)))] ++ behind g

def codes (start : Nat → Nat) : Nat → Nat → List Step → List Instr
  | _, _, [] => []
  | off, g, s :: ss => stepCode start off g s ++ codes start (off + (assemble (stepCode start off g s)).length) (s.after g) ss

/-- The first number of the answer goes to `rax`. If there's a second one, it's the argument's, and goes from `rsi` to `rdx`. -/
def answerCode (e : Num) (more d : Nat) : List Instr :=
  code e d ++ copy rax (reg e d) ++ if more = 0 then [] else [.mov rdx rsi]

/-- The function's own code. After it come the functions that it calls, one after the other. -/
def own (p : Program) (start : Nat → Nat) : List Instr :=
  codes start 0 0 p.steps ++ answerCode p.answer p.more (loaded 0 p.steps) ++ [.ret]

/-- How long the function's own code is. That doesn't depend on where the others start, because every `call` is five bytes. -/
def ownLength (p : Program) : Nat := (assemble (own p fun _ => 0)).length

/-- Where function `f` starts. -/
def start (p : Program) (f : Nat) : Nat := ownLength p + ((p.fns.take f).flatMap Fn.code).length

/-- The whole function, as bytes, with everything that it calls. -/
def bytes (p : Program) : List Byte := assemble (own p (start p)) ++ p.fns.flatMap Fn.code

/-- How much of the stack a list of steps needs: at a call that's what it saves, the address to go back to, and what the other function needs. -/
def need (fns : List Fn) : Nat → List Step → Nat
  | _, [] => 0
  | g, .call f _ :: ss => max (8 * (saved g).length + 8 + (fns[f]?.getD default).stack) (need fns (g + 1) ss)
  | g, s :: ss => need fns (s.after g) ss

/-- How much of the stack the whole function needs. -/
def stack (p : Program) : Nat := need p.fns 0 p.steps

/-- Everything has to fit in what a `call` can reach. -/
def fits (p : Program) : Bool := (assemble (own p (start p))).length = ownLength p && (bytes p).length < 2 ^ 31 && stack p < 2 ^ 31

/-! ## The proof -/

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work d`. -/
def rank (q : Reg) : Nat := [1, 2, 3, 0, 0, 0, 0, 0, 4, 5, 6, 7, 0, 0, 0, 0][q.toNat]?.getD 0

theorem rank_work : ∀ d < 7, rank (work d) = d + 1 := by decide
theorem rank_param (i : Nat) : rank (param i) = 0 := by unfold param; split <;> rfl
theorem work_plain : ∀ d < 7, work d ≠ rsp ∧ work d ∉ theirs := by decide

/-- The argument's numbers are in their registers. -/
def Has (xs : List Word) (c : Core) : Prop := ∀ i (h : i < xs.length), c.r (param i) = xs[i]

/-- The first `g` things that it got are in the registers to work in. -/
def HasGot (gs : List Got) (g : Nat) (c : Core) : Prop := ∀ k < g, c.r (work k) = (gs[k]?.getD default).value.full

/-- What stays the same below `d` keeps the argument and everything it got. -/
theorem Has.keep {xs : List Word} {c c' : Core} {d : Nat} (has : Has xs c) (same : ∀ q, rank q ≤ d → c'.r q = c.r q) : Has xs c' :=
  fun i hi => (same _ (by rw [rank_param]; omega)).trans (has i hi)
theorem HasGot.keep {gs : List Got} {g d : Nat} (few : g ≤ 7) (le : g ≤ d) {c c' : Core} (got : HasGot gs g c)
    (same : ∀ q, rank q ≤ d → c'.r q = c.r q) : HasGot gs g c' :=
  fun k hk => (same _ (by rw [rank_work k (by omega)]; omega)).trans (got k hk)

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .mov d _ | .num d _ | .add d _ => d ≠ rsp ∧ d ∉ theirs
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.stores {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) (a : Word) : ¬ Stores s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.looks {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) (a : Word) : ¬ Looks s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.mem {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) : (run s is).2 = s.2 :=
  funext fun a => run_other (Quiet.stores h s a)

theorem copy_quiet {d s : Reg} (h : d ≠ rsp ∧ d ∉ theirs) : ∀ i ∈ copy d s, Quiet i := by
  unfold copy; split
  · nofun
  · intro i hi; cases List.mem_singleton.1 hi; exact h

theorem copy_right (d q : Reg) (s : Core × Mem) :
    (run s (copy d q)).1.r d = s.1.r q ∧ ∀ p, p ≠ d → (run s (copy d q)).1.r p = s.1.r p := by
  unfold copy; split
  · subst d; exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨set_same .., fun _ => set_other _ _⟩

/-- The code for a number works it out, loads and stores nothing, and touches only its own registers. -/
theorem code_right {xs : List Word} {gs : List Got} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem)
    (le : g ≤ 7) (lo : g ≤ d) (hi : 0 < room → d + room ≤ 7) (ok : e.ok limits xs.length g room = true) (has : Has xs s.1) (got : HasGot gs g s.1) :
    (∀ i ∈ code e d, Quiet i) ∧ (run s (code e d)).1.r (reg e d) = e.eval xs gs ∧ rank (reg e d) ≤ d + 1 ∧
      ∀ q, rank q ≤ d → (run s (code e d)).1.r q = s.1.r q := by
  have other {d : Nat} (hd : d < 7) {q : Reg} (hq : rank q ≤ d) : q ≠ work d := by
    rintro rfl; rw [rank_work d hd] at hq; omega
  have hi' : 1 ≤ room → d < 7 := fun h => by have := hi h; omega
  induction e generalizing d room s with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    exact ⟨nofun, (has i hi).trans (by simp [Num.eval, hi]), by rw [reg, rank_param]; omega, fun _ _ => rfl⟩
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    exact ⟨nofun, got k hk, by rw [reg, rank_work k (by omega)]; omega, fun _ _ => rfl⟩
  | lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨?_, (set_same ..).trans ?_, by rw [reg, rank_work d (by omega)]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi; cases List.mem_singleton.1 hi; exact work_plain d (by omega)
    · apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
    · intro q hq; exact set_other _ _ (other (by omega) hq)
  | add a b iha ihb =>
    simp only [Num.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, va, ra, ka⟩ := iha d room s lo hi ok.1.2 has got hi'
    obtain ⟨qb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (run s (code a d)) (by omega) (by omega) ok.2
      (has.keep ka) (got.keep le lo ka) (by omega)
    -- The register of `b` isn't the one that `a` is copied to.
    have ne : reg b (d + 1) ≠ work d := by
      cases b with
      | arg i => intro e; have := congrArg rank e; rw [reg, rank_param, rank_work d (by omega)] at this; omega
      | got k =>
        have hk : k < g := by simpa [Num.ok] using ok.2
        intro e; have := congrArg rank e; rw [reg, rank_work k (by omega), rank_work d (by omega)] at this; omega
      | lit | add =>
        have : 1 ≤ room - 1 := by have := ok.2; simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at this; omega
        intro e; have := congrArg rank e; rw [reg, rank_work (d + 1) (by omega), rank_work d (by omega)] at this
        · omega
        all_goals nofun
    obtain ⟨c1, c2⟩ := copy_right (work d) (reg a d) (run (run s (code a d)) (code b (d + 1)))
    refine ⟨?_, ?_, by rw [reg, rank_work d (by omega)]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi
      simp only [code, List.mem_append] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · exact qa i hi
      · exact qb i hi
      · exact copy_quiet (work_plain d (by omega)) i hi
      · cases List.mem_singleton.1 hi; exact work_plain d (by omega)
    · rw [code, run_append, run_append, run_append]
      refine (set_same ..).trans ?_
      rw [c1, c2 _ ne, vb, kb _ (by omega), va]; rfl
    · intro q hq
      rw [code, run_append, run_append, run_append]
      have := other (d := d) (by omega) hq
      exact (set_other _ _ this).trans ((c2 q this).trans ((kb q (by omega)).trans (ka q hq)))

/-- The address that the instruction works out is the one we mean. -/
theorem place_right {xs : List Word} {gs : List Got} {n g room : Nat} {p : Place} (ok : p.ok limits n g room = true) {v : Word}
    (base : v = p.base.eval xs gs) : v + (rest p).signExtend 64 = p.eval xs gs := by
  simp only [Place.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  subst base
  unfold Place.eval rest
  cases e : p.offset with
  | none => simp
  | some i =>
    rw [e] at ok; dsimp only; congr 1
    have small : i < 2 ^ 31 := by simpa using ok.2
    have : (BitVec.ofNat 32 i).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
    simp only [Option.getD_some]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false this]
    apply BitVec.eq_of_toNat_eq; simp; omega

/-- The code for another function's argument works it out, and changes nothing that matters to this one. -/
theorem arg_right {xs : List Word} {gs : List Got} {g : Nat} (args : List Num) (s : Core × Mem) (lt : g < 7) (few : args.length ≤ 2)
    (ok : args.all (·.ok limits xs.length g (6 - g)) = true) (has : Has xs s.1) (got : HasGot gs g s.1) :
    (∀ i ∈ argCode g args, Quiet i) ∧ ∀ i (h : i < args.length), (run s (argCode g args)).1.r (param i) = args[i].eval xs gs := by
  match args, few with
  | [], _ => exact ⟨nofun, nofun⟩
  | [a], _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨q, v, -, -⟩ := code_right a g (6 - g) s (by omega) (Nat.le_refl _) (by omega) ok has got
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (q i) (copy_quiet (by decide) i), fun i hi => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    rw [argCode, run_append]; exact (copy_right rdi (reg a g) _).1.trans v
  | [a, b], _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
    obtain ⟨qa, va, -, ka⟩ := code_right a g (6 - g) s (by omega) (Nat.le_refl _) (by omega) ok.1 has got
    have rg := rank_work g lt
    have wp := work_plain g lt
    let s₁ := run s (code a g)
    obtain ⟨c1, c2⟩ := copy_right (work g) (reg a g) s₁
    let s₂ := run s₁ (copy (work g) (reg a g))
    have k₂ : ∀ q, rank q ≤ g → s₂.1.r q = s.1.r q := fun q hq => (c2 q (by rintro rfl; omega)).trans (ka q hq)
    obtain ⟨qb, vb, -, kb⟩ := code_right b (g + 1) (6 - g) s₂ (by omega) (by omega) (by omega) ok.2 (has.keep k₂) (got.keep (by omega) (Nat.le_refl _) k₂)
    let s₃ := run s₂ (code b (g + 1))
    obtain ⟨d1, d2⟩ := copy_right rsi (reg b (g + 1)) s₃
    let s₄ := run s₃ (copy rsi (reg b (g + 1)))
    obtain ⟨e1, e2⟩ := copy_right rdi (work g) s₄
    have all : run s (argCode g [a, b]) = run s₄ (copy rdi (work g)) := by simp only [argCode, run_append]; rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [argCode, List.mem_append] at hi
      rcases hi with (((hi | hi) | hi) | hi) | hi
      · exact qa i hi
      · exact copy_quiet wp i hi
      · exact qb i hi
      · exact copy_quiet (by decide) i hi
      · exact copy_quiet (by decide) i hi
    · rw [all]
      match i, hi with
      | 0, _ =>
        refine e1.trans ((d2 _ (by intro h; rw [h] at rg; revert rg; exact fun h => absurd h (by simp [rank, rsi]))).trans ?_)
        exact (kb _ (by omega)).trans (c1.trans va)
      | 1, _ => exact (e2 rsi (by decide)).trans (d1.trans vb)

/-! ### What holds between two steps -/

variable {T : Target} (K : Speaks T) {α : Type} [Passed α] (x : α) (whole : List Byte) (place : Word) (n : Nat) (s₀ : T.chip.S)

/-- What the function may write to: what came with the argument, and its part of the stack. -/
abbrev Mine : Word → Prop := fun a => (Passed.memory x).Has a ∨ T.stack s₀.1 n a
/-- What it may only look at. -/
abbrev Loan : Word → Prop := fun a => row place whole.length a ∨ (Passed.lent x).Has a ∨ T.slip s₀.1 a

/-- **English:** the function is at byte `off` of its code, and got `g` things so far. The stack pointer and the caller's registers are as they were
at the start, and so is all the memory that isn't its own. `M` is what memory should be. Only on its own part of the stack it may be something else. -/
structure Between (gs : List Got) (g off : Nat) (c : T.chip.Core) (m M : Mem) : Prop where
  loaded : Loaded whole place (K.get c) m
  pc     : (K.get c).pc = place + BitVec.ofNat 64 off
  kept   : ∀ q, q = rsp ∨ q ∈ theirs → (K.get c).r q = (K.get s₀.1).r q
  ready  : K.ready c
  has    : Has (Passed.words x) (K.get c)
  got    : HasGot gs g (K.get c)
  off_   : ∀ a, ¬ T.stack s₀.1 n a → m a = M a
  rest   : ∀ a, ¬ Mine x n s₀ a → m a = s₀.2 a

variable {K x whole place n s₀}

/-- Some plain instructions, one after the other. -/
theorem Between.go {gs : List Got} {g off : Nat} {c : T.chip.Core} {m M : Mem} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) {is : List Instr} (plain : ∀ i ∈ is, Plain i)
    (sits : Sits whole (assemble is) off) (looks : ∀ a, Looks (K.get c, m) is a → (Passed.memory x).Has a ∨ (Passed.lent x).Has a)
    (stores : ∀ a, Stores (K.get c, m) is a → (Passed.memory x).Has a) {g' : Nat} {M' : Mem}
    (has : Has (Passed.words x) (run (K.get c, m) is).1) (got : HasGot gs g' (run (K.get c, m) is).1)
    (mem : ∀ a, ¬ T.stack s₀.1 n a → (run (K.get c, m) is).2 a = M' a) :
    ∃ c' m', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs g' (off + (assemble is).length) c' m' M' ∧ K.get c' = (run (K.get c, m) is).1 := by
  obtain ⟨path, loaded⟩ := go_on K room (fun i hi => (plain i hi).onward) sits b.loaded b.pc
    (fun a h => (looks a h).imp .inl fun h => .inr (.inl h)) fun a h => .inl (stores a h)
  have e : K.get (K.set c (run (K.get c, m) is).1) = (run (K.get c, m) is).1 := K.get_set ..
  refine ⟨_, _, path, ⟨?_, ?_, fun q hq => ?_, K.ready_set _ b.ready, ?_, ?_, mem, fun a h => ?_⟩, e⟩
  · rw [e]; exact loaded
  · rw [e, run_pc fun i hi => (plain i hi).onward, b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [e]; exact (run_plain plain _ q hq).trans (b.kept q hq)
  · rw [e]; exact has
  · rw [e]; exact got
  · exact (run_other fun h' => h (.inl (stores a h'))).trans (b.rest a h)

theorem saved_length (g : Nat) : (saved g).length = 2 + g + if g % 2 = 0 then 1 else 0 := by
  unfold saved; split <;> simp <;> omega

theorem mem_saved {g : Nat} {q : Reg} : q ∈ saved g ↔ q = rdi ∨ q = rsi ∨ ∃ k < g, work k = q := by
  unfold saved; split <;> simp <;> grind

theorem not_saved : ∀ g < 7, rsp ∉ saved g ∧ work g ∉ saved g := by decide
theorem theirs_not_saved : ∀ q ∈ theirs, ∀ g < 7, q ∉ saved g := by decide

/-- **Calling another function.** All that's used about it is what it promises: `Returns`. -/
theorem call_right {gs : List Got} {g off : Nat} {c : T.chip.Core} {m M : Mem} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ (Passed.lent x).Has a)
    (even : K.even ((K.get s₀.1).r rsp))
    {fn : Fn} {begin : Nat} (there : Sits whole fn.code begin) (short : whole.length < 2 ^ 31) (small : n < 2 ^ 31)
    {start : Nat → Nat} {f : Nat} (at_ : start f = begin) {args : List Num} (sits : Sits whole (assemble (stepCode start off g (.call f args))) off)
    (later : off + (assemble (stepCode start off g (.call f args))).length < begin) (enough : 8 * (saved g).length + 8 + fn.stack ≤ n)
    (lt : g < 7) (few : args.length ≤ 2) (ok : args.all (·.ok limits (Passed.words x).length g (6 - g)) = true)
    (answers : Answers T fn (args.map (·.eval (Passed.words x) gs)) (gs[g]?.getD default))
    (true_ : (Step.act (Passed.words x) gs g (.call f args)).Right M)
    (within : (Step.act (Passed.words x) gs g (.call f args)).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (g + 1) (off + (assemble (stepCode start off g (.call f args))).length) c' m' M' ∧
      (Step.act (Passed.words x) gs g (.call f args)).Does M M' := by
  obtain ⟨β, γ, _, _, x', y', promise, words, answer, gave, lent, back⟩ := answers
  simp only [Step.act, ← gave, ← lent, ← back] at true_ within ⊢
  obtain ⟨giveIn, lentIn⟩ := true_
  obtain ⟨giveMine, lentMine, backPart, noTwice⟩ := within
  classical
  obtain ⟨nosp, nowork⟩ := not_saved g lt
  -- The pieces of the code.
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = (K.get s₀.1).r rsp := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (saved g).length := ⟨_, rfl⟩
  have p9 : p ≤ 9 := by rw [hp, saved_length]; split <;> omega
  obtain ⟨half, odd⟩ : ∃ k, p + 1 = 2 * k := ⟨(p + 1) / 2, by rw [hp, saved_length]; split <;> omega⟩
  rw [← hp] at enough
  rw [← hsp] at even
  let rel := BitVec.ofNat 32 (start f - (off + (assemble (before g args)).length + 5))
  have total : assemble (stepCode start off g (.call f args)) = assemble ((saved g).map .push) ++ (assemble (argCode g args) ++
      (Instr.bytes (.call rel) ++ (assemble (copy (work g) rax) ++ assemble ((saved g).reverse.map .pop)))) := by
    simp only [stepCode, before, behind, assemble_append, List.append_assoc]; simp [assemble, rel, before]
  rw [total] at sits later ⊢
  obtain ⟨sits₁, sits⟩ := sits.split
  obtain ⟨sits₂, sits⟩ := sits.split
  obtain ⟨sits₃, sits⟩ := sits.split
  obtain ⟨sits₄, sits₅⟩ := sits.split
  have stackIs (a : Word) : T.stack s₀.1 n a ↔ 0 < depth sp a ∧ depth sp a ≤ n := by
    rw [K.stack, ← hsp, row_depth (Nat.le_refl _) (by omega)]; omega
  have csp : (K.get c).r rsp = sp := (b.kept rsp (.inl rfl)).trans hsp.symm
  -- Save the registers.
  obtain ⟨r₁, sp₁, there₁, w₁, l₁⟩ := pushes_right (saved g) nosp (K.get c, m) (by omega)
  simp only [csp, ← hp] at sp₁ there₁ w₁
  obtain ⟨path₁, loaded₁⟩ := go_on K room (is := (saved g).map .push) (by simp [Onward]) sits₁ b.loaded b.pc (fun a h => (l₁ a h).elim)
    fun a h => .inr ((stackIs a).2 (by have := w₁ a h; omega))
  generalize hs₁ : run (K.get c, m) ((saved g).map .push) = s₁ at *
  have pc₁ : s₁.1.pc = place + BitVec.ofNat 64 (off + (assemble ((saved g).map .push)).length) := by
    rw [← hs₁, run_pc (by simp [Onward]), b.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ne_sp {q : Reg} (h : rank q ≠ 0 ∨ q = rdi ∨ q = rsi) : q ≠ rsp := by rintro rfl; revert h; decide
  have has₁ : Has (Passed.words x) s₁.1 := fun i hi => (r₁ _ (ne_sp (.inr (by unfold param; split <;> simp)))).trans (b.has i hi)
  have got₁ : HasGot gs g s₁.1 := fun k hk => (r₁ _ (ne_sp (.inl (by rw [rank_work k (by omega)]; omega)))).trans (b.got k hk)
  have mem₁ (a : Word) (h : ¬ T.stack s₀.1 n a) : s₁.2 a = m a := by
    rw [← hs₁]; exact run_other fun h' => h ((stackIs a).2 (by have := w₁ a h'; omega))
  -- Get the argument ready.
  obtain ⟨q₂, v₂⟩ := arg_right args s₁ lt few ok has₁ got₁
  let c₁ := K.set c s₁.1
  have e₁ : K.get c₁ = s₁.1 := K.get_set ..
  obtain ⟨path₂, loaded₂⟩ := go_on K room (is := argCode g args) (c := c₁) (m := s₁.2) (fun i hi => (q₂ i hi).plain.onward) sits₂ (by rw [e₁]; exact loaded₁)
    (by rw [e₁]; exact pc₁) (fun a h => (Quiet.looks q₂ _ _ h).elim) fun a h => (Quiet.stores q₂ _ _ h).elim
  rw [e₁, K.set_set] at path₂
  rw [e₁] at loaded₂
  have m₂ : (run (s₁.1, s₁.2) (argCode g args)).2 = s₁.2 := Quiet.mem q₂ _
  have k₂ := run_plain (is := argCode g args) (fun i hi => (q₂ i hi).plain) (s₁.1, s₁.2)
  have pc₂ : (run (s₁.1, s₁.2) (argCode g args)).1.pc = place + BitVec.ofNat 64 (off + (assemble ((saved g).map .push)).length + (assemble (argCode g args)).length) := by
    rw [run_pc fun i hi => (q₂ i hi).plain.onward, pc₁, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [m₂] at path₂ loaded₂
  have v₂ : ∀ i (h : i < args.length), (run (s₁.1, s₁.2) (argCode g args)).1.r (param i) = args[i].eval (Passed.words x) gs := v₂
  generalize run (s₁.1, s₁.2) (argCode g args) = s₂ at *
  -- The call itself.
  let c₂ := K.set c s₂.1
  have e₂ : K.get c₂ = s₂.1 := K.get_set ..
  have sp₂ : s₂.1.r rsp = sp - BitVec.ofNat 64 (8 * p) := (k₂ rsp (.inl rfl)).trans sp₁
  let next := place + BitVec.ofNat 64 (off + (assemble (before g args)).length + 5)
  have len₂ : off + (assemble ((saved g).map .push)).length + (assemble (argCode g args)).length = off + (assemble (before g args)).length := by
    rw [before, assemble_append, List.length_append]; omega
  rw [len₂] at pc₂ sits₃ sits₄ sits₅
  obtain ⟨path₃, loaded₃⟩ := one_of K room (c := c₂) (m := s₁.2) (i := .call rel) sits₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (fun a h => h.elim) (fun a h => .inr ((stackIs a).2 (by
      have h : row ((K.get c₂).r rsp - BitVec.ofNat 64 8) 8 a := h
      rw [e₂, sp₂, sub_sub, row_depth (by omega) (by omega)] at h; omega)))
  rw [e₂, K.set_set] at path₃
  rw [e₂] at loaded₃
  let k₃ := (s₂.1.exec s₁.2 (.call rel)).1
  let m₃ := (s₂.1.exec s₁.2 (.call rel)).2
  have sp₃ : k₃.r rsp = sp - BitVec.ofNat 64 (8 * p + 8) := by
    refine (set_same s₂.1 rsp (s₂.1.r rsp - 8)).trans ?_
    rw [sp₂]; exact sub_sub _ _ 8
  have r₃ (q : Reg) (h : q ≠ rsp) : k₃.r q = s₂.1.r q := set_other _ _ h
  have pcNext : s₂.1.pc + BitVec.ofNat 64 5 = next := by rw [pc₂, BitVec.add_assoc, ← BitVec.ofNat_add]
  have longer : off + (assemble (before g args)).length + 5 < begin := by
    simp only [List.length_append, Instr.bytes, Instr.four, List.length_cons, List.length_nil] at later; omega
  have beginLt : begin < 2 ^ 31 := by have := there.long; omega
  have pc₃ : k₃.pc = place + BitVec.ofNat 64 begin := by
    show s₂.1.pc + BitVec.ofNat 64 5 + rel.signExtend 64 = _
    have : rel.signExtend 64 = BitVec.ofNat 64 (begin - (off + (assemble (before g args)).length + 5)) := by
      have : rel.toNat = begin - (off + (assemble (before g args)).length + 5) := by simp only [rel, at_, BitVec.toNat_ofNat]; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega)]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, this, BitVec.toNat_ofNat]
    rw [pcNext, this, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have top : wordAt m₃ (k₃.r rsp) = next := by
    have : k₃.r rsp = s₂.1.r rsp - 8 := set_same s₂.1 rsp _
    rw [this]; exact (wordAt_putWord s₁.2 _ _).trans pcNext
  have mem₃ (a : Word) (h : ¬ (8 * p < depth sp a ∧ depth sp a ≤ 8 * p + 8)) : m₃ a = s₁.2 a := by
    refine Core.exec_other fun h' => h ?_
    have h' : row (s₂.1.r rsp - BitVec.ofNat 64 8) 8 a := h'
    rw [sp₂, sub_sub, row_depth (by omega) (by omega)] at h'; omega
  have mem₃' (a : Word) (h : ¬ T.stack s₀.1 n a) : m₃ a = M a :=
    (mem₃ a fun h' => h ((stackIs a).2 (by omega))).trans ((mem₁ a h).trans (b.off_ a h))
  let c₃ := K.set c k₃
  have e₃ : K.get c₃ = k₃ := K.get_set ..
  -- It's a proper call of the other function.
  have theirStack (a : Word) : T.stack c₃ fn.stack a ↔ 8 * p + 8 < depth sp a ∧ depth sp a ≤ 8 * p + 8 + fn.stack := by
    rw [K.stack, e₃, sp₃, sub_sub, row_depth (by omega) (by omega)]; omega
  have theirSlip (a : Word) : T.slip c₃ a ↔ 8 * p < depth sp a ∧ depth sp a ≤ 8 * p + 8 := by
    rw [K.slip, e₃, sp₃, row_depth (by omega) (by omega)]; omega
  have stackOk (a : Word) (h : T.stack c₃ fn.stack a) : T.stack s₀.1 n a := (stackIs a).2 (by have := (theirStack a).1 h; omega)
  have slipOk (a : Word) (h : T.slip c₃ a) : T.stack s₀.1 n a := (stackIs a).2 (by have := (theirSlip a).1 h; omega)
  have nwords : (Passed.words x').length = args.length := by rw [words, List.length_map]
  have call : Call T fn.code (place + BitVec.ofNat 64 begin) next x' (c₃, m₃) fn.stack := by
    refine ⟨fun k hk => ?_, by rw [K.pc, e₃]; exact pc₃, ⟨fun i hi => ?_, fun a v hv => ?_, fun a v hv => ?_⟩, K.called.2 ⟨⟨fun a ha => ?_, ?_⟩, ?_, ?_⟩,
      fun a ha => ⟨?_, ?_, ?_⟩, ?_, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded₃.bytes _ (by have := there.long; omega)]; exact there.get k hk
    · have hi' : i < args.length := nwords ▸ hi
      have val : (Passed.words x')[i] = args[i].eval (Passed.words x) gs := by simp only [words, List.getElem_map]
      rw [K.argument, val, ← v₂ i hi']
      match i, (show i < 2 by omega) with
      | 0, _ => show some ((K.get c₃).r rdi) = _; rw [e₃]; exact congrArg some (r₃ rdi (by decide))
      | 1, _ => show some ((K.get c₃).r rsi) = _; rw [e₃]; exact congrArg some (r₃ rsi (by decide))
    · have has : (Passed.memory x').Has a := by rw [Piece.Has, hv]; nofun
      exact (mem₃' a fun h => (free a h).1 (giveMine a has)).trans (giveIn a v hv)
    · have has : (Passed.lent x').Has a := by rw [Piece.Has, hv]; nofun
      exact (mem₃' a fun h => (lentMine a has).elim (free a h).1 (free a h).2).trans (lentIn a v hv)
    · rw [e₃]; exact loaded₃.fresh a (there.row ha)
    · rw [e₃]; exact top
    · rw [e₃, sp₃, show 8 * p + 8 = 16 * half by omega]; exact K.even_sub _ even
    · exact K.ready_set _ b.ready
    · exact fun h => room.apart a (.inl (giveMine a ha)) (there.row h)
    · exact fun h => (noTwice a).elim ha h
    · exact fun h => (free a (slipOk a h)).1 (giveMine a ha)
    · intro h
      obtain ⟨i, hi, e⟩ := of_row h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      have e := congrArg BitVec.toNat e
      have := there.long; have := place.isLt
      simp only [next, BitVec.toNat_add, BitVec.toNat_ofNat] at e; omega
    · exact fun h => room.apart a (.inr (stackOk a ha)) (there.row h)
    · exact fun h => (lentMine a h).elim (free a (stackOk a ha)).1 (free a (stackOk a ha)).2
    · intro h; have := (theirSlip a).1 h; have := (theirStack a).1 ha; omega
    · exact fun h => (free a (stackOk a ha)).1 (giveMine a h)
  -- So it comes back, with its answer.
  obtain ⟨⟨c₄, m₄⟩, path₄, home, holds, others, kept⟩ := path_of_returns promise call
  have path₄ := path₄.mono (code' := row place whole.length) (mine' := Mine x n s₀) (lent' := Loan x whole place s₀) (fun a h => there.row h)
    (fun a h => h.elim (.inl ∘ giveMine a) (.inr ∘ stackOk a)) fun a h => by
      rcases h with h | h | h
      · exact .inr (.inl (there.row h))
      · exact (lentMine a h).imp .inl fun h => .inr (.inl h)
      · exact .inl (.inr (slipOk a h))
  obtain ⟨⟨sp₄, kept₄⟩, ready₄⟩ := K.kept.1 kept
  rw [e₃, sp₃] at sp₄
  have sp₄ : (K.get c₄).r rsp = sp - BitVec.ofNat 64 (8 * p) := sp₄.trans ((sub_add sp (j := 8) (by omega)).trans (by congr 2))
  have pc₄ : (K.get c₄).pc = next := (K.pc c₄).symm.trans home
  have mem₄ (a : Word) (h : ¬ (Passed.memory x').Has a) (h' : ¬ T.stack c₃ fn.stack a) : m₄ a = m₃ a := others a h h'
  have rax₄ : (K.get c₄).r rax = (gs[g]?.getD default).value.full := by
    have hw : 0 < (Passed.words y').length := (List.getElem?_eq_some_iff.1 answer).1
    have h := holds.words 0 hw
    rw [K.answer, ← List.getElem?_eq_getElem, answer] at h
    exact Option.some.inj h
  have loaded₄ : Loaded whole place (K.get c₄) m₄ := by
    refine loaded₃.keep room (fun a h => mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))) fun a h => ?_
    have := wrote_path K path₄ h
    rwa [show K.get (c₃, m₃).1 = k₃ from e₃] at this
  -- What was saved is still there.
  have there₄ : Stacked m₄ ((K.get c₄).r rsp) ((saved g).reverse.map (K.get c).r) := by
    rw [sp₄]
    refine Stacked.same there₁ (fun a ha => ?_) (by simp only [List.length_map, List.length_reverse]; omega)
    simp only [List.length_map, List.length_reverse, ← hp] at ha
    rw [row_depth (Nat.le_refl _) (by omega)] at ha
    have ha : 0 < depth sp a ∧ depth sp a ≤ 8 * p := by omega
    have inStack := (stackIs a).2 ⟨ha.1, by omega⟩
    refine (mem₄ a (fun h => (free a inStack).1 (giveMine a h)) fun h => ?_).trans (mem₃ a (by omega))
    have := (theirStack a).1 h; omega
  -- Keep the answer.
  have wp := work_plain g lt
  have q₅ := copy_quiet (s := rax) wp
  obtain ⟨a₅, o₅⟩ := copy_right (work g) rax (K.get c₄, m₄)
  obtain ⟨path₅, loaded₅⟩ := go_on K room (is := copy (work g) rax) (fun i hi => (q₅ i hi).plain.onward) sits₄ loaded₄ pc₄
    (fun a h => (Quiet.looks q₅ _ _ h).elim) fun a h => (Quiet.stores q₅ _ _ h).elim
  have pc₅ := run_pc (is := copy (work g) rax) (fun i hi => (q₅ i hi).plain.onward) (K.get c₄, m₄)
  rw [show (K.get c₄, m₄).1.pc = _ from pc₄, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₅
  have m₅ : (run (K.get c₄, m₄) (copy (work g) rax)).2 = m₄ := Quiet.mem q₅ _
  rw [m₅] at path₅ loaded₅
  generalize (run (K.get c₄, m₄) (copy (work g) rax)).1 = k₅ at *
  let c₅ := K.set c₄ k₅
  have e₅ : K.get c₅ = k₅ := K.get_set ..
  -- And get the registers back.
  have sp₅ : k₅.r rsp = (K.get c₄).r rsp := o₅ rsp wp.1.symm
  obtain ⟨m₆, sp₆, r₆, o₆, l₆, w₆⟩ := pops_right (saved g).reverse (by simpa using nosp) (k₅, m₄) (K.get c).r (by rw [show (k₅, m₄).1.r rsp = _ from sp₅]; exact there₄)
    (by simp only [List.length_reverse]; omega)
  simp only [List.length_reverse, List.mem_reverse, ← hp] at sp₆ r₆ o₆ l₆
  obtain ⟨path₆, loaded₆⟩ := go_on K room (is := (saved g).reverse.map .pop) (c := c₅) (m := m₄) (by simp [Onward]) sits₅ (by rw [e₅]; exact loaded₅)
    (by rw [e₅]; exact pc₅) (by
      rw [e₅]; intro a h
      have h := l₆ a h
      rw [show (k₅, m₄).1.r rsp = _ from sp₅, sp₄, row_depth (Nat.le_refl _) (by omega)] at h
      exact .inl (.inr ((stackIs a).2 (by omega)))) (by rw [e₅]; exact fun a h => (w₆ a h).elim)
  rw [e₅, K.set_set, m₆] at path₆
  rw [e₅, m₆] at loaded₆
  have pc₆ := run_pc (is := (saved g).reverse.map .pop) (by simp [Onward]) (k₅, m₄)
  rw [show (k₅, m₄).1.pc = _ from pc₅, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₆
  generalize (run (k₅, m₄) ((saved g).reverse.map .pop)).1 = k₆ at *
  have e₆ : K.get (K.set c₄ k₆) = k₆ := K.get_set ..
  let M' : Mem := fun a => if T.stack s₀.1 n a then M a else m₄ a
  have off' (a : Word) (h : ¬ T.stack s₀.1 n a) : M' a = m₄ a := by simp only [M', h, ite_false]
  refine ⟨K.set c₄ k₆, m₄, M', path₁.trans (path₂.trans (path₃.trans (path₄.trans (path₅.trans path₆)))),
    ⟨by rw [e₆]; exact loaded₆, ?_, fun q hq => ?_, K.ready_set _ ready₄, ?_, ?_, fun a h => (off' a h).symm, fun a h => ?_⟩, fun a h => ?_, fun a v hv => ?_⟩
  · rw [e₆, pc₆]; congr 2
    simp only [before, assemble_append, List.length_append, Instr.bytes, Instr.four, List.length_cons, List.length_nil]; omega
  · rw [e₆]
    rcases hq with rfl | hq
    · refine sp₆.trans ?_
      rw [show (k₅, m₄).1.r rsp = _ from sp₅, sp₄, sub_add _ (Nat.le_refl _), Nat.sub_self]; exact (BitVec.sub_zero _).trans hsp
    · have hsp : q ≠ rsp := by rintro rfl; revert hq; decide
      refine (o₆ q (theirs_not_saved q hq g lt) hsp).trans ((o₅ q (by rintro rfl; exact wp.2 hq)).trans ((kept₄ q hq).trans ?_))
      rw [e₃]
      exact (r₃ q hsp).trans ((k₂ q (.inr hq)).trans ((r₁ q hsp).trans (b.kept q (.inr hq))))
  · rw [e₆]; intro i hi
    refine (r₆ _ (mem_saved.2 ?_)).trans (b.has i hi)
    unfold param; split <;> simp
  · rw [e₆]; intro k hk
    by_cases h : k = g
    · subst h; exact (o₆ _ nowork wp.1).trans (a₅.trans rax₄)
    · exact (r₆ _ (mem_saved.2 (.inr (.inr ⟨k, by omega, rfl⟩)))).trans (b.got k (by omega))
  · exact (mem₄ a (fun h' => h (.inl (giveMine a h'))) fun h' => h (.inr (stackOk a h'))).trans ((mem₃ a fun h' =>
      h (.inr ((stackIs a).2 (by omega)))).trans ((mem₁ a fun h' => h (.inr h')).trans (b.rest a h)))
  · by_cases h' : T.stack s₀.1 n a
    · simp only [M', h', ite_true]
    · rw [off' a h', mem₄ a h fun h => h' (stackOk a h)]; exact mem₃' a h'
  · have has : (Passed.memory y').Has a := by rw [Piece.Has, hv]; nofun
    rw [off' a fun h => (free a h).1 (giveMine a (backPart a has))]
    exact holds.memory a v hv

/-- What a step does to memory, and to what the function got. -/
theorem step_right {gs : List Got} {g off : Nat} {c : T.chip.Core} {m M : Mem} (b : Between K x whole place n s₀ gs g off c m M)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ (Passed.lent x).Has a)
    {start : Nat → Nat} {fns : List Fn} (h : Step) (notCall : ∀ f args, h ≠ .call f args) (sits : Sits whole (assemble (stepCode start off g h)) off)
    (le : g ≤ 7) (ok : h.ok limits fns.length (Passed.words x).length g = true) (gets : Gets T fns (Passed.words x) gs g [h])
    (true_ : (h.act (Passed.words x) gs g).Right M) (within : (h.act (Passed.words x) gs g).Within (Passed.memory x) (Passed.lent x)) :
    ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (h.after g) (off + (assemble (stepCode start off g h)).length) c' m' M' ∧
      (h.act (Passed.words x) gs g).Does M M' := by
  cases h with
  | call f args => exact (notCall f args rfl).elim
  | load p =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qb, vb, rb, kb⟩ := code_right p.base g (7 - g) (K.get c, m) le (Nat.le_refl _) (by omega) okb.1 b.has b.got
    have at_ := place_right ok.2 vb
    have rg := rank_work g ok.1
    obtain ⟨⟨v, is⟩, -⟩ := gets
    have seen : m (p.eval (Passed.words x) gs) = v := by
      rw [b.off_ _ fun h => (within.elim (free _ h).1 (free _ h).2)]
      exact (show M _ = _ from true_).trans (by rw [is]; rfl)
    have quiet (a : Word) : ¬ Stores (K.get c, m) (stepCode start off g (.load p)) a := by
      rw [stepCode, stores_append]; rintro (h | h | h)
      · exact Quiet.stores qb _ _ h
      · exact h
      · exact h
    have regs (q : Reg) (hq : q ≠ work g) : (run (K.get c, m) (stepCode start off g (.load p))).1.r q = (run (K.get c, m) (code p.base g)).1.r q := by
      rw [stepCode, run_append]; exact set_other _ _ hq
    refine Exists.elim (b.go room (is := stepCode start off g (.load p)) (g' := g + 1) (M' := M) ?_ sits ?_ (fun a h => (quiet a h).elim) ?_ ?_
      fun a h => (run_other (quiet a)).trans (b.off_ a h)) fun c' ⟨m', path, b', _⟩ => ⟨c', m', M, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact work_plain g ok.1
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · have : a = _ + _ := ha
        rw [this, at_]; exact within
      · exact ha.elim
    · exact b.has.keep (d := g) fun q hq => (regs q (by rintro rfl; omega)).trans (kb q hq)
    · intro k hk
      by_cases e : k = g
      · subst e
        rw [stepCode, run_append]
        refine (set_same ..).trans ?_
        rw [at_, Quiet.mem qb, show (K.get c, m).2 _ = v from seen, is]; rfl
      · have rk := rank_work k (by omega)
        exact (regs _ fun e' => by rw [e', rg] at rk; omega).trans ((kb _ (by omega)).trans (b.got k (by omega)))
  | store p v =>
    simp only [Step.ok, Bool.and_eq_true] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qv, vv, rv, kv⟩ := code_right v g (7 - g) (K.get c, m) le (Nat.le_refl _) (by omega) ok.1 b.has b.got
    have got' := b.got.keep le (Nat.le_refl _) kv
    obtain ⟨qb, vb, rb, kb⟩ := code_right p.base (g + 1) (6 - g) (run (K.get c, m) (code v g)) le (by omega) (by omega) okb.1 (b.has.keep kv) got'
    have at_ := place_right ok.2 vb
    have split : run (K.get c, m) (stepCode start off g (.store p v)) =
        run (run (run (K.get c, m) (code v g)) (code p.base (g + 1))) [.store (reg p.base (g + 1)) (rest p) (reg v g)] := by
      rw [stepCode, run_append, run_append]
    have same : ∀ q, rank q ≤ g → (run (K.get c, m) (stepCode start off g (.store p v))).1.r q = (K.get c).r q := by
      intro q hq; rw [split]; exact (kb q (by omega)).trans (kv q hq)
    have mem : (run (K.get c, m) (stepCode start off g (.store p v))).2 =
        fun a => if a = p.eval (Passed.words x) gs then v.low (Passed.words x) gs else m a := by
      rw [split]
      show (fun a => if a = _ + _ then BitVec.setWidth 8 _ else _) = _
      rw [at_, kb _ (by omega), vv, Num.low_eval, Quiet.mem qb, Quiet.mem qv]
    refine Exists.elim (b.go room (is := stepCode start off g (.store p v)) (g' := g)
      (M' := fun a => if a = p.eval (Passed.words x) gs then v.low (Passed.words x) gs else M a) ?_ sits ?_ ?_ ?_ ?_ fun a h => ?_)
      fun c' ⟨m', path, b', _⟩ => ⟨c', m', _, path, b', rfl⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; trivial
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim
    · intro a ha
      rcases (stores_append ..).1 ha with ha | ha
      · rcases (stores_append ..).1 ha with ha | ha
        · exact (Quiet.stores qv _ _ ha).elim
        · exact (Quiet.stores qb _ _ ha).elim
      · rcases ha with ha | ha
        · have : a = _ + _ := ha
          rw [run_append] at this
          rw [this, at_]; exact within
        · exact ha.elim
    · exact b.has.keep same
    · exact b.got.keep le (Nat.le_refl _) same
    · rw [mem]; dsimp only; rw [b.off_ a h]

/-- All the steps, one after the other. -/
theorem steps_right {gs : List Got} {start : Nat → Nat} {fns : List Fn} (even : K.even ((K.get s₀.1).r rsp)) (short : whole.length < 2 ^ 31) (small : n < 2 ^ 31)
    (room : Room whole place (Mine x n s₀) (Loan x whole place s₀)) (free : ∀ a, T.stack s₀.1 n a → ¬ (Passed.memory x).Has a ∧ ¬ (Passed.lent x).Has a)
    (there : ∀ f (h : f < fns.length), Sits whole fns[f].code (start f)) (hs : List Step) {g off : Nat} {c : T.chip.Core} {m M : Mem}
    (b : Between K x whole place n s₀ gs g off c m M) (le : g ≤ 7) (ok : oks limits fns.length (Passed.words x).length g hs = true)
    (gets : Gets T fns (Passed.words x) gs g hs) (true_ : AllTrue M (acts (Passed.words x) gs g hs))
    (within : ∀ a ∈ acts (Passed.words x) gs g hs, a.Within (Passed.memory x) (Passed.lent x))
    (sits : Sits whole (assemble (codes start off g hs)) off) (later : ∀ f < fns.length, off + (assemble (codes start off g hs)).length < start f)
    (enough : need fns g hs ≤ n) :
    ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
      Between K x whole place n s₀ gs (loaded g hs) (off + (assemble (codes start off g hs)).length) c' m' M' ∧
      After M (acts (Passed.words x) gs g hs) M' ∧ loaded g hs ≤ 7 := by
  induction hs generalizing g off c m M with
  | nil => exact ⟨c, m, M, .here, b, rfl, le⟩
  | cons h hs ih =>
    rw [oks, Bool.and_eq_true] at ok
    simp only [codes, assemble_append, List.length_append] at sits later ⊢
    obtain ⟨sits₁, sits₂⟩ := sits.split
    have first : ∃ c' m' M', Path T (row place whole.length) (Mine x n s₀) (Loan x whole place s₀) (c, m) (c', m') ∧
        Between K x whole place n s₀ gs (h.after g) (off + (assemble (stepCode start off g h)).length) c' m' M' ∧
        (h.act (Passed.words x) gs g).Does M M' ∧ h.after g ≤ 7 ∧ Gets T fns (Passed.words x) gs (h.after g) hs ∧ need fns (h.after g) hs ≤ n := by
      have w := within _ (.head _)
      cases h with
      | load p =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free (fns := fns) (.load p) nofun sits₁ le ok.1 ⟨gets.1, trivial⟩ true_.1 w
        refine ⟨c', m', M', path, b', does, ?_, gets.2, enough⟩
        have := ok.1; simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
      | store p v =>
        obtain ⟨c', m', M', path, b', does⟩ := step_right b room free (fns := fns) (.store p v) nofun sits₁ le ok.1 trivial true_.1 w
        exact ⟨c', m', M', path, b', does, le, gets, enough⟩
      | call f args =>
        have o := ok.1
        simp only [Step.ok, limits, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at o
        obtain ⟨⟨lt, hf⟩, few⟩ := o.1
        have get : fns[f]?.getD default = fns[f] := by rw [List.getElem?_eq_getElem hf]; rfl
        have big : 8 * (saved g).length + 8 + fns[f].stack ≤ n ∧ need fns (g + 1) hs ≤ n := by
          simp only [need, get] at enough; omega
        obtain ⟨c', m', M', path, b', does⟩ := call_right b room free even (there f hf) short small rfl sits₁ (by have := later f hf; omega) big.1 lt few o.2
          (get ▸ gets.1) true_.1 w
        exact ⟨c', m', M', path, b', does, lt, gets.2, big.2⟩
    obtain ⟨c', m', M', path, b', does, le', gets', enough'⟩ := first
    obtain ⟨c'', m'', M'', path', b'', after, le''⟩ := ih b' le' ok.2 gets' (true_.2 _ does) (fun a ha => within a (.tail _ ha)) sits₂
      (fun f hf => by have := later f hf; omega) enough'
    exact ⟨c'', m'', M'', path.trans path', by rw [← Nat.add_assoc]; exact b'', ⟨M', does, after⟩, le''⟩

theorem answer_right {xs : List Word} {gs : List Got} {g : Nat} (e : Num) (more : Nat) (s : Core × Mem) (le : g ≤ 7)
    (ok : e.ok limits xs.length g (7 - g) = true) (has : Has xs s.1) (got : HasGot gs g s.1) :
    (∀ i ∈ answerCode e more g, Quiet i) ∧ (run s (answerCode e more g)).1.r rax = e.eval xs gs ∧
      (0 < more → (run s (answerCode e more g)).1.r rdx = s.1.r rsi) := by
  obtain ⟨q, v, -, k⟩ := code_right e g (7 - g) s le (Nat.le_refl _) (by omega) ok has got
  obtain ⟨c1, c2⟩ := copy_right rax (reg e g) (run s (code e g))
  have here := c1.trans v
  have rsi_same := (c2 rsi (by decide)).trans (k rsi (Nat.zero_le _))
  unfold answerCode
  split
  · rename_i no
    rw [List.append_nil]
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (q i) (copy_quiet (by decide) i), ?_, fun h => absurd h (by omega)⟩
    rw [run_append]; exact here
  · refine ⟨fun i hi => ?_, ?_, fun _ => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (q i) (copy_quiet (by decide) i)
      · cases List.mem_singleton.1 hi; exact ⟨by decide, by decide⟩
    · rw [run_append, run_append]; exact (set_other _ _ (by decide)).trans here
    · rw [run_append, run_append]; exact (set_same ..).trans rsi_same

/-- Where the code of each function is. -/
theorem fns_sit (fns : List Fn) (before : List Byte) (f : Nat) (h : f < fns.length) :
    Sits (before ++ fns.flatMap Fn.code) fns[f].code (before.length + ((fns.take f).flatMap Fn.code).length) := by
  refine ⟨before ++ (fns.take f).flatMap Fn.code, (fns.drop (f + 1)).flatMap Fn.code, ?_, by simp⟩
  have : fns = fns.take f ++ fns[f] :: fns.drop (f + 1) := by simp
  have := congrArg (List.flatMap Fn.code) this
  rw [List.flatMap_append, List.flatMap_cons] at this
  rw [this, List.append_assoc]

/-- **The compiler is right, on x86-64.** Take a program of the middle whose numbers are those of `y`, and an account of permissions that
has what the program does with memory, and a line in it for the memory of `y`. If the functions that it calls answer what the program counts on,
then the code gives back `y`, and it's Safe. -/
theorem right (K : Speaks T) (p : Program) {β : Type} [Passed β] (x : α) (y : β) (gs : List Got)
    (ok : p.ok limits (Passed.words x).length = true) (fit : fits p = true) (words : Passed.words y = p.words (Passed.words x) gs)
    (gets : Gets T p.fns (Passed.words x) gs 0 p.steps) {held : List (Option (Erased Piece))}
    (account : Account (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : Passed.lent y = .empty) : Returns T (bytes p) x y (stack p) := by
  simp only [Program.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨few, oks⟩, -⟩, oka⟩, more⟩ := ok
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨same, short⟩, small⟩ := fit
  refine right_if p x y gs (stack p) words account i hi memory over (by rw [K.argument]; exact few) small fun place back s call true_ within => ?_
  obtain ⟨⟨fresh, comeBack⟩, even, ready⟩ := K.called.1 call.called
  have room : Room (bytes p) place (Mine x (stack p) s) (Loan x (bytes p) place s) :=
    ⟨fun _ h => .inl h, fun a h => h.elim (fun h => (call.apart a h).1) fun h => (call.room a h).1⟩
  have has : Has (Passed.words x) (K.get s.1) := fun i hi => by
    have e := call.argument.words i hi
    rw [K.argument] at e
    match i, (show i < 2 by omega) with
    | 0, _ | 1, _ => exact Option.some.inj e
  -- The function's own code, in three parts.
  let steps := codes (start p) 0 0 p.steps
  let answer := answerCode p.answer p.more (loaded 0 p.steps)
  have whole : bytes p = assemble steps ++ (assemble answer ++ (Instr.bytes .ret ++ p.fns.flatMap Fn.code)) := by
    simp [bytes, own, assemble, steps, answer]
  have ownLen : ownLength p = (assemble steps).length + (assemble answer).length + 1 := by
    rw [← same]; simp [own, assemble, steps, answer, Instr.bytes]; omega
  have sits : Sits (bytes p) (assemble steps ++ (assemble answer ++ Instr.bytes .ret)) 0 := ⟨[], p.fns.flatMap Fn.code, by rw [whole]; simp, rfl⟩
  obtain ⟨sits₁, sits⟩ := sits.split
  obtain ⟨sits₂, sits₃⟩ := sits.split
  have b₀ : Between K x (bytes p) place (stack p) s gs 0 0 s.1 s.2 s.2 :=
    ⟨⟨call.loaded, fresh⟩, by rw [← K.pc, call.begins]; exact (BitVec.add_zero _).symm, fun _ _ => rfl, ready, has, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨c₁, m₁, M, path₁, b₁, after, le⟩ := steps_right (start := start p) even short small room (fun a h => ⟨(call.room a h).2.2.2, (call.room a h).2.1⟩)
    (fun f hf => by have := fns_sit p.fns (assemble (own p (start p))) f hf; rw [same] at this; exact this)
    p.steps b₀ (Nat.zero_le _) oks gets true_ within sits₁ (fun f _ => by simp only [start, ownLen, steps]; omega) (Nat.le_refl _)
  obtain ⟨qa, va, ka⟩ := answer_right p.answer p.more (K.get c₁, m₁) le oka b₁.has b₁.got
  obtain ⟨path₂, loaded₂⟩ := go_on K room (is := answer) (fun i hi => (qa i hi).plain.onward) sits₂ b₁.loaded b₁.pc
    (fun a h => (Quiet.looks qa _ _ h).elim) fun a h => (Quiet.stores qa _ _ h).elim
  have pc₂ := run_pc (is := answer) (fun i hi => (qa i hi).plain.onward) (K.get c₁, m₁)
  rw [show (K.get c₁, m₁).1.pc = _ from b₁.pc, BitVec.add_assoc, ← BitVec.ofNat_add] at pc₂
  have k₂ := run_plain (is := answer) (fun i hi => (qa i hi).plain) (K.get c₁, m₁)
  have m₂ : (run (K.get c₁, m₁) answer).2 = m₁ := Quiet.mem qa _
  rw [m₂] at path₂ loaded₂
  have va : (run (K.get c₁, m₁) answer).1.r rax = _ := va
  have ka : 0 < p.more → (run (K.get c₁, m₁) answer).1.r rdx = _ := ka
  generalize (run (K.get c₁, m₁) answer).1 = k at *
  let c₂ := K.set c₁ k
  have e₂ : K.get c₂ = k := K.get_set ..
  have sp : k.r rsp = (K.get s.1).r rsp := (k₂ rsp (.inl rfl)).trans (b₁.kept rsp (.inl rfl))
  obtain ⟨path₃, -⟩ := one_of K room (c := c₂) (m := m₁) (i := .ret) sits₃ (by rw [e₂]; exact loaded₂) (by rw [e₂]; exact pc₂)
    (fun a h => .inr (.inr (.inr (by
      have h : row ((K.get c₂).r rsp) 8 a := h
      rw [K.slip, ← sp]; rwa [e₂] at h)))) fun a h => h.elim
  rw [e₂, K.set_set] at path₃
  let k₃ := (k.exec m₁ .ret).1
  have e₃ : K.get (K.set c₁ k₃) = k₃ := K.get_set ..
  have r₃ (q : Reg) (h : q ≠ rsp) : k₃.r q = k.r q := set_other _ _ h
  have slip (a : Word) (h : row ((K.get s.1).r rsp) 8 a) : ¬ Mine x (stack p) s a := by
    rw [← K.slip] at h
    exact fun h' => h'.elim (fun h' => (call.apart a h').2.2 h) fun h' => (call.room a h').2.2.1 h
  refine ⟨(K.set c₁ k₃, m₁), M, path₁.trans (path₂.trans path₃), ?_, fun i hi => ?_, after, b₁.off_, K.kept.2 ⟨⟨?_, fun q hq => ?_⟩, K.ready_set _ b₁.ready⟩⟩
  · show T.pc (K.set c₁ k₃) = back
    rw [K.pc, e₃, ← comeBack]
    refine (congrArg (wordAt m₁) sp).trans (wordAt_same fun a h => b₁.rest a (slip a h))
  · rw [K.answer]
    match i, hi with
    | 0, _ => show some ((K.get (K.set c₁ k₃)).r rax) = _; rw [e₃]; exact congrArg some ((r₃ rax (by decide)).trans va)
    | 1, hi =>
      have : 0 < p.more ∧ 1 < (Passed.words x).length := by simp [Program.words] at hi; omega
      show some ((K.get (K.set c₁ k₃)).r rdx) = _
      rw [e₃]
      refine congrArg some ((r₃ rdx (by decide)).trans ((ka this.1).trans ((b₁.has 1 this.2).trans ?_)))
      simp [Program.words]
    | i + 2, hi => simp [Program.words] at hi; omega
  · rw [e₃]; exact (set_same k rsp _).trans (congrArg (· + 8) sp)
  · rw [e₃]; exact (r₃ q (by rintro rfl; revert hq; decide)).trans ((k₂ q (.inr hq)).trans (b₁.kept q (.inr hq)))

end Leanlean.X86
