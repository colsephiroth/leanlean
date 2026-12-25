import Leanlean.X86.Straight
import Leanlean.Middle

/-! # Layer 5: from the middle to x86-64 code, with the proof -/

namespace Leanlean.X86
open Compile

/-! ## The code -/

/-- A single value has at most two numbers in registers. `mov` has room for 32 bits. So have `load` and `store`, but there the highest bit is
for going back. -/
abbrev limits : Limits := { args := 2, number := 2 ^ 32, offset := 2 ^ 31 }

/-- The register of the argument's number `i`. -/
def param (i : Nat) : Reg := if i = 0 then rdi else rsi

/-- The registers to work in, from number 0 to number 6: the ones that a function may change, apart from the argument's. -/
def work (d : Nat) : Reg := [rax, rcx, rdx, 8, 9, 10, 11][d]?.getD rax

/-- The register that ends up with the number, if `work d` is the first free one. The argument stays where it is, and loaded byte `k` is in
`work k`. -/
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

def stepCode (g : Nat) : Step → List Instr
  | .load p => code p.base g ++ [.load (work g) (reg p.base g) (rest p)]
  | .store p v => code v g ++ code p.base (g + 1) ++ [.store (reg p.base (g + 1)) (rest p) (reg v g)]

def codes : Nat → List Step → List Instr
  | _, [] => []
  | g, s :: ss => stepCode g s ++ codes (s.after g) ss

/-- The first number of the answer goes to `rax`. If there's a second one, it's the argument's, and goes from `rsi` to `rdx`. -/
def answerCode (e : Num) (more d : Nat) : List Instr :=
  code e d ++ copy rax (reg e d) ++ if more = 0 then [] else [.mov rdx rsi]

/-- The code before the final `ret`. -/
def body (p : Program) : List Instr := codes 0 p.steps ++ answerCode p.answer p.more (loaded 0 p.steps)

/-- The whole function, as bytes. -/
def bytes (p : Program) : List Byte := assemble (body p ++ [.ret])

/-! ## The proof -/

/-- 0 for a register that the code leaves alone until the end, and d + 1 for `work d`. -/
def rank (q : Reg) : Nat := [1, 2, 3, 0, 0, 0, 0, 0, 4, 5, 6, 7, 0, 0, 0, 0][q.toNat]?.getD 0

theorem rank_work : ∀ d < 7, rank (work d) = d + 1 := by decide
theorem rank_param (i : Nat) : rank (param i) = 0 := by unfold param; split <;> rfl
theorem work_plain : ∀ d < 7, work d ≠ rsp ∧ work d ∉ theirs := by decide

/-- The argument's numbers are in their registers. -/
def Has (xs : List Word) (c : Core) : Prop := ∀ i (h : i < xs.length), c.r (param i) = xs[i]

/-- The first `g` loaded bytes are in the registers to work in. -/
def Got (gs : List Byte) (g : Nat) (c : Core) : Prop := ∀ k < g, c.r (work k) = (gs[k]?.getD 0).setWidth 64

/-- What stays the same below `d` keeps the argument and the loaded bytes. -/
theorem Has.keep {xs : List Word} {c c' : Core} {d : Nat} (has : Has xs c) (same : ∀ q, rank q ≤ d → c'.r q = c.r q) : Has xs c' :=
  fun i hi => (same _ (by rw [rank_param]; omega)).trans (has i hi)
theorem Got.keep {gs : List Byte} {g d : Nat} (few : g ≤ 7) (le : g ≤ d) {c c' : Core} (got : Got gs g c)
    (same : ∀ q, rank q ≤ d → c'.r q = c.r q) : Got gs g c' :=
  fun k hk => (same _ (by rw [rank_work k (by omega)]; omega)).trans (got k hk)

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .mov d _ | .num d _ | .add d _ => d ≠ rsp ∧ d ∉ theirs
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.writes {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) : writes s is = [] := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [X86.writes, ih fun j hj => h j (.tail _ hj)]
    have := h i (.head _); cases i <;> first | rfl | exact this.elim

theorem Quiet.looks {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) (a : Word) : ¬ Looks s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.mem {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem) : (run s is).2 = s.2 := by
  rw [run_mem, Quiet.writes h]; rfl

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
theorem code_right {xs : List Word} {gs : List Byte} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem)
    (le : g ≤ 7) (lo : g ≤ d) (hi : 0 < room → d + room ≤ 7) (ok : e.ok limits xs.length g room = true) (has : Has xs s.1) (got : Got gs g s.1) :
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
theorem place_right {xs : List Word} {gs : List Byte} {n g room : Nat} {p : Place} (ok : p.ok limits n g room = true) {v : Word}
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

/-- The code for one step does what the step means. -/
theorem step_right {xs : List Word} {gs : List Byte} {g : Nat} (h : Step) (s : Core × Mem) (le : g ≤ 7)
    (ok : h.ok limits xs.length g = true) (has : Has xs s.1) (got : Got gs g s.1) (gets : GetsRight s.2 [h.act xs gs g]) :
    (∀ i ∈ stepCode g h, Plain i) ∧ writes s (stepCode g h) = stored [h.act xs gs g] ∧
      (∀ a, Looks s (stepCode g h) a → ∃ v, .got a v ∈ [h.act xs gs g]) ∧
      h.after g ≤ 7 ∧ Got gs (h.after g) (run s (stepCode g h)).1 ∧ ∀ q, rank q ≤ 0 → (run s (stepCode g h)).1.r q = s.1.r q := by
  cases h with
  | load p =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qb, vb, rb, kb⟩ := code_right p.base g (7 - g) s le (Nat.le_refl _) (by omega) okb.1 has got
    have at_ := place_right ok.2 vb
    have rg := rank_work g ok.1
    refine ⟨?_, ?_, ?_, ok.1, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact work_plain g ok.1
    · rw [stepCode, writes_append, Quiet.writes qb]; rfl
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · refine ⟨gs[g]?.getD 0, ?_⟩
        have : a = _ + _ := ha
        rw [this, at_]; exact .head _
      · exact ha.elim
    · intro k hk
      rw [stepCode, run_append]
      by_cases e : k = g
      · subst e
        refine (set_same ..).trans ?_
        rw [at_, Quiet.mem qb]; exact congrArg (BitVec.setWidth 64) gets.1
      · have hk : k < g := by simp only [Step.after] at hk; omega
        have rk := rank_work k (by omega)
        exact (set_other _ _ (fun e' => by rw [e', rg] at rk; omega)).trans ((kb _ (by omega)).trans (got k hk))
    · intro q hq
      rw [stepCode, run_append]
      exact (set_other _ _ (by rintro rfl; omega)).trans (kb q (by omega))
  | store p v =>
    simp only [Step.ok, Bool.and_eq_true] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qv, vv, rv, kv⟩ := code_right v g (7 - g) s le (Nat.le_refl _) (by omega) ok.1 has got
    have got' := got.keep le (Nat.le_refl _) kv
    obtain ⟨qb, vb, rb, kb⟩ := code_right p.base (g + 1) (6 - g) (run s (code v g)) le (by omega) (by omega) okb.1 (has.keep kv) got'
    have same : ∀ q, rank q ≤ g → (run s (stepCode g (.store p v))).1.r q = s.1.r q := by
      intro q hq
      rw [stepCode, run_append, run_append]
      exact (kb q (by omega)).trans (kv q hq)
    refine ⟨?_, ?_, ?_, le, got.keep le (Nat.le_refl _) same, fun q hq => same q (by omega)⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; trivial
    · rw [stepCode, writes_append, writes_append, Quiet.writes qv, Quiet.writes qb, run_append]
      show [(_ + _, BitVec.setWidth 8 _)] = [(_, _)]
      rw [place_right ok.2 vb, kb _ (by omega), vv, Num.low_eval]
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim

theorem steps_right {xs : List Word} {gs : List Byte} {g : Nat} (hs : List Step) (s : Core × Mem) (le : g ≤ 7)
    (ok : oks limits xs.length g hs = true) (has : Has xs s.1) (got : Got gs g s.1) (gets : GetsRight s.2 (acts xs gs g hs)) :
    (∀ i ∈ codes g hs, Plain i) ∧ writes s (codes g hs) = stored (acts xs gs g hs) ∧
      (∀ a, Looks s (codes g hs) a → ∃ v, .got a v ∈ acts xs gs g hs) ∧
      loaded g hs ≤ 7 ∧ Got gs (loaded g hs) (run s (codes g hs)).1 ∧ ∀ q, rank q ≤ 0 → (run s (codes g hs)).1.r q = s.1.r q := by
  induction hs generalizing g s with
  | nil => exact ⟨nofun, rfl, fun _ h => h.elim, le, got, fun _ _ => rfl⟩
  | cons h hs ih =>
    rw [oks, Bool.and_eq_true] at ok
    have split : acts xs gs g (h :: hs) = [h.act xs gs g] ++ acts xs gs (h.after g) hs := rfl
    rw [split, getsRight_append] at gets
    obtain ⟨p, w, l, le', got', k⟩ := step_right h s le ok.1 has got gets.1
    obtain ⟨p', w', l', le'', got'', k'⟩ := ih (run s (stepCode g h)) le' ok.2 (has.keep k) got' (by rw [run_mem, w]; exact gets.2)
    rw [codes, split]
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (p i) (p' i), ?_, fun a ha => ?_, le'', ?_, fun q hq => ?_⟩
    · rw [writes_append, stored_append, w, w']
    · rcases (looks_append ..).1 ha with ha | ha
      · exact (l a ha).imp fun v => List.mem_append_left _
      · exact (l' a ha).imp fun v => List.mem_append_right _
    · rw [run_append]; exact got''
    · rw [run_append]; exact (k' q hq).trans (k q hq)

theorem answer_right {xs : List Word} {gs : List Byte} {g : Nat} (e : Num) (more : Nat) (s : Core × Mem) (le : g ≤ 7)
    (ok : e.ok limits xs.length g (7 - g) = true) (has : Has xs s.1) (got : Got gs g s.1) :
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

/-- **The compiler is right, on x86-64.** Take a program of the middle whose numbers are those of `y`, and an account of permissions that
has what the program does with memory, and a line in it for the memory of `y`. Then the code gives back `y`, and it's Safe. -/
theorem right (p : Program) {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (gs : List Byte)
    (ok : p.ok limits (Passed.words x).length = true) (words : Passed.words y = p.words (Passed.words x) gs)
    {held : List (Option (Erased Piece))}
    (account : Account (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : Passed.lent y = .empty) : Returns linux (bytes p) x y := by
  simp only [Program.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨few, oks⟩, -⟩, oka⟩, more⟩ := ok
  refine right_if p x y gs words account i hi memory over few fun place back (s : Core × Mem) call gets inside seen => ?_
  have has : Has (Passed.words x) s.1 := fun i hi => by
    have e := call.argument.words i hi
    match i, (show i < 2 by omega) with
    | 0, _ | 1, _ => exact Option.some.inj e
  obtain ⟨ps, ws, ls, le, got, ks⟩ := steps_right p.steps s (Nat.zero_le _) oks has (fun _ h => absurd h (Nat.not_lt_zero _)) gets
  obtain ⟨qa, va, ka⟩ := answer_right p.answer p.more (run s (codes 0 p.steps)) le oka (has.keep ks) got
  have w : writes s (body p) = stored (acts (Passed.words x) gs 0 p.steps) := by
    rw [body, writes_append, ws, Quiet.writes qa]; exact List.append_nil _
  have plain : ∀ i ∈ body p, Plain i := fun i hi => (List.mem_append.1 hi).elim (ps i) fun h => (qa i h).plain
  obtain ⟨reach, back, safe⟩ := straight plain call (by rw [w]; exact inside) fun a ha => by
    rcases (looks_append ..).1 ha with ha | ha
    · obtain ⟨v, hv⟩ := ls a ha; exact seen a v hv
    · exact (Quiet.looks qa _ _ ha).elim
  have last (q : Reg) (h : q ≠ rsp) : (run s (body p ++ [.ret])).1.r q = (run s (body p)).1.r q := by
    rw [run_append]; exact set_other _ _ h
  have kept := (run_plain plain s).2
  refine ⟨⟨_, reach, back, fun i hi => ?_, ?_, ?_, fun q hq => ?_⟩, safe⟩
  · match i, hi with
    | 0, _ => exact congrArg some ((last rax (by decide)).trans (by rw [body, run_append]; exact va))
    | 1, hi =>
      have : 0 < p.more ∧ 1 < (Passed.words x).length := by simp [Program.words] at hi; omega
      refine congrArg some ((last rdx (by decide)).trans ?_)
      rw [body, run_append]
      refine (ka this.1).trans ((ks rsi (Nat.le_refl _)).trans ((has 1 this.2).trans ?_))
      simp [Program.words]
    | i + 2, hi => simp [Program.words] at hi; omega
  · rw [run_append]; exact (run_mem s (body p)).trans (by rw [w])
  · rw [run_append]; exact (set_same (run s (body p)).1 rsp _).trans (congrArg (· + 8) (kept rsp (.inl rfl)))
  · exact (last q (by rintro rfl; revert hq; decide)).trans (kept q (.inr hq))

end Leanlean.X86
