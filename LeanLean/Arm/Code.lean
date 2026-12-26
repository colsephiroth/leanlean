import LeanLean.Arm.Straight
import LeanLean.Middle

/-! # Layer 5: from the middle to Arm code, with the proof -/

namespace LeanLean.Arm
open Compile

/-! ## The code -/

/-- An argument can have as many numbers as Arm has registers for them. `mov` has room for 16 bits, and `strb` and `ldrb` for 12. -/
abbrev limits : Limits := { args := 8, number := 65536, offset := 4096 }

/-- The register that ends up with the number, if `d` is the first free one. The argument stays where it is, and loaded byte `k` is in
`x9` plus `k`. -/
def reg : Num → Nat → Reg
  | .arg i, _ => BitVec.ofNat 5 i
  | .got k, _ => BitVec.ofNat 5 (9 + k)
  | _, d => BitVec.ofNat 5 d

/-- The code that works the number out, using the registers from `d` on. -/
def code : Num → Nat → List Instr
  | .arg _, _ | .got _, _ => []
  | .lit n, d => [.mov (BitVec.ofNat 5 d) (BitVec.ofNat 16 n)]
  | .add a b, d => code a d ++ code b (d + 1) ++ [.add (BitVec.ofNat 5 d) (reg a d) (reg b (d + 1))]
  -- `limits` keeps these out.
  | .sub .., _ | .byte _, _ => []

/-- The code that puts the number in `x0`, with `d` as the first free register. -/
def answerCode : Num → Nat → List Instr
  | .arg 0, _ => []
  | .arg i, _ => [.add 0 (BitVec.ofNat 5 i) 31]
  | .got k, _ => [.add 0 (BitVec.ofNat 5 (9 + k)) 31]
  | .lit n, _ => [.mov 0 (BitVec.ofNat 16 n)]
  | .add a b, d => code a d ++ code b (d + 1) ++ [.add 0 (reg a d) (reg b (d + 1))]
  | .sub .., _ | .byte _, _ => []

/-- The part of the address that goes into the instruction itself. -/
def rest (p : Place) : BitVec 12 := BitVec.ofNat 12 (p.offset.getD 0)

/-- There's no way yet to call another function or to load and store eight bytes at once, so `limits` keeps that out. -/
def stepCode (g : Nat) : Step → List Instr
  | .load p => code p.base (9 + g) ++ [.ldrb (BitVec.ofNat 5 (9 + g)) (reg p.base (9 + g)) (rest p)]
  | .store p v => code v (9 + g) ++ code p.base (10 + g) ++ [.strb (reg v (9 + g)) (reg p.base (10 + g)) (rest p)]
  | .loadWord .. | .storeWord .. | .call .. => []

def codes : Nat → List Step → List Instr
  | _, [] => []
  | g, s :: ss => stepCode g s ++ codes (s.after g) ss

/-- The code before the final `ret`. It works in `x9` to `x15`, which Arm's rules leave free, and the answer goes to `x0`. -/
def body (p : Program) : List Instr := codes 0 p.steps ++ answerCode p.answer (9 + loaded 0 p.steps)

/-- The whole function, as bytes. -/
def bytes (p : Program) : List Byte := (body p ++ [Instr.ret 30]).flatMap Instr.bytes

/-! ## The proof -/

/-- The argument's numbers are in the first registers. -/
def Has (xs : List Word) (c : Core) : Prop := ∀ i (h : i < xs.length), c.x (BitVec.ofNat 5 i) = xs[i]

/-- The first `g` things that it got are in the registers from `x9` on. -/
def HasGot (gs : List (Got 64)) (g : Nat) (c : Core) : Prop := ∀ k < g, c.x (BitVec.ofNat 5 (9 + k)) = (gs[k]?.getD default).value.full

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .add d _ _ | .mov d _ => d.toNat < 18
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.writes {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) : writes s is = [] := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [Arm.writes, ih fun j hj => h j (.tail _ hj)]
    have := h i (.head _); cases i <;> first | rfl | exact this.elim

theorem Quiet.looks {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) (a : Word) : ¬ Looks s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.mem {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : Core × Mem 64) : (run s is).2 = s.2 := by
  rw [run_mem, Quiet.writes h]; rfl

theorem small {d : Nat} (h : d < 32) : (BitVec.ofNat 5 d).toNat = d := by simp; omega

theorem big {d : Nat} (h : d < 31) : BitVec.ofNat 5 d ≠ 31 := fun e => by
  have := congrArg BitVec.toNat e; rw [small (by omega)] at this; simp at this; omega

theorem get_small (c : Core) {d : Nat} (h : d < 31) : c.get (BitVec.ofNat 5 d) = c.x (BitVec.ofNat 5 d) := ite_eq_right (big h)

/-- What stays the same below `d` keeps the argument and the loaded bytes. -/
theorem Has.keep {xs : List Word} (few : xs.length ≤ 8) {c c' : Core} (has : Has xs c)
    (same : ∀ r : Reg, r.toNat < 9 → c'.x r = c.x r) : Has xs c' :=
  fun i hi => (same _ (by rw [small (by omega)]; omega)).trans (has i hi)
theorem HasGot.keep {gs : List (Got 64)} {g : Nat} (few : g ≤ 7) {c c' : Core} (got : HasGot gs g c)
    (same : ∀ r : Reg, r.toNat < 9 + g → c'.x r = c.x r) : HasGot gs g c' :=
  fun k hk => (same _ (by rw [small (by omega)]; omega)).trans (got k hk)

/-- The code for a number works it out, loads and stores nothing, and touches only its own registers. -/
theorem code_right {xs : List Word} (few : xs.length ≤ 8) {gs : List (Got 64)} {g : Nat} (e : Num) (d room : Nat) (s : Core × Mem 64)
    (lo : 9 + g ≤ d) (hi : d + room ≤ 17) (ok : e.ok limits xs.length g room = true) (has : Has xs s.1) (got : HasGot gs g s.1) :
    (∀ i ∈ code e d, Quiet i) ∧ reg e d ≠ 31 ∧ (run s (code e d)).1.x (reg e d) = e.eval xs gs ∧
      (reg e d).toNat ≤ d ∧
      ∀ r : Reg, r.toNat < d → (run s (code e d)).1.x r = s.1.x r := by
  induction e generalizing d room s with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    refine ⟨nofun, big (by omega), ?_, ?_, fun _ _ => rfl⟩
    · refine (has i hi).trans ?_; simp [Num.eval, hi]
    · rw [reg, small (by omega)]; omega
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    refine ⟨nofun, big (by omega), got k hk, ?_, fun _ _ => rfl⟩
    rw [reg, small (by omega)]; omega
  | lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := small (d := d) (by omega)
    refine ⟨?_, big (by omega), ?_, by rw [reg, hd]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi; cases List.mem_singleton.1 hi; show (BitVec.ofNat 5 d).toNat < 18; omega
    · refine (set_same _ _ (big (by omega))).trans ?_
      apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
    · intro r hr; exact set_other _ _ (by rintro rfl; omega)
  | add a b iha ihb =>
    simp only [Num.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hd := small (d := d) (by omega)
    obtain ⟨qa, na, va, ra, ka⟩ := iha d room s lo hi ok.1.2 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (run s (code a d)) (by omega) (by omega) ok.2
      (has.keep few fun r hr => ka r (by omega)) (got.keep (by omega) fun r hr => ka r (by omega))
    have va' : (run (run s (code a d)) (code b (d + 1))).1.x (reg a d) = a.eval xs gs := by
      rw [← va]; exact kb _ (by omega)
    refine ⟨?_, big (by omega), ?_, by rw [reg, hd]; exact Nat.le_refl _; all_goals nofun, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (qa i) (qb i)
      · cases List.mem_singleton.1 hi; show (BitVec.ofNat 5 d).toNat < 18; omega
    · rw [code, run_append, run_append]
      refine (set_same _ _ (big (by omega))).trans ?_
      rw [Core.get, Core.get, ite_eq_right na, ite_eq_right nb, va', vb]; rfl
    · intro r hr
      rw [code, run_append, run_append]
      exact (set_other _ _ (by rintro rfl; omega)).trans ((kb r (by omega)).trans (ka r hr))
  | sub | byte => simp [Num.ok, limits] at ok

/-- The address that the instruction works out is the one we mean. -/
theorem place_right {xs : List Word} {gs : List (Got 64)} {n g room : Nat} {p : Place} (ok : p.ok limits n g room = true) {v : Word}
    (base : v = p.base.eval xs gs) : v + (rest p).setWidth 64 = p.eval xs gs := by
  simp only [Place.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  subst base
  rw [Place.eval, BitVec.setWidth_eq]; unfold Place.number rest
  cases e : p.offset with
  | none => simp
  | some i =>
    rw [e] at ok; dsimp only; congr 1
    apply BitVec.eq_of_toNat_eq; simp at ok ⊢; omega

/-- The code for one step does what the step means. -/
theorem step_right {xs : List Word} (few : xs.length ≤ 8) {gs : List (Got 64)} {g : Nat} {fns : List Fn} (h : Step) (s : Core × Mem 64) (le : g ≤ 7)
    (ok : h.ok limits fns.length xs.length g = true) (has : Has xs s.1) (got : HasGot gs g s.1) (gets : (h.act xs gs g).Right s.2)
    (shape : Gets bare [] fns xs gs g [h]) :
    ¬ (h.act xs gs g).IsCall ∧ (∀ i ∈ stepCode g h, Plain i) ∧ writes s (stepCode g h) = stored [h.act xs gs g] ∧
      (∀ a, Looks s (stepCode g h) a → ∃ v, .got a v ∈ [h.act xs gs g]) ∧
      h.after g ≤ 7 ∧ HasGot gs (h.after g) (run s (stepCode g h)).1 ∧ ∀ r : Reg, r.toNat < 9 → (run s (stepCode g h)).1.x r = s.1.x r := by
  cases h with
  | load p =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have okb := ok.2; simp only [Place.ok, limits, Bool.and_eq_true] at okb
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few p.base (9 + g) (7 - g) s (by omega) (by omega) okb.1 has got
    have here := place_right ok.2 vb
    have hd := small (d := 9 + g) (by omega)
    refine ⟨id, ?_, ?_, ?_, ok.1, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact ⟨by omega, nb⟩
    · rw [stepCode, writes_append, Quiet.writes qb]; rfl
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · refine ⟨(gs[g]?.getD default).value.low, ?_⟩
        have : a = _ + _ := ha
        rw [this, here]; exact .head _
      · exact ha.elim
    · intro k hk
      rw [stepCode, run_append]
      by_cases e : k = g
      · subst e
        refine (set_same _ _ (big (by omega))).trans ?_
        obtain ⟨⟨b, is⟩, -⟩ := shape
        rw [here, Quiet.mem qb, is]
        exact congrArg (BitVec.setWidth 64) (gets.trans (by rw [is]; rfl))
      · have hk : k < g := by simp only [Step.after] at hk; omega
        have := small (d := 9 + k) (by omega)
        refine (set_other _ _ (fun e' => ?_)).trans ((kb _ (by omega)).trans (got k hk))
        have := congrArg BitVec.toNat e'; omega
    · intro r hr
      rw [stepCode, run_append]
      exact (set_other _ _ (by rintro rfl; omega)).trans (kb r (by omega))
  | store p v =>
    simp only [Step.ok, Bool.and_eq_true] at ok
    have okb := ok.2; simp only [Place.ok, limits, Bool.and_eq_true] at okb
    obtain ⟨qv, nv, vv, rv, kv⟩ := code_right few v (9 + g) (7 - g) s (by omega) (by omega) ok.1 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few p.base (10 + g) (7 - g - 1) (run s (code v (9 + g))) (by omega) (by omega) okb.1
      (has.keep few fun r hr => kv r (by omega)) (got.keep le kv)
    have same : ∀ r : Reg, r.toNat < 9 + g → (run s (stepCode g (.store p v))).1.x r = s.1.x r := by
      intro r hr
      rw [stepCode, run_append, run_append]
      exact (kb r (by omega)).trans (kv r hr)
    refine ⟨id, ?_, ?_, ?_, le, got.keep le same, fun r hr => same r (by omega)⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; exact nb
    · rw [stepCode, writes_append, writes_append, Quiet.writes qv, Quiet.writes qb, run_append]
      show [(_ + _, BitVec.setWidth 8 (Core.get _ _))] = [(_, _)]
      rw [place_right ok.2 vb, Core.get, ite_eq_right nv, kb _ (by omega), vv, Num.low_eval]
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim
  | loadWord | storeWord | call => simp [Step.ok, limits] at ok

theorem steps_right {xs : List Word} (few : xs.length ≤ 8) {gs : List (Got 64)} {g : Nat} {fns : List Fn} (hs : List Step) (s : Core × Mem 64) (le : g ≤ 7)
    (ok : oks limits fns.length xs.length g hs = true) (has : Has xs s.1) (got : HasGot gs g s.1) (gets : AllTrue s.2 (acts xs gs g hs))
    (shape : Gets bare [] fns xs gs g hs) :
    (∀ a ∈ acts xs gs g hs, ¬ a.IsCall) ∧ (∀ i ∈ codes g hs, Plain i) ∧ writes s (codes g hs) = stored (acts xs gs g hs) ∧
      (∀ a, Looks s (codes g hs) a → ∃ v, .got a v ∈ acts xs gs g hs) ∧
      loaded g hs ≤ 7 ∧ HasGot gs (loaded g hs) (run s (codes g hs)).1 ∧ ∀ r : Reg, r.toNat < 9 → (run s (codes g hs)).1.x r = s.1.x r := by
  induction hs generalizing g s with
  | nil => exact ⟨nofun, nofun, rfl, fun _ h => h.elim, le, got, fun _ _ => rfl⟩
  | cons h hs ih =>
    rw [oks, Bool.and_eq_true] at ok
    have split : acts xs gs g (h :: hs) = [h.act xs gs g] ++ acts xs gs (h.after g) hs := rfl
    have shape' : Gets bare [] fns xs gs g [h] ∧ Gets bare [] fns xs gs (h.after g) hs := by
      cases h <;> simp only [Gets, and_true, true_and] at shape ⊢ <;> exact shape
    obtain ⟨n, p, w, l, le', got', k⟩ := step_right few h s le ok.1 has got gets.1 shape'.1
    obtain ⟨n', p', w', l', le'', got'', k'⟩ := ih (run s (stepCode g h)) le' ok.2 (has.keep few k) got'
      (by rw [run_mem, w]; exact gets.2 _ (after_one.1 (after_stored (fun a ha => List.mem_singleton.1 ha ▸ n) _))) shape'.2
    rw [codes, split]
    refine ⟨fun a ha => (List.mem_append.1 ha).elim (fun ha => List.mem_singleton.1 ha ▸ n) (n' a), fun i hi => (List.mem_append.1 hi).elim (p i) (p' i), ?_, fun a ha => ?_, le'', ?_, fun r hr => ?_⟩
    · rw [writes_append, stored_append, w, w']
    · rcases (looks_append ..).1 ha with ha | ha
      · exact (l a ha).imp fun v => List.mem_append_left _
      · exact (l' a ha).imp fun v => List.mem_append_right _
    · rw [run_append]; exact got''
    · rw [run_append]; exact (k' r hr).trans (k r hr)

theorem answer_right {xs : List Word} (few : xs.length ≤ 8) {gs : List (Got 64)} {g : Nat} (e : Num) (s : Core × Mem 64) (le : g ≤ 7)
    (ok : e.ok limits xs.length g (7 - g) = true) (has : Has xs s.1) (got : HasGot gs g s.1) :
    (∀ i ∈ answerCode e (9 + g), Quiet i) ∧ (run s (answerCode e (9 + g))).1.x 0 = e.eval xs gs ∧
      ∀ r : Reg, 0 < r.toNat → r.toNat < 9 → (run s (answerCode e (9 + g))).1.x r = s.1.x r := by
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
    · show (s.1.set 0 (s.1.get _ + s.1.get 31)).x 0 = _
      rw [set_same s.1 _ (by decide), get_small _ (by omega), has _ hi]; simp [Num.eval, hi, Core.get]
  | .got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (s.1.set 0 (s.1.get _ + s.1.get 31)).x 0 = _
      rw [set_same s.1 _ (by decide), get_small _ (by omega), got _ hk]; simp [Num.eval, Core.get]
  | .lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (s.1.set 0 ((BitVec.ofNat 16 n).setWidth 64)).x 0 = _
      rw [set_same s.1 _ (by decide)]; apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
  | .add a b =>
    simp only [Num.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, na, va, ra, ka⟩ := code_right few a (9 + g) (7 - g) s (by omega) (by omega) ok.1.2 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few b (9 + g + 1) (7 - g - 1) (run s (code a (9 + g))) (by omega) (by omega) ok.2
      (has.keep few fun r hr => ka r (by omega)) (got.keep le ka)
    refine ⟨fun i hi => ?_, ?_, fun r lo hr => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (qa i) (qb i)
      · cases List.mem_singleton.1 hi; exact nine _ rfl
    · rw [answerCode, run_append, run_append]
      show ((run (run s (code a (9 + g))) (code b (9 + g + 1))).1.set 0 (Core.get _ (reg a (9 + g)) + Core.get _ (reg b (9 + g + 1)))).x 0 = _
      rw [set_same _ _ (by decide)]
      rw [Core.get, Core.get, ite_eq_right na, ite_eq_right nb, kb _ (by omega), va, vb]; rfl
    · rw [answerCode, run_append, run_append]
      exact (set_other _ _ (zero lo)).trans ((kb r (by omega)).trans (ka r (by omega)))
  | .sub .. | .byte _ => simp [Num.ok, limits] at ok

/-- **The compiler is right, on Arm.** Take a program of the middle whose numbers are those of `y`, and an account of permissions that
has what the program does with memory, and a line in it for the memory of `y`. Then the code gives back `y`, and it's Safe. -/
theorem right (p : Program) {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (gs : List (Got 64))
    (ok : p.ok limits (Passed.words 64 x).length = true) (words : p.words (Passed.words 64 x) gs = Passed.words 64 y)
    (gets : Gets bare [] p.fns (Passed.words 64 x) gs 0 p.steps) {ws : List (Act 64)} (acted : acts (Passed.words 64 x) gs 0 p.steps = ws)
    {held : List (Option (Erased (Piece 64)))} (account : Account (Passed.memory x) (Passed.lent x) ws held)
    (i : Nat) {last : Erased (Piece 64)} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : (Passed.lent y : List (Piece 64)) = []) (whole : Passed.whole 64 x ∧ Passed.whole 64 y) : Returns bare (bytes p) x y := by
  subst acted
  simp only [Program.ok, limits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨few, oks⟩, -⟩, oka⟩, -⟩ := ok
  refine (works_if x y 0 True account i hi memory over ?_).returns few (by decide) whole
  rw [← words]
  refine fun place back (s : Core × Mem 64) call out true_ within => ?_
  have call : Call bare (bytes p) place back x s := ⟨call.loaded, call.begins, call.argument, call.called, call.apart, out trivial, call.room⟩
  have has : Has (Passed.words 64 x) s.1 := fun i hi => by
    have e := call.argument.words i hi
    simpa only [List.getElem?_map, List.getElem?_range (show i < 8 by omega), Option.map_some, Option.some.injEq] using e
  obtain ⟨ns, ps, ws, ls, le, got, ks⟩ := steps_right few p.steps s (Nat.zero_le _) oks has (fun _ h => absurd h (Nat.not_lt_zero _)) true_ gets
  obtain ⟨qa, va, ka⟩ := answer_right few p.answer (run s (codes 0 p.steps)) le oka (has.keep few ks) got
  have w : writes s (body p) = stored (acts (Passed.words 64 x) gs 0 p.steps) := by
    rw [body, writes_append, ws, Quiet.writes qa]; exact List.append_nil _
  have plain : ∀ i ∈ body p, Plain i := fun i hi => (List.mem_append.1 hi).elim (ps i) fun h => (qa i h).plain
  have inside : ∀ v ∈ writes s (body p), (Passed.memory x).Has v.1 := by
    rw [w]; intro v hv; exact within _ (mem_stored hv)
  obtain ⟨path, back⟩ := straight plain call inside fun a ha => by
    rcases (looks_append ..).1 ha with ha | ha
    · obtain ⟨v, hv⟩ := ls a ha; exact within _ hv
    · exact (Quiet.looks qa _ _ ha).elim
  refine ⟨_, _, path.mono (fun _ h => h) (fun _ h => .inl h) (fun _ h => .inr h), back, fun i hi => ?_, after_stored ns _, fun a _ => ?_,
    fun r lo _ => ?_⟩
  · have hi8 : i < 8 := by simp [Program.words] at hi; omega
    simp only [List.getElem?_map, List.getElem?_range hi8, Option.map_some, Option.some.injEq]
    rw [run_append]
    show (run s (body p)).1.x _ = _
    simp only [body, run_append]
    match i, hi with
    | 0, _ => exact va
    | i + 1, hi =>
      have hi' : i + 1 < (Passed.words 64 x).length := by simp [Program.words] at hi; omega
      refine (ka _ (by rw [small (by omega)]; omega) (by rw [small (by omega)]; omega)).trans ?_
      refine (ks _ (by rw [small (by omega)]; omega)).trans ((has _ hi').trans ?_)
      simp [Program.words]
  · rw [run_append]; exact congrFun ((run_mem s (body p)).trans (by rw [w])) a
  · rw [run_append]; exact (run_plain plain s).2 r lo

end LeanLean.Arm
