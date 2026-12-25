import Leanlean.Straight
import Lean

/-! # Layer 5: the compiler, as far as it goes

It starts from a Lean function, not from what Lean's own compiler makes of it. So far it knows functions with one argument, that
only add, load and store bytes in memory they own, load bytes from memory they were lent, and never have to choose between two ways to go on.

There are three parts: a small language for the middle, a proof that covers everything in that language, and a command that
reads a Lean function. Only the proof matters for trust. If the command reads a function wrongly, the theorem doesn't check, and
there's no code.

It doesn't know what a `Buf` is. It opens up `Buf.get` and `Buf.set` like any other function, down to the steps with a permission in
`Permission.lean`. So a piece that you build yourself out of permissions works the same way.
-/

namespace Leanlean.Compile

/-! ## The middle

Everything here is about the numbers of the argument, called `xs`, and the bytes that were loaded on the way, called `gs`. -/

/-- A number that the code works out. -/
inductive Num where
  /-- One of the numbers that the argument is made of. -/
  | arg (i : Nat)
  /-- One of the bytes that were loaded. The first one has number 0. -/
  | got (k : Nat)
  | lit (n : Nat)
  | add (a b : Num)
  deriving Lean.ToExpr, Inhabited, BEq

/-- The address `base`, or a bit further on. -/
structure Place where
  base   : Num
  offset : Option Nat
  deriving Lean.ToExpr

inductive Step where
  /-- Load the byte at a place. It gets the next free number. -/
  | load (from_ : Place)
  /-- Put the lowest byte of `value` at a place. -/
  | store (to : Place) (value : Num)
  deriving Lean.ToExpr

/-- What's left of a function once it's taken apart: what it does with memory, one step after the other, and the first number of its
answer. The answer can have `more` numbers. Those are the argument's own, from the second one on. -/
structure Program where
  steps  : List Step
  answer : Num
  more   : Nat
  deriving Lean.ToExpr

namespace Num

/-- What it means, if these are the argument's numbers and the loaded bytes. -/
def eval (xs : List Word) (gs : List Byte) : Num → Word
  | arg i => xs[i]?.getD 0
  | got k => (gs[k]?.getD 0).setWidth 64
  | lit n => BitVec.ofNat 64 n
  | add a b => a.eval xs gs + b.eval xs gs

/-- What it means as a byte: the same sum, but with bytes. -/
def low (xs : List Word) (gs : List Byte) : Num → Byte
  | arg i => (xs[i]?.getD 0).setWidth 8
  | got k => gs[k]?.getD 0
  | lit n => BitVec.ofNat 8 n
  | add a b => a.low xs gs + b.low xs gs

/-- Working with bytes gives the lowest byte of working with whole numbers. -/
theorem low_eval (xs : List Word) (gs : List Byte) (e : Num) : (e.eval xs gs).setWidth 8 = e.low xs gs := by
  induction e with
  | add a b iha ihb => rw [eval, low, BitVec.setWidth_add _ _ (by decide), iha, ihb]
  | lit n => simp [eval, low]
  | _ => simp [eval, low]

/-- The register that ends up with the number, if `d` is the first free one. The argument stays where it is, and loaded byte `k` is in
`x9` plus `k`. -/
def reg : Num → Nat → Reg
  | arg i, _ => BitVec.ofNat 5 i
  | got k, _ => BitVec.ofNat 5 (9 + k)
  | _, d => BitVec.ofNat 5 d

/-- The code that works the number out, using the registers from `d` on. -/
def code : Num → Nat → List Instr
  | arg _, _ | got _, _ => []
  | lit n, d => [.mov (BitVec.ofNat 5 d) (BitVec.ofNat 16 n)]
  | add a b, d => a.code d ++ b.code (d + 1) ++ [.add (BitVec.ofNat 5 d) (a.reg d) (b.reg (d + 1))]

/-- Can we do this with `room` free registers, for an argument of `n` numbers, once `g` bytes are loaded? -/
def ok (n g : Nat) : Num → Nat → Bool
  | arg i, _ => i < n
  | got k, _ => k < g
  | lit v, room => v < 65536 && 1 ≤ room
  | add a b, room => 1 ≤ room && a.ok n g room && b.ok n g (room - 1)

/-- The code that puts the number in `x0`, with `d` as the first free register. -/
def answer : Num → Nat → List Instr
  | arg 0, _ => []
  | arg i, _ => [.add 0 (BitVec.ofNat 5 i) 31]
  | got k, _ => [.add 0 (BitVec.ofNat 5 (9 + k)) 31]
  | lit n, _ => [.mov 0 (BitVec.ofNat 16 n)]
  | add a b, d => a.code d ++ b.code (d + 1) ++ [.add 0 (a.reg d) (b.reg (d + 1))]

end Num

def Place.eval (xs : List Word) (gs : List Byte) (p : Place) : Word :=
  match p.offset with | none => p.base.eval xs gs | some i => p.base.eval xs gs + BitVec.ofNat 64 i

/-- The part of the address that goes into the instruction itself. -/
def Place.rest (p : Place) : BitVec 12 := BitVec.ofNat 12 (p.offset.getD 0)

def Place.ok (n g : Nat) (p : Place) (room : Nat) : Bool := p.base.ok n g room && p.offset.getD 0 < 4096

namespace Step

/-- How many bytes are loaded after this step, if it was `g` before? -/
def after (g : Nat) : Step → Nat
  | load _ => g + 1
  | store .. => g

/-- What it does with memory, if `g` bytes are loaded already. -/
def act (xs : List Word) (gs : List Byte) (g : Nat) : Step → Act
  | load p => .got (p.eval xs gs) (gs[g]?.getD 0)
  | store p v => .put (p.eval xs gs) (v.low xs gs)

def code (g : Nat) : Step → List Instr
  | load p => p.base.code (9 + g) ++ [.ldrb (BitVec.ofNat 5 (9 + g)) (p.base.reg (9 + g)) p.rest]
  | store p v => v.code (9 + g) ++ p.base.code (10 + g) ++ [.strb (v.reg (9 + g)) (p.base.reg (10 + g)) p.rest]

def ok (n g : Nat) : Step → Bool
  | load p => g < 7 && p.ok n g (7 - g)
  | store p v => v.ok n g (7 - g) && p.ok n g (6 - g)

end Step

/-! The same for a whole list of steps, with `g` bytes loaded before the first one. -/

def acts (xs : List Word) (gs : List Byte) : Nat → List Step → List Act
  | _, [] => []
  | g, s :: ss => s.act xs gs g :: acts xs gs (s.after g) ss

def codes : Nat → List Step → List Instr
  | _, [] => []
  | g, s :: ss => s.code g ++ codes (s.after g) ss

def oks (n : Nat) : Nat → List Step → Bool
  | _, [] => true
  | g, s :: ss => s.ok n g && oks n (s.after g) ss

def loaded (g : Nat) (ss : List Step) : Nat := ss.foldl Step.after g

namespace Program

/-- The code before the final `ret`. It works in `x9` to `x15`, which Arm's rules leave free, and the answer goes to `x0`. -/
def body (p : Program) : List Instr := codes 0 p.steps ++ p.answer.answer (9 + loaded 0 p.steps)

/-- The whole function, as bytes. -/
def bytes (p : Program) : List Byte := (p.body ++ [Instr.ret 30]).flatMap Instr.bytes

def words (p : Program) (xs : List Word) (gs : List Byte) : List Word := p.answer.eval xs gs :: xs.tail.take p.more
def ok (p : Program) (n : Nat) : Bool :=
  n ≤ 8 && oks n 0 p.steps && loaded 0 p.steps ≤ 7 && p.answer.ok n (loaded 0 p.steps) (7 - loaded 0 p.steps)

end Program

/-! ## The proof -/

/-- The argument's numbers are in the first registers. -/
def Has (xs : List Word) (c : ArmCore) : Prop := ∀ i (h : i < xs.length), c.x (BitVec.ofNat 5 i) = xs[i]

/-- The first `g` loaded bytes are in the registers from `x9` on. -/
def Got (gs : List Byte) (g : Nat) (c : ArmCore) : Prop := ∀ k < g, c.x (BitVec.ofNat 5 (9 + k)) = (gs[k]?.getD 0).setWidth 64

/-- An instruction that only works something out. -/
def Quiet : Instr → Prop
  | .add d _ _ | .mov d _ => d.toNat < 18
  | _ => False

theorem Quiet.plain {i : Instr} (h : Quiet i) : Plain i := by cases i <;> first | exact h | exact h.elim

theorem Quiet.writes {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : ArmCore × Mem) : writes s is = [] := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [Compile.writes, ih fun j hj => h j (.tail _ hj)]
    have := h i (.head _); cases i <;> first | rfl | exact this.elim

theorem Quiet.looks {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : ArmCore × Mem) (a : Word) : ¬ Looks s is a := by
  induction is generalizing s with
  | nil => exact id
  | cons i is ih =>
    rintro (l | l)
    · have := h i (.head _); cases i <;> first | exact l | exact this
    · exact ih (fun j hj => h j (.tail _ hj)) _ l

theorem Quiet.mem {is : List Instr} (h : ∀ i ∈ is, Quiet i) (s : ArmCore × Mem) : (run s is).2 = s.2 := by
  rw [run_mem, Quiet.writes h]; rfl

theorem small {d : Nat} (h : d < 32) : (BitVec.ofNat 5 d).toNat = d := by simp; omega

theorem big {d : Nat} (h : d < 31) : BitVec.ofNat 5 d ≠ 31 := fun e => by
  have := congrArg BitVec.toNat e; rw [small (by omega)] at this; simp at this; omega

theorem get_small (c : ArmCore) {d : Nat} (h : d < 31) : c.get (BitVec.ofNat 5 d) = c.x (BitVec.ofNat 5 d) := ite_eq_right (big h)

/-- What stays the same below `d` keeps the argument and the loaded bytes. -/
theorem Has.keep {xs : List Word} (few : xs.length ≤ 8) {c c' : ArmCore} (has : Has xs c)
    (same : ∀ r : Reg, r.toNat < 9 → c'.x r = c.x r) : Has xs c' :=
  fun i hi => (same _ (by rw [small (by omega)]; omega)).trans (has i hi)
theorem Got.keep {gs : List Byte} {g : Nat} (few : g ≤ 7) {c c' : ArmCore} (got : Got gs g c)
    (same : ∀ r : Reg, r.toNat < 9 + g → c'.x r = c.x r) : Got gs g c' :=
  fun k hk => (same _ (by rw [small (by omega)]; omega)).trans (got k hk)

/-- The code for a number works it out, loads and stores nothing, and touches only its own registers. -/
theorem code_right {xs : List Word} (few : xs.length ≤ 8) {gs : List Byte} {g : Nat} (e : Num) (d room : Nat) (s : ArmCore × Mem)
    (lo : 9 + g ≤ d) (hi : d + room ≤ 17) (ok : e.ok xs.length g room = true) (has : Has xs s.1) (got : Got gs g s.1) :
    (∀ i ∈ e.code d, Quiet i) ∧ e.reg d ≠ 31 ∧ (run s (e.code d)).1.x (e.reg d) = e.eval xs gs ∧
      (e.reg d).toNat ≤ d ∧
      ∀ r : Reg, r.toNat < d → (run s (e.code d)).1.x r = s.1.x r := by
  induction e generalizing d room s with
  | arg i =>
    have hi : i < xs.length := by simpa [Num.ok] using ok
    refine ⟨nofun, big (by omega), ?_, ?_, fun _ _ => rfl⟩
    · refine (has i hi).trans ?_; simp [Num.eval, hi]
    · rw [Num.reg, small (by omega)]; omega
  | got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    refine ⟨nofun, big (by omega), got k hk, ?_, fun _ _ => rfl⟩
    rw [Num.reg, small (by omega)]; omega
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
    obtain ⟨qa, na, va, ra, ka⟩ := iha d room s lo hi ok.1.2 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := ihb (d + 1) (room - 1) (run s (a.code d)) (by omega) (by omega) ok.2
      (has.keep few fun r hr => ka r (by omega)) (got.keep (by omega) fun r hr => ka r (by omega))
    have va' : (run (run s (a.code d)) (b.code (d + 1))).1.x (a.reg d) = a.eval xs gs := by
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

/-- The address that the instruction works out is the one we mean. -/
theorem place_right {xs : List Word} {gs : List Byte} {n g room : Nat} {p : Place} (ok : p.ok n g room = true) {v : Word}
    (base : v = p.base.eval xs gs) : v + p.rest.setWidth 64 = p.eval xs gs := by
  simp only [Place.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  subst base
  unfold Place.eval Place.rest
  cases e : p.offset with
  | none => simp
  | some i =>
    rw [e] at ok; dsimp only; congr 1
    apply BitVec.eq_of_toNat_eq; simp at ok ⊢; omega

/-- The code for one step does what the step means. -/
theorem step_right {xs : List Word} (few : xs.length ≤ 8) {gs : List Byte} {g : Nat} (h : Step) (s : ArmCore × Mem) (le : g ≤ 7)
    (ok : h.ok xs.length g = true) (has : Has xs s.1) (got : Got gs g s.1) (gets : GetsRight s.2 [h.act xs gs g]) :
    (∀ i ∈ h.code g, Plain i) ∧ writes s (h.code g) = stored [h.act xs gs g] ∧
      (∀ a, Looks s (h.code g) a → ∃ v, .got a v ∈ [h.act xs gs g]) ∧
      h.after g ≤ 7 ∧ Got gs (h.after g) (run s (h.code g)).1 ∧ ∀ r : Reg, r.toNat < 9 → (run s (h.code g)).1.x r = s.1.x r := by
  cases h with
  | load p =>
    simp only [Step.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few p.base (9 + g) (7 - g) s (by omega) (by omega) okb.1 has got
    have here := place_right ok.2 vb
    have hd := small (d := 9 + g) (by omega)
    refine ⟨?_, ?_, ?_, ok.1, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact (qb i hi).plain
      · cases List.mem_singleton.1 hi; exact ⟨by omega, nb⟩
    · rw [Step.code, writes_append, Quiet.writes qb]; rfl
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha | ha
      · exact (Quiet.looks qb _ _ ha).elim
      · refine ⟨gs[g]?.getD 0, ?_⟩
        have : a = _ + _ := ha
        rw [this, here]; exact .head _
      · exact ha.elim
    · intro k hk
      rw [Step.code, run_append]
      by_cases e : k = g
      · subst e
        refine (set_same _ _ (big (by omega))).trans ?_
        rw [here, Quiet.mem qb]; exact congrArg (BitVec.setWidth 64) gets.1
      · have hk : k < g := by simp only [Step.after] at hk; omega
        have := small (d := 9 + k) (by omega)
        refine (set_other _ _ (fun e' => ?_)).trans ((kb _ (by omega)).trans (got k hk))
        have := congrArg BitVec.toNat e'; omega
    · intro r hr
      rw [Step.code, run_append]
      exact (set_other _ _ (by rintro rfl; omega)).trans (kb r (by omega))
  | store p v =>
    simp only [Step.ok, Bool.and_eq_true] at ok
    have okb := ok.2; simp only [Place.ok, Bool.and_eq_true] at okb
    obtain ⟨qv, nv, vv, rv, kv⟩ := code_right few v (9 + g) (7 - g) s (by omega) (by omega) ok.1 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few p.base (10 + g) (6 - g) (run s (v.code (9 + g))) (by omega) (by omega) okb.1
      (has.keep few fun r hr => kv r (by omega)) (got.keep le kv)
    have same : ∀ r : Reg, r.toNat < 9 + g → (run s (Step.code g (.store p v))).1.x r = s.1.x r := by
      intro r hr
      rw [Step.code, run_append, run_append]
      exact (kb r (by omega)).trans (kv r hr)
    refine ⟨?_, ?_, ?_, le, got.keep le same, fun r hr => same r (by omega)⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact ((List.mem_append.1 hi).elim (qv i) (qb i)).plain
      · cases List.mem_singleton.1 hi; exact nb
    · rw [Step.code, writes_append, writes_append, Quiet.writes qv, Quiet.writes qb, run_append]
      show [(_ + _, BitVec.setWidth 8 (ArmCore.get _ _))] = [(_, _)]
      rw [place_right ok.2 vb, ArmCore.get, ite_eq_right nv, kb _ (by omega), vv, Num.low_eval]
    · intro a ha
      rcases (looks_append ..).1 ha with ha | ha
      · rcases (looks_append ..).1 ha with ha | ha
        · exact (Quiet.looks qv _ _ ha).elim
        · exact (Quiet.looks qb _ _ ha).elim
      · exact (ha.elim id id).elim

theorem steps_right {xs : List Word} (few : xs.length ≤ 8) {gs : List Byte} {g : Nat} (hs : List Step) (s : ArmCore × Mem) (le : g ≤ 7)
    (ok : oks xs.length g hs = true) (has : Has xs s.1) (got : Got gs g s.1) (gets : GetsRight s.2 (acts xs gs g hs)) :
    (∀ i ∈ codes g hs, Plain i) ∧ writes s (codes g hs) = stored (acts xs gs g hs) ∧
      (∀ a, Looks s (codes g hs) a → ∃ v, .got a v ∈ acts xs gs g hs) ∧
      loaded g hs ≤ 7 ∧ Got gs (loaded g hs) (run s (codes g hs)).1 ∧ ∀ r : Reg, r.toNat < 9 → (run s (codes g hs)).1.x r = s.1.x r := by
  induction hs generalizing g s with
  | nil => exact ⟨nofun, rfl, fun _ h => h.elim, le, got, fun _ _ => rfl⟩
  | cons h hs ih =>
    rw [oks, Bool.and_eq_true] at ok
    have split : acts xs gs g (h :: hs) = [h.act xs gs g] ++ acts xs gs (h.after g) hs := rfl
    rw [split, getsRight_append] at gets
    obtain ⟨p, w, l, le', got', k⟩ := step_right few h s le ok.1 has got gets.1
    obtain ⟨p', w', l', le'', got'', k'⟩ := ih (run s (h.code g)) le' ok.2 (has.keep few k) got'
      (by rw [run_mem, w]; exact gets.2)
    rw [codes, split]
    refine ⟨fun i hi => (List.mem_append.1 hi).elim (p i) (p' i), ?_, fun a ha => ?_, le'', ?_, fun r hr => ?_⟩
    · rw [writes_append, stored_append, w, w']
    · rcases (looks_append ..).1 ha with ha | ha
      · exact (l a ha).imp fun v => List.mem_append_left _
      · exact (l' a ha).imp fun v => List.mem_append_right _
    · rw [run_append]; exact got''
    · rw [run_append]; exact (k' r hr).trans (k r hr)

theorem answer_right {xs : List Word} (few : xs.length ≤ 8) {gs : List Byte} {g : Nat} (e : Num) (s : ArmCore × Mem) (le : g ≤ 7)
    (ok : e.ok xs.length g (7 - g) = true) (has : Has xs s.1) (got : Got gs g s.1) :
    (∀ i ∈ e.answer (9 + g), Quiet i) ∧ (run s (e.answer (9 + g))).1.x 0 = e.eval xs gs ∧
      ∀ r : Reg, 0 < r.toNat → r.toNat < 9 → (run s (e.answer (9 + g))).1.x r = s.1.x r := by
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
      rw [set_same s.1 _ (by decide), get_small _ (by omega), has _ hi]; simp [Num.eval, hi, ArmCore.get]
  | .got k =>
    have hk : k < g := by simpa [Num.ok] using ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (s.1.set 0 (s.1.get _ + s.1.get 31)).x 0 = _
      rw [set_same s.1 _ (by decide), get_small _ (by omega), got _ hk]; simp [Num.eval, ArmCore.get]
  | .lit n =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨fun j hj => ?_, ?_, fun r lo _ => set_other _ _ (zero lo)⟩
    · cases List.mem_singleton.1 hj; exact nine _ rfl
    · show (s.1.set 0 ((BitVec.ofNat 16 n).setWidth 64)).x 0 = _
      rw [set_same s.1 _ (by decide)]; apply BitVec.eq_of_toNat_eq; simp [Num.eval]; omega
  | .add a b =>
    simp only [Num.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨qa, na, va, ra, ka⟩ := code_right few a (9 + g) (7 - g) s (by omega) (by omega) ok.1.2 has got
    obtain ⟨qb, nb, vb, rb, kb⟩ := code_right few b (9 + g + 1) (7 - g - 1) (run s (a.code (9 + g))) (by omega) (by omega) ok.2
      (has.keep few fun r hr => ka r (by omega)) (got.keep le ka)
    refine ⟨fun i hi => ?_, ?_, fun r lo hr => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · exact (List.mem_append.1 hi).elim (qa i) (qb i)
      · cases List.mem_singleton.1 hi; exact nine _ rfl
    · rw [Num.answer, run_append, run_append]
      show ((run (run s (a.code (9 + g))) (b.code (9 + g + 1))).1.set 0 (ArmCore.get _ (a.reg (9 + g)) + ArmCore.get _ (b.reg (9 + g + 1)))).x 0 = _
      rw [set_same _ _ (by decide)]
      rw [ArmCore.get, ArmCore.get, ite_eq_right na, ite_eq_right nb, kb _ (by omega), va, vb]; rfl
    · rw [Num.answer, run_append, run_append]
      exact (set_other _ _ (zero lo)).trans ((kb r (by omega)).trans (ka r (by omega)))

/-- **The compiler is right.** Take a program of the middle whose numbers are those of `y`, and an account of permissions that
has what the program does with memory, and a line in it for the memory of `y`. Then the code gives back `y`, and it's Safe. -/
theorem right (p : Program) {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (gs : List Byte)
    (ok : p.ok (Passed.words x).length = true) (words : Passed.words y = p.words (Passed.words x) gs)
    {held : List (Option (Erased Piece))}
    (account : Account (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held)
    (i : Nat) {last : Erased Piece} (hi : held[i]? = some (some last)) (memory : Passed.memory y = last.out)
    (over : Passed.lent y = .empty) : Returns p.bytes x y := by
  simp only [Program.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨few, oks⟩, -⟩, oka⟩ := ok
  have all : ∀ {place back : Word} {s : ArmCore × Mem}, Call p.bytes place back x s →
      Account.Right (Passed.memory x) (Passed.lent x) (acts (Passed.words x) gs 0 p.steps) held ∧ (∀ i ∈ p.body, Plain i) ∧
      writes s p.body = stored (acts (Passed.words x) gs 0 p.steps) ∧
      (∀ a, Looks s p.body a → may (Passed.memory x).Has (Passed.lent x).Has a) ∧ Has (Passed.words y) (run s p.body).1 := by
    intro place back s call
    have r := account.right
    have has : Has (Passed.words x) s.1 := call.argument.words
    obtain ⟨ps, ws, ls, le, got, ks⟩ := steps_right few p.steps s (Nat.zero_le _) oks has (fun _ h => absurd h (Nat.not_lt_zero _))
      (r.gets (fun a ha => (call.apart a ha).2) _ call.argument.memory call.argument.lent)
    obtain ⟨qa, va, ka⟩ := answer_right few p.answer (run s (codes 0 p.steps)) le oka (has.keep few ks) got
    refine ⟨r, fun i hi => (List.mem_append.1 hi).elim (ps i) fun h => (qa i h).plain, ?_, fun a ha => ?_, ?_⟩
    · rw [Program.body, writes_append, ws, Quiet.writes qa]; exact List.append_nil _
    · rcases (looks_append ..).1 ha with ha | ha
      · obtain ⟨v, hv⟩ := ls a ha; exact r.seen a v hv
      · exact (Quiet.looks qa _ _ ha).elim
    · intro i hi
      simp only [words, Program.body, run_append] at hi ⊢
      match i, hi with
      | 0, _ => exact va
      | i + 1, hi =>
        have hi' : i + 1 < (Passed.words x).length := by simp [Program.words] at hi; omega
        refine (ka _ (by rw [small (by omega)]; omega) (by rw [small (by omega)]; omega)).trans ?_
        refine (ks _ (by rw [small (by omega)]; omega)).trans ((has _ hi').trans ?_)
        simp [Program.words]
  have ends (s : ArmCore × Mem) : (run s (p.body ++ [.ret 30])).2 = (run s p.body).2 := by rw [run_append]; rfl
  refine ⟨?_, ?_, fun a ha => account.right.part i last hi a (memory ▸ ha), over⟩
  · intro place back (s : ArmCore × Mem) call
    obtain ⟨r, plain, w, looks, has⟩ := all call
    obtain ⟨run', back, -⟩ := straight plain call (by rw [w]; exact r.inside) looks
    refine ⟨_, run', back, ⟨fun i hi => ?_, ?_, ?_⟩, fun a ha => ?_, fun r lo _ => ?_⟩
    · rw [run_append]; exact has i hi
    · rw [ends, memory, run_mem, w]; exact r.true_ _ call.argument.memory i last hi
    · rw [over]; nofun
    · rw [ends, run_mem, w]; exact put_other _ fun v hv e => ha (e ▸ r.inside v hv)
    · rw [run_append]; exact (run_plain plain s).2 r lo
  · intro place back (s : ArmCore × Mem) call
    obtain ⟨r, plain, w, looks, -⟩ := all call
    exact (straight plain call (by rw [w]; exact r.inside) looks).2.2

/-! ## The command

It goes through the function the way a machine would: arguments first, then what's done with them. Every permission it meets
gets a line in the account, and every step with a permission is one rule of `Account`. A byte is loaded at the moment when the function
looks at it, so a later store can't change it. Nothing here has to be trusted. -/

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

/-- A byte that was loaded, or one that gets stored. -/
structure Moved where
  /-- What the reader writes for a loaded byte until it's done. -/
  hole? : Option Lean.Expr
  place : Lean.Expr
  byte  : Lean.Expr
  deriving Inhabited

structure Reading where
  start   : Lean.Expr
  lent    : Lean.Expr
  tokens  : Array Token := #[]
  /-- The permission that's only lent to the function, if there is one: what the reader writes for it. It's not a line in the account. -/
  loan?   : Option Lean.Expr := none
  /-- What happened to memory so far. -/
  moved   : Array Moved := #[]
  /-- Everything that the reader has written something else for, oldest first. -/
  holes   : Array (Lean.Expr × Lean.Expr) := #[]
  /-- The proof that the account is as it is: its type is `Account start lent moved tokens`. -/
  account : Lean.Expr
  /-- The function's argument, and the same with placeholders in it. -/
  arg     : Lean.Expr
  opened  : Lean.Expr := arg

abbrev ReadM := StateRefT Reading MetaM

/-- Put back what the placeholders stand for. -/
def known (e : Lean.Expr) : ReadM Lean.Expr := do
  let s ← get
  let e := e.replace fun x => if x == s.opened then some s.arg else none
  return s.holes.foldr (fun (hole, term) e => e.replace fun x => if x == hole then some term else none) e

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
  let ws ← mkListLit (mkConst ``Act) (s.moved.map fun m =>
    mkApp2 (mkConst (if m.hole?.isSome then ``Act.got else ``Act.put)) m.place m.byte).toList
  let held ← mkListLit lineType (← s.tokens.mapM fun t => pure <|
    if t.live then someLine t.piece else mkApp (mkConst ``none [0]) pieceType).toList
  set { s with account := mkAppN (mkConst rule) (#[s.start, s.lent, ws, held, s.account] ++ args) }

def addToken (term piece : Lean.Expr) : ReadM Lean.Expr := do
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Permission) piece)
  modify fun s => { s with tokens := s.tokens.push { hole, term, piece }, holes := s.holes.push (hole, term) }
  return hole

/-- Which line of the account a permission is on. It has to be there still. -/
def line (own : Lean.Expr) : ReadM Nat := do
  if (← get).loan? == some own then
    throwError "This is only lent to the function:{indentExpr (whole (← known own))}\n\
      It may look at it, but not change it or keep it."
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

/-- Load a byte. `term` is how Lean says it. -/
def load (own p x piece part term : Lean.Expr) : ReadM Lean.Expr := do
  let s ← get
  if s.loan? == some own then
    step ``Account.lookLent #[piece, ← mkAppM ``Erased.out_mk #[s.lent], p, x, part]
  else
    let i ← line own
    step ``Account.look #[toExpr i, piece, isThere piece, p, x, part]
  let hole ← mkFreshExprSyntheticOpaqueMVar (mkConst ``UInt8)
  let byte := mkApp (mkConst ``UInt8.toBitVec) (← mkAppM ``Erased.out #[x])
  modify fun s => { s with
    moved := s.moved.push { hole? := hole, place := mkApp2 (mkConst ``Ptr.addr) (mkConst ``UInt8) p, byte }
    holes := s.holes.push (hole, term) }
  return hole

/-- Is this a number that a machine works out, with something in it that the reader has met? Then there may be a byte to load. -/
def mayLoad (e : Lean.Expr) : MetaM Bool := do
  unless e.hasExprMVar do return false
  let type ← whnfR (← inferType e)
  return type.isConstOf ``UInt8 || type.isConstOf ``UInt64 || type.isAppOf ``BitVec

/-- Is there a permission somewhere in a value of this type? -/
def carries (e : Lean.Expr) : ReadM Bool := do
  if ← Once.isGone e then return false
  return !(← Once.atoms .copy (← known (← inferType e))).isEmpty

/-- Work `e` out as far as it has to do with permissions and with loading. What comes back has the reader's placeholders for them, and no
steps left to do. -/
partial def goThrough (e : Lean.Expr) : ReadM Lean.Expr := do
  let e := (← instantiateMVars e).consumeMData
  if e.isMVar || !((← carries e) || (← mayLoad e)) then return e
  match e with
  | .letE _ _ v b _ => goThrough (b.instantiate1 (← goThrough v))
  | .proj _ i s => part e (← goThrough s) i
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
      | ``Ptr.readIn, #[α, inst, p, x, c, own, h] =>
        unless ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) do
          oops e "So far I can only load single bytes."
        let own ← goThrough own
        load own p x c h (mkAppN e.getAppFn #[α, inst, p, x, c, own, h])
      -- Arithmetic: only the parts can have something to load in them.
      | ``HAdd.hAdd, _ | ``UInt64.toBitVec, _ | ``UInt8.toBitVec, _ | ``UInt8.toUInt64, _ | ``BitVec.setWidth, _ =>
        return mkAppN e.getAppFn (← args.mapM goThrough)
      | ``OfNat.ofNat, _ | ``BitVec.ofNat, _ | ``UInt64.ofNat, _ => return e
      | ``Ptr.write, #[α, inst, p, x, own, y] =>
        unless ← isDefEq α (mkConst ``UInt8) <&&> isDefEq inst (mkConst ``instStoredUInt8) do
          oops e "So far I can only store single bytes."
        let own ← goThrough own
        let y ← goThrough y
        let i ← line own
        let holds (v : Lean.Expr) := do mkAppM ``Erased.mk #[mkAppN (mkConst ``Ptr.holds) #[α, inst, p, ← mkAppM ``Erased.out #[v]]]
        step ``Account.write #[toExpr i, p, ← mkAppM ``Erased.out #[x], isThere (← holds x), y]
        crossOff i
        let m : Moved := { hole? := none, place := mkApp2 (mkConst ``Ptr.addr) α p, byte := mkApp (mkConst ``UInt8.toBitVec) y }
        modify fun s => { s with moved := s.moved.push m }
        addToken (mkAppN e.getAppFn #[α, inst, p, x, own, y]) (← holds (← mkAppM ``Erased.mk #[y]))
      | _, _ =>
        if privateToUserName f == `Leanlean.Permission.mk then oops e "This makes up a permission out of nothing."
        if let some (.ctorInfo _) := (← getEnv).find? f then return mkAppN e.getAppFn (← args.mapM goThrough)
        if let some info ← getProjectionFnInfo? f then
          if !info.fromClass && args.size > info.numParams then
            let field ← part (mkAppN e.getAppFn args[:info.numParams + 1]) (← goThrough args[info.numParams]!) info.i
            let rest := args[info.numParams + 1:]
            return ← if rest.size = 0 then pure field else goThrough (mkAppN field rest)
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
  /-- `field`, which is field `i` of something that has been worked out. A plain number like an address can stay as it is. -/
  part (field s : Lean.Expr) (i : Nat) : ReadM Lean.Expr := do
    let s ← whnfCore s
    unless (← carries field) || (← isConstructorApp s) do return field
    let some e ← projectCore? s i | oops s "I can't tell what's in here."
    goThrough e

/-- The argument, taken apart as far as there are permissions in it. If it's the function's own, the first line of the account is for the
one that's in there. -/
partial def openUp (x : Lean.Expr) (lent : Bool) : ReadM Lean.Expr := do
  unless ← carries x do return x
  let type ← whnf (← inferType x)
  if type.isAppOf ``Permission then
    let s ← get
    unless s.holes.isEmpty do oops x "So far an argument can only have one permission in it."
    unless ← isDefEq type.appArg! (← mkAppM ``Erased.mk #[if lent then s.lent else s.start]) do
      oops x "This permission isn't for the memory that comes with the argument."
    let hole ← mkFreshExprSyntheticOpaqueMVar type
    modify fun s => { s with holes := #[(hole, x)] }
    if lent then modify ({ · with loan? := some hole })
    else modify fun s => { s with tokens := s.tokens.modify 0 ({ · with hole, term := x }) }
    return hole
  let .const c us := type.getAppFn | oops x "I can't look into a value of this type yet."
  let some info := getStructureInfo? (← getEnv) c | oops x "I can't look into a value of this type yet."
  let fields ← (Array.range info.fieldNames.size).mapM fun i => openUp (.proj c i x) lent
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

/-- Is this the argument's number `x`? -/
def sameNumber (x e : Lean.Expr) : MetaM Bool := do
  if x == e then return true
  match x.getAppFnArgs, e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, m]), (``BitVec.ofNat, #[_, n]) => return (← whnf m) == (← whnf n)
  | _, _ => return false

/-- One of the loaded bytes, if that's what these 8 bits are. -/
def gotByte (e : Lean.Expr) : ReadM (Option Num) := do
  let (``UInt8.toBitVec, #[b]) := e.consumeMData.getAppFnArgs | return none
  let b ← whnfCore b.consumeMData
  return ((← get).moved.filterMap (·.hole?)).findIdx? (· == b) |>.map .got

/-- Read how a 64-bit number is worked out. `args` are the numbers of the argument. -/
partial def number (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Num := do
  let e ← whnfCore (← instantiateMVars e).consumeMData
  if let some i ← args.findIdxM? (sameNumber · e) then return .arg i
  let other := "So far I only know the function's own argument, numbers, bytes that it loads, and +."
  -- A field of something: look inside, if there's anything to see.
  let inside? ← match e with
    | .proj _ i s => pure (some (i, s))
    | _ => match e.getAppFn.constName? with
      | some ``UInt64.toBitVec | some ``UInt8.toBitVec => pure none   -- those come below
      | some f => pure <| (← Once.fieldOf? f).bind fun (_, params, i) => if e.getAppNumArgs = params + 1 then some (i, e.appArg!) else none
      | none => pure none
  if let some (i, s) := inside? then
    if let some e ← projectCore? (← whnf s) i then return ← number args e
    -- There's nothing to see, so it's a field of the argument itself, like `b.ptr.addr`. That could be one of its numbers, like `b.address`.
    if let some i ← args.findIdxM? fun x => return !x.isAppOf ``BitVec.ofNat && (← isDefEq (← whnf x) (← whnf e)) then return .arg i
  let small (n : Lean.Expr) : ReadM (Option Num) := do
    let some n ← literal? n | return none
    unless n < 65536 do oops e "So far I only know numbers below 65536."
    return some (.lit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``BitVec.add, #[_, a, b]) => return .add (← number args a) (← number args b)
  | (``BitVec.ofNat, #[_, n]) => if let some n ← small n then return n
  | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
  -- A loaded byte, as a 64-bit number.
  | (``BitVec.setWidth, #[_, _, b]) => if let some n ← gotByte b then return n
  | (``UInt64.toBitVec, #[u]) =>
    -- The same again, one layer in.
    let u ← whnfCore u.consumeMData
    let bits (u : Lean.Expr) := mkApp (mkConst ``UInt64.toBitVec) u
    match u.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``UInt64.add, #[a, b]) => return .add (← number args (bits a)) (← number args (bits b))
    | (``OfNat.ofNat, #[_, n, _]) => if let some n ← small n then return n
    | (``UInt64.ofBitVec, #[b]) => return ← number args b
    | (``UInt8.toUInt64, #[b]) => if let some n ← gotByte (mkApp (mkConst ``UInt8.toBitVec) b) then return n
    | _ => pure ()
    if let .const f _ := u.getAppFn then
      unless ← isProjectionFn f do
        if let some u ← unfoldDefinition? u then return ← number args (bits u)
    oops u other
  | _ => pure ()
  if let some e ← unfoldDefinition? e then return ← number args e
  oops e other

/-- Read a place in memory: `base + number` fits in one instruction. -/
def place (args : Array Lean.Expr) (e : Lean.Expr) : ReadM Place := do
  match ← number args e with
  | .add base (.lit i) => return if i < 4096 then { base, offset := some i } else { base := .add base (.lit i), offset := none }
  | base => return { base, offset := none }

/-- Read how a byte that gets stored is worked out. -/
partial def lowByte (e : Lean.Expr) : ReadM Num := do
  if let some n ← gotByte e then return n
  if let some n ← literal? (mkApp2 (mkConst ``BitVec.toNat) (toExpr 8) e) then return .lit n
  if let (``UInt8.toBitVec, #[y]) := e.getAppFnArgs then
    if let (``HAdd.hAdd, #[_, _, _, _, a, b]) := (← whnfCore y.consumeMData).getAppFnArgs then
      let bits (u : Lean.Expr) := mkApp (mkConst ``UInt8.toBitVec) u
      return .add (← lowByte (bits a)) (← lowByte (bits b))
  oops e "So far I can only store a byte that's known beforehand, one that was loaded, or a sum of those."

/-- The numbers that a value is made of. -/
partial def numbers (v : Lean.Expr) : ReadM (Array Lean.Expr) := do
  let some inst ← synthInstance? (← mkAppM ``Passed #[← inferType v])
    | throwError "I don't know yet how a function gets or gives back something of type{indentExpr (← inferType v)}"
  let rec go (e : Lean.Expr) (out : Array Lean.Expr) : ReadM (Array Lean.Expr) := do
    match (← whnf e).getAppFnArgs with
    | (``List.nil, _) => return out
    | (``List.cons, #[_, x, xs]) => go xs <| out.push <| x.replace fun
      | mkApp2 (.const ``Lent.value _) _ (mkApp2 (.const ``Lent.mk _) _ b) => some b
      | _ => none
    | _ => oops e "I can't tell which numbers these are."
  go (mkApp3 (mkConst ``Passed.words) (← inferType v) inst v) #[]

/-- The type of argument `i`, with Lean's mark for a loan still on it. -/
def argument : Lean.Expr → Nat → Lean.Expr
  | .forallE _ d _ _, 0 => d
  | .forallE _ _ b _, i + 1 => argument b i
  | e, _ => e

/-- `compile_def f` turns the Lean function `f` into Arm machine code. It makes two things:

- `f.code`: the bytes.
- `f.compiled`: the proof that this code, called with any `x`, comes back with `f x`, changes no memory apart from what came with
  `x`, and is Safe. If the argument is marked `@&`, it's only lent, so then it changes no memory at all. -/
elab "compile_def " f:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do throwError "So far I can only compile functions for one fixed type."
  forallTelescope info.type fun xs _ => do
    -- One argument, and maybe proofs about it. Those are gone when the program runs.
    let #[x] ← xs.filterM fun x => return !(← isProp (← inferType x))
      | throwError "So far I can only compile functions with one argument, and '{name}' has type{indentExpr info.type}"
    let y := mkAppN (mkConst name) xs
    -- What came in: the argument, or a loan of it if it's marked `@&`.
    let lent := isMarkedBorrowed (argument info.type (xs.idxOf x))
    let came ← if lent then mkAppM ``Lent.mk #[x] else pure x
    let start ← mkAppM ``Passed.memory #[came]
    let onLoan ← mkAppM ``Passed.lent #[came]
    let first : Token := { hole := x, term := x, piece := ← mkAppM ``Erased.mk #[start] }
    let ((p, i), s) ← (do
        let args ← numbers came
        let opened ← openUp x lent
        modify ({ · with opened })
        let answer ← goThrough (mkAppN (mkConst name) (xs.map fun z => if z == x then opened else z))
        let kept ← permissions answer
        let s ← get
        if s.tokens.zipIdx.any fun (t, i) => t.live && t.hole.isMVar && !kept.contains i then
          throwError "'{name}' forgets memory that it owns, and so far I can't give memory back.\n\
            If it only looks at that, mark the argument with @&. Then it's only lent."
        unless kept.size ≤ 1 do throwError "'{name}' gives back more than one piece of memory, and so far I can only give back one."
        -- The loaded bytes stay as placeholders here, so that `number` can see which one is which.
        let free (e : Lean.Expr) : ReadM Lean.Expr := do
          let loads := (← get).moved.filterMap (·.hole?)
          let holes := (← get).holes
          modify fun s => { s with holes := holes.filter fun h => !loads.contains h.1 }
          let e ← known e
          modify fun s => { s with holes }
          return e
        let steps : Array Step ← s.moved.mapM fun m => do
          let at_ ← place args (← free m.place)
          if m.hole?.isSome then return .load at_ else return .store at_ (← lowByte (← free m.byte))
        let answers ← (← numbers (← free answer)).mapM (number args)
        unless 0 < answers.size && answers.size ≤ args.size && (answers.zipIdx.all fun (n, i) => i == 0 || n == .arg i) do
          throwError "So far I can only give back something as big as the argument or smaller, and only its first number may be new."
        return ({ steps := steps.toList, answer := answers[0]!, more := answers.size - 1 }, kept[0]?.getD 0) : ReadM (Program × Nat)).run
      { start, lent := onLoan, account := mkApp2 (mkConst ``Account.begin) start onLoan, tokens := #[first], arg := x }
    unless p.ok 8 do throwError "'{name}' has too much to remember on the way: there are only 7 registers for that, and each byte it loads takes one."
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
      let gs ← mkListLit (mkConst ``Byte) (s.moved.filterMap fun m => m.hole?.map fun _ => m.byte).toList
      let over := mkApp2 (mkConst ``rfl [1]) (mkConst ``Piece) (mkConst ``Piece.empty)
      for (hole, term) in s.holes do hole.mvarId!.assign term
      let proof ← instantiateMVars <| mkAppN (mkConst ``right) #[toExpr p, ← inferType came, ← inferType y, ← instOf came, ← instOf y,
        came, y, gs, ok, words, held, s.account, toExpr i, piece, isThere piece, memory, over]
      let claim ← mkAppM ``Returns #[mkConst code, came, y]
      -- Lean likes to check proofs in the background. Here we wait for it, because without the proof there should be no code either.
      withOptions (Elab.async.set · false) <| addDecl <| .thmDecl
        { name := compiled, levelParams := [], type := ← mkForallFVars xs claim, value := ← mkLambdaFVars xs proof }
    catch e =>
      setEnv env
      throwError "The proof for '{name}' doesn't check, so there's no code for it. That's a mistake in the compiler.\n{e.toMessageData}"
    addDocStringCore code s!"The Arm machine code of `{name}`."
    addDocStringCore compiled s!"The machine code of `{name}` always gives the same answer as `{name}`, and it's Safe."

end Leanlean.Compile
