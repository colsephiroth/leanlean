import LeanLean.Machine.Arm.Target
import LeanLean.Compiler.Chip

/-! # Layer 5: Arm as the compiler sees it

This fills in `Chip`, `Calls` and `Speaks` from `Compiler/Chip.lean`, and says what it does to put some registers on the stack and to load them again. Nobody has to read it to know what the
compiler promises. -/

namespace LeanLean.Arm
open Compile

/-- The registers that a function leaves as they were: `x18` to `x30`. -/
def theirs : List Reg := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

theorem set_other (c : Core) {d r : Reg} (v : Word) (h : r ≠ d) : (c.set d v).get r = c.get r := by
  unfold Core.set; split
  · rfl
  · simp only [Core.get, h, ite_false]

theorem set_same (c : Core) {d : Reg} (v : Word) (h : d ≠ 31) : (c.set d v).get d = v := by
  simp only [Core.set, Core.get, h, ite_false, ite_true]

theorem set_sp (c : Core) (d : Reg) (v : Word) : (c.set d v).sp = c.sp := by unfold Core.set; split <;> rfl
theorem base_other (c : Core) {d r : Reg} (v : Word) (h : r ≠ d) : (c.setBase d v).get r = c.get r := by
  unfold Core.setBase; split
  · rfl
  · exact set_other c v h
theorem base_wrote (c : Core) (d : Reg) (v : Word) : (c.setBase d v).wrote = c.wrote := by
  unfold Core.setBase; split
  · rfl
  · unfold Core.set; split <;> rfl
theorem set_wrote (c : Core) (d : Reg) (v : Word) : (c.set d v).wrote = c.wrote := by unfold Core.set; split <;> rfl

/-- The core remembers where it wrote. -/
theorem wrote_exec {c : Core} {m : Mem 64} {i : Instr} {a : Word} (h : (c.exec m i).1.wrote a = true) : c.wrote a = true ∨ c.stores i a := by
  cases i with
  | strb t n k =>
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact .inr (of_decide_eq_true (p := a = c.base n + k.setWidth 64) h)
    · exact .inl h
  | str t n k =>
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact .inr (of_decide_eq_true (p := (a - (c.base n + (k ++ 0#3).setWidth 64)).toNat < 8) h)
    · exact .inl h
  | add | mov | ldrb | movk | sub | uxtb | ldr | mul | udiv | msub | and | orr | eor | mvn | lsl | lsr | ubfm => exact .inl ((congrFun (set_wrote ..) a).symm.trans h)
  | addNum | subNum => exact .inl ((congrFun (base_wrote ..) a).symm.trans h)
  | bl => exact .inl ((congrFun (set_wrote c 30 (c.pc + 4)) a).symm.trans h)
  | _ => exact .inl h

/-- What an instruction does to the core depends only on the boxes that it loads from. -/
theorem exec_same {c : Core} {m m' : Mem 64} {i : Instr} (same : ∀ a, c.loads i a → m a = m' a) : (c.exec m i).1 = (c.exec m' i).1 := by
  cases i with
  | ldrb t n k => simp only [Core.exec]; rw [same _ rfl]
  | ldr => simp only [Core.exec]; rw [wordAt_same same]
  | _ => rfl

theorem exec_same_mem {c : Core} {m m' : Mem 64} {i : Instr} {a : Word} (same : m a = m' a) : (c.exec m i).2 a = (c.exec m' i).2 a := by
  cases i <;> simp only [Core.exec, putWord] <;> first | exact same | (split <;> first | rfl | exact same)

theorem here_facts {c : Core} {m : Mem 64} {i : Instr} (is : here c m = some i) : fetch m c.pc = i.encode ∧ c.Ready ∧ c.Level i := by
  obtain ⟨dec, h⟩ := Option.filter_eq_some_iff.1 is
  have h := of_decide_eq_true h
  exact ⟨(of_decide_eq_true (List.find?_some (p := fun j : Instr => decide (j.encode = fetch m c.pc)) dec)).symm, h⟩

/-- The same bytes are the same instruction. -/
theorem here_same {c : Core} {m m' : Mem 64} {i : Instr} (is : here c m = some i) (same : ∀ a, row c.pc 4 a → m a = m' a) : here c m' = some i := by
  obtain ⟨dec, ready, level⟩ := here_facts is
  refine here_eq (Eq.trans ?_ dec) ready level
  have near (k : Nat) (hk : k < 4) := same _ (in_row c.pc 4 k hk)
  have h0 : m c.pc = m' c.pc := by simpa using near 0 (by decide)
  rw [fetch, fetch, h0, show m (c.pc + 1) = _ from near 1 (by decide), show m (c.pc + 2) = _ from near 2 (by decide), show m (c.pc + 3) = _ from near 3 (by decide)]; rfl

theorem here_is {c : Core} {m : Mem 64} {i : Instr} (is : ∀ k (h : k < i.bytes.length), m (c.pc + BitVec.ofNat 64 k) = i.bytes[k])
    (fresh : ∀ k < i.bytes.length, c.wrote (c.pc + BitVec.ofNat 64 k) = false) (even : 4 ∣ c.pc.toNat) (level : c.Level i) : here c m = some i := by
  have zero : c.pc + BitVec.ofNat 64 0 = c.pc := BitVec.add_zero _
  have i0 := is 0 (show 0 < 4 by decide); have f0 := fresh 0 (show 0 < 4 by decide)
  rw [zero] at i0 f0
  exact here_eq (fetch_eq i0 (is 1 (show 1 < 4 by decide)) (is 2 (show 2 < 4 by decide)) (is 3 (show 3 < 4 by decide)))
    ⟨Nat.mod_eq_zero_of_dvd even, f0, fresh 1 (show 1 < 4 by decide), fresh 2 (show 2 < 4 by decide), fresh 3 (show 3 < 4 by decide)⟩ level

/-- All the bytes of some instructions, one after the other. -/
abbrev assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

/-- This chip, as the compiler sees it. An instruction is at a multiple of 4. -/
abbrev asChip : Compile.Chip where
  Reg    := Reg
  regEq  := inferInstance
  Instr  := Instr
  Core   := Core
  r      := Core.get
  sp     := Core.sp
  pc     := Core.pc
  wrote  := Core.wrote
  even   := 4
  bytes  := Instr.bytes
  exec   := Core.exec
  loads  := Core.loads
  stores := Core.stores
  able   := Core.Level
  here   := here
  theirs := theirs
  even_divides := ⟨2 ^ 62, rfl⟩
  bytes_even _ := ⟨1, rfl⟩
  bytes_pos _  := show 0 < 4 by decide
  exec_other   := Core.exec_other
  exec_same    := exec_same
  exec_same_mem := exec_same_mem
  exec_wrote   := wrote_exec
  here_same    := here_same
  here_is      := here_is

/-- The register of the argument's number `i`. The answer's numbers go there too. -/
def param (i : Nat) : Reg := BitVec.ofNat 5 i

/-- The address to go back to is in `x30`, and `sp` is always a multiple of 16. -/
abbrev calls : Calls asChip where
  args     := 8
  argument := param
  result i := if i = 0 then 0 else 1
  slip     := 0
  link     := [30]
  level w  := w.toNat % 16 = 0
  Back c _ back := c.get 30 = back
  link_theirs := by decide
  back_same link _ _ back := (link 30 (.head _)).trans back

theorem even_sub {w : Word} (k : Nat) (h : w.toNat % 16 = 0) : (w - BitVec.ofNat 64 (16 * k)).toNat % 16 = 0 := by
  have := w.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem none_there {a : Word} {b : Word} : False ↔ row b 0 a := ⟨False.elim, fun h => Nat.not_lt_zero _ h⟩

theorem named : ∀ i < 8, param i ≠ 31 := by decide
theorem get_param {c : Core} {i : Nat} (h : i < 8) : c.get (param i) = c.x (BitVec.ofNat 5 i) := ite_eq_right (named i h)

theorem kept_iff {c c' : Core} {lo hi : Nat} {rs : List Reg} (is : ∀ r : Reg, r ∈ rs ↔ lo ≤ r.toNat ∧ r.toNat ≤ hi) (h : hi < 31) :
    (c'.sp = c.sp ∧ ∀ r : Reg, lo ≤ r.toNat → r.toNat ≤ hi → c'.x r = c.x r) ↔ (c'.sp = c.sp + BitVec.ofNat 64 0 ∧ ∀ q ∈ rs, c'.get q = c.get q) := by
  have real {r : Reg} (hr : r ∈ rs) (c : Core) : c.get r = c.x r := ite_eq_right (by rintro rfl; have := ((is 31).1 hr).2; simp at this; omega)
  rw [show c.sp + BitVec.ofNat 64 0 = c.sp from BitVec.add_zero _]
  exact and_congr Iff.rfl ⟨fun h r hr => by rw [real hr, real hr]; exact h r ((is r).1 hr).1 ((is r).1 hr).2,
    fun h r lo hi => by have hr := (is r).2 ⟨lo, hi⟩; have := h r hr; rwa [real hr, real hr] at this⟩

def onBare : Speaks asChip calls bare where
  get := id
  set _ k := k
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  inMemory := rfl
  there _ _ := trivial
  enough _ _ := trivial
  accepts _ _ _ := trivial
  step {c m i} h := (congrArg (Option.map fun i => (c.exec m i, [])) (show here c m = some i from h) :)
  reads h := by rintro ⟨i, is, r⟩; cases h.symm.trans is; exact r
  writes h := by rintro ⟨i, is, r⟩; cases h.symm.trans is; exact r
  notes st h := by
    obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
    cases e; exact (wrote_exec h).imp id fun h => ⟨i, is, h⟩
  even w := w.toNat % 16 = 0
  even_level h := h
  even_sub k h := even_sub k h
  ready _ := True
  ready_set _ _ := trivial
  keeps := theirs
  keeps_theirs _ h := h
  pc _ := rfl
  argument i h c := by
    have h : i < 8 := h
    simp only [List.getElem?_map, List.getElem?_range h, Option.map_some]; exact congrArg some (get_param h).symm
  count := rfl
  more := congrArg some (funext fun _ => (BitVec.add_zero _).symm)
  answer | 0, _, _ | 1, _, _ => rfl
  slip _ _ := none_there.trans (or_iff_left none_runs).symm
  stack _ _ _ := Iff.rfl
  called := ⟨fun h => ⟨⟨⟨h.1, Nat.dvd_of_mod_eq_zero h.2.1, h.2.2.1⟩, h.2.2.2, trivial⟩, .none⟩, fun ⟨h, _⟩ => ⟨h.1.1, Nat.mod_eq_zero_of_dvd h.1.2.1, h.1.2.2, h.2.1⟩⟩
  kept := (kept_iff (by decide) (by decide)).trans ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem RealChip.step_known (real : RealChip) {c : Core} {r : real.Rest} {m : Mem 64} {i : Instr} (h : here c m = some i) :
    real.chip.step ((c, r), m) = some ((((c.exec m i).1, r), (c.exec m i).2), []) := by simp only [RealChip.chip, h]

def onReal (real : RealChip) : Speaks asChip calls (bareOn real) where
  get c := c.1
  set c k := (k, c.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  inMemory := rfl
  there _ _ := trivial
  enough _ _ := trivial
  accepts _ _ _ := trivial
  step h := real.step_known h
  reads {c m i a} h r := by
    have h : here c.1 m = some i := h
    simp only [RealChip.chip, h] at r; exact r
  writes {c m i a} h r := by
    have h : here c.1 m = some i := h
    simp only [RealChip.chip, h] at r; exact r
  notes {s t es a} st h := by
    obtain ⟨⟨c, r⟩, m⟩ := s
    simp only [RealChip.chip] at st ⊢
    split at st
    · cases st; exact wrote_exec h
    · obtain ⟨u, is, e⟩ := Option.map_eq_some_iff.1 st
      cases e; exact real.notes _ _ _ is h
  even w := w.toNat % 16 = 0
  even_level h := h
  even_sub k h := even_sub k h
  ready c := real.ready c.2
  ready_set _ h := h
  keeps := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
  keeps_theirs := by decide
  pc _ := rfl
  argument i h c := by
    have h : i < 8 := h
    simp only [List.getElem?_map, List.getElem?_range h, Option.map_some]; exact congrArg some (get_param h).symm
  count := rfl
  more := congrArg some (funext fun _ => (BitVec.add_zero _).symm)
  answer | 0, _, _ | 1, _, _ => rfl
  slip _ _ := none_there.trans (or_iff_left none_runs).symm
  stack _ _ _ := Iff.rfl
  called := ⟨fun h => ⟨⟨⟨h.1.1, Nat.dvd_of_mod_eq_zero h.1.2.1, h.1.2.2.1⟩, h.1.2.2.2, h.2⟩, .none⟩,
    fun ⟨h, _⟩ => ⟨⟨h.1.1, Nat.mod_eq_zero_of_dvd h.1.2.1, h.1.2.2, h.2.1⟩, h.2.2⟩⟩
  kept := and_congr (kept_iff (by decide) (by decide)) Iff.rfl

/-! ## Registers on the stack -/

/-- Store these registers one after the other, from `sp + 8k` on. -/
def puts : List Reg → Nat → List Instr
  | [], _ => []
  | q :: qs, k => .str q 31 (BitVec.ofNat 12 k) :: puts qs (k + 1)

/-- Load them again. -/
def gets : List Reg → Nat → List Instr
  | [], _ => []
  | q :: qs, k => .ldr q 31 (BitVec.ofNat 12 k) :: gets qs (k + 1)

/-- Where one of those boxes is. -/
theorem slot {k : Nat} (h : k < 4096) : (BitVec.ofNat 12 k ++ 0#3).setWidth 64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq]; omega

theorem next_slot (sp : Word) (k : Nat) : sp + BitVec.ofNat 64 (8 * k) + 8 = sp + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem puts_right (qs : List Reg) (k : Nat) (s : Core × Mem 64) (small : k + qs.length < 4096) (level : s.1.sp.toNat % 16 = 0) :
    asChip.Goes s (puts qs k) ∧ (∀ q, (asChip.run s (puts qs k)).1.get q = s.1.get q) ∧ (asChip.run s (puts qs k)).1.sp = s.1.sp ∧
    Stacked (asChip.run s (puts qs k)).2 (s.1.sp + BitVec.ofNat 64 (8 * k)) (qs.map s.1.get) ∧
    (∀ a, asChip.Stores s (puts qs k) a → row (s.1.sp + BitVec.ofNat 64 (8 * k)) (8 * qs.length) a) ∧ ∀ a, ¬ asChip.Looks s (puts qs k) a := by
  induction qs generalizing k s with
  | nil => exact ⟨trivial, fun _ => rfl, rfl, trivial, fun _ h => h.elim, fun _ => id⟩
  | cons q qs ih =>
    simp only [List.length_cons] at small
    let s₁ := asChip.run s [.str q 31 (BitVec.ofNat 12 k)]
    have at_ : s.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64 = s.1.sp + BitVec.ofNat 64 (8 * k) := by rw [slot (by omega)]; rfl
    obtain ⟨go, regs, sp, there, stores, looks⟩ := ih (k + 1) s₁ (by omega) level
    rw [show s₁.1.sp = s.1.sp from rfl] at there stores
    have mem : s₁.2 = putWord s.2 (s.1.sp + BitVec.ofNat 64 (8 * k)) (s.1.get q) := by rw [← at_]; rfl
    have wrap := (s.1.sp + BitVec.ofNat 64 (8 * k)).isLt
    refine ⟨⟨⟨fun _ => level, rfl⟩, go⟩, regs, sp, ⟨?_, by rw [next_slot]; exact there⟩, fun a h => ?_, fun a h => h.elim id (looks a)⟩
    · have put : wordAt s₁.2 (s.1.sp + BitVec.ofNat 64 (8 * k)) = s.1.get q := by rw [mem]; exact wordAt_putWord ..
      refine (wordAt_same fun a ha => ?_).trans put
      refine asChip.run_other (s := s₁) fun h => ?_
      have h := stores a h
      rw [← next_slot] at h
      have := a.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at ha h wrap; omega
    · rw [List.length_cons]
      rcases h with h | h
      · have h : row (s.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64) 8 a := h
        rw [at_] at h; unfold row at h ⊢; omega
      · have h := stores a h
        rw [← next_slot] at h
        have := a.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at h wrap ⊢; omega

theorem gets_right (qs : List Reg) (real : 31 ∉ qs) (k : Nat) (s : Core × Mem 64) (v : Reg → Word) (small : k + qs.length < 4096) (level : s.1.sp.toNat % 16 = 0)
    (there : Stacked s.2 (s.1.sp + BitVec.ofNat 64 (8 * k)) (qs.map v)) :
    asChip.Goes s (gets qs k) ∧ (∀ q ∈ qs, (asChip.run s (gets qs k)).1.get q = v q) ∧ (∀ q, q ∉ qs → (asChip.run s (gets qs k)).1.get q = s.1.get q) ∧
    (asChip.run s (gets qs k)).1.sp = s.1.sp ∧
    (∀ a, asChip.Looks s (gets qs k) a → row (s.1.sp + BitVec.ofNat 64 (8 * k)) (8 * qs.length) a) ∧ ∀ a, ¬ asChip.Stores s (gets qs k) a := by
  induction qs generalizing k s with
  | nil => exact ⟨trivial, nofun, fun _ _ => rfl, rfl, fun _ h => h.elim, fun _ => id⟩
  | cons q qs ih =>
    simp only [List.length_cons] at small
    simp only [List.mem_cons, not_or] at real
    let s₁ := asChip.run s [.ldr q 31 (BitVec.ofNat 12 k)]
    have at_ : s.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64 = s.1.sp + BitVec.ofNat 64 (8 * k) := by rw [slot (by omega)]; rfl
    have sp₁ : s₁.1.sp = s.1.sp := set_sp ..
    have got : s₁.1.get q = v q := by
      refine (set_same s.1 _ (Ne.symm real.1)).trans ?_
      rw [at_]; exact there.1
    have rest (p : Reg) (h : p ≠ q) : s₁.1.get p = s.1.get p := set_other s.1 _ h
    obtain ⟨go, r, o, sp, looks, stores⟩ := ih real.2 (k + 1) s₁ (by omega) (by rw [sp₁]; exact level) (by rw [sp₁, ← next_slot]; exact there.2)
    rw [sp₁] at sp looks
    refine ⟨⟨⟨fun _ => level, rfl⟩, go⟩, fun p hp => ?_, fun p hp => ?_, sp, fun a h => ?_, fun a h => h.elim id (stores a)⟩
    · by_cases h : p ∈ qs
      · exact r p h
      · obtain rfl := (List.mem_cons.1 hp).resolve_right h
        exact (o p h).trans got
    · simp only [List.mem_cons, not_or] at hp
      exact (o p hp.2).trans (rest p hp.1)
    · rw [List.length_cons]
      have wrap := (s.1.sp + BitVec.ofNat 64 (8 * k)).isLt
      rcases h with h | h
      · have h : row (s.1.base 31 + (BitVec.ofNat 12 k ++ 0#3).setWidth 64) 8 a := h
        rw [at_] at h; unfold row at h ⊢; omega
      · have h := looks a h
        rw [← next_slot] at h
        have := a.isLt
        simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at h wrap ⊢; omega

end LeanLean.Arm
