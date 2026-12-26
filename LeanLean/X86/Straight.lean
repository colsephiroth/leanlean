import LeanLean.X86.Target
import LeanLean.Run

/-! # Layer 5: running some instructions, on x86-64

What a list of instructions does when they run one after the other, and what it takes for every step to be fine. The compiler's proof
is built on this. Nobody has to read it to know what the compiler promises.
-/

namespace LeanLean.X86
open Compile

/-! ## Two kinds of computer, one proof

The code is the same for `linux` and for `linuxOn real`, so the proof should be too. This is all that it needs to know about them. -/

/-- **English:** this computer does what our description says, wherever that says something. `get` is the part of its core that we describe, and
`set` puts another one in its place. -/
structure Speaks (T : Target 64) where
  get : T.chip.Core → Core
  set : T.chip.Core → Core → T.chip.Core
  get_set : ∀ c k, get (set c k) = k
  set_get : ∀ c, set c (get c) = c
  set_set : ∀ c k k', set (set c k) k' = set c k'
  step : ∀ {c m i}, here (get c) m = some i → T.chip.step (c, m) = some ((set c ((get c).exec m i).1, ((get c).exec m i).2), [])
  reads : ∀ {c m i a}, here (get c) m = some i → T.chip.reads (c, m) a → row (get c).pc i.bytes.length a ∨ (get c).loads i a
  writes : ∀ {c m i a}, here (get c) m = some i → T.chip.writes (c, m) a → (get c).stores i a
  notes : ∀ {s t es a}, T.chip.step s = some (t, es) → (get t.1).wrote a = true → (get s.1).wrote a = true ∨ T.chip.writes s a
  /-- What the stack pointer has to be when a function starts. -/
  even : Word → Prop
  even_sub : ∀ {w} k, even w → even (w - BitVec.ofNat 64 (16 * k))
  /-- What has to be true of the rest of the core before and after a function. -/
  ready : T.chip.Core → Prop
  ready_set : ∀ {c} k, ready c → ready (set c k)
  pc : ∀ c, T.pc c = (get c).pc
  argument : T.argument = [fun c => (get c).r rdi, fun c => (get c).r rsi, fun c => (get c).r rdx, fun c => (get c).r rcx, fun c => (get c).r 8,
    fun c => (get c).r 9]
  answer : T.answer = [fun c => (get c).r rax, fun c => (get c).r rdx]
  slip : ∀ c, T.slip c = row ((get c).r rsp) 8
  stack : ∀ c n, T.stack c n = row ((get c).r rsp - BitVec.ofNat 64 n) n
  called : ∀ {code place back s}, T.called code place back s ↔
    ((∀ a, row place code.length a → (get s.1).wrote a = false) ∧ wordAt s.2 ((get s.1).r rsp) = back) ∧ even ((get s.1).r rsp) ∧ ready s.1
  kept : ∀ {c c'}, T.kept c c' ↔ ((get c').r rsp = (get c).r rsp + 8 ∧ ∀ q ∈ theirs, (get c').r q = (get c).r q) ∧ ready c'

/-- The core remembers where it wrote. -/
theorem wrote_exec {c : Core} {m : Mem 64} {i : Instr} {a : Word} (h : (c.exec m i).1.wrote a = true) : c.wrote a = true ∨ c.stores i a := by
  cases i with
  | store b k =>
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact .inr (of_decide_eq_true (p := a = c.r b + k.signExtend 64) h)
    · exact .inl h
  | storeWord b k =>
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact .inr (of_decide_eq_true (p := (a - (c.r b + k.signExtend 64)).toNat < 8) h)
    · exact .inl h
  | push | call =>
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact .inr (of_decide_eq_true (p := (a - (c.r rsp - 8)).toNat < 8) h)
    · exact .inl h
  | jne | jae => simp only [Core.exec] at h; split at h <;> exact .inl h
  | _ => exact .inl h

def onLinux : Speaks linux where
  get := id
  set _ k := k
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  step {c m i} h := (congrArg (Option.map fun i => (c.exec m i, [])) (show here c m = some i from h) :)
  reads h := by rintro ⟨i, is, r⟩; cases h.symm.trans is; exact r
  writes h := by rintro ⟨i, is, r⟩; cases h.symm.trans is; exact r
  notes st h := by
    obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
    cases e; exact (wrote_exec h).imp id fun h => ⟨i, is, h⟩
  even _ := True
  even_sub _ _ := trivial
  ready _ := True
  ready_set _ _ := trivial
  pc _ := rfl
  argument := rfl
  answer := rfl
  slip _ := rfl
  stack _ _ := rfl
  called := ⟨fun h => ⟨h, trivial, trivial⟩, fun h => h.1⟩
  kept := ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem RealChip.step_known (real : RealChip) {c : Core} {r : real.Rest} {m : Mem 64} {i : Instr} (h : here c m = some i) :
    real.chip.step ((c, r), m) = some ((((c.exec m i).1, r), (c.exec m i).2), []) := by simp only [RealChip.chip, h]

def onReal (real : RealChip) : Speaks (linuxOn real) where
  get c := c.1
  set c k := (k, c.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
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
      cases e; exact real.notes _ _ a is h
  even w := w.toNat % 16 = 8
  even_sub {w} k h := by
    have := w.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  ready c := real.ready c.2
  ready_set _ h := h
  pc _ := rfl
  argument := rfl
  answer := rfl
  slip _ := rfl
  stack _ _ := rfl
  called := Iff.rfl
  kept := Iff.rfl

/-! ## Which boxes are where on the stack -/

/-- How far `a` is below `sp`. -/
def depth (sp a : Word) : Nat := (sp - a).toNat

theorem row_depth {sp a : Word} {k n : Nat} (hn : n ≤ k) (hk : k < 2 ^ 64) :
    row (sp - BitVec.ofNat 64 k) n a ↔ k - n < depth sp a ∧ depth sp a ≤ k := by
  have := sp.isLt; have := a.isLt
  simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega


theorem sub_sub (sp : Word) (j k : Nat) : sp - BitVec.ofNat 64 j - BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (j + k) := by
  rw [BitVec.ofNat_add]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl

theorem sub_add (sp : Word) {j k : Nat} (h : j ≤ k) : sp - BitVec.ofNat 64 k + BitVec.ofNat 64 j = sp - BitVec.ofNat 64 (k - j) := by
  apply BitVec.eq_of_toNat_eq
  have := sp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem wordAt_same {m m' : Mem 64} {a : Word} (same : ∀ b, row a 8 b → m b = m' b) : wordAt m a = wordAt m' a := by
  have near (k : Nat) (hk : k < 8) := same _ (in_row a 8 k hk)
  have h0 : m a = m' a := by simpa using near 0 (by decide)
  simp only [wordAt]
  rw [h0, show m (a + 1) = _ from near 1 (by decide), show m (a + 2) = _ from near 2 (by decide),
    show m (a + 3) = _ from near 3 (by decide), show m (a + 4) = _ from near 4 (by decide),
    show m (a + 5) = _ from near 5 (by decide), show m (a + 6) = _ from near 6 (by decide),
    show m (a + 7) = _ from near 7 (by decide)]; rfl

/-- What was put there is there. -/
theorem wordAt_putWord (m : Mem 64) (a w : Word) : wordAt (putWord m a w) a = w := by
  have far (k : Nat) (hk : k < 8) : putWord m a w (a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8 := by
    have e : (a + BitVec.ofNat 64 k - a).toNat = k := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
    simp only [putWord, e]; exact ite_eq_left hk
  have h0 : putWord m a w a = w.extractLsb' 0 8 := by simpa using far 0 (by decide)
  simp only [wordAt]
  rw [h0, show putWord m a w (a + 1) = _ from far 1 (by decide), show putWord m a w (a + 2) = _ from far 2 (by decide),
    show putWord m a w (a + 3) = _ from far 3 (by decide), show putWord m a w (a + 4) = _ from far 4 (by decide),
    show putWord m a w (a + 5) = _ from far 5 (by decide), show putWord m a w (a + 6) = _ from far 6 (by decide),
    show putWord m a w (a + 7) = _ from far 7 (by decide)]
  bv_decide

/-! ## One step -/

/-- What an instruction does to the core depends only on the boxes that it loads from. -/
theorem exec_same {c : Core} {m m' : Mem 64} {i : Instr} (same : ∀ a, c.loads i a → m a = m' a) : (c.exec m i).1 = (c.exec m' i).1 := by
  cases i with
  | load d b i => simp only [Core.exec]; rw [same _ rfl]
  | loadWord | ret | pop => simp only [Core.exec]; rw [wordAt_same same]
  | _ => rfl

theorem exec_same_mem {c : Core} {m m' : Mem 64} {i : Instr} {a : Word} (same : m a = m' a) : (c.exec m i).2 a = (c.exec m' i).2 a := by
  cases i <;> simp only [Core.exec, putWord] <;> first | exact same | (split <;> first | rfl | exact same)

/-- The same bytes are the same instruction. -/
theorem here_same {c : Core} {m m' : Mem 64} {i : Instr} (is : here c m = some i) (same : ∀ a, row c.pc i.bytes.length a → m a = m' a) :
    here c m' = some i := by
  obtain ⟨dec, fresh⟩ := Option.filter_eq_some_iff.1 is
  refine here_eq ((Instr.decode_iff _ i).2 fun k hk => ?_) (of_decide_eq_true fresh)
  exact (same _ (in_row _ _ _ hk)).symm.trans ((Instr.decode_iff _ i).1 dec k hk)

variable {T : Target 64} {code mine lent : Word → Prop}

theorem one (K : Speaks T) {c : T.chip.Core} {m : Mem 64} {i : Instr} (is : here (K.get c) m = some i)
    (near : ∀ a, row (K.get c).pc i.bytes.length a → code a) (lends : ∀ a, code a → lent a) (there : code (K.get c).pc)
    (l : ∀ a, (K.get c).loads i a → may mine lent a) (w : ∀ a, (K.get c).stores i a → mine a) :
    Path T code mine lent (c, m) (K.set c ((K.get c).exec m i).1, ((K.get c).exec m i).2) := by
  have again {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) : here (K.get c) m' = some i :=
    here_same is fun a h => same a (.inr (lends a (near a h)))
  refine .step ⟨?_, ?_, ?_, ?_⟩ (K.step is) .here
  · rw [K.pc]; exact there
  · rw [K.step is]; rfl
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a ha
    have is' := again same
    refine ⟨fun h => ha (w a (K.writes is' h)), ?_⟩
    cases (K.step is').symm.trans st
    exact Core.exec_other fun h => ha (w a h)
  · refine ⟨fun a _ h => (K.reads is h).elim (fun h => .inr (lends a (near a h))) (l a), ?_⟩
    rintro ⟨_, m'⟩ ⟨rfl, same⟩
    refine .inr ⟨_, _, _, K.step is, K.step (again same), ?_, fun a ha => exec_same_mem (same a ha)⟩
    exact congrArg (K.set c) (exec_same fun a h => same a (l a h))

/-- However it goes on, the core writes down where it wrote, and that was only in `mine`. -/
theorem wrote_path (K : Speaks T) {s t : T.chip.S} (p : Path T code mine lent s t) {a : Word} (h : (K.get t.1).wrote a = true) :
    (K.get s.1).wrote a = true ∨ mine a := by
  induction p with
  | here => exact .inl h
  | @step s t u f st _ ih =>
    refine (ih h).elim (fun h => (K.notes st h).imp id fun w => ?_) .inr
    exact Classical.byContradiction fun no => (f.alone s ⟨rfl, fun _ _ => rfl⟩ t _ st a no).1 w

/-! ## A list of instructions -/

/-- The core and the memory after some instructions. -/
def run (s : Core × Mem 64) (is : List Instr) : Core × Mem 64 := is.foldl (fun s i => s.1.exec s.2 i) s

/-- Every box that a list of instructions stores in. -/
def Stores (s : Core × Mem 64) : List Instr → Word → Prop
  | [], _ => False
  | i :: is, a => s.1.stores i a ∨ Stores (run s [i]) is a

/-- Every box that a list of instructions loads from. -/
def Looks (s : Core × Mem 64) : List Instr → Word → Prop
  | [], _ => False
  | i :: is, a => s.1.loads i a ∨ Looks (run s [i]) is a

theorem run_append (s : Core × Mem 64) (is js : List Instr) : run s (is ++ js) = run (run s is) js := List.foldl_append ..

theorem stores_append (s : Core × Mem 64) (is js : List Instr) (a : Word) : Stores s (is ++ js) a ↔ Stores s is a ∨ Stores (run s is) js a := by
  induction is generalizing s with
  | nil => simp [Stores, run]
  | cons i is ih => simp only [List.cons_append, Stores, ih, or_assoc]; rfl

theorem looks_append (s : Core × Mem 64) (is js : List Instr) (a : Word) : Looks s (is ++ js) a ↔ Looks s is a ∨ Looks (run s is) js a := by
  induction is generalizing s with
  | nil => simp [Looks, run]
  | cons i is ih => simp only [List.cons_append, Looks, ih, or_assoc]; rfl

theorem run_other {s : Core × Mem 64} {is : List Instr} {a : Word} (h : ¬ Stores s is a) : (run s is).2 a = s.2 a := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact (ih fun h' => h (.inr h')).trans (Core.exec_other fun h' => h (.inl h'))

/-- An instruction that goes on to the next one. -/
def Onward : Instr → Prop
  | .ret | .call _ | .jmp _ | .jne _ | .jae _ => False
  | _ => True

/-- An instruction that goes on to the next one, and leaves alone the stack pointer and the registers that belong to the caller. -/
def Plain : Instr → Prop
  | .mov d _ | .num d _ | .add d _ | .load d _ _ | .loadWord d _ _ | .sub d _ | .low d _ => d ≠ rsp ∧ d ∉ theirs
  | .store .. | .storeWord .. | .cmp .. => True
  | _ => False

theorem Plain.onward {i : Instr} (h : Plain i) : Onward i := by cases i <;> first | trivial | exact h

theorem set_other (c : Core) {d q : Reg} (v : Word) (h : q ≠ d) : (c.set d v).r q = c.r q := ite_eq_right h
theorem set_same (c : Core) (d : Reg) (v : Word) : (c.set d v).r d = v := ite_eq_left rfl

/-- All the bytes of some instructions, one after the other. -/
abbrev assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

theorem assemble_append (is js : List Instr) : assemble (is ++ js) = assemble is ++ assemble js := List.flatMap_append

theorem exec_pc {c : Core} {m : Mem 64} {i : Instr} (h : Onward i) : (c.exec m i).1.pc = c.pc + BitVec.ofNat 64 i.bytes.length := by
  cases i <;> first | exact h.elim | rfl

theorem run_pc {is : List Instr} (h : ∀ i ∈ is, Onward i) (s : Core × Mem 64) : (run s is).1.pc = s.1.pc + BitVec.ofNat 64 (assemble is).length := by
  induction is generalizing s with
  | nil => simp [run]
  | cons i is ih =>
    refine (ih (fun j hj => h j (.tail _ hj)) _).trans ?_
    rw [exec_pc (h i (.head _)), show assemble (i :: is) = i.bytes ++ assemble is from rfl, List.length_append, BitVec.add_assoc,
      ← BitVec.ofNat_add]

theorem run_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (s : Core × Mem 64) : ∀ q, q = rsp ∨ q ∈ theirs → (run s is).1.r q = s.1.r q := by
  induction is generalizing s with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    intro q hq
    refine (ih (fun j hj => h j (.tail _ hj)) _ q hq).trans ?_
    have p := h i (.head _)
    cases i with
    | ret | push | pop | call | jmp | jne | jae => exact p.elim
    | store | storeWord | cmp => rfl
    | _ => exact set_other _ _ (by rintro rfl; exact hq.elim p.1 p.2)

/-! ## From bytes in memory to instructions -/

theorem bytes_pos (i : Instr) : 0 < i.bytes.length := by cases i <;> simp [Instr.bytes]

/-- `part` is what the code has from byte `off` on. -/
def Sits (whole part : List Byte) (off : Nat) : Prop := ∃ before after, whole = before ++ (part ++ after) ∧ before.length = off

theorem Sits.split {whole a b : List Byte} {off : Nat} (h : Sits whole (a ++ b) off) : Sits whole a off ∧ Sits whole b (off + a.length) := by
  obtain ⟨p, q, e, l⟩ := h
  exact ⟨⟨p, b ++ q, by rw [e]; simp, l⟩, ⟨p ++ a, q, by rw [e]; simp, by simp [l]⟩⟩

theorem Sits.long {whole part : List Byte} {off : Nat} (h : Sits whole part off) : off + part.length ≤ whole.length := by
  obtain ⟨p, q, rfl, rfl⟩ := h; simp

theorem Sits.get {whole part : List Byte} {off : Nat} (h : Sits whole part off) (k : Nat) (hk : k < part.length) :
    whole[off + k]'(by have := h.long; omega) = part[k] := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]; simp

/-- Its boxes are some of the boxes of the whole code. -/
theorem Sits.row {whole part : List Byte} {off : Nat} (h : Sits whole part off) {place a : Word}
    (ha : LeanLean.row (place + BitVec.ofNat 64 off) part.length a) : LeanLean.row place whole.length a := by
  obtain ⟨i, hi, rfl⟩ := of_row ha
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact in_row _ _ _ (by have := h.long; omega)

/-- The code is in memory at `place`, and the core didn't write it itself. -/
structure Loaded (whole : List Byte) (place : Word) (c : Core) (m : Mem 64) : Prop where
  bytes : ∀ k (h : k < whole.length), m (place + BitVec.ofNat 64 k) = whole[k]
  fresh : ∀ a, row place whole.length a → c.wrote a = false

theorem Loaded.here {whole : List Byte} {place : Word} {c : Core} {m : Mem 64} (l : Loaded whole place c m) {i : Instr} {off : Nat}
    (sits : Sits whole i.bytes off) (pc : c.pc = place + BitVec.ofNat 64 off) : here c m = some i := by
  refine here_eq ((Instr.decode_iff _ i).2 fun k hk => ?_) fun k hk => l.fresh _ (sits.row (by rw [pc]; exact in_row _ _ _ hk))
  rw [← sits.get k hk, ← l.bytes _ (by have := sits.long; omega), pc, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What it takes for some code to run in peace: nobody may write to it. -/
structure Room (whole : List Byte) (place : Word) (mine lent : Word → Prop) : Prop where
  lends : ∀ a, row place whole.length a → lent a
  apart : ∀ a, mine a → ¬ row place whole.length a

theorem Loaded.keep {whole : List Byte} {place : Word} (room : Room whole place mine lent) {c c' : Core} {m m' : Mem 64} (l : Loaded whole place c m)
    (mem : ∀ a, ¬ mine a → m' a = m a) (wrote : ∀ a, c'.wrote a = true → c.wrote a = true ∨ mine a) : Loaded whole place c' m' where
  bytes k h := (mem _ fun h' => room.apart _ h' (in_row _ _ _ h)).trans (l.bytes k h)
  fresh a ha := Bool.eq_false_iff.2 fun h => (wrote a h).elim (fun h => by rw [l.fresh a ha] at h; cases h) fun h => room.apart a h ha

/-- One instruction that's part of the code. -/
theorem one_of (K : Speaks T) {whole : List Byte} {place : Word} (room : Room whole place mine lent) {c : T.chip.Core} {m : Mem 64} {i : Instr}
    {off : Nat} (sits : Sits whole i.bytes off) (l : Loaded whole place (K.get c) m) (pc : (K.get c).pc = place + BitVec.ofNat 64 off)
    (looks : ∀ a, (K.get c).loads i a → may mine lent a) (stores : ∀ a, (K.get c).stores i a → mine a) :
    Path T (row place whole.length) mine lent (c, m) (K.set c ((K.get c).exec m i).1, ((K.get c).exec m i).2) ∧
      Loaded whole place ((K.get c).exec m i).1 ((K.get c).exec m i).2 := by
  have near (a : Word) (h : row (K.get c).pc i.bytes.length a) : row place whole.length a := sits.row (pc ▸ h)
  refine ⟨one K (l.here sits pc) near room.lends (near _ ?_) looks stores,
    l.keep room (fun a h => Core.exec_other fun h' => h (stores a h')) fun a h => (wrote_exec h).imp id (stores a)⟩
  have := in_row (K.get c).pc i.bytes.length 0 (bytes_pos i)
  rwa [show (K.get c).pc + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at this

/-- A list of them, one after the other. -/
theorem go_on (K : Speaks T) {whole : List Byte} {place : Word} (room : Room whole place mine lent) {is : List Instr} (onward : ∀ i ∈ is, Onward i)
    {c : T.chip.Core} {m : Mem 64} {off : Nat} (sits : Sits whole (assemble is) off) (l : Loaded whole place (K.get c) m)
    (pc : (K.get c).pc = place + BitVec.ofNat 64 off) (looks : ∀ a, Looks (K.get c, m) is a → may mine lent a)
    (stores : ∀ a, Stores (K.get c, m) is a → mine a) :
    Path T (row place whole.length) mine lent (c, m) (K.set c (run (K.get c, m) is).1, (run (K.get c, m) is).2) ∧
      Loaded whole place (run (K.get c, m) is).1 (run (K.get c, m) is).2 := by
  induction is generalizing c m off with
  | nil => exact ⟨by rw [show (run (K.get c, m) []).1 = K.get c from rfl, K.set_get]; exact .here, l⟩
  | cons i is ih =>
    obtain ⟨first, rest⟩ := sits.split
    obtain ⟨p, l'⟩ := one_of K room first l pc (fun a h => looks a (.inl h)) fun a h => stores a (.inl h)
    have := ih (fun j hj => onward j (.tail _ hj)) (c := K.set c ((K.get c).exec m i).1) (m := ((K.get c).exec m i).2) rest
      (by rw [K.get_set]; exact l') (by rw [K.get_set, exec_pc (onward i (.head _)), pc, BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [K.get_set]; exact fun a h => looks a (.inr h)) (by rw [K.get_set]; exact fun a h => stores a (.inr h))
    rw [K.get_set, K.set_set] at this
    exact ⟨p.trans this.1, this.2⟩

/-! ## The stack -/

/-- These numbers are on the stack, the first one on top. -/
def Stacked (m : Mem 64) (sp : Word) : List Word → Prop
  | [] => True
  | w :: ws => wordAt m sp = w ∧ Stacked m (sp + 8) ws

theorem Stacked.append {m : Mem 64} {sp : Word} {ws vs : List Word} :
    Stacked m sp (ws ++ vs) ↔ Stacked m sp ws ∧ Stacked m (sp + BitVec.ofNat 64 (8 * ws.length)) vs := by
  induction ws generalizing sp with
  | nil => simp [Stacked]
  | cons w ws ih =>
    have e : sp + 8 + BitVec.ofNat 64 (8 * ws.length) = sp + BitVec.ofNat 64 (8 * (w :: ws).length) := by
      rw [List.length_cons, Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    simp only [List.cons_append, Stacked, ih, and_assoc, e]

theorem Stacked.same {m m' : Mem 64} {sp : Word} {ws : List Word} (h : Stacked m sp ws)
    (same : ∀ a, row sp (8 * ws.length) a → m' a = m a) (small : 8 * ws.length < 2 ^ 64) : Stacked m' sp ws := by
  induction ws generalizing sp with
  | nil => trivial
  | cons w ws ih =>
    simp only [List.length_cons] at same small
    refine ⟨(wordAt_same fun a ha => ?_).trans h.1, ih h.2 (fun a ha => same a ?_) (by omega)⟩
    · exact same a (by unfold row at *; omega)
    · have := sp.isLt; have := a.isLt
      simp only [row, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at *; omega

/-- Put some registers on the stack, one after the other. -/
theorem pushes_right (rs : List Reg) (no : rsp ∉ rs) (s : Core × Mem 64) (small : 8 * rs.length < 2 ^ 64) :
    (∀ q, q ≠ rsp → (run s (rs.map .push)).1.r q = s.1.r q) ∧
    (run s (rs.map .push)).1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * rs.length) ∧
    Stacked (run s (rs.map .push)).2 (s.1.r rsp - BitVec.ofNat 64 (8 * rs.length)) (rs.reverse.map s.1.r) ∧
    (∀ a, Stores s (rs.map .push) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * rs.length) ∧
    ∀ a, ¬ Looks s (rs.map .push) a := by
  induction rs generalizing s with
  | nil => exact ⟨fun _ _ => rfl, (BitVec.sub_zero _).symm, trivial, fun _ h => h.elim, fun _ => id⟩
  | cons q rs ih =>
    simp only [List.length_cons] at small
    have hq : q ≠ rsp := fun e => no (e ▸ .head _)
    obtain ⟨regs, sp, there, stores, looks⟩ := ih (fun h => no (.tail _ h)) (run s [.push q]) (by omega)
    have r1 (p : Reg) (hp : p ≠ rsp) : (run s [.push q]).1.r p = s.1.r p := set_other _ _ hp
    have sp1 : (run s [.push q]).1.r rsp = s.1.r rsp - BitVec.ofNat 64 8 := set_same s.1 rsp (s.1.r rsp - 8)
    rw [sp1] at sp there stores
    have total : s.1.r rsp - BitVec.ofNat 64 8 - BitVec.ofNat 64 (8 * rs.length) = s.1.r rsp - BitVec.ofNat 64 (8 * (q :: rs).length) := by
      rw [sub_sub, List.length_cons]; congr 2; omega
    rw [total] at sp there
    refine ⟨fun p hp => (regs p hp).trans (r1 p hp), sp, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, Stacked.append]
      refine ⟨?_, ?_, trivial⟩
      · rw [List.map_congr_left (g := (run s [.push q]).1.r) fun p hp => (r1 p ?_).symm]
        · exact there
        · rintro rfl; exact no (.tail _ (List.mem_reverse.1 hp))
      · have e : s.1.r rsp - BitVec.ofNat 64 (8 * (q :: rs).length) + BitVec.ofNat 64 (8 * (rs.reverse.map s.1.r).length) =
            s.1.r rsp - BitVec.ofNat 64 8 := by
          rw [sub_add _ (by simp; omega)]; congr 2; simp; omega
        rw [e]
        refine (wordAt_same fun a ha => ?_).trans (wordAt_putWord s.2 (s.1.r rsp - BitVec.ofNat 64 8) (s.1.r q))
        refine run_other (s := run s [.push q]) fun h => ?_
        have h := stores a h
        have := a.isLt; have := (s.1.r rsp).isLt
        simp only [row, depth, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha h; omega
    · rintro a (h | h)
      · have h : row (s.1.r rsp - BitVec.ofNat 64 8) 8 a := h
        rw [row_depth (by omega) (by omega)] at h
        simp only [List.length_cons]; omega
      · have h := stores a h
        have := a.isLt; have := (s.1.r rsp).isLt
        simp only [depth, List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢; omega
    · rintro a (h | h)
      · exact h
      · exact looks a h

/-- And take them off again. Each register gets the number that's there for it. -/
theorem pops_right (rs : List Reg) (no : rsp ∉ rs) (s : Core × Mem 64) (v : Reg → Word) (there : Stacked s.2 (s.1.r rsp) (rs.map v))
    (small : 8 * rs.length < 2 ^ 64) :
    (run s (rs.map .pop)).2 = s.2 ∧ (run s (rs.map .pop)).1.r rsp = s.1.r rsp + BitVec.ofNat 64 (8 * rs.length) ∧
    (∀ q ∈ rs, (run s (rs.map .pop)).1.r q = v q) ∧ (∀ q, q ∉ rs → q ≠ rsp → (run s (rs.map .pop)).1.r q = s.1.r q) ∧
    (∀ a, Looks s (rs.map .pop) a → row (s.1.r rsp) (8 * rs.length) a) ∧ ∀ a, ¬ Stores s (rs.map .pop) a := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, (BitVec.add_zero _).symm, nofun, fun _ _ _ => rfl, fun _ h => h.elim, fun _ => id⟩
  | cons q rs ih =>
    simp only [List.length_cons] at small
    have hq : q ≠ rsp := fun e => no (e ▸ .head _)
    have sp1 : (run s [.pop q]).1.r rsp = s.1.r rsp + 8 := (set_other _ _ hq.symm).trans (set_same ..)
    obtain ⟨mem, sp, back, others, looks, stores⟩ := ih (fun h => no (.tail _ h)) (run s [.pop q]) (by rw [sp1]; exact there.2) (by omega)
    rw [sp1] at sp looks
    refine ⟨mem, ?_, fun p hp => ?_, fun p hp np => ?_, ?_, ?_⟩
    · refine sp.trans ?_
      rw [List.length_cons, Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    · by_cases h : p ∈ rs
      · exact back p h
      · obtain rfl : p = q := (List.mem_cons.1 hp).resolve_right h
        exact (others p h hq).trans ((set_same ..).trans there.1)
    · simp only [List.mem_cons, not_or] at hp
      exact (others p hp.2 np).trans ((set_other _ _ hp.1).trans (set_other _ _ np))
    · rintro a (h | h)
      · have h : row (s.1.r rsp) 8 a := h
        unfold row at *; simp only [List.length_cons]; omega
      · have h := looks a h
        have := a.isLt; have := (s.1.r rsp).isLt
        simp only [row, List.length_cons, BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at h ⊢; omega
    · rintro a (h | h)
      · exact h
      · exact stores a h

end LeanLean.X86
