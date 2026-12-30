import LeanLean.Machine.Run

/-! # Layer 5: what the compiler has to know about a chip with registers

The compiler's proof is the same for every chip that has registers, a stack pointer and a place in the code. This file says what such a chip is, and what a list of its instructions does
when they run one after the other. `Code.lean` builds the compiler on that. A chip joins by filling in `Chip`, and nothing that's proved here says which chip it is.

Addresses are as wide as registers here, so 64 bits. Nobody has to read this file to know what the compiler promises. -/

namespace LeanLean.Compile

/-- **English:** a chip as the compiler sees it. First come the parts:
- `r`, `sp`, `pc`, `wrote`: what's in a register, the stack pointer, where the next instruction is, and which boxes the core has written to.
- `bytes`: how an instruction looks in memory. Its length is a multiple of `even`, and so is every place that the core can go on at.
- `exec`, `loads`, `stores`: what an instruction does, which boxes it takes something from, and in which ones it puts something.
- `able`: some instructions have a meaning only in some states. On Arm, the stack pointer has to be at a multiple of 16 if an address is worked out from it.
- `here`: the instruction at `pc`, if there is one that the core can run.
- `theirs`: the registers that belong to the caller. Only the code around a call touches them.

And then the facts about them. -/
structure Chip where
  Reg    : Type
  regEq  : DecidableEq Reg
  Instr  : Type
  Core   : Type
  r      : Core → Reg → Word
  sp     : Core → Word
  pc     : Core → Word
  wrote  : Core → Word → Bool
  even   : Nat
  bytes  : Instr → List Byte
  exec   : Core → Mem 64 → Instr → Core × Mem 64
  loads  : Core → Instr → Word → Prop
  stores : Core → Instr → Word → Prop
  able   : Core → Instr → Prop
  here   : Core → Mem 64 → Option Instr
  theirs : List Reg
  even_divides : even ∣ 2 ^ 64
  bytes_even   : ∀ i, even ∣ (bytes i).length
  bytes_pos    : ∀ i, 0 < (bytes i).length
  /-- An instruction changes nothing in memory but what's on the list. -/
  exec_other   : ∀ {c m i a}, ¬ stores c i a → (exec c m i).2 a = m a
  /-- What it does to the core depends only on the boxes that it loads from. -/
  exec_same    : ∀ {c m m' i}, (∀ a, loads c i a → m a = m' a) → (exec c m i).1 = (exec c m' i).1
  exec_same_mem : ∀ {c m m' i a}, m a = m' a → (exec c m i).2 a = (exec c m' i).2 a
  /-- The core remembers where it wrote. -/
  exec_wrote   : ∀ {c m i a}, wrote (exec c m i).1 a = true → wrote c a = true ∨ stores c i a
  /-- The same bytes are the same instruction. -/
  here_same    : ∀ {c m m' i}, here c m = some i → (∀ a, row (pc c) (bytes i).length a → m a = m' a) → here c m' = some i
  /-- If the bytes of an instruction are there, and the core didn't write them, then the core can run it. -/
  here_is      : ∀ {c m i}, (∀ k (h : k < (bytes i).length), m (pc c + BitVec.ofNat 64 k) = (bytes i)[k]) →
    (∀ k < (bytes i).length, wrote c (pc c + BitVec.ofNat 64 k) = false) → even ∣ (pc c).toNat → able c i → here c m = some i

instance (C : Chip) : DecidableEq C.Reg := C.regEq

/-! ## Two kinds of computer, one proof

The code is the same for our description of a chip and for a real chip that can do more, so the proof should be too. This is all that it needs to know about them. -/

/-- How functions call each other on a chip.

- `args`: how many numbers an argument can have. `argument i` is the register that number `i` goes in, and `result i` is the one that number `i` of an answer comes out in.
- `slip`: how many boxes of the stack a call uses for the address to go back to. On Arm it's 0, because that address is in a register.
- `Back c m a`: that address is `a`, for a function that was just called.
- `link`: the registers that say so, if there are any.
- `level`: what the rules want of the stack pointer at every moment, like a multiple of 16. -/
structure Calls (C : Chip) where
  args     : Nat
  argument : Nat → C.Reg
  result   : Nat → C.Reg
  slip     : Nat
  link     : List C.Reg
  level    : Word → Prop
  Back     : C.Core → Mem 64 → Word → Prop
  link_theirs : ∀ q ∈ link, q ∈ C.theirs
  back_same : ∀ {c c' m m' a}, (∀ q ∈ link, C.r c' q = C.r c q) → C.sp c' = C.sp c → (∀ b, row (C.sp c) slip b → m' b = m b) → Back c m a → Back c' m' a

/-- The code is in memory at `place`, which is a place where code can be, and the core didn't write it itself. -/
structure Loaded (C : Chip) (whole : List Byte) (place : Word) (c : C.Core) (m : Mem 64) : Prop where
  bytes : ∀ k (h : k < whole.length), m (place + BitVec.ofNat 64 k) = whole[k]
  fresh : ∀ a, row place whole.length a → C.wrote c a = false
  even  : C.even ∣ place.toNat

/-- For a computer with no code that's there already, there's nothing to load. -/
theorem Loaded.none {C : Chip} {c : C.Core} {m : Mem 64} : Loaded C [] 0 c m := ⟨nofun, fun _ h => absurd h (Nat.not_lt_zero _), Nat.dvd_zero _⟩

theorem none_runs {place a : Word} : ¬ row place ([] : List Byte).length a := Nat.not_lt_zero _

/-- **English:** this computer does what the chip's description says, wherever that says something. `get` is the part of its core that we describe, and
`set` puts another one in its place. -/
structure Speaks (C : Chip) (R : Calls C) (T : Target 64) where
  get : T.chip.Core → C.Core
  set : T.chip.Core → C.Core → T.chip.Core
  get_set : ∀ c k, get (set c k) = k
  set_get : ∀ c, set c (get c) = c
  set_set : ∀ c k k', set (set c k) k' = set c k'
  /-- The code is in the same memory as everything else. -/
  inMemory : T.elsewhere = none
  /-- Every box is there, calls take up no room outside of memory, and any code will do. -/
  there : ∀ c a, T.there c a
  enough : ∀ c n, T.enough c n
  accepts : ∀ code gets gives, T.accepts code gets gives
  step : ∀ {c m i}, C.here (get c) m = some i → T.chip.step (c, m) = some ((set c (C.exec (get c) m i).1, (C.exec (get c) m i).2), [])
  reads : ∀ {c m i a}, C.here (get c) m = some i → T.chip.reads (c, m) a → row (C.pc (get c)) (C.bytes i).length a ∨ C.loads (get c) i a
  writes : ∀ {c m i a}, C.here (get c) m = some i → T.chip.writes (c, m) a → C.stores (get c) i a
  notes : ∀ {s t es a}, T.chip.step s = some (t, es) → C.wrote (get t.1) a = true → C.wrote (get s.1) a = true ∨ T.chip.writes s a
  /-- What the stack pointer has to be when a function starts. -/
  even : Word → Prop
  even_level : ∀ {w}, even w → R.level w
  even_sub : ∀ {w} k, even w → even (w - BitVec.ofNat 64 (16 * k))
  /-- What has to be true of the rest of the core before and after a function. -/
  ready : T.chip.Core → Prop
  ready_set : ∀ {c} k, ready c → ready (set c k)
  /-- The registers that every function there leaves alone. -/
  keeps : List C.Reg
  keeps_theirs : ∀ q ∈ keeps, q ∈ C.theirs
  pc : ∀ c, T.pc c = C.pc (get c)
  argument : ∀ i < R.args, ∀ c : T.chip.Core, T.argument[i]?.map (· c) = some (C.r (get c) (R.argument i))
  /-- The numbers that the registers have no room for are on the stack, right behind the address to go back to. -/
  count : T.argument.length = R.args
  more : T.more = some fun c => C.sp (get c) + BitVec.ofNat 64 R.slip
  answer : ∀ i < 2, ∀ c : T.chip.Core, T.answer[i]?.map (· c) = some (C.r (get c) (R.result i))
  slip : ∀ c a, T.slip c a ↔ row (C.sp (get c)) R.slip a ∨ T.Runs a
  stack : ∀ c n a, T.stack c n a ↔ row (C.sp (get c) - BitVec.ofNat 64 n) n a
  called : ∀ {code place back s}, T.called code place back s ↔
    (((∀ a, row place code.length a → C.wrote (get s.1) a = false) ∧ C.even ∣ place.toNat ∧ R.Back (get s.1) s.2 back) ∧ even (C.sp (get s.1)) ∧ ready s.1) ∧
      Loaded C T.text T.base (get s.1) s.2
  kept : ∀ {c c'}, T.kept c c' ↔ (C.sp (get c') = C.sp (get c) + BitVec.ofNat 64 R.slip ∧ ∀ q ∈ keeps, C.r (get c') q = C.r (get c) q) ∧ ready c'

theorem Speaks.code {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) (s : T.chip.S) (a : Word) : T.code s a = s.2 a := code_in K.inMemory s a
theorem Speaks.takes {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) : T.Takes = row := takes_in K.inMemory
theorem Speaks.row {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {p a : Word} {n : Nat} : T.Takes p n a ↔ LeanLean.row p n a := by rw [K.takes]

/-! Where the numbers of an argument are. -/
theorem Speaks.number_reg {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {i : Nat} (h : i < R.args) (s : T.chip.S) : T.number s i = some (C.r (K.get s.1) (R.argument i)) := by
  have := K.argument i h s.1
  unfold Target.number
  cases e : T.argument[i]? with
  | none => rw [e] at this; cases this
  | some r => rw [e] at this; exact this
theorem Speaks.number_mem {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {i : Nat} (h : R.args ≤ i) (s : T.chip.S) :
    T.number s i = some (wordAt s.2 (C.sp (K.get s.1) + BitVec.ofNat 64 R.slip + BitVec.ofNat 64 (8 * (i - R.args)))) := by
  unfold Target.number
  rw [List.getElem?_eq_none (by rw [K.count]; exact h), K.more, K.count]; rfl
theorem Speaks.over {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {c : T.chip.Core} {n : Nat} {a : Word} :
    T.Over c n a ↔ LeanLean.row (C.sp (K.get c) + BitVec.ofNat 64 R.slip) (8 * (n - R.args)) a := by
  unfold Target.Over
  rw [K.more, K.count]
/-- If they all fit in the registers, there's nothing but the stack. -/
theorem Speaks.free {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {α : Type} [Passed α] {x : α} (few : (Passed.words 64 x).length ≤ R.args) {c : T.chip.Core} {n : Nat} {a : Word} :
    T.Free x c n a ↔ T.stack c n a := by
  unfold Target.Free
  rw [K.over, Nat.sub_eq_zero_of_le few]; exact or_iff_left (Nat.not_lt_zero _)
/-- What a function has for itself depends only on the stack pointer. -/
theorem Speaks.free_same {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {α : Type} [Passed α] {x : α} {c c' : T.chip.Core} {n : Nat} (sp : C.sp (K.get c') = C.sp (K.get c)) {a : Word} :
    T.Free x c' n a ↔ T.Free x c n a := by
  unfold Target.Free
  rw [K.over, K.over, K.stack, K.stack, sp]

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

theorem wordAt_is {m : Mem 64} {a w : Word} (h : ∀ b, row a 8 b → m b = w.extractLsb' (8 * (b - a).toNat) 8) : wordAt m a = w :=
  (wordAt_same fun b hb => (h b hb).trans (ite_eq_left (show (b - a).toNat < 8 from hb)).symm).trans (wordAt_putWord m a w)

/-! ## One step -/

variable {C : Chip} {R : Calls C} {T : Target 64} {code mine lent : Word → Prop}

theorem one (K : Speaks C R T) {c : T.chip.Core} {m : Mem 64} {i : C.Instr} (is : C.here (K.get c) m = some i)
    (near : ∀ a, row (C.pc (K.get c)) (C.bytes i).length a → code a) (lends : ∀ a, code a → lent a) (there : code (C.pc (K.get c)))
    (l : ∀ a, C.loads (K.get c) i a → may mine lent a) (w : ∀ a, C.stores (K.get c) i a → mine a) :
    Path T code mine lent (c, m) (K.set c (C.exec (K.get c) m i).1, (C.exec (K.get c) m i).2) := by
  have again {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) : C.here (K.get c) m' = some i :=
    C.here_same is fun a h => same a (.inr (lends a (near a h)))
  refine .step ⟨?_, ?_, ?_, ?_⟩ (K.step is) .here
  · rw [K.pc]; exact there
  · rw [K.step is]; rfl
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a ha
    have is' := again same
    refine ⟨fun h => ha (w a (K.writes is' h)), ?_⟩
    cases (K.step is').symm.trans st
    exact C.exec_other fun h => ha (w a h)
  · refine ⟨fun a _ h => (K.reads is h).elim (fun h => .inr (lends a (near a h))) (l a), ?_⟩
    rintro ⟨_, m'⟩ ⟨rfl, same⟩
    refine .inr ⟨_, _, _, K.step is, K.step (again same), ?_, fun a ha => C.exec_same_mem (same a ha)⟩
    exact congrArg (K.set c) (C.exec_same fun a h => same a (l a h))

/-- However it goes on, the core writes down where it wrote, and that was only in `mine`. -/
theorem wrote_path (K : Speaks C R T) {s t : T.chip.S} (p : Path T code mine lent s t) {a : Word} (h : C.wrote (K.get t.1) a = true) :
    C.wrote (K.get s.1) a = true ∨ mine a := by
  induction p with
  | here => exact .inl h
  | @step s t u f st _ ih =>
    refine (ih h).elim (fun h => (K.notes st h).imp id fun w => ?_) .inr
    exact Classical.byContradiction fun no => (f.alone s ⟨rfl, fun _ _ => rfl⟩ t _ st a no).1 w

/-! ## A list of instructions -/

namespace Chip

/-- The core and the memory after some instructions. -/
def run (C : Chip) (s : C.Core × Mem 64) (is : List C.Instr) : C.Core × Mem 64 := is.foldl (fun s i => C.exec s.1 s.2 i) s

/-- Every box that a list of instructions stores in. -/
def Stores (C : Chip) (s : C.Core × Mem 64) : List C.Instr → Word → Prop
  | [], _ => False
  | i :: is, a => C.stores s.1 i a ∨ C.Stores (C.run s [i]) is a

/-- Every box that a list of instructions loads from. -/
def Looks (C : Chip) (s : C.Core × Mem 64) : List C.Instr → Word → Prop
  | [], _ => False
  | i :: is, a => C.loads s.1 i a ∨ C.Looks (C.run s [i]) is a

/-- The core can run each of them, and each goes on to the next one. -/
def Goes (C : Chip) (s : C.Core × Mem 64) : List C.Instr → Prop
  | [] => True
  | i :: is => (C.able s.1 i ∧ C.pc (C.exec s.1 s.2 i).1 = C.pc s.1 + BitVec.ofNat 64 (C.bytes i).length) ∧ C.Goes (C.run s [i]) is

theorem run_append (s : C.Core × Mem 64) (is js : List C.Instr) : C.run s (is ++ js) = C.run (C.run s is) js := List.foldl_append ..

theorem stores_append (s : C.Core × Mem 64) (is js : List C.Instr) (a : Word) : C.Stores s (is ++ js) a ↔ C.Stores s is a ∨ C.Stores (C.run s is) js a := by
  induction is generalizing s with
  | nil => simp [Stores, run]
  | cons i is ih => simp only [List.cons_append, Stores, ih, or_assoc]; rfl

theorem looks_append (s : C.Core × Mem 64) (is js : List C.Instr) (a : Word) : C.Looks s (is ++ js) a ↔ C.Looks s is a ∨ C.Looks (C.run s is) js a := by
  induction is generalizing s with
  | nil => simp [Looks, run]
  | cons i is ih => simp only [List.cons_append, Looks, ih, or_assoc]; rfl

theorem goes_append (s : C.Core × Mem 64) (is js : List C.Instr) : C.Goes s (is ++ js) ↔ C.Goes s is ∧ C.Goes (C.run s is) js := by
  induction is generalizing s with
  | nil => simp [Goes, run]
  | cons i is ih => simp only [List.cons_append, Goes, ih, and_assoc]; rfl

theorem run_other {s : C.Core × Mem 64} {is : List C.Instr} {a : Word} (h : ¬ C.Stores s is a) : (C.run s is).2 a = s.2 a := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact (ih fun h' => h (.inr h')).trans (C.exec_other fun h' => h (.inl h'))

/-- An instruction that goes on to the next one, whatever the state, and leaves alone the stack pointer and the registers that belong to the caller. -/
structure Plain (C : Chip) (i : C.Instr) : Prop where
  able : ∀ c, C.able c i
  on   : ∀ c m, C.pc (C.exec c m i).1 = C.pc c + BitVec.ofNat 64 (C.bytes i).length
  sp   : ∀ c m, C.sp (C.exec c m i).1 = C.sp c
  kept : ∀ c m, ∀ q ∈ C.theirs, C.r (C.exec c m i).1 q = C.r c q

/-- An instruction that only works something out. -/
structure Quiet (C : Chip) (i : C.Instr) : Prop where
  plain  : C.Plain i
  loads  : ∀ c a, ¬ C.loads c i a
  stores : ∀ c a, ¬ C.stores c i a

/-- All the bytes of some instructions, one after the other. -/
abbrev assemble (C : Chip) (is : List C.Instr) : List Byte := is.flatMap C.bytes

theorem assemble_append (is js : List C.Instr) : C.assemble (is ++ js) = C.assemble is ++ C.assemble js := List.flatMap_append

theorem assemble_even (is : List C.Instr) : C.even ∣ (C.assemble is).length := by
  induction is with
  | nil => exact Nat.dvd_zero _
  | cons i is ih => rw [assemble, List.flatMap_cons, List.length_append]; exact Nat.dvd_add (C.bytes_even i) ih

theorem run_pc {is : List C.Instr} {s : C.Core × Mem 64} (h : C.Goes s is) : C.pc (C.run s is).1 = C.pc s.1 + BitVec.ofNat 64 (C.assemble is).length := by
  induction is generalizing s with
  | nil => simp [run]
  | cons i is ih =>
    refine (ih h.2).trans ?_
    rw [show C.pc (C.run s [i]).1 = _ from h.1.2, show C.assemble (i :: is) = C.bytes i ++ C.assemble is from rfl, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Math:** Goes(s, is), and with t = run(s, is), sp(t) = sp(s) and r_q(t) = r_q(s) for every q ∈ theirs

**English:** from this state, some instructions go on one after the other, and leave alone the stack pointer and the registers that belong to the caller. -/
structure Passes (C : Chip) (s : C.Core × Mem 64) (is : List C.Instr) : Prop where
  goes : C.Goes s is
  sp   : C.sp (C.run s is).1 = C.sp s.1
  kept : ∀ q ∈ C.theirs, C.r (C.run s is).1 q = C.r s.1 q

/-- **Math:** Passes(s, is), Looks(s, is) = ∅ and Stores(s, is) = ∅

**English:** from this state, some instructions only work something out, and touch no memory. It's about one state, because nobody can divide by zero: dividing is something that the core
can do only in some of them. -/
structure Calm (C : Chip) (s : C.Core × Mem 64) (is : List C.Instr) : Prop extends C.Passes s is where
  looks  : ∀ a, ¬ C.Looks s is a
  stores : ∀ a, ¬ C.Stores s is a

theorem Plain.passes {i : C.Instr} (h : C.Plain i) (s : C.Core × Mem 64) : C.Passes s [i] := ⟨⟨⟨h.able _, h.on _ _⟩, trivial⟩, h.sp _ _, h.kept _ _⟩
theorem Quiet.calm {i : C.Instr} (h : C.Quiet i) (s : C.Core × Mem 64) : C.Calm s [i] := ⟨h.plain.passes s, fun _ l => l.elim (h.loads _ _) id, fun _ l => l.elim (h.stores _ _) id⟩

theorem Passes.append {s : C.Core × Mem 64} {is js : List C.Instr} (h : C.Passes s is) (h' : C.Passes (C.run s is) js) : C.Passes s (is ++ js) :=
  ⟨(goes_append ..).2 ⟨h.goes, h'.goes⟩, by rw [run_append]; exact h'.sp.trans h.sp, fun q hq => by rw [run_append]; exact (h'.kept q hq).trans (h.kept q hq)⟩

theorem calm_nil {s : C.Core × Mem 64} : C.Calm s [] := ⟨⟨trivial, rfl, fun _ _ => rfl⟩, fun _ => id, fun _ => id⟩
theorem Calm.append {s : C.Core × Mem 64} {is js : List C.Instr} (h : C.Calm s is) (h' : C.Calm (C.run s is) js) : C.Calm s (is ++ js) :=
  ⟨h.toPasses.append h'.toPasses, fun a l => ((looks_append ..).1 l).elim (h.looks a) (h'.looks a), fun a l => ((stores_append ..).1 l).elim (h.stores a) (h'.stores a)⟩
theorem Calm.mem {s : C.Core × Mem 64} {is : List C.Instr} (h : C.Calm s is) : (C.run s is).2 = s.2 := funext fun a => run_other (h.stores a)

/-- **Math:** Passes(s, is), Looks(s, is) ⊆ at and Stores(s, is) = ∅

**English:** from this state, some instructions work something out, and the only boxes that they look at are these. -/
structure Peeks (C : Chip) (at_ : Word → Prop) (s : C.Core × Mem 64) (is : List C.Instr) : Prop extends C.Passes s is where
  looks  : ∀ a, C.Looks s is a → at_ a
  stores : ∀ a, ¬ C.Stores s is a

theorem Calm.peeks {at_ : Word → Prop} {s : C.Core × Mem 64} {is : List C.Instr} (h : C.Calm s is) : C.Peeks at_ s is := ⟨h.toPasses, fun a l => (h.looks a l).elim, h.stores⟩
theorem Peeks.append {at_ : Word → Prop} {s : C.Core × Mem 64} {is js : List C.Instr} (h : C.Peeks at_ s is) (h' : C.Peeks at_ (C.run s is) js) : C.Peeks at_ s (is ++ js) :=
  ⟨h.toPasses.append h'.toPasses, fun a l => ((looks_append ..).1 l).elim (h.looks a) (h'.looks a), fun a l => ((stores_append ..).1 l).elim (h.stores a) (h'.stores a)⟩
theorem Peeks.mem {at_ : Word → Prop} {s : C.Core × Mem 64} {is : List C.Instr} (h : C.Peeks at_ s is) : (C.run s is).2 = s.2 := funext fun a => run_other (h.stores a)
theorem Peeks.calm {at_ : Word → Prop} {s : C.Core × Mem 64} {is : List C.Instr} (h : C.Peeks at_ s is) (none_ : ∀ a, ¬ at_ a) : C.Calm s is := ⟨h.toPasses, fun a l => none_ a (h.looks a l), h.stores⟩

/-- Some instructions that put `v` in register `d`, and do nothing else. -/
structure Makes (C : Chip) (is : List C.Instr) (s : C.Core × Mem 64) (d : C.Reg) (v : Word) : Prop where
  calm : C.Calm s is
  has  : C.r (C.run s is).1 d = v
  same : ∀ q, q ≠ d → C.r (C.run s is).1 q = C.r s.1 q

end Chip

/-! ## From bytes in memory to instructions -/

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

theorem Chip.even_add {C : Chip} {place : Word} {off : Nat} (h : C.even ∣ place.toNat) (h' : C.even ∣ off) : C.even ∣ (place + BitVec.ofNat 64 off).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  exact (Nat.dvd_mod_iff C.even_divides).2 (Nat.dvd_add h h')

theorem Loaded.here {whole : List Byte} {place : Word} {c : C.Core} {m : Mem 64} (l : Loaded C whole place c m) {i : C.Instr} {off : Nat}
    (sits : Sits whole (C.bytes i) off) (at_ : C.even ∣ off) (pc : C.pc c = place + BitVec.ofNat 64 off) (able : C.able c i) : C.here c m = some i := by
  refine C.here_is (fun k hk => ?_) (fun k hk => l.fresh _ (sits.row (by rw [pc]; exact in_row _ _ _ hk))) (by rw [pc]; exact Chip.even_add l.even at_) able
  rw [← sits.get k hk, ← l.bytes _ (by have := sits.long; omega), pc, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What it takes for some code to run in peace: nobody may write to it. -/
structure Room (whole : List Byte) (place : Word) (mine lent : Word → Prop) : Prop where
  lends : ∀ a, row place whole.length a → lent a
  apart : ∀ a, mine a → ¬ row place whole.length a

theorem Loaded.keep {whole : List Byte} {place : Word} (room : Room whole place mine lent) {c c' : C.Core} {m m' : Mem 64} (l : Loaded C whole place c m)
    (mem : ∀ a, ¬ mine a → m' a = m a) (wrote : ∀ a, C.wrote c' a = true → C.wrote c a = true ∨ mine a) : Loaded C whole place c' m' where
  bytes k h := (mem _ fun h' => room.apart _ h' (in_row _ _ _ h)).trans (l.bytes k h)
  fresh a ha := Bool.eq_false_iff.2 fun h => (wrote a h).elim (fun h => by rw [l.fresh a ha] at h; cases h) fun h => room.apart a h ha
  even := l.even

/-- After a whole path it's still there. -/
theorem Loaded.along (K : Speaks C R T) {whole : List Byte} {place : Word} (room : Room whole place mine lent) {code' lent' : Word → Prop} {s t : T.chip.S} (l : Loaded C whole place (K.get s.1) s.2)
    (p : Path T code' mine lent' s t) (mem : ∀ a, ¬ mine a → t.2 a = s.2 a) : Loaded C whole place (K.get t.1) t.2 := l.keep room mem fun _ => wrote_path K p

/-- Where the core may be: in the function's own code, or in the code that's there already. -/
abbrev Zone (T : Target 64) (place : Word) (n : Nat) (a : Word) : Prop := row place n a ∨ T.Runs a

/-- With no code that's there already, it's the function's own code. -/
theorem Path.alone (none_ : T.text = []) {mine lent : Word → Prop} {place : Word} {n : Nat} {s t : T.chip.S} (p : Path T (Zone T place n) mine lent s t) : Path T (row place n) mine lent s t :=
  p.mono (fun a h => h.resolve_right (by rw [Target.Runs, none_]; exact none_runs)) (fun _ => id) fun _ => .inr

/-- Nobody may write to either of the two. -/
structure Rooms (T : Target 64) (whole : List Byte) (place : Word) (mine lent : Word → Prop) : Prop where
  own  : Room whole place mine lent
  text : Room T.text T.base mine lent

/-- One instruction that's part of the code. -/
theorem one_of (K : Speaks C R T) {whole : List Byte} {place : Word} (room : Room whole place mine lent) {c : T.chip.Core} {m : Mem 64} {i : C.Instr}
    {off : Nat} (sits : Sits whole (C.bytes i) off) (at_ : C.even ∣ off) (l : Loaded C whole place (K.get c) m) (pc : C.pc (K.get c) = place + BitVec.ofNat 64 off)
    (able : C.able (K.get c) i) (looks : ∀ a, C.loads (K.get c) i a → may mine lent a) (stores : ∀ a, C.stores (K.get c) i a → mine a) :
    Path T (Zone T place whole.length) mine lent (c, m) (K.set c (C.exec (K.get c) m i).1, (C.exec (K.get c) m i).2) ∧
      Loaded C whole place (C.exec (K.get c) m i).1 (C.exec (K.get c) m i).2 := by
  have near (a : Word) (h : row (C.pc (K.get c)) (C.bytes i).length a) : row place whole.length a := sits.row (pc ▸ h)
  refine ⟨(one K (code := row place whole.length) (l.here sits at_ pc able) near room.lends (near _ ?_) looks stores).mono (fun _ => .inl) (fun _ => id) fun _ => .inr,
    l.keep room (fun a h => C.exec_other fun h' => h (stores a h')) fun a h => (C.exec_wrote h).imp id (stores a)⟩
  have := in_row (C.pc (K.get c)) (C.bytes i).length 0 (C.bytes_pos i)
  rwa [show C.pc (K.get c) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at this

/-- A list of them, one after the other. -/
theorem go_on (K : Speaks C R T) {whole : List Byte} {place : Word} (room : Room whole place mine lent) {is : List C.Instr}
    {c : T.chip.Core} {m : Mem 64} (goes : C.Goes (K.get c, m) is) {off : Nat} (sits : Sits whole (C.assemble is) off) (at_ : C.even ∣ off) (l : Loaded C whole place (K.get c) m)
    (pc : C.pc (K.get c) = place + BitVec.ofNat 64 off) (looks : ∀ a, C.Looks (K.get c, m) is a → may mine lent a)
    (stores : ∀ a, C.Stores (K.get c, m) is a → mine a) :
    Path T (Zone T place whole.length) mine lent (c, m) (K.set c (C.run (K.get c, m) is).1, (C.run (K.get c, m) is).2) ∧
      Loaded C whole place (C.run (K.get c, m) is).1 (C.run (K.get c, m) is).2 := by
  induction is generalizing c m off with
  | nil => exact ⟨by rw [show (C.run (K.get c, m) []).1 = K.get c from rfl, K.set_get]; exact .here, l⟩
  | cons i is ih =>
    obtain ⟨first, rest⟩ := sits.split
    obtain ⟨p, l'⟩ := one_of K room first at_ l pc goes.1.1 (fun a h => looks a (.inl h)) fun a h => stores a (.inl h)
    have := ih (c := K.set c (C.exec (K.get c) m i).1) (m := (C.exec (K.get c) m i).2) (by rw [K.get_set]; exact goes.2) rest (Nat.dvd_add at_ (C.bytes_even i))
      (by rw [K.get_set]; exact l') (by rw [K.get_set, goes.1.2, pc, BitVec.add_assoc, ← BitVec.ofNat_add])
      (by rw [K.get_set]; exact fun a h => looks a (.inr h)) (by rw [K.get_set]; exact fun a h => stores a (.inr h))
    rw [K.get_set, K.set_set] at this
    exact ⟨p.trans this.1, this.2⟩

/-! ## Numbers on the stack -/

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

theorem Stacked.get {m : Mem 64} {sp : Word} {ws : List Word} (h : Stacked m sp ws) (i : Nat) (hi : i < ws.length) : wordAt m (sp + BitVec.ofNat 64 (8 * i)) = ws[i] := by
  induction ws generalizing sp i with
  | nil => cases hi
  | cons w ws ih =>
    cases i with
    | zero => rw [show sp + BitVec.ofNat 64 (8 * 0) = sp from BitVec.add_zero _]; exact h.1
    | succ i =>
      rw [show sp + BitVec.ofNat 64 (8 * (i + 1)) = sp + 8 + BitVec.ofNat 64 (8 * i) by rw [Nat.mul_add, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      exact ih h.2 i (by simpa using hi)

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

end LeanLean.Compile
