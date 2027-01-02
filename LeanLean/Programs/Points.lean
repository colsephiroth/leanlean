import LeanLean.Compiler.Compile

/-! # Calculating with a decimal point

Lean's `Float.add` and its relatives, as machine code of our own. First comes x86-64. There's no description yet of how an Arm chip calculates with these, so for Arm there's only what looks at the bits.

On x86-64, it's like this. Each one gets its numbers as 64 plain bits in ordinary registers, copies them into `xmm0` and `xmm1`, lets the chip calculate, and copies the
answer back. If what comes out isn't a number, the chip has bits of its own for that, so the code puts Lean's there.

What the chip does with a decimal point depends on a setting, and `linux` says nothing about that. So these claims are about `linuxOn real`, with the condition that the setting is the usual one whenever
a function gets called: `RealChip.Points`. The rules for calls on Linux say so. At the end, each function gets its name, so that every compiled function can call it. -/

namespace LeanLean.X86
open Lean Meta Compile Compile.Command

/-! ## Some instructions and a `ret`, on a chip with the usual setting -/

theorem here_same_usual {c : Core} {m m' : Mem 64} {i : Instr} (is : hereIn true c m = some i) (same : ∀ a, row c.pc i.bytes.length a → m a = m' a) :
    hereIn true c m' = some i := by
  obtain ⟨dec, can⟩ := Option.filter_eq_some_iff.1 is
  have can := of_decide_eq_true can
  have dec' : Instr.decode (fun k => m' (c.pc + BitVec.ofNat 64 k)) = some i :=
    (Instr.decode_iff _ i).2 fun k hk => (same _ (in_row _ _ _ hk)).symm.trans ((Instr.decode_iff _ i).1 dec k hk)
  rw [hereIn, dec']; simp [can.1, can.2]

theorem step_usual (real : RealChip) {c : Core} {r : real.Rest} (usual : real.usual r = true) {m : Mem 64} {i : Instr} (h : hereIn true c m = some i) :
    real.chip.step ((c, r), m) = some ((((c.exec m i).1, r), (c.exec m i).2), []) := by simp only [RealChip.chip, usual, h]

/-- One step that touches no memory, but for the place to go back to. -/
theorem fine_usual (real : RealChip) {c : Core} {r : real.Rest} (usual : real.usual r = true) {m : Mem 64} {i : Instr} (is : hereIn true c m = some i) {code mine lent : Word → Prop}
    (there : code c.pc) (near : ∀ a, row c.pc i.bytes.length a → lent a) (looks : ∀ a, c.loads i a → lent a) (stores : ∀ a, ¬ c.stores i a) :
    Compile.Fine (linuxOn real) code mine lent ((c, r), m) := by
  have again {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) : hereIn true c m' = some i := here_same_usual is fun a h => same a (.inr (near a h))
  refine ⟨there, by rw [step_usual real usual is]; rfl, ?_, ?_, ?_⟩
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a _
    have is' := again same
    cases (step_usual real usual is').symm.trans st
    refine ⟨fun w => ?_, Core.exec_other (stores a)⟩
    simp only [RealChip.chip, usual, is'] at w; exact (stores a w).elim
  · intro a _ h
    simp only [RealChip.chip, usual, is] at h
    exact h.elim (fun h => .inr (near a h)) fun h => .inr (looks a h)
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    refine .inr ⟨_, _, _, step_usual real usual is, step_usual real usual (again same), ?_, fun a ha => exec_same_mem (same a ha)⟩
    exact congrArg (fun k : Core => (k, r)) (exec_same fun a h => same a (.inr (looks a h)))

/-- An instruction that only works something out: it goes on to the next one, and touches no memory. -/
structure Figures (i : Instr) : Prop where
  on     : ∀ c m, (Core.exec c m i).1.pc = c.pc + BitVec.ofNat 64 i.bytes.length
  wrote  : ∀ c m, (Core.exec c m i).1.wrote = c.wrote
  mem    : ∀ c m, (Core.exec c m i).2 = m
  loads  : ∀ c a, ¬ Core.loads c i a
  stores : ∀ c a, ¬ Core.stores c i a

/-- With the usual setting, the core can run each of them when it gets there. -/
def CanAll : Core × Mem 64 → List Instr → Prop
  | _, [] => True
  | s, i :: is => s.1.Can true i ∧ CanAll (s.1.exec s.2 i) is

/-- The instruction is there, if its bytes are. -/
theorem here_usual {whole : List Byte} {place : Word} {c : Core} {m : Mem 64} (loaded : ∀ k (h : k < whole.length), m (place + BitVec.ofNat 64 k) = whole[k])
    (fresh : ∀ a, row place whole.length a → c.wrote a = false) {i : Instr} {off : Nat} (sits : Sits whole i.bytes off) (pc : c.pc = place + BitVec.ofNat 64 off) (can : c.Can true i) :
    hereIn true c m = some i := by
  have dec : Instr.decode (fun k => m (c.pc + BitVec.ofNat 64 k)) = some i := (Instr.decode_iff _ i).2 fun k hk => by
    rw [← sits.get k hk, ← loaded _ (by have := sits.long; omega), pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have new : c.Fresh i := fun k hk => fresh _ (sits.row (by rw [pc]; exact in_row _ _ _ hk))
  rw [hereIn, dec]; simp [new, can]

/-- One after the other. -/
theorem figures_on (real : RealChip) {r : real.Rest} (usual : real.usual r = true) {whole : List Byte} {place : Word} {m : Mem 64} (loaded : ∀ k (h : k < whole.length), m (place + BitVec.ofNat 64 k) = whole[k])
    {mine lent : Word → Prop} (near : ∀ a, row place whole.length a → lent a) {is : List Instr} (each : ∀ i ∈ is, Figures i) {off : Nat} {c : Core} (can : CanAll (c, m) is) (sits : Sits whole (assemble is) off)
    (fresh : ∀ a, row place whole.length a → c.wrote a = false) (pc : c.pc = place + BitVec.ofNat 64 off) :
    Path (linuxOn real) (row place whole.length) mine lent ((c, r), m) (((asChip.run (c, m) is).1, r), m) ∧ (asChip.run (c, m) is).2 = m ∧
      (asChip.run (c, m) is).1.wrote = c.wrote ∧ (asChip.run (c, m) is).1.pc = place + BitVec.ofNat 64 (off + (assemble is).length) := by
  induction is generalizing c off with
  | nil => exact ⟨.here, rfl, rfl, pc⟩
  | cons i is ih =>
    obtain ⟨first, rest⟩ := sits.split
    have f := each i (.head _)
    have is_ := here_usual loaded fresh first pc can.1
    have run : asChip.run (c, m) (i :: is) = asChip.run ((c.exec m i).1, m) is := by
      show asChip.run (c.exec m i) is = _
      rw [show c.exec m i = ((c.exec m i).1, m) from Prod.ext rfl (f.mem c m)]
    obtain ⟨p, e, w, q⟩ := ih (c := (c.exec m i).1) (fun j hj => each j (.tail _ hj)) (by have := can.2; rwa [show Core.exec c m i = ((c.exec m i).1, m) from Prod.ext rfl (f.mem c m)] at this) rest (by rw [f.wrote]; exact fresh) (by rw [f.on, pc, BitVec.add_assoc, ← BitVec.ofNat_add])
    rw [run]
    refine ⟨.step (fine_usual real usual is_ ?_ (fun a h => near a (first.row (pc ▸ h))) (fun a h => (f.loads _ _ h).elim) (f.stores _)) (step_usual real usual is_) (by rw [f.mem c m]; exact p), e,
      w.trans (f.wrote ..), ?_⟩
    · have := first.row (by rw [← pc]; exact in_row c.pc i.bytes.length 0 (bytes_pos i))
      simpa using this
    · rw [q, show (assemble (i :: is)).length = i.bytes.length + (assemble is).length from List.length_append, Nat.add_assoc]

/-- **English:** some instructions that only work something out, and then a `ret`: that's a function, on every chip with the usual setting. -/
theorem figures_right {is : List Instr} (each : ∀ i ∈ is, Figures i) {α β : Type} [Passed α] [Passed β] {x : α} {y : β} (whole : Passed.whole 64 x ∧ Passed.whole 64 y)
    (none_ : ∀ a, ¬ (Passed.memory (bits := 64) y).Has a) (over : (Passed.lent y : List (Piece 64)) = []) (fits : (Passed.words 64 x).length ≤ 6)
    (does : ∀ s : Core × Mem 64, (∀ i (h : i < (Passed.words 64 x).length), s.1.r (param i) = (Passed.words 64 x)[i]) →
      CanAll s is ∧ (∀ i (h : i < (Passed.words 64 y).length), i < 2 ∧ (asChip.run s is).1.r (result i) = (Passed.words 64 y)[i]) ∧ ∀ q, q = rsp ∨ q ∈ theirs → (asChip.run s is).1.r q = s.1.r q)
    (real : RealChip) (points : real.Points) : Returns (linuxOn real) (assemble (is ++ [.ret])) x y := by
  let code := assemble (is ++ [.ret])
  have e : code = assemble is ++ [0xc3] := by simp [code, assemble, Instr.bytes]
  have go {place back : Word} {s : real.chip.S} (call : Call (linuxOn real) code place back x s) :
      ∃ t : real.chip.S, Path (linuxOn real) (row place code.length) (fun a => (Passed.memory x).Has a ∨ (linuxOn real).Free x s.1 0 a)
        (fun a => row place code.length a ∨ Passed.Lends x a ∨ (linuxOn real).slip s.1 a) s t ∧ (linuxOn real).BackAt back t ∧ Holds (linuxOn real).answer y t ∧ t.2 = s.2 ∧ (linuxOn real).kept s.1 t.1 := by
    obtain ⟨⟨c, r⟩, m⟩ := s
    have usual := points r call.called.2.2
    have loaded : ∀ k (h : k < code.length), m (place + BitVec.ofNat 64 k) = code[k] := call.loaded
    obtain ⟨can, has, kept⟩ := does (c, m) fun i h => by
      have a := call.argument.words i h
      have lt : i < 6 := by omega
      match i, lt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact Option.some.inj a
    obtain ⟨p, em, w, pc⟩ := figures_on real usual loaded (mine := fun a => (Passed.memory x).Has a ∨ (linuxOn real).Free x (c, r) 0 a)
      (lent := fun a => row place code.length a ∨ Passed.Lends x a ∨ (linuxOn real).slip (c, r) a) (fun _ => .inl) each (off := 0) (c := c) can
      ⟨[], [0xc3], e, rfl⟩ call.called.1.1 (call.begins.trans (BitVec.add_zero _).symm)
    let c' := (asChip.run (c, m) is).1
    have sits : Sits code (Instr.ret.bytes) (assemble is).length := ⟨assemble is, [], by rw [e]; rfl, rfl⟩
    rw [Nat.zero_add] at pc
    have ret := here_usual loaded (c := c') (by rw [w]; exact call.called.1.1) sits pc (.inl trivial)
    have sp : c'.r rsp = c.r rsp := kept rsp (.inl rfl)
    refine ⟨((({ c'.set rsp (c'.r rsp + 8) with pc := wordAt m (c'.r rsp) } : Core), r), m),
      p.trans (.step (fine_usual real usual ret ?_ (fun a h => .inl (sits.row (pc ▸ h))) (fun a h => .inr (.inr ?_)) fun _ => id) (step_usual real usual ret) .here), ?_, ⟨fun i h => ?_, ?_, ?_⟩, rfl,
      ⟨show (c'.set rsp (c'.r rsp + 8)).r rsp = c.r rsp + 8 from (set_same c' rsp _).trans (congrArg (· + 8) sp), fun q hq => ?_⟩, call.called.2.2⟩
    · have := sits.row (by rw [← pc]; exact in_row c'.pc 1 0 (by decide)); simpa using this
    · show row (c.r rsp) 8 a; rw [← sp]; exact h
    · show wordAt m (c'.r rsp) = back; rw [sp]; exact call.called.1.2
    · obtain ⟨lt, v⟩ := has i h
      match i, lt with
      | 0, _ => exact congrArg some ((show (c'.set rsp (c'.r rsp + 8)).r rax = _ from (set_other c' _ (by decide)).trans v))
      | 1, _ => exact congrArg some ((show (c'.set rsp (c'.r rsp + 8)).r rdx = _ from (set_other c' _ (by decide)).trans v))
    · intro a v h; exact (none_ a (by rw [Piece.Has, h]; nofun)).elim
    · rw [over]; nofun
    · exact (set_other _ _ (by rintro rfl; revert hq; decide)).trans (kept q (.inr hq))
  refine ⟨fun place back s call => ?_, fun place back s call => ?_, fun a h => (none_ a h).elim, over, .regs fits, fun place back s call => ?_, by decide, whole, trivial⟩ <;> obtain ⟨t, p, home, holds, mem, kept⟩ := go call
  · exact ⟨t, (p.whole home call.outside).1, home, holds, fun _ _ _ => by rw [mem], kept⟩
  · exact (p.whole home call.outside).2.1
  · exact (p.whole home call.outside).2.2

/-! ## The functions -/

/-- **Math:** d := x if x is a number, and 0x7ff8000000000000 if not

**English:** copy a number with a decimal point into an ordinary register. If it's not a number, put the bits there that Lean has for that. `t` is a register to work in. -/
def leansOwn (d x t : Reg) : List Instr := [.num t 0x7ff8, .shlNum t 48, .order x x, .ofPoint d x, .movp d t]

/-- `a` and `b` come in `rdi` and `rsi`. -/
def reckonCode (op : Point.Calc) : List Instr := [.toPoint 0 rdi, .toPoint 1 rsi, .reckon op 0 1] ++ leansOwn rax 0 rcx
/-- The square root only looks at the second one, so its one number goes there. -/
def rootCode : List Instr := [.toPoint 1 rdi, .reckon .sqrt 0 1] ++ leansOwn rax 0 rcx
/-- A whole number comes in `rdi`. -/
def wholeCode : List Instr := [.ofWhole 0 rdi, .ofPoint rax 0]
/-- The answer is 1 or 0. -/
def askCode (what : Point.Ask) : List Instr := [.toPoint 0 rdi, .toPoint 1 rsi, .ask what 0 1, .ofPoint rax 0, .andNum rax 1]
theorem figures {i : Instr} (h : match i with | .num .. | .shlNum .. | .order .. | .ofPoint .. | .movp .. | .toPoint .. | .reckon .. | .ask .. | .andNum .. | .ofWhole .. => True | _ => False) : Figures i := by
  cases i <;> first
    | exact h.elim
    | exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => id⟩
    | exact ⟨fun _ _ => by simp only [Core.exec]; split <;> rfl, fun _ _ => by simp only [Core.exec]; split <;> rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ => id⟩

theorem quiet_NaN {v : Word} (h : Point.NaN v) : Point.NaN (Point.quiet v) := by
  unfold Point.NaN Point.quiet at *
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, BitVec.lt_def, BitVec.toNat_or, BitVec.and_comm]
  exact Nat.lt_of_lt_of_le h Nat.left_le_or

/-- What the chip calculates is what Lean says, once every NaN is Lean's own. -/
theorem calculated_is (op : Point.Calc) (a b : Word) :
    (if Point.NaN (calculated op a b) then Point.one else calculated op a b) = Point.bits (op.lean (Point.model a) (Point.model b)) := by
  have at_ : ∀ {v}, Point.NaN v → Point.NaN (Point.bits (Point.model v)) := fun h => by rw [Point.bits_model, ite_eq_left h]; decide
  unfold calculated
  split
  · rename_i h; rw [ite_eq_left (quiet_NaN h.2), Point.lean_NaN op _ _ (.inl ⟨h.1, at_ h.2⟩)]
  · split
    · rename_i h; rw [ite_eq_left (quiet_NaN h), Point.lean_NaN op _ _ (.inr (at_ h))]
    · dsimp only
      split
      · rename_i h; rw [ite_eq_left (by decide)]; exact (Point.bits_NaN _ ((Point.isNaN_iff _).1 h)).symm
      · rename_i h; exact ite_eq_right fun n => h ((Point.isNaN_iff _).2 n)

/-- What `leansOwn` leaves in `d`. -/
theorem leansOwn_does (s : Core × Mem 64) (x : Reg) :
    (asChip.run s (leansOwn rax x rcx)).1.r rax = (if Point.NaN (s.1.x x) then Point.one else s.1.x x) ∧
      ∀ q, q ≠ rax → q ≠ rcx → (asChip.run s (leansOwn rax x rcx)).1.r q = s.1.r q := by
  by_cases h : Point.NaN (s.1.x x)
  · refine ⟨?_, fun q a b => ?_⟩ <;> simp [leansOwn, Chip.run, asChip, Core.exec, Flags.ofOrder, h, Core.set] <;> first | rfl | exact fun c => (b c).elim | (intros; simp_all)
  · refine ⟨?_, fun q a b => ?_⟩ <;> simp [leansOwn, Chip.run, asChip, Core.exec, Flags.ofOrder, h, Core.set] <;> first | exact fun c => (a c).elim | (intros; simp_all)

theorem of_leansOwn {i : Instr} {x : Reg} (h : i ∈ leansOwn rax x rcx) : Figures i := by
  simp only [leansOwn, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact figures trivial

theorem leansOwn_can (s : Core × Mem 64) (x : Reg) : CanAll s (leansOwn rax x rcx) :=
  ⟨.inl trivial, .inl trivial, .inr ⟨rfl, trivial⟩, .inl trivial, .inl (by simp [Core.Able, Core.exec, Flags.ofOrder, Core.set]), trivial⟩

theorem CanAll.append {is js : List Instr} : ∀ {s}, CanAll s is → CanAll (asChip.run s is) js → CanAll s (is ++ js) := by
  induction is with
  | nil => exact fun _ h => h
  | cons i is go => exact fun a h => ⟨a.1, go a.2 h⟩

private theorem nothing_apart : (Piece.empty : Piece 64).Apart .empty := fun _ => .inl rfl

/-- **Math:** Returns(code(op), (x, y), x op y) for every `op` in {+, -, ·, /}, on every chip with the usual setting -/
theorem reckon_right (op : Point.Calc) (real : RealChip) (points : real.Points) (x y : Float) :
    Returns (linuxOn real) (assemble (reckonCode op ++ [.ret])) (x, y) (Float.ofModel (op.lean x.toModel y.toModel)) := by
  refine figures_right (α := Float × Float) (β := Float) (fun i h => ?_) ⟨(⟨trivial, trivial, nothing_apart⟩ : _ ∧ _ ∧ Piece.Apart _ _), trivial⟩ (fun _ h => h rfl) rfl (Nat.le_of_ble_eq_true rfl) (fun s args => ?_) real points
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact figures trivial
    · exact of_leansOwn h
  · have a : s.1.r rdi = x.toModel.toBits.toBitVec := args 0 (Nat.le_of_ble_eq_true rfl)
    have b : s.1.r rsi = y.toModel.toBits.toBitVec := args 1 (Nat.le_of_ble_eq_true rfl)
    unfold reckonCode
    rw [Chip.run_append]
    have ⟨has, kept⟩ := leansOwn_does (asChip.run s [.toPoint 0 rdi, .toPoint 1 rsi, .reckon op 0 1]) 0
    refine ⟨CanAll.append ⟨.inl trivial, .inl trivial, .inr ⟨rfl, trivial⟩, trivial⟩ (leansOwn_can _ _), fun i h => ?_, fun q hq => ?_⟩
    · match i, h with
      | 0, _ =>
        refine ⟨by decide, has.trans ?_⟩
        show (if Point.NaN (calculated op (s.1.r rdi) (s.1.r rsi)) then Point.one else calculated op (s.1.r rdi) (s.1.r rsi)) = _
        rw [calculated_is, a, b]
        exact congr (congrArg (fun a b => Point.bits (op.lean a b)) (Point.model_bits _)) (Point.model_bits _)
    · exact kept q (by rintro rfl; revert hq; decide) (by rintro rfl; revert hq; decide)

/-- **Math:** Returns(code(√), x, √x), on every chip with the usual setting -/
theorem root_right (real : RealChip) (points : real.Points) (x : Float) : Returns (linuxOn real) (assemble (rootCode ++ [.ret])) x (Float.ofModel (Point.Calc.sqrt.lean x.toModel x.toModel)) := by
  refine figures_right (α := Float) (β := Float) (fun i h => ?_) ⟨trivial, trivial⟩ (fun _ h => h rfl) rfl (Nat.le_of_ble_eq_true rfl) (fun s args => ?_) real points
  · rcases List.mem_append.1 h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact figures trivial
    · exact of_leansOwn h
  · have a : s.1.r rdi = x.toModel.toBits.toBitVec := args 0 (Nat.le_of_ble_eq_true rfl)
    unfold rootCode
    rw [Chip.run_append]
    have ⟨has, kept⟩ := leansOwn_does (asChip.run s [.toPoint 1 rdi, .reckon .sqrt 0 1]) 0
    refine ⟨CanAll.append ⟨.inl trivial, .inr ⟨rfl, trivial⟩, trivial⟩ (leansOwn_can _ _), fun i h => ?_, fun q hq => ?_⟩
    · match i, h with
      | 0, _ =>
        refine ⟨by decide, has.trans ?_⟩
        show (if Point.NaN (calculated .sqrt (s.1.x 0) (s.1.r rdi)) then Point.one else calculated .sqrt (s.1.x 0) (s.1.r rdi)) = _
        rw [calculated_is, a]
        exact congrArg (fun b => Point.bits (Point.Calc.sqrt.lean b b)) (Point.model_bits _)
    · exact kept q (by rintro rfl; revert hq; decide) (by rintro rfl; revert hq; decide)

/-- **Math:** Returns(code(op), (x, y), x op y) for every `op` in {==, <, ≤}, on every chip with the usual setting -/
theorem ask_right (what : Point.Ask) (real : RealChip) (points : real.Points) (x y : Float) :
    Returns (linuxOn real) (assemble (askCode what ++ [.ret])) (x, y) (what.lean x.toModel y.toModel) := by
  refine figures_right (α := Float × Float) (β := Bool) (fun i h => ?_) ⟨(⟨trivial, trivial, nothing_apart⟩ : _ ∧ _ ∧ Piece.Apart _ _), trivial⟩ (fun _ h => h rfl) rfl (Nat.le_of_ble_eq_true rfl) (fun s args => ?_) real points
  · simp only [askCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact figures trivial
  · have a : s.1.r rdi = x.toModel.toBits.toBitVec := args 0 (Nat.le_of_ble_eq_true rfl)
    have b : s.1.r rsi = y.toModel.toBits.toBitVec := args 1 (Nat.le_of_ble_eq_true rfl)
    refine ⟨⟨.inl trivial, .inl trivial, .inr ⟨rfl, trivial⟩, .inl trivial, .inl trivial, trivial⟩, fun i h => ?_, fun q hq => ?_⟩
    · match i, h with
      | 0, _ =>
        refine ⟨by decide, ?_⟩
        show (if what.lean (Point.model (s.1.r rdi)) (Point.model (s.1.r rsi)) then (-1 : Word) else 0) &&& 1 = if what.lean x.toModel y.toModel then 1 else 0
        rw [a, b, show Point.model x.toModel.toBits.toBitVec = x.toModel from Point.model_bits _, show Point.model y.toModel.toBits.toBitVec = y.toModel from Point.model_bits _]
        split <;> decide
    · show (if q = rax then _ else if q = rax then _ else s.1.r q) = _
      rw [ite_eq_right (by rintro rfl; revert hq; decide), ite_eq_right (by rintro rfl; revert hq; decide)]

/-- **Math:** Returns(code, w, w as a number with a decimal point), on every chip with the usual setting. `w` counts as a signed number. -/
theorem fromSigned_right (real : RealChip) (points : real.Points) (w : UInt64) :
    Returns (linuxOn real) (assemble (wholeCode ++ [.ret])) w (Point.fromSigned w) := by
  refine figures_right (α := UInt64) (β := Float) (fun i h => ?_) ⟨trivial, trivial⟩ (fun _ h => h rfl) rfl (Nat.le_of_ble_eq_true rfl) (fun s args => ?_) real points
  · simp only [wholeCode, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact figures trivial
  · have a : s.1.r rdi = w.toBitVec := args 0 (Nat.le_of_ble_eq_true rfl)
    refine ⟨⟨.inr ⟨rfl, trivial⟩, .inl trivial, trivial⟩, fun i h => ?_, fun q hq => ?_⟩
    · match i, h with
      | 0, _ =>
        refine ⟨by decide, ?_⟩
        show Point.bits (.ofInt (s.1.r rdi).toInt) = _
        rw [a]; rfl
    · show (if q = rax then _ else s.1.r q) = _
      rw [ite_eq_right (by rintro rfl; revert hq; decide)]

/-! ## The names -/

-- What this writes down gets checked by Lean's proof checker. So a default that nobody asked for can only end in an error.
set_option linter.panic false in
/-- Write down the code and the claim of one of Lean's own functions. `right` is the proof, for this function's arguments. -/
def addPoint (f code right : Name) (first : Array Expr) : MetaM Unit := do
  addBytes (f ++ `code) (← bytesOf code)
  let right := mkAppN (mkConst right) first
  let type ← forallTelescope (← inferType right) fun ys claim => do
    let args := claim.getAppArgs
    mkForallFVars ys (mkAppN claim.getAppFn (args.set! 6 (mkConst (f ++ `code)) |>.set! 8 (mkAppN (mkConst f) ys[2:])))
  addDecl <| .thmDecl { name := f ++ `compiled, levelParams := [], type, value := right }
  addDocStringCore (f ++ `code) s!"The x86-64 machine code of `{f}`."
  addDocStringCore (f ++ `compiled) s!"The x86-64 machine code of `{f}` always gives the same answer as `{f}`, on every chip that has the usual setting for numbers with a decimal point, and it's Safe."
  modifyEnv (callees.addEntry · (f, { stack := 0, isC := false, trusts := #[``RealChip.Points] }))
  Costs.withCost x64 (← MonadRef.getRef) f

def addCode : List Byte := assemble (reckonCode .add ++ [.ret])
def subCode : List Byte := assemble (reckonCode .sub ++ [.ret])
def mulCode : List Byte := assemble (reckonCode .mul ++ [.ret])
def divCode : List Byte := assemble (reckonCode .div ++ [.ret])
def sqrtCode : List Byte := assemble (rootCode ++ [.ret])
def fromSignedCode : List Byte := assemble (wholeCode ++ [.ret])
def ltCode : List Byte := assemble (askCode .below ++ [.ret])
def leCode : List Byte := assemble (askCode .atMost ++ [.ret])
def beqCode : List Byte := assemble (askCode .same ++ [.ret])

run_meta
  addPoint ``Float.add ``addCode ``reckon_right #[mkConst ``Point.Calc.add]
  addPoint ``Float.sub ``subCode ``reckon_right #[mkConst ``Point.Calc.sub]
  addPoint ``Float.mul ``mulCode ``reckon_right #[mkConst ``Point.Calc.mul]
  addPoint ``Float.div ``divCode ``reckon_right #[mkConst ``Point.Calc.div]
  addPoint ``Float.sqrt ``sqrtCode ``root_right #[]
  addPoint ``Point.fromSigned ``fromSignedCode ``fromSigned_right #[]
  addPoint ``Float.lt ``ltCode ``ask_right #[mkConst ``Point.Ask.below]
  addPoint ``Float.le ``leCode ``ask_right #[mkConst ``Point.Ask.atMost]
  addPoint ``Float.beq ``beqCode ``ask_right #[mkConst ``Point.Ask.same]

end LeanLean.X86

/-! ## The ones that take a few steps more

Those are functions like anybody's: `PointMath.lean` proves what steps come to the same as Lean's own function, and the compiler compiles them. -/

namespace LeanLean.Compile.Command
open Lean Meta

-- Here too, Lean's proof checker looks at all of it.
set_option linter.panic false in
/-- Compile `f` by the steps that `way` says, and give it the code and the claim of those. -/
def byWay (b : Backend) (f way : Name) : MetaM Unit := do
  let steps := f ++ b.names ++ `steps
  -- `way` can have a condition, like that a number fits in a register. Then the claim about those steps has it too.
  forallTelescope (← inferType (mkConst way)) fun xs says => do
    let some (_, _, does) := says.eq? | throwError "'{way}' isn't an equation."
    let value ← mkLambdaFVars (← xs.filterM fun x => return !(← isProof x)) does
    addAndCompile <| .defnDecl { name := steps, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
  addDocStringCore steps s!"The same as `{f}`, in a few steps for a machine: `{way}` proves it."
  compile b (mkIdent steps)
  let code := f ++ b.names ++ `code
  addBytes code (← bytesOf (steps ++ b.names ++ `code))
  let right := mkConst (steps ++ b.names ++ `compiled)
  let (type, value) ← forallTelescope (← inferType right) fun ys claim => do
    let args := claim.getAppArgs
    let xs := args[8]!.getAppArgs
    -- What it says about the numbers is among the conditions.
    let (given, _, _) ← forallMetaTelescope (← inferType (mkAppN (mkConst way) xs))
    for g in given do
      let some h ← ys.findM? fun y => do isDefEq (← inferType y) (← inferType g) | throwError "I don't have what '{way}' asks for."
      g.mvarId!.assign h
    let same ← mkEqSymm (← instantiateMVars (mkAppN (mkAppN (mkConst way) xs) given))
    let about (y : Expr) := mkAppN claim.getAppFn (args.set! 6 (mkConst code) |>.set! 8 y)
    let α ← inferType args[8]!
    let motive ← withLocalDeclD `y α fun y => mkLambdaFVars #[y] (about y)
    let proof ← mkEqNDRec motive (mkAppN right ys) same
    return (← mkForallFVars ys (about (mkAppN (mkConst f) xs)), ← mkLambdaFVars ys proof)
  addDecl <| .thmDecl { name := f ++ b.names ++ `compiled, levelParams := [], type, value }
  let some callee := b.callee? (← getEnv) steps | throwError "'{steps}' has no code."
  addDocStringCore code s!"The {b.name} machine code of `{f}`."
  addDocStringCore (f ++ b.names ++ `compiled) (claimWords (← getEnv) callee.trusts s!"the {b.name} machine code of `{f}` always gives the same answer as `{f}`, and it's Safe.")
  modifyEnv (callees.addEntry · (f ++ b.names, callee))
  Costs.withCost b.toComputer (← MonadRef.getRef) f

run_meta
  for (f, way) in [(``UInt8.toFloat, ``Point.fromUInt8_way), (``UInt16.toFloat, ``Point.fromUInt16_way), (``UInt32.toFloat, ``Point.fromUInt32_way), (``UInt64.toFloat, ``Point.fromUInt64_way), (``Float.ofNat, ``Point.ofNat_way),
      (``Float.minimum, ``Point.minimum_way), (``Float.minimumNumber, ``Point.minimumNumber_way), (``Float.maximum, ``Point.maximum_way), (``Float.maximumNumber, ``Point.maximumNumber_way)] do
    byWay x86 f way
  for b in [x86, arm] do
    for (f, way) in [(``Float.toUInt8, ``Point.toUInt8_way), (``Float.toUInt16, ``Point.toUInt16_way), (``Float.toUInt32, ``Point.toUInt32_way), (``Float.toUInt64, ``Point.toUInt64_way)] do
      byWay b f way

end LeanLean.Compile.Command
