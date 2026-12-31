import LeanLean.Compiler.Compile
import LeanLean.Machine.X86.Program

/-! # Layer 6: a program that works out a number and prints it

This makes a whole program out of a compiled function that needs nothing and answers with a number, and proves that it does what `Prints` says. Nobody has to read this file to know what
a program promises. That's in `Machine/X86/Program.lean`.

A few instructions of our own go in front. They set up the stack, call the function, let `lengthFrom` and `putLine` make text out of the number, and hand that to Linux until all of it is gone.
These are the only instructions in the program that didn't come out of `compile_def`. -/

namespace LeanLean.X86
open Linux Compile

compile_def lengthFrom
compile_def putFrom
compile_def putLine

/-- The two bytes of `syscall`. -/
def syscall : List Byte := [0x0f, 0x05]

/-! ## The code in front

`rbx` keeps the number. `rsi` is where the text goes on that isn't out yet, `rdx` says how much that is, and `r8` is 1. The numbers behind the jumps and calls are how many bytes to skip. -/

/-- The stack begins at `top`, and the function that works out the number comes after everything else. -/
def callAnswer (top : Nat) : List Instr := [.num rsp (BitVec.ofNat 32 top)]
def callLength : List Instr := [.mov rbx rax, .mov rdi rax, .num rsi 1]
def callLine : List Instr := [.mov rdi rax, .num rsi (BitVec.ofNat 32 memoryAt), .mov rdx rbx]
def ready : List Instr := [.mov rsi rdx, .mov rdx rax, .num r8 1]
def askToWrite : List Instr := [.num rax 1, .num rdi 1]
/-- Linux took at least one byte and at most all of them if `rax - 1` is below `rdx`. An error is such a big number that it isn't. -/
def lookAtAnswer : List Instr := [.mov rcx rax, .sub rcx r8, .cmp rcx rdx]
def goFurther : List Instr := [.add rsi rax, .sub rdx rax]
def askToQuit (code : BitVec 32) : List Instr := [.num rdi code, .num rax 231]

/-- Everything from the first instruction up to the first function. -/
def start (top : Nat) : List Byte :=
  assemble (callAnswer top) ++ (Instr.call (115 + BitVec.ofNat 32 (lengthFrom.code.length + putLine.code.length))).bytes ++
  assemble callLength ++ (Instr.call 98).bytes ++
  assemble callLine ++ (Instr.call (81 + BitVec.ofNat 32 lengthFrom.code.length)).bytes ++
  assemble ready ++
  assemble askToWrite ++ syscall ++ assemble lookAtAnswer ++ (Instr.jae 26).bytes ++ assemble goFurther ++ (Instr.jne (-41)).bytes ++
  assemble (askToQuit 0) ++ syscall ++
  assemble (askToQuit 1) ++ syscall

/-- How much memory the program brings along, if its function needs `stack` boxes. The lowest 32 are for the text, and the rest is the stack. It's a multiple of 16, as the rules for calls want it. -/
def memoryFor (stack : Nat) : Nat := 32 + 16 * ((max stack 200 + 23) / 16)

/-- The program: the code in front, the two functions that make text, and the function that works out the number. -/
def numberCode (code : List Byte) (stack : Nat) : List Byte := start (memoryAt + memoryFor stack) ++ (lengthFrom.code ++ (putLine.code ++ code))

def numberFile (code : List Byte) (stack : Nat) : List Byte := file (numberCode code stack) (memoryFor stack)

/-! ## Runs of a whole program

The same as `Path` in `Machine/Run.lean`, for a program with Linux under it, and with what it shows on the way. -/

/-- **English:** from here, the core runs something in `code`, the step writes only to `mine`, and it looks only at that and at `lent`. -/
structure Good (code mine lent : Word → Prop) (s : process.S) : Prop where
  here  : code s.1.core.pc
  goes  : (process.step s).isSome
  alone : ∀ s', process.LooksSame (may mine lent) s s' → process.LeavesAlone mine s'
  blind : process.LooksOnlyAt (may mine lent) s

/-- **English:** the program gets from `s` to `t`, every step on the way is good, and somebody outside sees `es`. -/
inductive Trail (code mine lent : Word → Prop) : process.S → List Event → process.S → Prop where
  | here {s} : Trail code mine lent s [] s
  | step {s t u es es'} (good : Good code mine lent s) (st : process.step s = some (t, es)) (rest : Trail code mine lent t es' u) : Trail code mine lent s (es ++ es') u

variable {code mine lent : Word → Prop}

theorem Trail.trans {s t u : process.S} {es es' : List Event} (p : Trail code mine lent s es t) (q : Trail code mine lent t es' u) : Trail code mine lent s (es ++ es') u := by
  induction p with
  | here => exact q
  | step g st _ ih => rw [List.append_assoc]; exact .step g st (ih q)

/-- What `chip` can do, it does here too, and nobody sees a thing. -/
theorem process_step {c : Core} {r : Nat → Reply} {m : Mem 64} {i : Instr} (is : X86.here c m = some i) :
    process.step (⟨c, r, false⟩, m) = some ((⟨(c.exec m i).1, r, false⟩, (c.exec m i).2), []) := by
  simp only [process, is]; rfl

/-- So everything that's proved about a run on `chip` holds here. -/
theorem Trail.of_path {r : Nat → Reply} {s t : linux.chip.S} (p : Path linux code mine lent s t) : Trail code mine lent (⟨s.1, r, false⟩, s.2) [] (⟨t.1, r, false⟩, t.2) := by
  induction p with
  | here => exact .here
  | @step s t u f st _ ih =>
    obtain ⟨c, m⟩ := s
    obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 st
    cases e
    have again (m' : Mem 64) (same : ∀ a, may mine lent a → m a = m' a) : ∃ i, X86.here c m' = some i := by
      rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, -, st, -⟩
      · exact absurd (st.symm.trans no) (by simp)
      · obtain ⟨i, is, -⟩ := Option.map_eq_some_iff.1 st; exact ⟨i, is⟩
    refine .step (es := []) ⟨f.here, by rw [process_step is]; rfl, ?_, ?_⟩ (process_step is) ih
    · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st' a ha
      obtain ⟨j, js⟩ := again m' same
      cases (process_step js).symm.trans st'
      have := f.alone (c, m') ⟨rfl, same⟩ _ _ (congrArg (Option.map fun i => (c.exec m' i, [])) js) a ha
      exact ⟨fun ⟨k, ks, w⟩ => this.1 ⟨k, ks, w⟩, this.2⟩
    · refine ⟨fun a _ h => f.blind.1 a f.goes ⟨i, is, ?_⟩, ?_⟩
      · simp only [process, is] at h; exact h
      · rintro ⟨_, m'⟩ ⟨rfl, same⟩
        obtain ⟨j, js⟩ := again m' same
        rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, st₁, st₂, look⟩
        · exact absurd (st.symm.trans no) (by simp)
        · cases st.symm.trans st₁
          cases (congrArg (Option.map fun i => (c.exec m' i, [])) js).symm.trans st₂
          exact .inr ⟨_, _, _, process_step is, process_step js, congrArg (fun c => (⟨c, r, false⟩ : Process)) look.1, look.2⟩

/-- One step of Linux. -/
theorem Trail.ask {p : Process} {m : Mem 64} {w : Wish} (runs : p.over = false) (asks : p.core.Asks m) (wish : p.core.wish = some w) (able : w.Able m)
    (near : ∀ a, row p.core.pc 2 a → code a) (lends : ∀ a, code a → lent a) (looks : ∀ a, w.looks a → may mine lent a) :
    Trail code mine lent (p, m) (p.ask m w).2 ((p.ask m w).1, m) := by
  have step {m' : Mem 64} (asks : p.core.Asks m') (able : w.Able m') : process.step (p, m') = some (((p.ask m' w).1, m'), (p.ask m' w).2) := by
    simp only [process, not_ours asks, wish, runs]
    exact (ite_eq_right (by simp)).trans ((ite_eq_left asks).trans (ite_eq_left able))
  have first : code p.core.pc := near _ (by unfold row; simp)
  have second : code (p.core.pc + 1) := near _ (in_row _ 2 1 (by decide))
  have again {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) : p.core.Asks m' :=
    ⟨(same _ (.inr (lends _ first))).symm.trans asks.1, (same _ (.inr (lends _ second))).symm.trans asks.2.1, asks.2.2⟩
  -- The numbers that say how long to wait are among the boxes that it may look at.
  have numbers {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) {a : Word} (is : w = .wait a) : wordAt m' a = wordAt m a ∧ wordAt m' (a + 8) = wordAt m (a + 8) := by
    subst is
    have look (k : Nat) (hk : k < 16) : m' (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) := (same _ (looks _ (in_row a 16 k hk))).symm
    refine ⟨wordAt_same fun b hb => ?_, wordAt_same fun b hb => ?_⟩ <;> obtain ⟨k, hk, rfl⟩ := of_row hb
    · exact look k (by omega)
    · rw [show a + 8 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 + k) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl]; exact look _ (by omega)
  have able' {m' : Mem 64} (same : ∀ a, may mine lent a → m a = m' a) : w.Able m' := by
    cases w with
    | wait a => have := numbers same rfl; simp only [Wish.Able, this.1, this.2]; exact able
    | _ => trivial
  have := Trail.step (code := code) (mine := mine) (lent := lent) (s := (p, m)) (es' := []) ⟨first, by rw [step asks able]; rfl, ?_, ?_, ?_⟩ (step asks able) .here
  · rwa [List.append_nil] at this
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a ha
    cases (step (again same) (able' same)).symm.trans st
    exact ⟨fun ⟨i, is, _⟩ => (by rw [not_ours (again same)] at is; cases is), rfl⟩
  · intro a _ h
    simp only [process, not_ours asks, wish] at h
    rcases h with h | ⟨w', e, h⟩
    · exact .inr (lends _ (near _ h))
    · cases e; exact looks a h
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    have bytes : (p.ask m' w).2 = (p.ask m w).2 := by
      cases w with
      | quit => rfl
      | wait a => have := numbers same rfl; simp only [Process.ask, nanosAt, this.1, this.2]
      | write a n =>
        have : bytesAt m' a ((p.replies 0).much n) = bytesAt m a ((p.replies 0).much n) := by
          refine List.map_congr_left fun i hi => (same _ (looks _ ?_)).symm
          exact in_row a n i (Nat.lt_of_lt_of_le (List.mem_range.1 hi) (Nat.min_le_right ..))
        simp only [Process.ask, this]
    exact .inr ⟨_, ((p.ask m' w).1, m'), _, step asks able, bytes ▸ step (again same) (able' same), (by cases w <;> rfl), same⟩

/-- **English:** if a trail ends with the program quitting, then that's a whole run, and it's Safe. -/
theorem Trail.whole {s t : process.S} {es : List Event} (p : Trail code mine lent s es t) (over : t.1.over = true) :
    process.Shows s es t ∧ (∃ own, Safe process mine lent nothing (fun t => t.1.over = true) s own) ∧ ∀ u, process.Reaches s u → u.1.over = true ∨ code u.1.core.pc := by
  have shows_ : ∀ r fs, process.Shows r fs s → process.Shows r (fs ++ es) t := by
    intro r fs h
    induction p generalizing fs with
    | here => simpa using h
    | step _ st _ ih => rw [← List.append_assoc]; exact ih over _ (.next h st)
  have all : ∀ u, process.Reaches s u → ∃ es, Trail code mine lent u es t := by
    intro u hu
    refine hu.induct (h := process) (motive := fun u => ∃ es, Trail code mine lent u es t) ⟨_, p⟩ ?_
    rintro v w es - st ⟨fs, pv⟩
    cases pv with
    | here => rw [step_over over] at st; cases st
    | step _ st' rest => rw [st'] at st; cases st; exact ⟨_, rest⟩
  have each : ∀ u, process.Reaches s u → u.1.over = true ∨ Good code mine lent u := by
    intro u hu
    obtain ⟨_, q⟩ := all u hu
    cases q with
    | here => exact .inl over
    | step g => exact .inr g
  have none_ {u : process.S} (h : u.1.over = true) : process.step u = none := step_over h
  refine ⟨shows_ s [] .here, ⟨fun _ => mine, fun _ h => h, fun u hu => (each u hu).imp id Good.goes, ?_, ?_, ?_, ?_, ?_⟩, fun u hu => (each u hu).imp id Good.here⟩
  · intro u hu u' look v es st
    rcases each u hu with h | g
    · rw [none_ (show u'.1.over = true from look.1 ▸ h)] at st; cases st
    · exact g.alone u' look v es st
  · intro u hu
    rcases each u hu with h | g
    · exact ⟨fun a go => (by rw [none_ h] at go; cases go), fun u' look => .inl ⟨none_ h, none_ (show u'.1.over = true from look.1 ▸ h)⟩⟩
    · exact g.blind
  · rintro u v es _ _ a ⟨_, _, h⟩; exact h.elim
  · rintro u v es _ _ a h; exact .inl ⟨h, fun ⟨_, _, h⟩ => h⟩
  · rintro u v es _ _ a ⟨_, _, h⟩; exact h.elim

/-! ## Calling a function from the code in front -/

/-- **English:** the core is at a call, and the function's argument is ready. Then the function runs, and it comes back to what's behind the call, with the answer, the stack pointer as it was, and
the registers in `theirs` too. `r` is all that this needs to know about the function. -/
theorem call_it {whole their : List Byte} {off to : Nat} {d : BitVec 32} {α β : Type} [Passed α] [Passed β] {x : α} {y : β} {n : Nat}
    (room : Room whole codeAt mine lent) (sits : Sits whole (Instr.call d).bytes off) (there : Sits whole their to)
    (aim : codeAt + BitVec.ofNat 64 off + 5 + d.signExtend 64 = codeAt + BitVec.ofNat 64 to) (away : off + 5 < to) (short : whole.length < 2 ^ 32)
    (r : Returns linux their x y n) {c : Core} {m : Mem 64} (l : Loaded asChip whole codeAt c m) (pc : c.pc = codeAt + BitVec.ofNat 64 off)
    (has : Holds (T := linux) linux.argument x (c, m)) (no : (Passed.lent x : List (Piece 64)) = [])
    (free : ∀ a, row (c.r rsp - BitVec.ofNat 64 (8 + n)) (8 + n) a → mine a ∧ ¬ (Passed.memory x).Has a) (own : ∀ a, (Passed.memory x).Has a → mine a) :
    ∃ t : linux.chip.S, Path linux (row codeAt whole.length) mine lent (c, m) t ∧ t.1.pc = codeAt + BitVec.ofNat 64 (off + 5) ∧ Holds linux.answer y t ∧
      Loaded asChip whole codeAt t.1 t.2 ∧ t.1.r rsp = c.r rsp ∧ ∀ q ∈ theirs, t.1.r q = c.r q := by
  have small := r.small
  -- They're all in registers. So there are six at most, and the function gets nothing on the stack but its free boxes.
  have few : (Passed.words 64 x).length ≤ 6 := Nat.le_of_not_lt fun h => by cases has.words 6 h
  have freeIs (c : Core) (a : Word) : linux.Free x c n a ↔ row (c.r rsp - BitVec.ofNat 64 n) n a := onLinux.free few
  have stackIs (a : Word) : row (c.r rsp - BitVec.ofNat 64 (8 + n)) (8 + n) a ↔ 0 < depth (c.r rsp) a ∧ depth (c.r rsp) a ≤ 8 + n := by
    rw [row_depth (Nat.le_refl _) (by omega)]; omega
  have slipIs (a : Word) : row (c.r rsp - 8) 8 a ↔ 0 < depth (c.r rsp) a ∧ depth (c.r rsp) a ≤ 8 :=
    (row_depth (sp := c.r rsp) (a := a) (k := 8) (n := 8) (by decide) (by decide)).trans (by omega)
  have restIs (a : Word) : row (c.r rsp - 8 - BitVec.ofNat 64 n) n a ↔ 8 < depth (c.r rsp) a ∧ depth (c.r rsp) a ≤ 8 + n := by
    rw [show c.r rsp - 8 - BitVec.ofNat 64 n = _ from sub_sub (c.r rsp) 8 n, row_depth (by omega) (by omega)]; omega
  obtain ⟨p, l'⟩ := one_of onLinux room (i := Instr.call d) (c := c) sits (Nat.one_dvd _) l pc trivial (fun a h => h.elim) fun a h =>
    (free a ((stackIs a).2 (by have := (slipIs a).1 h; omega))).1
  have keep (a : Word) (h : ¬ row (c.r rsp - 8) 8 a) : (c.exec m (.call d)).2 a = m a := Core.exec_other (i := .call d) h
  have notSlip (a : Word) (h : (Passed.memory x).Has a) : ¬ row (c.r rsp - 8) 8 a := fun h' => (free a ((stackIs a).2 (by have := (slipIs a).1 h'; omega))).2 h
  have codeRow (a : Word) (h : row (codeAt + BitVec.ofNat 64 to) their.length a) : row codeAt whole.length a := there.row h
  have call : Call linux their (codeAt + BitVec.ofNat 64 to) (c.pc + 5) x (c.exec m (.call d)) n := by
    refine ⟨fun i hi => ?_, ?_, ⟨fun i hi => ?_, fun a v hv => ?_, by rw [no]; nofun⟩, ⟨fun a h => l'.fresh a (codeRow a h), wordAt_putWord ..⟩, fun a h => ⟨?_, ?_, ?_⟩, ?_, fun a h => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => trivial, trivial⟩
    · rw [← there.get i hi, ← l'.bytes _ (by have := there.long; omega), BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    · show c.pc + 5 + d.signExtend 64 = _
      rw [pc]; exact aim
    · refine Eq.trans ?_ (has.words i hi)
      match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
    · exact (keep a (notSlip a (by rw [Piece.Has, hv]; nofun))).trans (has.memory a v hv)
    · exact fun h' => room.apart a (own a h) (codeRow a h')
    · rintro ⟨_, h', -⟩; rw [no] at h'; cases h'
    · exact notSlip a h
    · intro h
      have long := there.long
      rw [row, pc, show codeAt + BitVec.ofNat 64 off + 5 - (codeAt + BitVec.ofNat 64 to) = BitVec.ofNat 64 (off + 5) - BitVec.ofNat 64 to by
        rw [BitVec.ofNat_add]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        rw [show ∀ a b c d e : Word, a + b + c + (d + e) = (a + d) + (b + c + e) by intros; ac_rfl, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]; rfl] at h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    all_goals have h : row (c.r rsp - 8 - BitVec.ofNat 64 n) n a := (freeIs (c.exec m (.call d)).1 a).1 h
    all_goals have far := (restIs a).1 h
    · exact fun h' => room.apart a (free a ((stackIs a).2 (by omega))).1 (codeRow a h')
    · rintro ⟨_, h', -⟩; rw [no] at h'; cases h'
    · intro h'; have := (slipIs a).1 h'; omega
    · exact (free a ((stackIs a).2 (by omega))).2
  obtain ⟨t, path, home, holds, -, kept⟩ := path_of_returns r call
  have inside : ∀ a, (Passed.memory x).Has a ∨ row (c.r rsp - 8 - BitVec.ofNat 64 n) n a → mine a := fun a h =>
    h.elim (own a) fun h => (free a ((stackIs a).2 (by have := (restIs a).1 h; omega))).1
  have path : Path linux (row codeAt whole.length) mine lent (c.exec m (.call d)) t := by
    refine path.mono codeRow (fun a h => inside a (h.imp_right (freeIs (c.exec m (.call d)).1 a).1)) ?_
    rintro a (h | ⟨_, h, -⟩ | h)
    · exact .inr (room.lends a (codeRow a h))
    · rw [no] at h; cases h
    · exact .inl (free a ((stackIs a).2 (by have := (slipIs a).1 h; omega))).1
  refine ⟨t, (p.alone rfl).trans path, ?_, holds, ?_, ?_, fun q hq => ?_⟩
  · rw [show t.1.pc = c.pc + 5 from home, pc, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  · refine l'.keep room (fun a h => ?_) fun a h => wrote_path onLinux path h
    have : ∀ {s t}, Path linux (row codeAt whole.length) mine lent s t → t.2 a = s.2 a := by
      intro s t p
      induction p with
      | here => rfl
      | step f st _ ih => exact ih.trans (f.alone _ ⟨rfl, fun _ _ => rfl⟩ _ _ st a h).2
    exact this path
  · exact kept.1.trans (BitVec.sub_add_cancel ..)
  · refine (kept.2 q hq).trans (set_other _ _ ?_)
    rintro rfl; revert hq; decide

/-! ## The code in front, piece by piece -/

/-- The core is `off` bytes into the code, and nobody touched the code. -/
structure Ready (whole : List Byte) (off : Nat) (c : Core) (m : Mem 64) : Prop where
  pc     : c.pc = codeAt + BitVec.ofNat 64 off
  loaded : Loaded asChip whole codeAt c m

private theorem further_on {a : Word} {x : Nat} (h : a = codeAt + BitVec.ofNat 64 x) (n : Nat) : a + BitVec.ofNat 64 n = codeAt + BitVec.ofNat 64 (x + n) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A few instructions in a row that only work with registers. -/
theorem go_through {whole : List Byte} (room : Room whole codeAt mine lent) {is : List Instr} {off : Nat} (sits : Sits whole (assemble is) off) {c : Core} {m : Mem 64}
    (r : Ready whole off c m) (onward : ∀ i ∈ is, Onward i) (quiet : ∀ i ∈ is, ∀ c a, ¬ Core.loads c i a ∧ ¬ Core.stores c i a) :
    Path linux (row codeAt whole.length) mine lent (c, m) ((asChip.run (c, m) is).1, m) ∧ Ready whole (off + (assemble is).length) (asChip.run (c, m) is).1 m := by
  have no : ∀ s : Core × Mem 64, (∀ a, ¬ asChip.Looks s is a) ∧ ∀ a, ¬ asChip.Stores s is a := by
    clear sits onward
    induction is with
    | nil => exact fun _ => ⟨fun _ => id, fun _ => id⟩
    | cons i is ih =>
      intro s
      have := ih (fun j hj => quiet j (.tail _ hj)) (asChip.run s [i])
      exact ⟨fun a h => h.elim (quiet i (.head _) s.1 a).1 (this.1 a), fun a h => h.elim (quiet i (.head _) s.1 a).2 (this.2 a)⟩
  have goes := onward_goes onward (c, m)
  have mem : (asChip.run (c, m) is).2 = m := funext fun a => Chip.run_other ((no _).2 a)
  obtain ⟨p, l⟩ := go_on onLinux room (c := c) goes sits (Nat.one_dvd _) r.loaded r.pc (fun a h => ((no _).1 a h).elim) fun a h => ((no _).2 a h).elim
  have pc := Chip.run_pc goes
  refine ⟨?_, ?_, ?_⟩
  · have p : Path linux _ mine lent (c, m) ((asChip.run (c, m) is).1, (asChip.run (c, m) is).2) := p.alone rfl
    rwa [mem] at p
  · rw [show (asChip.run (c, m) is).1.pc = _ from pc, show asChip.pc (c, m).1 = _ from r.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have l : Loaded asChip whole codeAt (asChip.run (c, m) is).1 (asChip.run (c, m) is).2 := l
    rwa [mem] at l

/-- The bytes of `syscall` are here. -/
theorem Ready.asks {whole : List Byte} {off : Nat} {c : Core} {m : Mem 64} (r : Ready whole off c m) (sits : Sits whole syscall off) : c.Asks m := by
  have long := sits.long
  have at_ (k : Nat) (hk : k < 2) : m (c.pc + BitVec.ofNat 64 k) = syscall[k] := by
    rw [← sits.get k hk, ← r.loaded.bytes _ (by simp only [syscall, List.length_cons, List.length_nil] at long; omega), r.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fresh (k : Nat) (hk : k < 2) : c.wrote (c.pc + BitVec.ofNat 64 k) = false := by
    refine r.loaded.fresh _ (sits.row ?_)
    rw [r.pc]; exact in_row _ _ _ hk
  have zero : c.pc + BitVec.ofNat 64 0 = c.pc := BitVec.add_zero _
  exact ⟨zero ▸ at_ 0 (by decide), at_ 1 (by decide), zero ▸ fresh 0 (by decide), fresh 1 (by decide)⟩

/-- How it went: all of the text and 0, or some of it, a no from Linux, and 1. -/
def Went (text : List Byte) (es : List Event) (code : Byte) : Prop := code = 0 ∧ output es = text ∧ .refused ∉ es ∨ code = 1 ∧ output es <+: text ∧ .refused ∈ es

/-- The last two numbers, and the program is over. -/
theorem quits {whole : List Byte} (room : Room whole codeAt mine lent) {off : Nat} {code : BitVec 32} (sits : Sits whole (assemble (askToQuit code) ++ syscall) off) {c : Core} {m : Mem 64}
    (r : Ready whole off c m) (replies : Nat → Reply) :
    ∃ t, Trail (row codeAt whole.length) mine lent (⟨c, replies, false⟩, m) [.quit (code.setWidth 8)] t ∧ t.1.over = true := by
  obtain ⟨s₁, s₂⟩ := sits.split
  obtain ⟨p, r⟩ := go_through room s₁ r (by intro i h; simp only [askToQuit, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [askToQuit, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have q := Trail.ask (code := row codeAt whole.length) (mine := mine) (lent := lent) (p := ⟨(asChip.run (c, m) (askToQuit code)).1, replies, false⟩) (w := .quit (code.setWidth 8)) rfl (r.asks s₂)
    (by
      show Core.wish _ = _
      have a : (asChip.run (c, m) (askToQuit code)).1.r rax = 231 := rfl
      have b : (asChip.run (c, m) (askToQuit code)).1.r rdi = code.setWidth 64 := rfl
      simp only [Core.wish, a, b]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]; rfl)
    trivial (fun a h => s₂.row (by rw [← r.pc]; exact h)) room.lends (fun a h => h.elim)
  exact ⟨_, (Trail.of_path p).trans q, rfl⟩

/-- From where it asks Linux to write, to the end. -/
def printing : List Byte :=
  (assemble askToWrite ++ syscall) ++ (assemble lookAtAnswer ++ ((Instr.jae 26).bytes ++ (assemble goFurther ++ ((Instr.jne (-41)).bytes ++ ((assemble (askToQuit 0) ++ syscall) ++ (assemble (askToQuit 1) ++ syscall))))))

/-- **English:** the text is in memory, and the program has asked for none of it or for a part of it so far. Then it goes on asking until everything is out, or Linux says no. Each time around there's
less to write, so that comes to an end. -/
theorem prints_rest {whole : List Byte} (room : Room whole codeAt mine lent) {off : Nat} (sits : Sits whole printing off) (k : Nat) :
    ∀ (rest : List Byte) (c : Core) (m : Mem 64) (replies : Nat → Reply), rest.length = k → 0 < k → k < 2 ^ 32 → Ready whole off c m →
      c.r rdx = BitVec.ofNat 64 k → c.r r8 = 1 → bytesAt m (c.r rsi) k = rest → (∀ a, row (c.r rsi) k a → mine a) →
      ∃ es code t, Trail (row codeAt whole.length) mine lent (⟨c, replies, false⟩, m) (es ++ [.quit code]) t ∧ t.1.over = true ∧ Went rest es code := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro rest c m replies len pos small r hdx h8 there own
  obtain ⟨sw, s₂⟩ := sits.split
  obtain ⟨s₁, sys⟩ := sw.split
  obtain ⟨look, s₃⟩ := s₂.split
  obtain ⟨jae, s₄⟩ := s₃.split
  obtain ⟨further, s₅⟩ := s₄.split
  obtain ⟨jne, s₆⟩ := s₅.split
  obtain ⟨good, bad⟩ := s₆.split
  -- Ask.
  obtain ⟨p₁, r₁⟩ := go_through room s₁ r (by intro i h; simp only [askToWrite, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
    (by intro i h; simp only [askToWrite, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have dx₁ : (asChip.run (c, m) askToWrite).1.r rdx = BitVec.ofNat 64 k := hdx
  have si₁ : (asChip.run (c, m) askToWrite).1.r rsi = c.r rsi := rfl
  have e₁ : (asChip.run (c, m) askToWrite).1.r r8 = 1 := h8
  have ax₁ : (asChip.run (c, m) askToWrite).1.r rax = 1 := rfl
  have di₁ : (asChip.run (c, m) askToWrite).1.r rdi = 1 := rfl
  generalize (asChip.run (c, m) askToWrite).1 = c₁ at *
  have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have p₂ := Trail.ask (code := row codeAt whole.length) (mine := mine) (lent := lent) (p := ⟨c₁, replies, false⟩) (w := .write (c.r rsi) k) rfl (r₁.asks sys)
    (by simp only [Core.wish, ax₁, di₁, si₁, dx₁, kn]; rfl) trivial (fun a h => sys.row (by rw [← r₁.pc]; exact h)) room.lends (fun a h => .inl (own a h))
  have pre := (Trail.of_path (r := replies) p₁).trans p₂
  obtain ⟨re, hre⟩ : ∃ re, re = replies 0 := ⟨_, rfl⟩
  simp only [Process.ask, ← hre] at pre
  -- What Linux said.
  obtain ⟨ans, hans⟩ : ∃ ans, ans = re.answer k := ⟨_, rfl⟩
  have ax₂ : (c₁.back ans re.rcx re.r11).r rax = ans := rfl
  have dx₂ : (c₁.back ans re.rcx re.r11).r rdx = BitVec.ofNat 64 k := dx₁
  have si₂ : (c₁.back ans re.rcx re.r11).r rsi = c.r rsi := si₁
  have e₂ : (c₁.back ans re.rcx re.r11).r r8 = 1 := e₁
  have r₂ : Ready whole (off + (assemble askToWrite ++ syscall).length) (c₁.back ans re.rcx re.r11) m := by
    refine ⟨?_, r₁.loaded.bytes, r₁.loaded.fresh, r₁.loaded.even⟩
    exact (further_on r₁.pc 2).trans (by rw [List.length_append, ← Nat.add_assoc]; rfl)
  rw [← hans] at pre
  generalize c₁.back ans re.rcx re.r11 = c₂ at *
  -- Look at it.
  obtain ⟨p₃, r₃⟩ := go_through room look r₂ (by intro i h; simp only [lookAtAnswer, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
    (by intro i h; simp only [lookAtAnswer, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
  have fl₃ : (asChip.run (c₂, m) lookAtAnswer).1.flags = .ofSub (c₂.r rax - c₂.r r8) (c₂.r rdx) := rfl
  have ax₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rax = c₂.r rax := rfl
  have dx₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rdx = c₂.r rdx := rfl
  have si₃ : (asChip.run (c₂, m) lookAtAnswer).1.r rsi = c₂.r rsi := rfl
  have e₃ : (asChip.run (c₂, m) lookAtAnswer).1.r r8 = c₂.r r8 := rfl
  rw [ax₂, e₂, dx₂] at fl₃
  rw [ax₂] at ax₃; rw [dx₂] at dx₃; rw [si₂] at si₃; rw [e₂] at e₃
  generalize (asChip.run (c₂, m) lookAtAnswer).1 = c₃ at *
  have carry : c₃.flags.carry = some (decide ((ans - 1).toNat < k)) := by rw [fl₃, Flags.ofSub, kn]
  obtain ⟨p₄, l₄⟩ := one_of onLinux room (i := Instr.jae 26) (c := c₃) (m := m) jae (Nat.one_dvd _) r₃.loaded r₃.pc (by show c₃.flags.carry ≠ none; rw [carry]; nofun) (fun a h => h.elim) fun a h => h.elim
  have pre := (pre.trans (Trail.of_path p₃)).trans (Trail.of_path (p₄.alone rfl))
  simp only [List.nil_append, List.append_nil] at pre
  have sets (c c' : Core) : onLinux.set c c' = c' := rfl
  have gets (c : Core) : onLinux.get c = c := rfl
  simp only [sets, gets] at pre l₄
  by_cases ok : re.no k = true
  · -- Linux said no.
    have big : ¬ (ans - 1).toNat < k := by
      rw [hans]
      cases h : re.error with
      | some e =>
        simp only [Reply.answer, h]
        have := e.isLt
        rw [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]
        simp; omega
      | none =>
        simp only [Reply.no, h, Reply.much] at ok
        simp at ok
        simp only [Reply.answer, h, Reply.much]
        rw [show min re.took k = 0 by omega]
        simp; omega
    have jump : (c₃.exec m (.jae 26)) = ({ c₃ with pc := c₃.pc + 6 + 26 }, m) := by
      simp only [Core.exec, carry, big]; rfl
    simp only [jump] at pre l₄
    have r₄ : Ready whole _ { c₃ with pc := c₃.pc + 6 + 26 } m := ⟨further_on (further_on r₃.pc 6) 26, l₄⟩
    obtain ⟨t, last, over⟩ := quits room bad (c := { c₃ with pc := c₃.pc + 6 + 26 }) (m := m) r₄ (fun i => replies (i + 1))
    refine ⟨_, _, t, pre.trans last, over, .inr ⟨rfl, ?_, ?_⟩⟩
    · have out : ∀ b : Bool, output (.wrote (bytesAt m (c.r rsi) (re.much k)) :: if b then [.refused] else []) = bytesAt m (c.r rsi) (re.much k) := by
        intro b; cases b <;> simp [output]
      rw [out, ← there]
      have : (List.range (re.much k)) <+: List.range k := by
        rw [List.prefix_iff_eq_take, List.length_range, List.take_range, Nat.min_eq_left (show re.much k ≤ k from Nat.min_le_right ..)]
      exact this.map _
    · simp [ok]
  · -- Linux took something.
    have ok : re.no k = false := by simpa using ok
    obtain ⟨none_, some_⟩ : re.error = none ∧ 0 < re.took := by
      simp only [Reply.no, Reply.much] at ok
      cases h : re.error <;> simp [h] at ok
      exact ⟨rfl, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, j = re.much k := ⟨_, rfl⟩
    have j1 : 0 < j := by simp only [Reply.much] at hj; omega
    have jk : j ≤ k := by simp only [Reply.much] at hj; omega
    have ansj : ans = BitVec.ofNat 64 j := by rw [hans]; simp only [Reply.answer, none_, hj]
    have little_ : (ans - 1).toNat < k := by
      rw [ansj, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
    have stay : (c₃.exec m (.jae 26)) = ({ c₃ with pc := c₃.pc + 6 }, m) := by
      simp only [Core.exec, carry, little_]; rfl
    simp only [stay] at pre l₄
    have r₄ : Ready whole _ { c₃ with pc := c₃.pc + 6 } m := ⟨further_on r₃.pc 6, l₄⟩
    obtain ⟨p₅, r₅⟩ := go_through room further r₄ (by intro i h; simp only [goFurther, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial)
      (by intro i h; simp only [goFurther, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have fl₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.flags = .ofSub (c₃.r rdx) (c₃.r rax) := rfl
    have dx₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r rdx = c₃.r rdx - c₃.r rax := rfl
    have si₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r rsi = c₃.r rsi + c₃.r rax := rfl
    have e₅ : (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1.r r8 = c₃.r r8 := rfl
    rw [dx₃, ax₃, ansj] at fl₅ dx₅
    rw [si₃, ax₃, ansj] at si₅; rw [e₃] at e₅
    generalize (asChip.run ({ c₃ with pc := c₃.pc + 6 }, m) goFurther).1 = c₅ at *
    have zero : c₅.flags.zero = some (decide (k = j)) := by
      rw [fl₅, Flags.ofSub]
      refine congrArg some (decide_eq_decide.2 ⟨fun h => ?_, fun h => h ▸ rfl⟩)
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    obtain ⟨p₆, l₆⟩ := one_of onLinux room (i := Instr.jne (-41)) (c := c₅) (m := m) jne (Nat.one_dvd _) r₅.loaded r₅.pc (by show c₅.flags.zero ≠ none; rw [zero]; nofun) (fun a h => h.elim) fun a h => h.elim
    have pre := (pre.trans (Trail.of_path p₅)).trans (Trail.of_path (p₆.alone rfl))
    simp only [List.append_nil, sets, gets, ok] at pre l₆
    have out : output [.wrote (bytesAt m (c.r rsi) j)] = bytesAt m (c.r rsi) j := by simp [output]
    by_cases all : k = j
    · have stop : (c₅.exec m (.jne (-41))) = ({ c₅ with pc := c₅.pc + 6 }, m) := by simp only [Core.exec, zero, all]; rfl
      simp only [stop] at pre l₆
      have r₆ : Ready whole _ { c₅ with pc := c₅.pc + 6 } m := ⟨further_on r₅.pc 6, l₆⟩
      obtain ⟨t, last, over⟩ := quits room good (c := { c₅ with pc := c₅.pc + 6 }) (m := m) r₆ (fun i => replies (i + 1))
      refine ⟨_, _, t, pre.trans last, over, .inl ⟨rfl, ?_, by simp⟩⟩
      rw [← there, ← hj, all]; exact out
    · have again : (c₅.exec m (.jne (-41))) = ({ c₅ with pc := c₅.pc + 6 + (-41) }, m) := by simp only [Core.exec, zero, all]; rfl
      simp only [again] at pre l₆
      have r₆ : Ready whole off { c₅ with pc := c₅.pc + 6 + (-41) } m := by
        refine ⟨?_, l₆⟩
        show c₅.pc + 6 + (-41) = _
        rw [r₅.pc]
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rw [show BitVec.ofNat 64 off + _ = BitVec.ofNat 64 off + 0 from congrArg _ (by decide)]
        exact congrArg (codeAt + ·) (BitVec.add_zero _)
      have parts : bytesAt m (c.r rsi) k = bytesAt m (c.r rsi) j ++ bytesAt m (c.r rsi + BitVec.ofNat 64 j) (k - j) := by
        rw [bytesAt, show k = j + (k - j) by omega, List.range_add, List.map_append, List.map_map]
        simp only [bytesAt, show j + (k - j) - j = k - j by omega]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]
      obtain ⟨es, code, t, trail, over, went⟩ := ih (k - j) (by omega) (bytesAt m (c.r rsi + BitVec.ofNat 64 j) (k - j)) { c₅ with pc := c₅.pc + 6 + (-41) } m (fun i => replies (i + 1))
        (by simp [bytesAt]) (by omega) (by omega) r₆
        (by show c₅.r rdx = _; rw [dx₅]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
        e₅ (by show bytesAt m (c₅.r rsi) _ = _; rw [si₅])
        (fun a h => own a (by
          have h : row (c₅.r rsi) (k - j) a := h
          rw [si₅] at h
          obtain ⟨i, hi, rfl⟩ := of_row h
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by omega)))
      refine ⟨.wrote (bytesAt m (c.r rsi) j) :: es, code, t, ?_, over, ?_⟩
      · rw [← hj] at pre
        exact pre.trans trail
      · have o : output (.wrote (bytesAt m (c.r rsi) j) :: es) = bytesAt m (c.r rsi) j ++ output es := by simp [output]
        rcases went with ⟨e, h, n⟩ | ⟨e, h, n⟩
        · exact .inl ⟨e, by rw [o, h, ← there, parts], by simpa using n⟩
        · refine .inr ⟨e, ?_, .tail _ n⟩
          rw [o, ← there, parts]; exact (List.prefix_append_right_inj _).2 h

/-! ## The whole program -/

theorem start_is (top : Nat) : start top = assemble (callAnswer top) ++ ((Instr.call (115 + BitVec.ofNat 32 (lengthFrom.code.length + putLine.code.length))).bytes ++
    (assemble callLength ++ ((Instr.call 98).bytes ++ (assemble callLine ++ ((Instr.call (81 + BitVec.ofNat 32 lengthFrom.code.length)).bytes ++ (assemble ready ++ printing)))))) := by
  simp only [start, printing, List.append_assoc]

theorem start_length (top : Nat) : (start top).length = 126 := by
  simp [start, assemble, callAnswer, callLength, callLine, ready, askToWrite, lookAtAnswer, goFurther, askToQuit, syscall, Instr.bytes, Instr.four]
theorem length_length : lengthFrom.code.length = 63 := by decide +kernel
theorem line_length : putLine.code.length = 231 := by decide +kernel

/-- Where each piece of the code in front is. -/
theorem pieces_sit {whole : List Byte} {top : Nat} (sits : Sits whole (start top) 0) :
    Sits whole (assemble (callAnswer top)) 0 ∧ Sits whole (Instr.call 409).bytes 6 ∧ Sits whole (assemble callLength) 11 ∧ Sits whole (Instr.call 98).bytes 23 ∧
      Sits whole (assemble callLine) 28 ∧ Sits whole (Instr.call 144).bytes 40 ∧ Sits whole (assemble ready) 45 ∧ Sits whole printing 57 := by
  rw [start_is, length_length, line_length] at sits
  obtain ⟨s₁, q⟩ := sits.split
  obtain ⟨c₁, q⟩ := q.split
  obtain ⟨s₂, q⟩ := q.split
  obtain ⟨c₂, q⟩ := q.split
  obtain ⟨s₃, q⟩ := q.split
  obtain ⟨c₃, q⟩ := q.split
  obtain ⟨s₄, print⟩ := q.split
  have len₁ : (assemble (callAnswer top)).length = 6 := rfl
  have len₂ : (assemble callLength).length = 12 := rfl
  have len₃ : (assemble callLine).length = 12 := rfl
  have len₄ : (assemble ready).length = 12 := rfl
  have five (d : BitVec 32) : (Instr.call d).bytes.length = 5 := rfl
  simp only [len₁, len₂, len₃, len₄, five] at *
  exact ⟨s₁, c₁, s₂, c₂, s₃, c₃, s₄, print⟩

/-- There's a block with whatever is in these boxes. -/
theorem block_there (m : Mem 64) (a : Word) (n : Nat) (fits : n < 2 ^ 64) : ∃ b : Buf, b.size = n ∧ b.address = a ∧ (Passed.memory b).In m := by
  refine ⟨?b, ?_⟩
  case b =>
    constructor
    case size => exact n
    case ptr => exact ⟨a⟩
    case items => exact .mk (Vector.ofFn fun i => ⟨m (a + BitVec.ofNat 64 i)⟩)
    case fits => exact fits
    case narrow => decide
    case own => constructor
  refine ⟨rfl, rfl, fun x v h => ?_⟩
  rw [Buf.memory_at] at h
  split at h <;> cases h
  simp only [Erased.out_mk, Vector.getElem_ofFn]
  exact congrArg m (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; show x = a + (x - a); rw [BitVec.add_comm, BitVec.sub_add_cancel])

/-- What's in memory where a block is. -/
theorem bytes_of_block {b : Buf} {m : Mem 64} (h : (Passed.memory b).In m) : bytesAt m b.address b.size = b.items.out.toList.map UInt8.toBitVec := by
  apply List.ext_getElem (by simp [bytesAt])
  intro i h₁ h₂
  have hi : i < b.size := by simpa [bytesAt] using h₁
  have e : (b.address + BitVec.ofNat 64 i - b.address).toNat = i := Address.from_start _ (Nat.lt_trans hi b.size_lt)
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  refine h _ _ ?_
  rw [Buf.memory_at]
  simp only [e]
  exact (dite_eq_left hi).trans (by simp)

/-- **Math:** if code comes back from () with y, words(y) = (n), memory(y) = ∅ and n < 2⁶⁴, then numberFile(code) prints n's text and a new line.

**English:** put a compiled function that works out a number in a program, and the program prints that number. -/
theorem prints_number {code : List Byte} {α : Type} [Passed α] {y : α} {n stack : Nat} (r : Returns linux code () y stack) (words : Passed.words 64 y = [BitVec.ofNat 64 n]) (fits : n < 2 ^ 64)
    (short : code.length < 2 ^ 26) : Prints (numberFile code stack) (toString n ++ "\n") := by
  have small := r.small
  obtain ⟨whole, hw⟩ : ∃ whole, whole = numberCode code stack := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = memoryFor stack := ⟨_, rfl⟩
  have M1 : 32 + 8 + stack ≤ M := by simp only [memoryFor] at hM; omega
  have M2 : 32 + 8 + 200 ≤ M := by simp only [memoryFor] at hM; omega
  have M3 : M ≤ 2 ^ 31 + 2 ^ 10 := by simp only [memoryFor] at hM; omega
  have total : whole.length = 126 + (63 + (231 + code.length)) := by rw [hw, numberCode]; simp only [List.length_append, start_length, length_length, line_length]
  have is : loads (numberFile code stack) = some ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole M, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate M 0, true⟩]⟩ := by
    rw [numberFile, ← hw, ← hM]; exact loads_file whole M (by simp only [front]; omega) (by omega) (by omega)
  -- Whose boxes are whose.
  let mine : Word → Prop := row (BitVec.ofNat 64 memoryAt) M
  let lent : Word → Prop := row (BitVec.ofNat 64 fileAt) (file whole M).length
  have flen : (file whole M).length = 232 + whole.length := file_length ..
  have memIs (a : Word) : mine a ↔ memoryAt ≤ a.toNat ∧ a.toNat < memoryAt + M := by
    have := a.isLt
    simp only [mine, row, BitVec.toNat_sub, show (BitVec.ofNat 64 memoryAt).toNat = memoryAt from rfl]; simp only [memoryAt]; omega
  have codeIs (a : Word) : row codeAt whole.length a ↔ fileAt + 232 ≤ a.toNat ∧ a.toNat < fileAt + 232 + whole.length := by
    have := a.isLt
    simp only [row, BitVec.toNat_sub, show codeAt.toNat = fileAt + 232 from rfl]; simp only [fileAt]; omega
  have fileIs (a : Word) : lent a ↔ fileAt ≤ a.toNat ∧ a.toNat < fileAt + (232 + whole.length) := by
    have := a.isLt
    simp only [lent, flen, row, BitVec.toNat_sub, show (BitVec.ofNat 64 fileAt).toNat = fileAt from rfl]; simp only [fileAt]; omega
  have room : Room whole codeAt mine lent := by
    refine ⟨fun a h => (fileIs a).2 (by have := (codeIs a).1 h; omega), fun a h h' => ?_⟩
    have := (memIs a).1 h; have := (codeIs a).1 h'
    simp only [memoryAt, fileAt] at *; omega
  -- The text.
  obtain ⟨text, ht⟩ : ∃ text, text = asBytes (toString n ++ "\n") := ⟨_, rfl⟩
  obtain ⟨long, notLong⟩ := line_short n fits
  rw [← ht] at long notLong
  -- What's where in the code.
  have parts : Sits whole whole 0 := ⟨[], [], by simp, rfl⟩
  have parts : Sits whole (start (memoryAt + M) ++ (lengthFrom.code ++ (putLine.code ++ code))) 0 := by
    have e : whole = start (memoryAt + M) ++ (lengthFrom.code ++ (putLine.code ++ code)) := by rw [hw, numberCode, hM]
    rwa [← e]
  obtain ⟨begin_, parts⟩ := parts.split
  obtain ⟨lengthSits, parts⟩ := parts.split
  obtain ⟨lineSits, answerSits⟩ := parts.split
  simp only [start_length, length_length, line_length] at lengthSits lineSits answerSits
  obtain ⟨s₁, c₁, s₂, c₂, s₃, c₃, s₄, print⟩ := pieces_sit begin_
  -- The run.
  have run : ∀ s, Starts ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole M, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate M 0, true⟩]⟩ s →
      ∃ es code t, Trail (row codeAt whole.length) mine lent s (es ++ [.quit code]) t ∧ t.1.over = true ∧ Went text es code := by
    rintro ⟨⟨c, replies, over⟩, m⟩ start_
    obtain rfl : over = false := start_.runs
    have r₀ : Ready whole 0 c m := by
      refine ⟨start_.begins.trans (BitVec.add_zero _).symm, fun k hk => ?_, fun a _ => start_.fresh a, Nat.one_dvd _⟩
      have at_ := start_.there _ (.head _) (232 + k) (by rw [flen]; omega)
      have at_ : m (BitVec.ofNat 64 fileAt + BitVec.ofNat 64 (232 + k)) = (file whole M)[232 + k]'(by rw [flen]; omega) := at_
      rw [show codeAt + BitVec.ofNat 64 k = BitVec.ofNat 64 fileAt + BitVec.ofNat 64 (232 + k) by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, at_]
      have := file_code whole M
      have : ((file whole M).drop front)[k]? = whole[k]? := by rw [this]
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by rw [flen]; simp only [front]; omega)] at this
      exact Option.some.inj this
    have topIs : (BitVec.ofNat 64 (memoryAt + M)).toNat = memoryAt + M := by rw [BitVec.toNat_ofNat]; simp only [memoryAt]; omega
    -- Any function that needs no more than this much stack may have it.
    have free (k : Nat) (hk : 32 + 8 + k ≤ M) (a : Word) (h : row (BitVec.ofNat 64 (memoryAt + M) - BitVec.ofNat 64 (8 + k)) (8 + k) a) : memoryAt + 32 ≤ a.toNat ∧ a.toNat < memoryAt + M := by
      have := a.isLt
      simp only [row, BitVec.toNat_sub, topIs, BitVec.toNat_ofNat] at h
      simp only [memoryAt] at *; omega
    -- Set up the stack, and call the function.
    obtain ⟨p, r₁⟩ := go_through room s₁ r₀ (by intro i h; cases List.mem_singleton.1 h; trivial) (by intro i h; cases List.mem_singleton.1 h; exact fun _ _ => ⟨id, id⟩)
    have sp : (asChip.run (c, m) (callAnswer (memoryAt + M))).1.r rsp = BitVec.ofNat 64 (memoryAt + M) := by
      show (BitVec.ofNat 32 (memoryAt + M)).setWidth 64 = _
      apply BitVec.eq_of_toNat_eq
      rw [topIs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [memoryAt]; omega
    generalize (asChip.run (c, m) (callAnswer (memoryAt + M))).1 = c₀ at *
    obtain ⟨⟨k₁, m₁⟩, path₁, pc₁, holds₁, loaded₁, sp₁, -⟩ := call_it room c₁ answerSits (by decide) (by decide) (by omega) r r₁.loaded r₁.pc ⟨nofun, nofun, nofun⟩ rfl
      (fun a h => by rw [sp] at h; exact ⟨(memIs a).2 (by have := free stack M1 a h; omega), fun h => h rfl⟩) fun a h => absurd rfl h
    have ax₁ : k₁.r rax = BitVec.ofNat 64 n := by
      have := holds₁.words 0 (by rw [words]; exact Nat.one_pos)
      simp only [words] at this; exact Option.some.inj this
    -- How long is the text?
    obtain ⟨p₂, r₂⟩ := go_through room s₂ (c := k₁) (m := m₁) ⟨pc₁, loaded₁⟩ (by intro i h; simp only [callLength, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
      (by intro i h; simp only [callLength, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have bx₂ : (asChip.run (k₁, m₁) callLength).1.r rbx = BitVec.ofNat 64 n := ax₁
    have di₂ : (asChip.run (k₁, m₁) callLength).1.r rdi = BitVec.ofNat 64 n := ax₁
    have si₂ : (asChip.run (k₁, m₁) callLength).1.r rsi = BitVec.ofNat 64 1 := rfl
    have sp₂ : (asChip.run (k₁, m₁) callLength).1.r rsp = BitVec.ofNat 64 (memoryAt + M) := sp₁.trans sp
    generalize (asChip.run (k₁, m₁) callLength).1 = c₂' at *
    have lengthIs := lengthFrom_one n (by omega)
    rw [← ht] at lengthIs
    obtain ⟨⟨k₃, m₃⟩, path₃, pc₃, holds₃, loaded₃, sp₃, kept₃⟩ := call_it room c₂ lengthSits (by decide) (by decide) (by omega) (lengthFrom.compiled n 1 (by omega) fits (by decide) (by rw [lengthIs]; omega))
      r₂.loaded r₂.pc ⟨fun i hi => match i, hi with | 0, _ => congrArg some di₂ | 1, _ => congrArg some si₂, nofun, nofun⟩ rfl
      (fun a h => by rw [sp₂] at h; exact ⟨(memIs a).2 (by have := free 0 (by omega) a h; omega), fun h => h rfl⟩) fun a h => absurd rfl h
    have ax₃ : k₃.r rax = BitVec.ofNat 64 text.length := (Option.some.inj (holds₃.words 0 (by decide : 0 < 1))).trans (congrArg (BitVec.ofNat 64) lengthIs)
    have bx₃ : k₃.r rbx = BitVec.ofNat 64 n := (kept₃ rbx (by decide)).trans bx₂
    -- Write it.
    obtain ⟨p₄, r₄⟩ := go_through room s₃ (c := k₃) (m := m₃) ⟨pc₃, loaded₃⟩ (by intro i h; simp only [callLine, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
      (by intro i h; simp only [callLine, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have di₄ : (asChip.run (k₃, m₃) callLine).1.r rdi = BitVec.ofNat 64 text.length := ax₃
    have si₄ : (asChip.run (k₃, m₃) callLine).1.r rsi = BitVec.ofNat 64 memoryAt := rfl
    have dx₄ : (asChip.run (k₃, m₃) callLine).1.r rdx = BitVec.ofNat 64 n := bx₃
    have sp₄ : (asChip.run (k₃, m₃) callLine).1.r rsp = BitVec.ofNat 64 (memoryAt + M) := sp₃.trans sp₂
    generalize (asChip.run (k₃, m₃) callLine).1 = c₄ at *
    obtain ⟨b, size, address, there⟩ := block_there m₃ (BitVec.ofNat 64 memoryAt) text.length (by omega)
    have boxes (a : Word) (h : (Passed.memory b).Has a) : memoryAt ≤ a.toNat ∧ a.toNat < memoryAt + 32 := by
      have := a.isLt
      rw [Buf.has_iff, size, address] at h
      simp only [row, BitVec.toNat_sub, show (BitVec.ofNat 64 memoryAt).toNat = memoryAt from rfl] at h
      simp only [memoryAt] at *; omega
    have pair (a : Word) : (Passed.memory (b, n) : Piece 64).Has a ↔ (Passed.memory b).Has a := by
      show ((Passed.memory b).join .empty).Has a ↔ _
      simp [Piece.Has, Piece.join, Piece.empty]
    obtain ⟨size', address', items'⟩ := putLine_right b n (by omega) (by rw [size, ht])
    obtain ⟨⟨k₅, m₅⟩, path₅, pc₅, holds₅, loaded₅, -, -⟩ := call_it room c₃ lineSits (by decide) (by decide) (by omega) (putLine.compiled b n (by omega) fits (by omega))
      r₄.loaded r₄.pc ⟨fun i hi => match i, hi with
          | 0, _ => congrArg some (di₄.trans (congrArg (BitVec.ofNat 64) size.symm))
          | 1, _ => congrArg some (si₄.trans ((BitVec.setWidth_eq _).symm.trans (congrArg (BitVec.setWidth 64) address.symm)))
          | 2, _ => congrArg some dx₄,
        fun a v h => there a v (by
          have h : ((Passed.memory b).join .empty) a = some v := h
          simpa [Piece.join, Piece.empty] using h), nofun⟩ rfl
      (fun a h => by
        rw [sp₄] at h; have := free 56 (by omega) a h
        exact ⟨(memIs a).2 (by omega), fun h => by have := boxes a ((pair a).1 h); omega⟩)
      fun a h => (memIs a).2 (by have := boxes a ((pair a).1 h); omega)
    have ax₅ : k₅.r rax = BitVec.ofNat 64 text.length := (Option.some.inj (holds₅.words 0 (by decide : 0 < 2))).trans (congrArg (BitVec.ofNat 64) (size'.trans size))
    have dx₅ : k₅.r rdx = BitVec.ofNat 64 memoryAt := (Option.some.inj (holds₅.words 1 (by decide : 1 < 2))).trans ((congrArg (BitVec.setWidth 64) (address'.trans address)).trans (BitVec.setWidth_eq _))
    -- Print it.
    obtain ⟨p₆, r₆⟩ := go_through room s₄ (c := k₅) (m := m₅) ⟨pc₅, loaded₅⟩ (by intro i h; simp only [ready, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> trivial)
      (by intro i h; simp only [ready, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact fun _ _ => ⟨id, id⟩)
    have si₆ : (asChip.run (k₅, m₅) ready).1.r rsi = BitVec.ofNat 64 memoryAt := dx₅
    have dx₆ : (asChip.run (k₅, m₅) ready).1.r rdx = BitVec.ofNat 64 text.length := ax₅
    have e₆ : (asChip.run (k₅, m₅) ready).1.r r8 = 1 := rfl
    generalize (asChip.run (k₅, m₅) ready).1 = c₆ at *
    obtain ⟨es, code, t, trail, over, went⟩ := prints_rest room print text.length text c₆ m₅ replies rfl (by omega) (by omega) r₆ dx₆ e₆
      (by
        have := (bytes_of_block holds₅.memory).trans items'
        rw [size', address', size, address, ← ht] at this
        rw [si₆]; exact this)
      (fun a h => (memIs a).2 (by
        rw [si₆] at h; have := a.isLt
        simp only [row, BitVec.toNat_sub, show (BitVec.ofNat 64 memoryAt).toNat = memoryAt from rfl] at h
        simp only [memoryAt] at *; omega))
    have all := ((p.trans path₁).trans ((p₂.trans path₃).trans ((p₄.trans path₅).trans p₆)))
    exact ⟨es, code, t, (Trail.of_path all).trans trail, over, went⟩
  have ownsIs : Image.owns ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole M, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate M 0, true⟩]⟩ = mine := by
    funext a; simp [Image.owns, mine]
  have lentIs : Image.lent ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file whole M, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate M 0, true⟩]⟩ = lent := by
    funext a; simp [Image.lent, lent]
  refine ⟨⟨_, is⟩, fun i s is' start_ => ?_, fun i s is' start_ => ?_, fun i s is' start_ => ?_⟩ <;> cases is.symm.trans is' <;> obtain ⟨es, code, t, trail, over, went⟩ := run s start_
  · exact ⟨es, code, t, (trail.whole over).1, over, ht ▸ went⟩
  · rw [ownsIs, lentIs]; exact (trail.whole over).2.1
  · rw [lentIs]; exact fun u hu => ((trail.whole over).2.2 u hu).imp id (room.lends _)

/-- **English:** the same for a `Nat`. That it fits in a register is a part of what the function's claim says. -/
theorem prints_nat {code : List Byte} {n stack : Nat} (r : Returns linux code () n stack) (short : code.length < 2 ^ 26) : Prints (numberFile code stack) (toString n ++ "\n") :=
  prints_number r rfl r.whole.2 short

theorem prints_uint64 {code : List Byte} {x : UInt64} {stack : Nat} (r : Returns linux code () x stack) (short : code.length < 2 ^ 26) : Prints (numberFile code stack) (toString x ++ "\n") :=
  prints_number r (congrArg (fun w => [w]) (BitVec.ofNat_toNat 64 x.toBitVec ▸ (BitVec.setWidth_eq _).symm)) x.toNat_lt short

end LeanLean.X86
