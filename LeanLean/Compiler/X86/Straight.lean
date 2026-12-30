import LeanLean.Machine.X86.Target
import LeanLean.Compiler.Chip

/-! # Layer 5: x86-64 as the compiler sees it

This fills in `Chip`, `Calls` and `Speaks` from `Compiler/Chip.lean`, and says what it does to put some registers on the stack and to take them off again. Nobody has to read it to know what the
compiler promises. -/

namespace LeanLean.X86
open Compile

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
  | jne | jae | movne | movp => simp only [Core.exec] at h; split at h <;> exact .inl h
  | _ => exact .inl h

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
  obtain ⟨dec, can⟩ := Option.filter_eq_some_iff.1 is
  obtain ⟨fresh, able⟩ := of_decide_eq_true can
  refine here_eq ((Instr.decode_iff _ i).2 fun k hk => ?_) fresh able
  exact (same _ (in_row _ _ _ hk)).symm.trans ((Instr.decode_iff _ i).1 dec k hk)

theorem bytes_pos (i : Instr) : 0 < i.bytes.length := by cases i <;> simp [Instr.bytes]

/-- All the bytes of some instructions, one after the other. -/
abbrev assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

/-- This chip, as the compiler sees it. An instruction can start anywhere. -/
abbrev asChip : Compile.Chip where
  Reg    := Reg
  regEq  := inferInstance
  Instr  := Instr
  Core   := Core
  r      := Core.r
  sp c   := c.r rsp
  pc     := Core.pc
  wrote  := Core.wrote
  even   := 1
  bytes  := Instr.bytes
  exec   := Core.exec
  loads  := Core.loads
  stores := Core.stores
  able   := Core.Able
  here   := here
  theirs := theirs
  even_divides := Nat.one_dvd _
  bytes_even _ := Nat.one_dvd _
  bytes_pos    := bytes_pos
  exec_other   := Core.exec_other
  exec_same    := exec_same
  exec_same_mem := exec_same_mem
  exec_wrote   := wrote_exec
  here_same    := here_same
  here_is is fresh _ able := here_eq ((Instr.decode_iff _ _).2 is) fresh able

/-- The registers that the argument's numbers come in, in order. -/
def params : List Reg := [rdi, rsi, rdx, rcx, 8, 9]

/-- The register of the argument's number `i`. -/
def param (i : Nat) : Reg := params[i]?.getD rdi

/-- The register of the answer's number `i`. -/
def result : Nat → Reg
  | 0 => rax
  | _ => rdx

/-- A call puts the address to go back to on top of the stack. -/
abbrev calls : Calls asChip where
  args     := 6
  argument := param
  result   := result
  slip     := 8
  link     := []
  level _  := True
  Back c m back := wordAt m (c.r rsp) = back
  link_theirs := nofun
  back_same {c c' _ m' _} _ sp mem back := (congrArg (wordAt m') (show c'.r rsp = c.r rsp from sp)).trans ((wordAt_same mem).trans back)

def onLinux : Speaks asChip calls linux where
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
  even _ := True
  even_level _ := trivial
  even_sub _ _ := trivial
  ready _ := True
  ready_set _ _ := trivial
  keeps := theirs
  keeps_theirs _ h := h
  pc _ := rfl
  argument | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl
  count := rfl
  more := rfl
  answer | 0, _, _ | 1, _, _ => rfl
  slip _ _ := (or_iff_left none_runs).symm
  stack _ _ _ := Iff.rfl
  called := ⟨fun h => ⟨⟨⟨h.1, Nat.one_dvd _, h.2⟩, trivial, trivial⟩, .none⟩, fun ⟨h, _⟩ => ⟨h.1.1, h.1.2.2⟩⟩
  kept := ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem RealChip.step_known (real : RealChip) {c : Core} {r : real.Rest} {m : Mem 64} {i : Instr} (h : here c m = some i) :
    real.chip.step ((c, r), m) = some ((((c.exec m i).1, r), (c.exec m i).2), []) := by simp only [RealChip.chip, hereIn_of_here _ h]

def onReal (real : RealChip) : Speaks asChip calls (linuxOn real) where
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
    have h := hereIn_of_here (real.usual c.2) (show here c.1 m = some i from h)
    simp only [RealChip.chip, h] at r; exact r
  writes {c m i a} h r := by
    have h := hereIn_of_here (real.usual c.2) (show here c.1 m = some i from h)
    simp only [RealChip.chip, h] at r; exact r
  notes {s t es a} st h := by
    obtain ⟨⟨c, r⟩, m⟩ := s
    simp only [RealChip.chip] at st ⊢
    split at st
    · cases st; exact wrote_exec h
    · obtain ⟨u, is, e⟩ := Option.map_eq_some_iff.1 st
      cases e; exact real.notes _ _ a is h
  even w := w.toNat % 16 = 8
  even_level _ := trivial
  even_sub {w} k h := by
    have := w.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  ready c := real.ready c.2
  ready_set _ h := h
  keeps := theirs
  keeps_theirs _ h := h
  pc _ := rfl
  argument | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl
  count := rfl
  more := rfl
  answer | 0, _, _ | 1, _, _ => rfl
  slip _ _ := (or_iff_left none_runs).symm
  stack _ _ _ := Iff.rfl
  called := ⟨fun h => ⟨⟨⟨h.1.1, Nat.one_dvd _, h.1.2⟩, h.2⟩, .none⟩, fun ⟨h, _⟩ => ⟨⟨h.1.1, h.1.2.2⟩, h.2⟩⟩
  kept := Iff.rfl

theorem set_other (c : Core) {d q : Reg} (v : Word) (h : q ≠ d) : (c.set d v).r q = c.r q := ite_eq_right h
theorem set_same (c : Core) (d : Reg) (v : Word) : (c.set d v).r d = v := ite_eq_left rfl

/-- An instruction that goes on to the next one, whatever the state. -/
def Onward : Instr → Prop
  | .ret | .call _ | .jmp _ | .jne _ | .jae _ | .div _ | .movne _ _ | .jmpReg _ | .movp _ _ | .reckon .. | .ask .. | .order .. | .ofWhole .. | .toWhole .. => False
  | _ => True

theorem onward_goes {is : List Instr} (h : ∀ i ∈ is, Onward i) (s : Core × Mem 64) : asChip.Goes s is := by
  induction is generalizing s with
  | nil => trivial
  | cons i is ih =>
    refine ⟨⟨?_, ?_⟩, ih (fun j hj => h j (.tail _ hj)) _⟩ <;> have := h i (.head _) <;> cases i <;> first | trivial | rfl | exact this.elim

/-! ## The stack -/

/-- Put some registers on the stack, one after the other. -/
theorem pushes_right (rs : List Reg) (no : rsp ∉ rs) (s : Core × Mem 64) (small : 8 * rs.length < 2 ^ 64) :
    (∀ q, q ≠ rsp → (asChip.run s (rs.map .push)).1.r q = s.1.r q) ∧
    (asChip.run s (rs.map .push)).1.r rsp = s.1.r rsp - BitVec.ofNat 64 (8 * rs.length) ∧
    Stacked (asChip.run s (rs.map .push)).2 (s.1.r rsp - BitVec.ofNat 64 (8 * rs.length)) (rs.reverse.map s.1.r) ∧
    (∀ a, asChip.Stores s (rs.map .push) a → 0 < depth (s.1.r rsp) a ∧ depth (s.1.r rsp) a ≤ 8 * rs.length) ∧
    ∀ a, ¬ asChip.Looks s (rs.map .push) a := by
  induction rs generalizing s with
  | nil => exact ⟨fun _ _ => rfl, (BitVec.sub_zero _).symm, trivial, fun _ h => h.elim, fun _ => id⟩
  | cons q rs ih =>
    simp only [List.length_cons] at small
    have hq : q ≠ rsp := fun e => no (e ▸ .head _)
    obtain ⟨regs, sp, there, stores, looks⟩ := ih (fun h => no (.tail _ h)) (asChip.run s [.push q]) (by omega)
    have r1 (p : Reg) (hp : p ≠ rsp) : (asChip.run s [.push q]).1.r p = s.1.r p := set_other _ _ hp
    have sp1 : (asChip.run s [.push q]).1.r rsp = s.1.r rsp - BitVec.ofNat 64 8 := set_same s.1 rsp (s.1.r rsp - 8)
    rw [sp1] at sp there stores
    have total : s.1.r rsp - BitVec.ofNat 64 8 - BitVec.ofNat 64 (8 * rs.length) = s.1.r rsp - BitVec.ofNat 64 (8 * (q :: rs).length) := by
      rw [sub_sub, List.length_cons]; congr 2; omega
    rw [total] at sp there
    refine ⟨fun p hp => (regs p hp).trans (r1 p hp), sp, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, Stacked.append]
      refine ⟨?_, ?_, trivial⟩
      · rw [List.map_congr_left (g := (asChip.run s [.push q]).1.r) fun p hp => (r1 p ?_).symm]
        · exact there
        · rintro rfl; exact no (.tail _ (List.mem_reverse.1 hp))
      · have e : s.1.r rsp - BitVec.ofNat 64 (8 * (q :: rs).length) + BitVec.ofNat 64 (8 * (rs.reverse.map s.1.r).length) =
            s.1.r rsp - BitVec.ofNat 64 8 := by
          rw [sub_add _ (by simp; omega)]; congr 2; simp; omega
        rw [e]
        refine (wordAt_same fun a ha => ?_).trans (wordAt_putWord s.2 (s.1.r rsp - BitVec.ofNat 64 8) (s.1.r q))
        refine Chip.run_other (C := asChip) (s := asChip.run s [.push q]) fun h => ?_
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
    (asChip.run s (rs.map .pop)).2 = s.2 ∧ (asChip.run s (rs.map .pop)).1.r rsp = s.1.r rsp + BitVec.ofNat 64 (8 * rs.length) ∧
    (∀ q ∈ rs, (asChip.run s (rs.map .pop)).1.r q = v q) ∧ (∀ q, q ∉ rs → q ≠ rsp → (asChip.run s (rs.map .pop)).1.r q = s.1.r q) ∧
    (∀ a, asChip.Looks s (rs.map .pop) a → row (s.1.r rsp) (8 * rs.length) a) ∧ ∀ a, ¬ asChip.Stores s (rs.map .pop) a := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, (BitVec.add_zero _).symm, nofun, fun _ _ _ => rfl, fun _ h => h.elim, fun _ => id⟩
  | cons q rs ih =>
    simp only [List.length_cons] at small
    have hq : q ≠ rsp := fun e => no (e ▸ .head _)
    have sp1 : (asChip.run s [.pop q]).1.r rsp = s.1.r rsp + 8 := (set_other _ _ hq.symm).trans (set_same ..)
    obtain ⟨mem, sp, back, others, looks, stores⟩ := ih (fun h => no (.tail _ h)) (asChip.run s [.pop q]) (by rw [sp1]; exact there.2) (by omega)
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
