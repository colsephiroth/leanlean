import Leanlean.X86.Target
import Leanlean.Run

/-! # Layer 5: running straight on, on x86-64

What a list of instructions does when they run one after the other, and what it takes for that to be Safe. The compiler's proof
is built on this. Nobody has to read it to know what the compiler promises.
-/

namespace Leanlean.X86
open Compile

/-! ## Straight code

What the core does next depends on the core, and on the bytes that it loads. -/

/-- The core after an instruction, if this is the memory. -/
abbrev next (c : Core) (m : Mem) (i : Instr) : Core := (c.exec m i).1

/-- What an instruction stores. -/
def stores (c : Core) : Instr → List Store
  | .store b i s => [(c.r b + i.signExtend 64, (c.r s).setWidth 8)]
  | _ => []

theorem exec_eq (c : Core) (m : Mem) (i : Instr) : c.exec m i = (next c m i, put m (stores c i)) := by cases i <;> rfl

theorem mem_stores {c : Core} {i : Instr} {a : Word} : c.stores i a ↔ ∃ v ∈ stores c i, v.1 = a := by
  cases i <;> simp [Core.stores, stores, eq_comm]

/-- What an instruction does to the core depends only on the boxes that it loads from. -/
theorem next_same {c : Core} {m m' : Mem} {i : Instr} (same : ∀ a, c.loads i a → m a = m' a) : next c m i = next c m' i := by
  cases i with
  | load d b i => simp only [next, Core.exec]; rw [same _ rfl]
  | ret =>
    have near (k : Nat) (hk : k < 8) := same _ (in_row (c.r rsp) 8 k hk)
    have h0 : m (c.r rsp) = m' (c.r rsp) := by simpa using near 0 (by decide)
    simp only [next, Core.exec, wordAt]
    rw [h0, show m (c.r rsp + 1) = _ from near 1 (by decide), show m (c.r rsp + 2) = _ from near 2 (by decide),
      show m (c.r rsp + 3) = _ from near 3 (by decide), show m (c.r rsp + 4) = _ from near 4 (by decide),
      show m (c.r rsp + 5) = _ from near 5 (by decide), show m (c.r rsp + 6) = _ from near 6 (by decide),
      show m (c.r rsp + 7) = _ from near 7 (by decide)]; rfl
  | _ => rfl

/-- The core and the memory after some instructions. -/
def run (s : Core × Mem) (is : List Instr) : Core × Mem := is.foldl (fun s i => (next s.1 s.2 i, put s.2 (stores s.1 i))) s

/-- Everything that a list of instructions stores, in order. -/
def writes (s : Core × Mem) : List Instr → List Store
  | [] => []
  | i :: is => stores s.1 i ++ writes (run s [i]) is

/-- Every box that a list of instructions loads from. -/
def Looks (s : Core × Mem) : List Instr → Word → Prop
  | [], _ => False
  | i :: is, a => s.1.loads i a ∨ Looks (run s [i]) is a

theorem run_append (s : Core × Mem) (is js : List Instr) : run s (is ++ js) = run (run s is) js := List.foldl_append ..

theorem writes_append (s : Core × Mem) (is js : List Instr) : writes s (is ++ js) = writes s is ++ writes (run s is) js := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, writes, ih, List.append_assoc]; rfl

theorem looks_append (s : Core × Mem) (is js : List Instr) (a : Word) :
    Looks s (is ++ js) a ↔ Looks s is a ∨ Looks (run s is) js a := by
  induction is generalizing s with
  | nil => simp [Looks, run]
  | cons i is ih => simp only [List.cons_append, Looks, ih, or_assoc]; rfl

theorem run_mem (s : Core × Mem) (is : List Instr) : (run s is).2 = put s.2 (writes s is) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => rw [writes, put_append]; exact ih _

/-- The core remembers where it wrote, and nothing else. -/
theorem wrote_run {s : Core × Mem} {is : List Instr} {a : Word} (h : (run s is).1.wrote a = true) :
    s.1.wrote a = true ∨ ∃ w ∈ writes s is, w.1 = a := by
  induction is generalizing s with
  | nil => exact .inl h
  | cons i is ih =>
    rcases ih (s := run s [i]) h with h | ⟨w, hw, e⟩
    · cases i with
      | store b i q =>
        rcases (Bool.or_eq_true ..).mp h with h | h
        · exact .inr ⟨_, .head _, (of_decide_eq_true h).symm⟩
        · exact .inl h
      | _ => exact .inl h
    · exact .inr ⟨w, List.mem_append_right _ hw, e⟩

/-- An instruction that goes on to the next one, and leaves alone the stack pointer and the registers that belong to the caller. -/
def Plain : Instr → Prop
  | .mov d _ | .num d _ | .add d _ | .load d _ _ => d ≠ rsp ∧ d ∉ theirs
  | .store .. => True
  | .ret => False

theorem set_other (c : Core) {d q : Reg} (v : Word) (h : q ≠ d) : (c.set d v).r q = c.r q := ite_eq_right h
theorem set_same (c : Core) (d : Reg) (v : Word) : (c.set d v).r d = v := ite_eq_left rfl

/-- All the bytes of some instructions, one after the other. -/
abbrev assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

theorem run_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (s : Core × Mem) :
    (run s is).1.pc = s.1.pc + BitVec.ofNat 64 (assemble is).length ∧
      ∀ q, q = rsp ∨ q ∈ theirs → (run s is).1.r q = s.1.r q := by
  induction is generalizing s with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨pc, r⟩ := ih (fun j hj => h j (.tail _ hj)) (run s [i])
    have p := h i (.head _)
    have one : (run s [i]).1.pc = s.1.pc + BitVec.ofNat 64 i.bytes.length ∧
        ∀ q, q = rsp ∨ q ∈ theirs → (run s [i]).1.r q = s.1.r q := by
      cases i with
      | ret => exact p.elim
      | store => exact ⟨rfl, fun _ _ => rfl⟩
      | _ => exact ⟨rfl, fun q hq => set_other _ _ (by rintro rfl; exact hq.elim p.1 p.2)⟩
    refine ⟨pc.trans ?_, fun q hq => (r q hq).trans (one.2 q hq)⟩
    rw [one.1, show assemble (i :: is) = i.bytes ++ assemble is from rfl, List.length_append, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## From bytes in memory to instructions -/

theorem bytes_pos (i : Instr) : 0 < i.bytes.length := by cases i <;> simp [Instr.bytes]

/-- Memory that has the code in it gives back the instructions. -/
theorem here_right {is js : List Instr} {i : Instr} {c : Core} {m : Mem} {place : Word}
    (loaded : ∀ k (h : k < (assemble (is ++ i :: js)).length), m (place + BitVec.ofNat 64 k) = (assemble (is ++ i :: js))[k])
    (pc : c.pc = place + BitVec.ofNat 64 (assemble is).length) (fresh : c.Fresh i) : here c m = some i := by
  refine here_eq ((Instr.decode_iff _ i).2 fun k hk => ?_) fresh
  have e : assemble (is ++ i :: js) = assemble is ++ (i.bytes ++ assemble js) := by simp [assemble]
  have l := loaded ((assemble is).length + k) (by rw [e]; simp only [List.length_append]; omega)
  show m (c.pc + _) = _
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, l]
  simp only [e]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  simp

/-! ## A whole run -/

/-- Straight code with a `ret` at the end, called the proper way. If it stores only in the argument's own memory, and loads only from that and
from what's lent, then it comes back with the registers and the memory that `run` says, and it's Safe. -/
theorem straight {α : Type} [Passed α] {is : List Instr} (plain : ∀ i ∈ is, Plain i) {place back : Word} {x : α}
    {s : Core × Mem} (call : Call linux (assemble (is ++ [.ret])) place back x s)
    (inside : ∀ v ∈ writes s is, (Passed.memory x).Has v.1)
    (seen : ∀ a, Looks s is a → may (Passed.memory x).Has (Passed.lent x).Has a) :
    (linux.until back).Reaches s (run s (is ++ [.ret])) ∧ (run s (is ++ [.ret])).1.pc = back ∧
    ∃ own, Safe (linux.until back) (Passed.memory x).Has
      (fun a => row place (assemble (is ++ [.ret])).length a ∨ (Passed.lent x).Has a ∨ linux.slip s.1 a) nothing
      (linux.BackAt back) s own := by
  obtain ⟨loaded, begins, -, ⟨settled, called⟩, apart, outside⟩ := call
  let all := is ++ [Instr.ret]
  let len := (assemble all).length
  let lent (a : Word) : Prop := row place len a ∨ (Passed.lent x).Has a ∨ linux.slip s.1 a
  let core (k : Nat) : Core := (run s (all.take k)).1
  let w (k : Nat) : List Store := (all[k]?.map (stores (core k))).getD []
  have writes_take (k : Nat) (hk : k ≤ all.length) : (List.range k).flatMap w = writes s (all.take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.take_succ_eq_append_getElem (by omega), writes_append]
      simp [w, writes, core, List.getElem?_eq_getElem (show k < all.length by omega)]
  have mem_at (k : Nat) (hk : k ≤ all.length) : put s.2 ((List.range k).flatMap w) = (run s (all.take k)).2 := by
    rw [writes_take k hk, run_mem]
  have writes_all : writes s all = writes s is := by rw [writes_append]; exact List.append_nil _
  have all_length : all.length = is.length + 1 := by simp [all]
  have w_inside (k : Nat) (hk : k < all.length) : ∀ v ∈ w k, (Passed.memory x).Has v.1 := by
    intro v hv
    refine inside v ?_
    rw [← writes_all, ← List.take_length (l := all), ← writes_take _ (Nat.le_refl _)]
    exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hv⟩
  have take_is (k : Nat) (hk : k ≤ is.length) : all.take k = is.take k := List.take_append_of_le_length hk
  have before (k : Nat) (hk : k ≤ is.length) := run_plain (is := is.take k) (fun i hi => plain i (List.mem_of_mem_take hi)) s
  have pc_at (k : Nat) (hk : k ≤ is.length) : (core k).pc = place + BitVec.ofNat 64 (assemble (all.take k)).length := by
    simp only [core, take_is k hk]; exact (before k hk).1.trans (congrArg (· + _) begins)
  -- The code never writes to itself or to the slip, so those stay as they were.
  have still (k : Nat) (hk : k ≤ all.length) (a : Word) (ha : row place len a ∨ linux.slip s.1 a) :
      put s.2 ((List.range k).flatMap w) a = s.2 a := by
    refine put_other _ fun v hv e => ?_
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
    have := apart _ (w_inside j (by have := List.mem_range.1 hj; omega) v hv)
    rw [e] at this
    exact ha.elim this.1 this.2.2
  have fresh (k : Nat) (hk : k ≤ all.length) (a : Word) (ha : row place len a) : (core k).wrote a = false := by
    refine Bool.eq_false_iff.2 fun h => ?_
    rcases wrote_run h with h | ⟨v, hv, rfl⟩
    · rw [settled a ha] at h; cases h
    · rw [← writes_take k hk] at hv
      obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
      exact (apart _ (w_inside j (by have := List.mem_range.1 hj; omega) v hv)).1 ha
  have sp : (run s is).1.r rsp = s.1.r rsp := (run_plain plain s).2 _ (.inl rfl)
  have ends : (run s all).1.pc = back := by
    rw [run_append]
    show wordAt (run s is).2 ((run s is).1.r rsp) = back
    rw [sp, ← called]
    have m := mem_at is.length (by omega)
    rw [take_is _ (Nat.le_refl _), List.take_length] at m
    rw [← m]
    exact congrArg Core.pc (next_same (c := s.1) (i := .ret) fun a ha => still _ (by omega) a (.inr ha))
  -- What each instruction loads is part of what the whole run may look at.
  have look (k : Nat) (hk : k < all.length) (a : Word) (h : (core k).loads all[k] a) : may (Passed.memory x).Has lent a := by
    have split : all = all.take k ++ all[k] :: all.drop (k + 1) := by simp
    have : Looks s all a := by rw [split, looks_append]; exact .inr (.inl h)
    rcases (looks_append ..).1 this with h | h | h
    · exact (seen a h).imp_right fun h => Or.inr (Or.inl h)
    · refine .inr (.inr (.inr ?_)); show row (s.1.r rsp) 8 a; rw [← sp]; exact h
    · exact h.elim
  have go (k : Nat) (hk : k < all.length) (m' : Mem)
      (same : ∀ a, may (Passed.memory x).Has lent a → m' a = put s.2 ((List.range k).flatMap w) a) :
      (linux.until back).step (core k, m') = some ((core (k + 1), put m' (w k)), []) ∧
      (∀ a, chip.reads (core k, m') a → may (Passed.memory x).Has lent a) ∧
      ∀ a, chip.writes (core k, m') a → (Passed.memory x).Has a := by
    have pc := pc_at k (by omega)
    have split : all = all.take k ++ all[k] :: all.drop (k + 1) := by simp
    have long : (assemble (all.take k)).length + all[k].bytes.length ≤ len := by
      have := congrArg (fun l => (assemble l).length) split
      simp only [assemble, List.flatMap_append, List.flatMap_cons, List.length_append] at this
      simp only [len, assemble]; omega
    have near (j : Nat) (hj : j < all[k].bytes.length) : row place len ((core k).pc + BitVec.ofNat 64 j) := by
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by omega)
    have ne : ¬ linux.BackAt back (core k, m') := fun h => by
      have := near 0 (bytes_pos _)
      rw [show (core k).pc + BitVec.ofNat 64 0 = back from (BitVec.add_zero _).trans h] at this
      exact outside this
    have is : here (core k) m' = some all[k] := by
      refine here_right (is := all.take k) (js := all.drop (k + 1)) (place := place) (fun j hj => ?_) pc fun j hj => fresh k (by omega) _ (near j hj)
      simp only [← split] at hj ⊢
      have r := in_row place len j hj
      exact ((same _ (.inr (.inl r))).trans (still k (by omega) _ (.inl r))).trans (loaded j hj)
    have next_core : next (core k) m' all[k] = core (k + 1) := by
      simp only [core]; rw [List.take_succ_eq_append_getElem hk, run_append]
      show _ = next _ (run s (all.take k)).2 _
      rw [← mem_at k (by omega)]
      exact next_same fun a h => same a (look k hk a h)
    refine ⟨?_, ?_, ?_⟩
    · refine (ite_eq_right ne).trans ?_
      show Option.map _ (here (core k) m') = _
      rw [is, Option.map_some, exec_eq, next_core]
      simp [w, List.getElem?_eq_getElem hk]
    · rintro a ⟨i, hi, h⟩
      cases is.symm.trans hi
      rcases h with h | h
      · have e : (core k).pc + BitVec.ofNat 64 (a - (core k).pc).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact .inr (.inl (e ▸ near _ h))
      · exact look k hk a h
    · rintro a ⟨i, hi, h⟩
      cases is.symm.trans hi
      obtain ⟨v, hv, rfl⟩ := mem_stores.1 h
      exact w_inside k hk v (by simpa [w, List.getElem?_eq_getElem hk] using hv)
  have done := follow (T := linux) (s := s) (back := back) all.length core w rfl (by simpa [core] using ends) go w_inside
  rw [mem_at _ (Nat.le_refl _), List.take_length] at done
  simp only [core, List.take_length] at done
  exact ⟨done.1, ends, done.2⟩

end Leanlean.X86
