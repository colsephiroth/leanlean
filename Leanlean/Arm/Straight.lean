import Leanlean.Arm.Target
import Leanlean.Run

/-! # Layer 5: running straight on, on Arm

What a list of instructions does when they run one after the other, and what it takes for that to be Safe. The compiler's proof
is built on this. Nobody has to read it to know what the compiler promises.
-/

namespace Leanlean.Arm
open Compile

/-! ## Straight code

What the core does next depends on the core, and on the bytes that it loads. -/

/-- The core after an instruction, if this is the memory. -/
def next (c : Core) (m : Mem) : Instr → Core
  | .add d n k => { c.set d (c.get n + c.get k) with pc := c.pc + 4 }
  | .ret n => { c with pc := c.get n }
  | .mov d v => { c.set d (v.setWidth 64) with pc := c.pc + 4 }
  | .strb _ n i => { c with pc := c.pc + 4, wrote := fun a => a = c.x n + i.setWidth 64 || c.wrote a }
  | .ldrb t n i => { c.set t ((m (c.x n + i.setWidth 64)).setWidth 64) with pc := c.pc + 4 }

/-- What an instruction stores. -/
def stores (c : Core) : Instr → List Store
  | .strb t n i => [(c.x n + i.setWidth 64, (c.get t).setWidth 8)]
  | _ => []

/-- Number 31 as an address is the stack pointer, and that has no meaning yet. -/
def NoSp : Instr → Prop
  | .strb _ n _ | .ldrb _ n _ => n ≠ 31
  | _ => True

theorem exec_eq (c : Core) (m : Mem) (i : Instr) (h : NoSp i) : c.exec m i = some (next c m i, put m (stores c i)) := by
  cases i with
  | strb t n k => exact ite_eq_right h
  | ldrb t n k => exact ite_eq_right h
  | _ => rfl

theorem mem_stores {c : Core} {i : Instr} {a : Word} : c.stores i a ↔ ∃ v ∈ stores c i, v.1 = a := by
  cases i <;> simp [Core.stores, stores, eq_comm]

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

theorem looks_append (s : Core × Mem) (is js : List Instr) (a : Word) : Looks s (is ++ js) a ↔ Looks s is a ∨ Looks (run s is) js a := by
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
      | strb t n k =>
        rcases (Bool.or_eq_true ..).mp h with h | h
        · exact .inr ⟨_, .head _, (of_decide_eq_true h).symm⟩
        · exact .inl h
      | ret => exact .inl h
      | _ => refine .inl ?_; simp only [run, List.foldl_cons, List.foldl_nil, next, Core.set] at h; split at h <;> exact h
    · exact .inr ⟨w, List.mem_append_right _ hw, e⟩

/-- An instruction that goes on to the next one, and leaves alone the registers that a function should leave alone. -/
def Plain : Instr → Prop
  | .add d _ _ | .mov d _ => d.toNat < 18
  | .strb _ n _ => n ≠ 31
  | .ldrb t n _ => t.toNat < 18 ∧ n ≠ 31
  | .ret _ => False

theorem Plain.noSp {i : Instr} (h : Plain i) : NoSp i := by
  cases i <;> first | exact h | exact h.2 | trivial

theorem set_pc (c : Core) (d : Reg) (v : Word) : (c.set d v).pc = c.pc := by unfold Core.set; split <;> rfl
theorem set_other (c : Core) {d r : Reg} (v : Word) (h : r ≠ d) : (c.set d v).x r = c.x r := by
  unfold Core.set; split
  · rfl
  · exact ite_eq_right h
theorem set_same (c : Core) {d : Reg} (v : Word) (h : d ≠ 31) : (c.set d v).x d = v := by
  rw [Core.set, ite_eq_right h]; exact ite_eq_left rfl

theorem run_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (s : Core × Mem) :
    (run s is).1.pc = s.1.pc + BitVec.ofNat 64 (4 * is.length) ∧ ∀ r : Reg, 18 ≤ r.toNat → (run s is).1.x r = s.1.x r := by
  induction is generalizing s with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨pc, x⟩ := ih (fun j hj => h j (.tail _ hj)) (run s [i])
    have p := h i (.head _)
    have one : (run s [i]).1.pc = s.1.pc + 4 ∧ ∀ r : Reg, 18 ≤ r.toNat → (run s [i]).1.x r = s.1.x r := by
      cases i with
      | ret => exact p.elim
      | strb => exact ⟨rfl, fun _ _ => rfl⟩
      | ldrb t => exact ⟨rfl, fun r hr => set_other _ _ (by rintro rfl; have := p.1; omega)⟩
      | _ => exact ⟨rfl, fun r hr => set_other _ _ (by rintro rfl; have : r.toNat < 18 := p; omega)⟩
    refine ⟨pc.trans ?_, fun r hr => (x r hr).trans (one.2 r hr)⟩
    rw [one.1, List.length_cons, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## From instructions to bytes in memory -/

theorem byte_of (is : List Instr) (k j : Nat) (hj : j < 4) :
    (is.flatMap Instr.bytes)[4 * k + j]? = is[k]?.bind fun i => i.bytes[j]? := by
  induction is generalizing k with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp [Instr.bytes]; omega)]; simp
    | succ k =>
      rw [List.getElem?_append_right (by simp [Instr.bytes]; omega)]
      have : 4 * (k + 1) + j - i.bytes.length = 4 * k + j := by simp [Instr.bytes]; omega
      rw [this, ih]; simp

theorem bytes_length (is : List Instr) : (is.flatMap Instr.bytes).length = 4 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [Instr.bytes]; omega

/-- Memory that has the code in it gives back the instructions. -/
theorem fetch_right {is : List Instr} {m : Mem} {place : Word}
    (loaded : ∀ i (h : i < (is.flatMap Instr.bytes).length), m (place + BitVec.ofNat 64 i) = (is.flatMap Instr.bytes)[i])
    (k : Nat) (hk : k < is.length) : Instr.decode (fetch m (place + BitVec.ofNat 64 (4 * k))) = some is[k] := by
  have h (j : Nat) (hj : j < 4) :
      some (m (place + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j)) = is[k].bytes[j]? := by
    have e := byte_of is k j hj
    rw [List.getElem?_eq_getElem hk, Option.bind_some, List.getElem?_eq_getElem (by rw [bytes_length]; omega)] at e
    rw [← e, ← loaded, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [Instr.bytes, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1 h2 h3
  rw [fetch_eq (i := is[k]) (by simpa using h0) h1 h2 h3, Instr.decode_encode]

/-! ## A whole run -/

/-- Straight code with a `ret` at the end, called the proper way. If it stores only in the argument's own memory, and loads only from that and
from what's lent, then it comes back with the registers and the memory that `run` says, and it's Safe. -/
theorem straight {α : Type} [Passed α] {is : List Instr} (plain : ∀ i ∈ is, Plain i) {place back : Word} {x : α}
    {s : Core × Mem} (call : Call bare ((is ++ [Instr.ret 30]).flatMap Instr.bytes) place back x s)
    (inside : ∀ v ∈ writes s is, (Passed.memory x).Has v.1)
    (seen : ∀ a, Looks s is a → may (Passed.memory x).Has (Passed.lent x).Has a) :
    (bare.until back).Reaches s (run s (is ++ [.ret 30])) ∧ (run s (is ++ [.ret 30])).1.pc = back ∧
    ∃ own, Safe (bare.until back) (Passed.memory x).Has
      (fun a => row place ((is ++ [Instr.ret 30]).flatMap Instr.bytes).length a ∨ (Passed.lent x).Has a ∨ bare.slip s.1 a) nothing (bare.BackAt back) s own := by
  obtain ⟨loaded, begins, -, ⟨settled, aligned, comeBack⟩, apart, outside⟩ := call
  let all := is ++ [Instr.ret 30]
  have length : (all.flatMap Instr.bytes).length = 4 * all.length := bytes_length _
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
  have pc_at (k : Nat) (hk : k ≤ is.length) : (core k).pc = place + BitVec.ofNat 64 (4 * k) := by
    have := (run_plain (is := is.take k) (fun i hi => plain i (List.mem_of_mem_take hi)) s).1
    simp only [core, take_is k hk]
    rw [this, List.length_take, Nat.min_eq_left hk]; exact congrArg (· + _) begins
  have ends : (run s all).1.pc = back := by
    rw [run_append]
    show (run s is).1.get 30 = back
    rw [Core.get, ite_eq_right (by decide)]; exact ((run_plain plain s).2 30 (by decide)).trans comeBack
  -- The core never writes to the code, so the code stays as it was, and the core can run it.
  have code_same (k : Nat) (hk : k ≤ all.length) (a : Word) (ha : row place (4 * all.length) a) :
      put s.2 ((List.range k).flatMap w) a = s.2 a := by
    refine put_other _ fun v hv e => ?_
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
    exact (apart _ (w_inside j (by have := List.mem_range.1 hj; omega) v hv)).1 (by rw [e, length]; exact ha)
  have fresh (k : Nat) (hk : k ≤ all.length) (a : Word) (ha : row place (4 * all.length) a) : (core k).wrote a = false := by
    refine Bool.eq_false_iff.2 fun h => ?_
    rcases wrote_run h with h | ⟨v, hv, rfl⟩
    · rw [settled a (by rw [length]; exact ha)] at h; cases h
    · rw [← writes_take k hk] at hv
      obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
      exact (apart _ (w_inside j (by have := List.mem_range.1 hj; omega) v hv)).1 (by rw [length]; exact ha)
  have go (k : Nat) (hk : k < all.length) (m' : Mem)
      (same : ∀ a, may (Passed.memory x).Has (fun a => row place (4 * all.length) a ∨ (Passed.lent x).Has a ∨ bare.slip s.1 a) a →
        m' a = put s.2 ((List.range k).flatMap w) a) :
      (bare.until back).step (core k, m') = some ((core (k + 1), put m' (w k)), []) ∧
      (∀ a, chip.reads (core k, m') a → may (Passed.memory x).Has (fun a => row place (4 * all.length) a ∨ (Passed.lent x).Has a ∨ bare.slip s.1 a) a) ∧
      ∀ a, chip.writes (core k, m') a → (Passed.memory x).Has a := by
    have pc := pc_at k (by omega)
    have near (j : Nat) (hj : j < 4) : row place (4 * all.length) ((core k).pc + BitVec.ofNat 64 j) := by
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by omega)
    have ne : ¬ bare.BackAt back (core k, m') := fun h => by
      have := near 0 (by omega)
      rw [← length, show (core k).pc + BitVec.ofNat 64 0 = back from (BitVec.add_zero _).trans h] at this
      exact outside this
    have ready : (core k).Ready := by
      refine ⟨by rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ?_⟩
      have f := fun j hj => fresh k (by omega) _ (near j hj)
      exact ⟨by simpa using f 0 (by omega), f 1 (by omega), f 2 (by omega), f 3 (by omega)⟩
    have dec := fetch_right (is := all) (m := m') (place := place)
      (fun i h => by
        have r := in_row place (4 * all.length) i (by rw [← length]; exact h)
        exact ((same _ (.inr (.inl r))).trans (code_same k (by omega) _ r)).trans (loaded i h)) k hk
    rw [← pc] at dec
    -- What this instruction loads and stores is part of what the whole run does.
    have split : all = all.take k ++ all[k] :: all.drop (k + 1) := by simp
    have look : ∀ a, (core k).loads all[k] a → may (Passed.memory x).Has (Passed.lent x).Has a := fun a h => seen a (by
      have : Looks s all a := by rw [split, looks_append]; exact .inr (.inl h)
      rcases (looks_append ..).1 this with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim)
    have next_same : next (core k) m' all[k] = core (k + 1) := by
      simp only [core]; rw [List.take_succ_eq_append_getElem hk, run_append]
      show _ = next _ (run s (all.take k)).2 _
      rw [← mem_at k (by omega)]
      cases e : all[k] with
      | ldrb t n i =>
        have := look ((core k).x n + i.setWidth 64) (by rw [e]; rfl)
        simp only [next]; rw [same _ (this.imp_right fun h => .inr (.inl h))]
      | _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · refine (ite_eq_right ne).trans ((ite_eq_left ready).trans ?_)
      show Option.map _ (Option.bind (Instr.decode (fetch m' (core k).pc)) ((core k).exec m')) = _
      rw [dec, Option.bind_some, exec_eq, next_same]
      · simp [w, List.getElem?_eq_getElem hk]
      · have : all[k] ∈ all := List.getElem_mem ..
        rcases List.mem_append.1 this with h | h
        · exact (plain _ h).noSp
        · rw [List.mem_singleton.1 h]; trivial
    · rintro a (h | ⟨i, hi, h⟩)
      · have e : (core k).pc + BitVec.ofNat 64 (a - (core k).pc).toNat = a := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact .inr (.inl (e ▸ near _ h))
      · cases dec.symm.trans hi; exact (look a h).imp_right fun h => .inr (.inl h)
    · rintro a ⟨i, hi, h⟩
      cases dec.symm.trans hi
      obtain ⟨v, hv, rfl⟩ := mem_stores.1 h
      exact w_inside k hk v (by simpa [w, List.getElem?_eq_getElem hk] using hv)
  have done := follow (T := bare) (s := s) (back := back) all.length core w rfl (by simpa [core] using ends) go w_inside
  rw [mem_at _ (Nat.le_refl _), List.take_length] at done
  simp only [core, List.take_length] at done
  rw [length]
  exact ⟨done.1, ends, done.2⟩

end Leanlean.Arm
