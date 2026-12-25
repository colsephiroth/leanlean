import Leanlean.Call

/-! # Layer 5: running straight on

What a list of instructions does when they run one after the other, and what it takes for that to be Safe. The compiler's proof
is built on this. Nobody has to read it to know what the compiler promises.
-/

namespace Leanlean.Compile

/-! ## Storing some bytes -/

/-- One byte that gets stored, and where. -/
abbrev Store := Word × Byte

/-- **Math:** m[a₁ ↦ v₁][a₂ ↦ v₂]…

**English:** the memory after these stores, one after the other. -/
def put (m : Mem) (ws : List Store) : Mem := ws.foldl (fun m w a => if a = w.1 then w.2 else m a) m

theorem put_append (m : Mem) (ws vs : List Store) : put m (ws ++ vs) = put (put m ws) vs := List.foldl_append ..

/-- What a box holds after some stores depends only on what it held before, and only if none of them went there. -/
theorem put_same {m m' : Mem} {a : Word} (ws : List Store) (h : m a = m' a) : put m ws a = put m' ws a := by
  induction ws generalizing m m' with
  | nil => exact h
  | cons w ws ih => exact ih (by dsimp only; rw [h])

theorem put_other (m : Mem) {a : Word} {ws : List Store} (h : ∀ w ∈ ws, w.1 ≠ a) : put m ws a = m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ fun v hv => h v (.tail _ hv)).trans (ite_eq_right (Ne.symm (h w (.head _))))

/-! ## Straight code

None of our instructions loads anything. So what the core does depends only on the core, and what it stores does too. -/

/-- The core after an instruction. -/
def next (c : ArmCore) : Instr → ArmCore
  | .add d n k => { c.set d (c.get n + c.get k) with pc := c.pc + 4 }
  | .ret n => { c with pc := c.get n }
  | .mov d v => { c.set d (v.setWidth 64) with pc := c.pc + 4 }
  | .strb _ n i => { c with pc := c.pc + 4, wrote := fun a => a = c.x n + i.setWidth 64 || c.wrote a }

/-- What an instruction stores. -/
def stores (c : ArmCore) : Instr → List Store
  | .strb t n i => [(c.x n + i.setWidth 64, (c.get t).setWidth 8)]
  | _ => []

theorem exec_eq (c : ArmCore) (m : Mem) (i : Instr) (h : ∀ t k, i ≠ .strb t 31 k) :
    c.exec m i = some (next c i, put m (stores c i)) := by
  cases i with
  | strb t n k => exact ite_eq_right (by rintro rfl; exact h _ _ rfl)
  | _ => rfl

def run (c : ArmCore) (is : List Instr) : ArmCore := is.foldl next c

/-- Everything that a list of instructions stores, in order. -/
def writes (c : ArmCore) : List Instr → List Store
  | [] => []
  | i :: is => stores c i ++ writes (next c i) is

theorem run_append (c : ArmCore) (is js : List Instr) : run c (is ++ js) = run (run c is) js := List.foldl_append ..

theorem writes_append (c : ArmCore) (is js : List Instr) : writes c (is ++ js) = writes c is ++ writes (run c is) js := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, writes, ih, List.append_assoc]; rfl

/-- The core remembers where it wrote, and nothing else. -/
theorem wrote_run {c : ArmCore} {is : List Instr} {a : Word} (h : (run c is).wrote a = true) :
    c.wrote a = true ∨ ∃ w ∈ writes c is, w.1 = a := by
  induction is generalizing c with
  | nil => exact .inl h
  | cons i is ih =>
    rcases ih h with h | ⟨w, hw, e⟩
    · cases i with
      | strb t n k =>
        rcases (Bool.or_eq_true ..).mp h with h | h
        · exact .inr ⟨_, .head _, (of_decide_eq_true h).symm⟩
        · exact .inl h
      | ret => exact .inl h
      | _ => refine .inl ?_; simp only [next, ArmCore.set] at h; split at h <;> exact h
    · exact .inr ⟨w, List.mem_append_right _ hw, e⟩

/-- An instruction that goes on to the next one, and leaves alone the registers that a function should leave alone. -/
def Plain : Instr → Prop
  | .add d _ _ | .mov d _ => d.toNat < 18
  | .strb _ n _ => n ≠ 31
  | .ret _ => False

theorem set_pc (c : ArmCore) (d : Reg) (v : Word) : (c.set d v).pc = c.pc := by unfold ArmCore.set; split <;> rfl
theorem set_other (c : ArmCore) {d r : Reg} (v : Word) (h : r ≠ d) : (c.set d v).x r = c.x r := by
  unfold ArmCore.set; split
  · rfl
  · exact ite_eq_right h
theorem set_same (c : ArmCore) {d : Reg} (v : Word) (h : d ≠ 31) : (c.set d v).x d = v := by
  rw [ArmCore.set, ite_eq_right h]; exact ite_eq_left rfl

theorem run_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (c : ArmCore) :
    (run c is).pc = c.pc + BitVec.ofNat 64 (4 * is.length) ∧ ∀ r : Reg, 18 ≤ r.toNat → (run c is).x r = c.x r := by
  induction is generalizing c with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨pc, x⟩ := ih (fun j hj => h j (.tail _ hj)) (next c i)
    have p := h i (.head _)
    have one : (next c i).pc = c.pc + 4 ∧ ∀ r : Reg, 18 ≤ r.toNat → (next c i).x r = c.x r := by
      cases i with
      | ret => exact p.elim
      | strb => exact ⟨rfl, fun _ _ => rfl⟩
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

theorem in_row (place : Word) (n i : Nat) (h : i < n) : row place n (place + BitVec.ofNat 64 i) := by
  have : place + BitVec.ofNat 64 i - place = BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [row, this, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) h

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

/-- A run whose steps are all known: the cores one after the other, and what each step stores. If every store goes to `mine`,
and that's apart from the code, then the run ends where the last core is, and it's Safe. -/
theorem follow {place back : Word} {len : Nat} {s : arm.S} {mine : Word → Prop} (n : Nat) (core : Nat → ArmCore)
    (w : Nat → List Store) (first : core 0 = s.1) (last : (core n).pc = back)
    (step : ∀ k < n, ∀ m : Mem, (∀ a, row place len a → m a = s.2 a) →
      (armUntil back).step (core k, m) = some ((core (k + 1), put m (w k)), []))
    (inside : ∀ k < n, ∀ v ∈ w k, mine v.1) (apart : ∀ a, mine a → ¬ row place len a) :
    (armUntil back).Reaches s (core n, put s.2 ((List.range n).flatMap w)) ∧
    ∃ own, Safe (armUntil back) (fun a => row place len a ∨ mine a) nothing (BackAt back) s own := by
  let mem (k : Nat) : Mem := put s.2 ((List.range k).flatMap w)
  have mem_succ (k : Nat) : mem (k + 1) = put (mem k) (w k) := by
    simp only [mem, List.range_succ, List.flatMap_append, put_append]; simp
  -- The code stays as it was.
  have code (k : Nat) (hk : k ≤ n) (a : Word) (ha : row place len a) : mem k a = s.2 a := by
    refine put_other _ fun v hv e => ?_
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
    exact apart _ (inside j (by have := List.mem_range.1 hj; omega) v hv) (e ▸ ha)
  have go (k : Nat) (hk : k < n) : (armUntil back).step (core k, mem k) = some ((core (k + 1), mem (k + 1)), []) := by
    rw [mem_succ]; exact step k hk _ (code k (by omega))
  have start : s = (core 0, mem 0) := by rw [first]; rfl
  have reach (k : Nat) (hk : k ≤ n) : (armUntil back).Reaches s (core k, mem k) := by
    induction k with
    | zero => exact start ▸ .here
    | succ k ih => exact .next (ih (by omega)) (go k (by omega))
  have stop (m : Mem) : (armUntil back).step (core n, m) = none := ite_eq_left (c := BackAt back (core n, m)) last
  have all : ∀ t, (armUntil back).Reaches s t → ∃ k ≤ n, t = (core k, mem k) := by
    intro t ht
    refine ht.induct (h := armUntil back) (motive := fun t => ∃ k ≤ n, t = (core k, mem k)) ⟨0, by omega, start⟩ ?_
    rintro _ t es - st ⟨k, hk, rfl⟩
    by_cases h : k < n
    · cases (go k h).symm.trans st; exact ⟨k + 1, h, rfl⟩
    · obtain rfl : k = n := by omega
      cases (stop _).symm.trans st
  -- Every step is one that we know, and it shows nothing.
  have known : ∀ t u es, (armUntil back).Reaches s t → (armUntil back).step t = some (u, es) →
      es = [] ∧ ∃ k < n, t = (core k, mem k) ∧ u = (core (k + 1), put (mem k) (w k)) := by
    intro t u es ht st
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · have e := (go k h).symm.trans st
      rw [mem_succ] at e; cases e; exact ⟨rfl, k, h, rfl, rfl⟩
    · obtain rfl : k = n := by omega
      cases (stop _).symm.trans st
  refine ⟨reach n (by omega), fun _ a => row place len a ∨ mine a, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · exact .inr (Option.isSome_iff_exists.2 ⟨_, go k h⟩)
    · obtain rfl : k = n := by omega
      exact .inl last
  · intro t ht u es st a ha
    obtain ⟨-, k, hk, rfl, rfl⟩ := known t u es ht st
    exact put_other _ fun v hv e => ha (.inr (e ▸ inside k hk v hv))
  · rintro t ht ⟨_, m'⟩ ⟨rfl, same⟩
    obtain ⟨k, hk, rfl⟩ := all t ht
    by_cases h : k < n
    · refine .inr ⟨_, _, _, step k h _ (code k hk), step k h m' fun a ha => ?_, rfl, fun a ha => put_same _ (same a ha)⟩
      exact (same a (.inl ha)).symm.trans (code k hk a ha)
    · obtain rfl : k = n := by omega
      exact .inl ⟨stop _, stop _⟩
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    simp [Hardware.gaveAway, Hardware.touched] at h
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    exact .inl ⟨h, by simp [Hardware.gaveAway]⟩
  · intro t u es ht st a h; obtain ⟨rfl, _⟩ := known t u es ht st
    simp [Hardware.given] at h

/-- Straight code with a `ret` at the end, called the proper way. If it stores only in the argument's memory, it comes back with
the registers and the memory that `run` and `writes` say, and it's Safe. -/
theorem straight {α : Type} [Passed α] {is : List Instr} (plain : ∀ i ∈ is, Plain i) {place back : Word} {x : α}
    {c : ArmCore} {m : Mem} (call : Call ((is ++ [Instr.ret 30]).flatMap Instr.bytes) place back x (c, m))
    (inside : ∀ v ∈ writes c is, (Passed.memory x).Has v.1) :
    (armUntil back).Reaches (c, m) (next (run c is) (.ret 30), put m (writes c is)) ∧ (next (run c is) (.ret 30)).pc = back ∧
    ∃ own, Safe (armUntil back) (fun a => row place ((is ++ [Instr.ret 30]).flatMap Instr.bytes).length a ∨
      (Passed.memory x).Has a) nothing (BackAt back) (c, m) own := by
  obtain ⟨loaded, settled, aligned, begins, -, apart, comeBack, outside⟩ := call
  have length : ((is ++ [Instr.ret 30]).flatMap Instr.bytes).length = 4 * (is.length + 1) := by
    rw [bytes_length, List.length_append]; rfl
  let all := is ++ [Instr.ret 30]
  let core (k : Nat) : ArmCore := run c (all.take k)
  let w (k : Nat) : List Store := (all[k]?.map (stores (core k))).getD []
  have core_succ (k : Nat) (hk : k < all.length) : core (k + 1) = next (core k) all[k] := by
    simp only [core]; rw [List.take_succ_eq_append_getElem hk, run_append]; rfl
  have writes_take (k : Nat) (hk : k ≤ all.length) : (List.range k).flatMap w = writes c (all.take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.take_succ_eq_append_getElem (by omega), writes_append]
      simp [w, writes, core, List.getElem?_eq_getElem (show k < all.length by omega)]
  have writes_all : writes c all = writes c is := by rw [writes_append]; exact List.append_nil _
  have run_all : run c all = next (run c is) (.ret 30) := run_append ..
  have all_length : all.length = is.length + 1 := by simp [all]
  have w_inside (k : Nat) (hk : k < is.length + 1) : ∀ v ∈ w k, (Passed.memory x).Has v.1 := by
    intro v hv
    refine inside v ?_
    rw [← writes_all, ← List.take_length (l := all), ← writes_take _ (Nat.le_refl _)]
    exact List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), hv⟩
  have take_is (k : Nat) (hk : k ≤ is.length) : all.take k = is.take k := List.take_append_of_le_length hk
  have pc_at (k : Nat) (hk : k ≤ is.length) : (core k).pc = place + BitVec.ofNat 64 (4 * k) := by
    have := (run_plain (is := is.take k) (fun i hi => plain i (List.mem_of_mem_take hi)) c).1
    simp only [core, take_is k hk]
    rw [this, List.length_take, Nat.min_eq_left hk]; exact congrArg (· + _) begins
  have link : (run c is).x 30 = back := ((run_plain plain c).2 30 (by decide)).trans comeBack
  have ends : (next (run c is) (.ret 30)).pc = back := by
    show (run c is).get 30 = back; rw [ArmCore.get, ite_eq_right (by decide)]; exact link
  -- The core never writes to the code, so it can run it.
  have fresh (k : Nat) (hk : k ≤ is.length) (a : Word) (ha : row place (4 * (is.length + 1)) a) : (core k).wrote a = false := by
    refine Bool.eq_false_iff.2 fun h => ?_
    rw [← length] at ha
    rcases wrote_run h with h | ⟨v, hv, rfl⟩
    · rw [settled a ha] at h; cases h
    · rw [← writes_take k (by omega)] at hv
      obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
      exact apart _ (w_inside j (by have := List.mem_range.1 hj; omega) v hv) ha
  have step (k : Nat) (hk : k < is.length + 1) (m' : Mem) (same : ∀ a, row place (4 * (is.length + 1)) a → m' a = m a) :
      (armUntil back).step (core k, m') = some ((core (k + 1), put m' (w k)), []) := by
    have near (j : Nat) (hj : j < 4) : row place (4 * (is.length + 1)) ((core k).pc + BitVec.ofNat 64 j) := by
      rw [pc_at k (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]; exact in_row _ _ _ (by omega)
    have ne : ¬ BackAt back (core k, m') := fun h => outside (by
      have := near 0 (by omega); rw [← length] at this
      simpa [show (core k).pc = back from h] using this)
    have ready : (core k).Ready := by
      refine ⟨by rw [pc_at k (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ?_⟩
      have f := fun j hj => fresh k (by omega) _ (near j hj)
      exact ⟨by simpa using f 0 (by omega), f 1 (by omega), f 2 (by omega), f 3 (by omega)⟩
    have dec := fetch_right (is := all) (m := m') (place := place)
      (fun i h => (same _ (in_row _ _ _ (by rw [← length]; exact h))).trans (loaded i h)) k (by omega)
    rw [← pc_at k (by omega)] at dec
    refine (ite_eq_right ne).trans ((ite_eq_left ready).trans ?_)
    show Option.map _ (Option.bind (Instr.decode (fetch m' (core k).pc)) ((core k).exec m')) = _
    rw [dec, Option.bind_some, exec_eq, core_succ k (by omega)]
    · simp [w, List.getElem?_eq_getElem (show k < all.length by omega)]
    · intro t i e
      have : all[k] ∈ all := List.getElem_mem ..
      rcases List.mem_append.1 this with h | h
      · exact (e ▸ plain _ h : Plain (.strb t 31 i)) rfl
      · rw [e] at h; simp at h
  have := follow (s := (c, m)) (back := back) (len := 4 * (is.length + 1)) (mine := (Passed.memory x).Has) (is.length + 1) core w rfl
    (by simp only [core]; rw [← all_length, List.take_length, run_all]; exact ends) step w_inside
    (fun a ha h => apart a ha (length ▸ h))
  rw [writes_take _ (by omega), ← all_length, List.take_length, writes_all, all_length] at this
  simp only [core] at this
  rw [← all_length, List.take_length, run_all, all_length] at this
  rw [length]
  exact ⟨this.1, ends, this.2⟩

end Leanlean.Compile
