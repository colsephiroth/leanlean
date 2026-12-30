import LeanLean.Machine.Call
import LeanLean.Machine.Account

/-! # Layer 5: a run that goes well

What it takes for a run to be Safe, once we know what each step does, and how a run goes on when it has another function's run in the middle. The
compiler's proof is built on this. Nobody has to read it to know what the compiler promises. Nothing in this file is about a particular chip.
-/

namespace LeanLean.Compile

variable {bits : Nat}

theorem in_row (place : Address bits) (n i : Nat) (h : i < n) : row place n (place + BitVec.ofNat bits i) := by
  have : place + BitVec.ofNat bits i - place = BitVec.ofNat bits i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [row, this, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) h

/-- Every box of a row is some number of boxes after the first one. -/
theorem of_row {place a : Address bits} {n : Nat} (h : row place n a) : ∃ i < n, a = place + BitVec.ofNat bits i :=
  ⟨_, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! If the code is in memory, then its bytes are bytes of memory, and it takes up the boxes that it's in. -/
theorem code_in {T : Target bits} (h : T.elsewhere = none) (s : T.chip.S) (a : Address bits) : T.code s a = s.2 a := by unfold Target.code; rw [h]
theorem takes_in {T : Target bits} (h : T.elsewhere = none) : T.Takes = row := by funext p n; unfold Target.Takes; rw [h]

/-- **English:** from here, the core runs an instruction of `code`, the step writes only to `mine`, and it looks only at that and at `lent`. -/
structure Fine (T : Target bits) (code mine lent : Address bits → Prop) (s : T.chip.S) : Prop where
  here : code (T.pc s.1)
  goes : (T.chip.step s).isSome
  alone : ∀ s', T.chip.LooksSame (may mine lent) s s' → T.chip.LeavesAlone mine s'
  blind : T.chip.LooksOnlyAt (may mine lent) s

/-- A step that's fine for a function is fine for its caller too, if the caller has everything that the function has. What the function owns may be
something that the caller owns, and what it's lent may be something that the caller owns or was lent itself. -/
theorem Fine.mono {T : Target bits} {code code' mine mine' lent lent' : Address bits → Prop} {s : T.chip.S} (f : Fine T code mine lent s)
    (hc : ∀ a, code a → code' a) (hm : ∀ a, mine a → mine' a) (hl : ∀ a, lent a → may mine' lent' a) : Fine T code' mine' lent' s where
  here := hc _ f.here
  goes := f.goes
  alone s' look t es st a ha :=
    f.alone s' ⟨look.1, fun a h => look.2 a (h.elim (.inl ∘ hm a) (hl a))⟩ t es st a fun h => ha (hm a h)
  blind := by
    have wide (a : Address bits) (h : may mine lent a) : may mine' lent' a := h.elim (.inl ∘ hm a) (hl a)
    refine ⟨fun a go r => wide a (f.blind.1 a go r), fun s' look => ?_⟩
    have look₁ : T.chip.LooksSame (may mine lent) s s' := ⟨look.1, fun a h => look.2 a (wide a h)⟩
    refine (f.blind.2 s' look₁).imp id ?_
    rintro ⟨t, t', es, st, st', same⟩
    refine ⟨t, t', es, st, st', same.1, fun a h => ?_⟩
    by_cases h₁ : mine a
    · exact same.2 a (.inl h₁)
    · rw [(f.alone s ⟨rfl, fun _ _ => rfl⟩ t es st a h₁).2, (f.alone s' look₁ t' es st' a h₁).2]
      exact look.2 a h

/-- **English:** the machine gets from `s` to `t`, and every step on the way is fine. -/
inductive Path (T : Target bits) (code mine lent : Address bits → Prop) : T.chip.S → T.chip.S → Prop where
  | here {s} : Path T code mine lent s s
  | step {s t u} (fine : Fine T code mine lent s) (st : T.chip.step s = some (t, [])) (rest : Path T code mine lent t u) : Path T code mine lent s u

variable {T : Target bits} {code mine lent : Address bits → Prop}

theorem Path.trans {s t u : T.chip.S} (p : Path T code mine lent s t) (q : Path T code mine lent t u) : Path T code mine lent s u := by
  induction p with
  | here => exact q
  | step f st _ ih => exact .step f st (ih q)

theorem Path.mono {code' mine' lent' : Address bits → Prop} {s t : T.chip.S} (p : Path T code mine lent s t)
    (hc : ∀ a, code a → code' a) (hm : ∀ a, mine a → mine' a) (hl : ∀ a, lent a → may mine' lent' a) : Path T code' mine' lent' s t := by
  induction p with
  | here => exact .here
  | step f st _ ih => exact .step (f.mono hc hm hl) st ih

theorem no_events : ∀ es : List Empty, es = []
  | [] => rfl

theorem until_same {back : Address bits} {s : T.chip.S} (h : ¬ T.BackAt back s) : (T.until back).step s = T.chip.step s := ite_eq_right h

/-- **English:** if a path ends at the caller, and the way back isn't in the code, then that's a whole run, and it's Safe. -/
theorem Path.whole {back : Address bits} {s t : T.chip.S} (p : Path T code mine lent s t) (home : T.BackAt back t) (outside : ¬ code back) :
    (T.until back).Reaches s t ∧ (∃ own, Safe (T.until back) mine lent nothing (T.BackAt back) s own) ∧
      ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ code (T.pc u.1) := by
  have away {u : T.chip.S} (f : Fine T code mine lent u) : ¬ T.BackAt back u := fun h => outside (h ▸ f.here)
  have stop {u : T.chip.S} (h : T.BackAt back u) : (T.until back).step u = none := ite_eq_left (c := T.BackAt back u) h
  have reach : ∀ r, (T.until back).Reaches r s → (T.until back).Reaches r t := by
    intro r hr
    induction p with
    | here => exact hr
    | step f st _ ih => exact ih home (.next hr ((until_same (away f)).trans st))
  -- Wherever it can get from here is on the path.
  have all : ∀ u, (T.until back).Reaches s u → Path T code mine lent u t := by
    intro u hu
    refine hu.induct (h := T.until back) (motive := fun u => Path T code mine lent u t) p ?_
    rintro v w es - st pv
    cases pv with
    | here => rw [stop home] at st; cases st
    | step f st' rest => rw [until_same (away f), st'] at st; cases st; exact rest
  have each : ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ Fine T code mine lent u := by
    intro u hu
    cases all u hu with
    | here => exact .inl home
    | step f => exact .inr f
  have same_core {u u' : T.chip.S} (h : u.1 = u'.1) : T.BackAt back u ↔ T.BackAt back u' := by unfold Target.BackAt; rw [h]
  refine ⟨reach s .here, ⟨fun _ => mine, fun _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun u hu => (each u hu).imp id Fine.here⟩
  · intro u hu
    refine (each u hu).imp id fun f => ?_
    rw [until_same (away f)]; exact f.goes
  · intro u hu u' look v es st
    rcases each u hu with h | f
    · rw [stop ((same_core look.1).1 h)] at st; cases st
    · rw [until_same fun h => away f ((same_core look.1).2 h)] at st
      exact f.alone u' look v es st
  · intro u hu
    rcases each u hu with h | f
    · refine ⟨fun a go => ?_, fun u' look => .inl ⟨stop h, stop ((same_core look.1).1 h)⟩⟩
      rw [stop h] at go; cases go
    · refine ⟨fun a _ => f.blind.1 a f.goes, fun u' look => ?_⟩
      rw [until_same (away f), until_same fun h => away f ((same_core look.1).2 h)]
      exact f.blind.2 u' look
  · intro u v es _ _ a h; cases no_events es; simp [Hardware.gaveAway] at h
  · intro u v es _ _ a h; cases no_events es; exact .inl ⟨h, by simp [Hardware.gaveAway]⟩
  · intro u v es _ _ a h; cases no_events es; simp [Hardware.given] at h

/-- **English:** the other way around. Whoever calls some code needs only its promise to know that every step of it is fine. -/
theorem path_of_returns {α β : Type} [Passed α bits] [Passed β bits] {bytes : List Byte} {x : α} {y : β} {n : Nat} (r : Returns T bytes x y n)
    {place back : Address bits} {s : T.chip.S} (call : Call T bytes place back x s n) :
    ∃ t, Path T (row place bytes.length) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 n a)
        (fun a => T.Takes place bytes.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 n a → t.2 a = s.2 a) ∧ T.kept s.1 t.1 := by
  obtain ⟨t, run, home, holds, rest, kept⟩ := r.answers _ _ _ call
  obtain ⟨own, safe⟩ := r.safe _ _ _ call
  refine ⟨t, ?_, home, holds, rest, kept⟩
  refine run.induct (h := T.until back) (motive := fun u => Path T _ _ _ s u) .here ?_
  intro u v es hu st p
  have away : ¬ T.BackAt back u := fun h => by rw [show (T.until back).step u = none from ite_eq_left (c := T.BackAt back u) h] at st; cases st
  have away' {u' : T.chip.S} (h : u.1 = u'.1) : ¬ T.BackAt back u' := by unfold Target.BackAt at *; rwa [← h]
  have mine (a : Address bits) (h : own u a) := (safe.owns_only hu a h).elim id False.elim
  cases no_events es
  have f : Fine T (row place bytes.length) (own u) (fun a => T.Takes place bytes.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) u := by
    refine ⟨(r.stays _ _ _ call u hu).resolve_left away, ?_, ?_, ?_⟩
    · rw [← until_same away, st]; rfl
    · intro u' look w es' st'
      exact safe.alone u hu u' look w es' ((until_same (away' look.1)).trans st')
    · have b := safe.blind u hu
      refine ⟨fun a go => b.1 a (by rw [until_same away]; exact go), fun u' look => ?_⟩
      have := b.2 u' look
      rwa [until_same away, until_same (away' look.1)] at this
  exact p.trans (.step (f.mono (fun _ h => h) mine fun _ h => .inr h) ((until_same away).symm.trans st) .here)

/-! ## The same promise, for a function that may call itself

`Returns` watches a run until the core gets to where the caller wants to go on. If a function calls itself, that place is in its own code, and the core may
come by there more than once: each inner call goes back to the same place. So the proof about such a function talks about the whole path instead, and says at the
end that this is a run in the sense of `Returns`. -/

/-- Some code, and the byte in it where a function starts. Functions that call each other lie in one piece of code, and each of them starts at a byte of its own.
If nobody says where, it's the first byte. -/
structure Entry where
  bytes : List Byte
  at_   : Nat := 0
  deriving Inhabited

instance : Coe (List Byte) Entry := ⟨fun bytes => ⟨bytes, 0⟩⟩

/-- A call as in `Call`, only that the place to go back to may be in the code itself, and that the function can start anywhere in it. `place` is where the code starts. -/
structure Enters (T : Target bits) {α : Type} [Passed α bits] (code : Entry) (place back : Address bits) (x : α) (s : T.chip.S) (stack : Nat) : Prop where
  loaded   : ∀ i (h : i < code.bytes.length), T.code s (place + BitVec.ofNat bits i) = code.bytes[i]
  begins   : T.pc s.1 = place + BitVec.ofNat bits code.at_
  argument : Holds T.argument x s
  called   : T.called code.bytes place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ T.Takes place code.bytes.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a
  room     : ∀ a, T.stack s.1 stack a → ¬ T.Takes place code.bytes.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a ∧ ¬ (Passed.memory x).Has a
  there    : ∀ a, (Passed.memory x).Has a ∨ T.stack s.1 stack a ∨ Passed.Lends x a ∨ T.slip s.1 a → T.there s.1 a
  enough   : T.enough s.1 stack

theorem Enters.of_call {α : Type} [Passed α bits] {bytes : List Byte} {place back : Address bits} {x : α} {s : T.chip.S} {n : Nat} (c : Call T bytes place back x s n) :
    Enters T bytes place back x s n := ⟨c.loaded, c.begins.trans (BitVec.add_zero _).symm, c.argument, c.called, c.apart, c.room, c.there, c.enough⟩

/-- **English:** the same as `Returns`, said about the path. If `far` holds, that's only for callers whose own place isn't in the code. If there's code already that functions may go on in, then
the path may go through that too. -/
structure Works (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : Entry) (x : α) (y : β) (n : Nat) (far : Prop) : Prop where
  runs : ∀ place back s, Enters T code place back x s n → (far → ¬ row place code.bytes.length back) →
    ∃ t, Path T (fun a => row place code.bytes.length a ∨ T.Runs a) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 n a)
        (fun a => T.Takes place code.bytes.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 n a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  yours : ∀ a : Address bits, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List (Piece bits)) = []

theorem Works.of_returns {α β : Type} [Passed α bits] [Passed β bits] {bytes : List Byte} {x : α} {y : β} {n : Nat} (r : Returns T bytes x y n) :
    Works T bytes x y n True where
  runs _ _ _ e out :=
    let ⟨t, p, h⟩ := path_of_returns r ⟨e.loaded, e.begins.trans (BitVec.add_zero _), e.argument, e.called, e.apart, out trivial, e.room, e.there, e.enough⟩
    ⟨t, p.mono (fun _ => .inl) (fun _ => id) fun _ => .inr, h⟩
  yours := r.yours
  over := r.over

/-- **English:** a caller is never inside the code that it calls, so that's all it takes. -/
theorem Works.returns {α β : Type} [Passed α bits] [Passed β bits] {bytes : List Byte} {x : α} {y : β} {n : Nat} {far : Prop} (w : Works T bytes x y n far)
    (alone : T.text = []) (fits : (Passed.words bits x).length ≤ T.argument.length) (small : n < 2 ^ 31) (whole : Passed.whole bits x ∧ Passed.whole bits y)
    (accepted : T.accepts bytes (Passed.words bits x).length (Passed.words bits y).length) : Returns T bytes x y n := by
  have none_ (a : Address bits) : ¬ T.Runs a := by rw [Target.Runs, alone]; exact Nat.not_lt_zero _
  have go {place back s} (call : Call T bytes place back x s n) : ∃ t, Path T (row place bytes.length) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 n a)
        (fun a => T.Takes place bytes.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 n a → t.2 a = s.2 a) ∧ T.kept s.1 t.1 :=
    let ⟨t, p, h⟩ := w.runs place back s (.of_call call) fun _ => call.outside
    ⟨t, p.mono (fun a h => h.resolve_right (none_ a)) (fun _ => id) fun _ => .inr, h⟩
  refine ⟨fun place back s call => ?_, fun place back s call => ?_, w.yours, w.over, fits, fun place back s call => ?_, small, whole, accepted⟩ <;>
    obtain ⟨t, path, home, holds, rest, kept⟩ := go call
  · exact ⟨t, (path.whole home call.outside).1, home, holds, rest, kept⟩
  · exact (path.whole home call.outside).2.1
  · exact (path.whole home call.outside).2.2

/-- **English:** the claim about a function that starts anywhere in its code, for whoever calls it from in there. If it starts at the first byte, that's `Returns`. -/
structure ComesFrom (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : Entry) (x : α) (y : β) (stack : Nat := 0) : Prop where
  works : Works T code x y stack False
  fits  : (Passed.words bits x).length ≤ T.argument.length
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y

theorem ComesFrom.returns {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat} (h : ComesFrom T code x y stack) (alone : T.text = [])
    (accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length) : Returns T code x y stack := h.works.returns alone h.fits h.small h.whole accepted

/-- A path whose steps are all known: the cores one after the other, and what each step stores. Every store goes to `mine`, and every
step looks only at `mine` and `lent`. -/
theorem follow {s : T.chip.S} (n : Nat) (core : Nat → T.chip.Core) (w : Nat → List (Store bits)) (first : core 0 = s.1)
    (there : ∀ k < n, code (T.pc (core k)))
    (step : ∀ k < n, ∀ m : Mem bits, (∀ a, may mine lent a → m a = put s.2 ((List.range k).flatMap w) a) →
      T.chip.step (core k, m) = some ((core (k + 1), put m (w k)), []) ∧
      (∀ a, T.chip.reads (core k, m) a → may mine lent a) ∧ ∀ a, T.chip.writes (core k, m) a → mine a)
    (inside : ∀ k < n, ∀ v ∈ w k, mine v.1) :
    Path T code mine lent s (core n, put s.2 ((List.range n).flatMap w)) := by
  suffices ∀ k ≤ n, Path T code mine lent s (core k, put s.2 ((List.range k).flatMap w)) from this n (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rw [first]; exact .here
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans (.step ⟨there k hk, ?_, ?_, ?_⟩ ?_ .here)
    · exact Option.isSome_iff_exists.2 ⟨_, (step k hk _ fun _ _ => rfl).1⟩
    · rintro ⟨_, m'⟩ ⟨rfl, same⟩ u es st a ha
      obtain ⟨st', -, only⟩ := step k hk m' fun a ha => (same a ha).symm
      refine ⟨fun h => ha (only a h), ?_⟩
      cases st'.symm.trans st
      exact put_other _ fun v hv e => ha (e ▸ inside k hk v hv)
    · obtain ⟨st, only, -⟩ := step k hk _ fun _ _ => rfl
      refine ⟨fun a _ => only a, ?_⟩
      rintro ⟨_, m'⟩ ⟨rfl, same⟩
      exact .inr ⟨_, _, _, st, (step k hk m' fun a ha => (same a ha).symm).1, rfl, fun a ha => put_same _ (same a ha)⟩
    · rw [List.range_succ, List.flatMap_append, put_append]; simpa using (step k hk _ fun _ _ => rfl).1

end LeanLean.Compile
