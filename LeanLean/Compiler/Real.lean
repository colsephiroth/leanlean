import LeanLean.Compiler.Chip
import LeanLean.Runtime.Alloc.New

/-! # Layer 5: what's proved for our description of a chip holds on every real one

A real chip does more than our description says, and a program that calls C needs that. Here is why it doesn't matter to a function that's proved: such a
function never uses anything else. It's the same for every kind of chip. `X86/Real.lean` and `Arm/Real.lean` say it for those two. -/

namespace LeanLean.Compile

variable {C : Chip} {R : Calls C} {T T' : Target 64} {code mine lent : Word → Prop}

/-- This computer does what our description of the chip says, and nothing else. `make` is a core for it. -/
structure Exact (K : Speaks C R T) where
  make   : C.Core → T.chip.Core
  get_make : ∀ k, K.get (make k) = k
  known  : ∀ {c m}, (T.chip.step (c, m)).isSome → ∃ i, C.here (K.get c) m = some i
  reads  : ∀ {c m i a}, C.here (K.get c) m = some i → row (C.pc (K.get c)) (C.bytes i).length a ∨ C.loads (K.get c) i a → T.chip.reads (c, m) a
  writes : ∀ {c m i a}, C.here (K.get c) m = some i → C.stores (K.get c) i a → T.chip.writes (c, m) a
  ready  : ∀ c, K.ready c
  args   : T.argument.length = R.args

theorem fine_on {K : Speaks C R T} (E : Exact K) (K' : Speaks C R T') (r : T'.chip.Core) {c : T.chip.Core} {m : Mem 64} (f : Fine T code mine lent (c, m)) :
    Fine T' code mine lent (K'.set r (K.get c), m) := by
  have get : K'.get (K'.set r (K.get c)) = K.get c := K'.get_set ..
  -- Whatever is in the memory that it can't see, it's an instruction that we know.
  have again (m' : Mem 64) (same : ∀ a, may mine lent a → m a = m' a) : ∃ i, C.here (K.get c) m' = some i := by
    rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, -, st, -⟩
    · have := f.goes; rw [no] at this; cases this
    · exact E.known (by rw [st]; rfl)
  have step {m' : Mem 64} {i : C.Instr} (is : C.here (K.get c) m' = some i) := K'.step (c := K'.set r (K.get c)) (m := m') (i := i) (by rw [get]; exact is)
  simp only [get, K'.set_set] at step
  refine ⟨by rw [K'.pc, get, ← K.pc]; exact f.here, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, is⟩ := E.known f.goes
    rw [step is]; rfl
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩ t es st a ha
    obtain ⟨i, is⟩ := again m' same
    cases (step is).symm.trans st
    have := f.alone (c, m') ⟨rfl, same⟩ _ _ (K.step (c := c) is) a ha
    refine ⟨fun w => this.1 (E.writes is ?_), this.2⟩
    have w := K'.writes (by rw [get]; exact is) w
    rwa [get] at w
  · intro a _ h
    obtain ⟨i, is⟩ := E.known f.goes
    have h := K'.reads (by rw [get]; exact is) h
    rw [get] at h
    exact f.blind.1 a f.goes (E.reads is h)
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    obtain ⟨i, is⟩ := E.known f.goes
    obtain ⟨j, js⟩ := again m' same
    rcases f.blind.2 (c, m') ⟨rfl, same⟩ with ⟨no, -⟩ | ⟨t, t', es, st, st', look⟩
    · have := f.goes; rw [no] at this; cases this
    · cases (K.step (c := c) is).symm.trans st
      cases (K.step (c := c) js).symm.trans st'
      have e := congrArg K.get look.1
      rw [K.get_set, K.get_set] at e
      exact .inr ⟨_, _, _, step is, step js, congrArg (K'.set r) e, look.2⟩

theorem path_on {K : Speaks C R T} (E : Exact K) (K' : Speaks C R T') (r : T'.chip.Core) {s t : T.chip.S} (p : Path T code mine lent s t) :
    Path T' code mine lent (K'.set r (K.get s.1), s.2) (K'.set r (K.get t.1), t.2) := by
  induction p with
  | here => exact .here
  | @step s t u f st _ ih =>
    obtain ⟨i, is⟩ := E.known f.goes
    cases (K.step is).symm.trans st
    have go := K'.step (c := K'.set r (K.get s.1)) (m := s.2) (i := i) (by rw [K'.get_set]; exact is)
    simp only [K'.get_set, K'.set_set] at go
    simp only [K.get_set] at ih
    exact .step (fine_on E K' r f) go ih

/-- **English:** the same for a path through some code, from a call to the place that it goes back to. -/
theorem works_on {K : Speaks C R T} (E : Exact K) (K' : Speaks C R T') (none_ : T.text = [] ∧ T.base = 0) (none' : T'.text = [])
    (answer : ∀ (c : T.chip.Core) (c' : T'.chip.Core), K.get c = K'.get c' → ∀ i : Nat, (T.answer[i]?.map (· c) : Option Word) = T'.answer[i]?.map (· c')) (even : ∀ w, K'.even w → K.even w)
    (keeps : ∀ q ∈ K'.keeps, q ∈ K.keeps) {α β : Type} [Passed α] [Passed β] {code : Entry} {x : α} {y : β} {n : Nat} {far : Prop} (w : Works T code x y n far) : Works T' code x y n far := by
  refine ⟨fun place back s call out => ?_, w.yours, w.over⟩
  let c := E.make (K'.get s.1)
  have get : K.get c = K'.get s.1 := E.get_make _
  have back_ : K'.set s.1 (K.get c) = s.1 := by rw [get, K'.set_get]
  have stack (a : Word) : T.Free x c n a ↔ T'.Free x s.1 n a := by unfold Target.Free; rw [K.stack, K'.stack, K.over, K'.over, get]
  have slip (a : Word) : T.slip c a ↔ T'.slip s.1 a := by rw [K.slip, K'.slip, get, Target.Runs, Target.Runs, none_.1, none', or_iff_left none_runs, or_iff_left none_runs]
  have takes : T.Takes = T'.Takes := K.takes.trans K'.takes.symm
  have runs (a : Word) : T.Runs a ↔ T'.Runs a := by rw [Target.Runs, Target.Runs, none_.1, none']; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  have called := (K'.called.1 call.called).1
  have call' : Enters T code place back x (c, s.2) n := by
    refine ⟨fun k hk => (K.code ..).trans ((K'.code ..).symm.trans (call.loaded k hk)), by rw [K.pc, get, ← K'.pc]; exact call.begins, ⟨fun i hi => ?_, call.argument.memory, call.argument.lent⟩,
      K.called.2 ⟨by simp only [get]; exact ⟨called.1, even _ called.2.1, E.ready _⟩, by rw [none_.1, none_.2]; exact .none⟩, fun a h => ?_, fun a h => ?_, fun _ _ => K.there .., K.enough ..⟩
    · have h := call.argument.words i hi
      by_cases few : i < R.args
      · rw [K'.number_reg few] at h
        rw [K.number_reg few, get]; exact h
      · rw [K'.number_mem (by omega)] at h
        rw [K.number_mem (by omega), get]; exact h
    · rw [slip, takes]; exact call.apart a h
    · rw [slip, takes]; exact call.room a ((stack a).1 h)
  obtain ⟨t, path, home, holds, rest, kept⟩ := w.runs place back _ call' out
  have path := path_on E K' s.1 path
  simp only [stack, slip, back_, takes, runs] at path rest
  obtain ⟨⟨sp, same⟩, -⟩ := K.kept.1 kept
  have get' : K'.get (K'.set s.1 (K.get t.1)) = K.get t.1 := K'.get_set ..
  refine ⟨_, path, ?_, ⟨fun i hi => ?_, holds.memory, holds.lent⟩, rest, K'.kept.2 ⟨⟨?_, fun q hq => ?_⟩, K'.ready_set _ called.2.2⟩⟩
  · show T'.pc _ = _
    rw [K'.pc, get', ← K.pc]; exact home
  · exact (answer _ _ get'.symm i).symm.trans (holds.words i hi)
  · rw [get', sp, get]
  · rw [get', same q (keeps q hq), get]

/-- **Math:** if the code comes back from x with y on our chip, then it does on every real chip.

**English:** a function that's proved for our description keeps its promise on a chip that can do more, next to code that does more. It needs no
trust in anything new. So it can be called from the same program as a C function. -/
theorem returns_on {K : Speaks C R T} (E : Exact K) (K' : Speaks C R T') (args : T'.argument.length = R.args) (none_ : T.text = [] ∧ T.base = 0) (none' : T'.text = [])
    (answer : ∀ (c : T.chip.Core) (c' : T'.chip.Core), K.get c = K'.get c' → ∀ i : Nat, (T.answer[i]?.map (· c) : Option Word) = T'.answer[i]?.map (· c')) (even : ∀ w, K'.even w → K.even w)
    (keeps : ∀ q ∈ K'.keeps, q ∈ K.keeps) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n : Nat} (r : Returns T code x y n) :
    Returns T' code x y n :=
  have fits : T'.Fits (Passed.words 64 x).length := r.fits.imp (fun h => by rw [E.args] at h; omega) fun h => ⟨by rw [K'.more]; rfl, h.2⟩
  (works_on E K' none_ none' answer even keeps (.of_returns r)).returns none' fits r.small r.whole (K'.accepts ..)

/-- The same for a function that starts anywhere in its code. -/
theorem comes_on {K : Speaks C R T} (E : Exact K) (K' : Speaks C R T') (args : T'.argument.length = R.args) (none_ : T.text = [] ∧ T.base = 0) (none' : T'.text = [])
    (answer : ∀ (c : T.chip.Core) (c' : T'.chip.Core), K.get c = K'.get c' → ∀ i : Nat, (T.answer[i]?.map (· c) : Option Word) = T'.answer[i]?.map (· c')) (even : ∀ w, K'.even w → K.even w)
    (keeps : ∀ q ∈ K'.keeps, q ∈ K.keeps) {α β : Type} [Passed α] [Passed β] {code : Entry} {x : α} {y : β} {n : Nat} (r : ComesFrom T code x y n) : ComesFrom T' code x y n :=
  have fits : T'.Fits (Passed.words 64 x).length := r.fits.imp (fun h => by rw [E.args] at h; omega) fun h => ⟨by rw [K'.more]; rfl, h.2⟩
  ⟨works_on E K' none_ none' answer even keeps r.works, fits, r.small, r.whole⟩

end LeanLean.Compile
