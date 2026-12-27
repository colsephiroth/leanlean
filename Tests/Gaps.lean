import Tests.Safety

/-! What the first sketch of `Safe` let through, and what today's version still does. -/

namespace Tests
open LeanLean

/-- To check every state that `a` can reach, check `a`, and then every state that its next step can reach. -/
theorem each_state {Event : Type} {h : Hardware 64 Event} {a : h.S} {P : h.S → Prop} (now : P a)
    (next : ∀ t es, h.step a = some (t, es) → ∀ s, h.Reaches t s → P s) : ∀ s, h.Reaches a s → P s := by
  intro s hs
  have : s = a ∨ ∃ t es, h.step a = some (t, es) ∧ h.Reaches t s := by
    refine hs.induct (motive := fun s => s = a ∨ ∃ t es, h.step a = some (t, es) ∧ h.Reaches t s) (.inl rfl) ?_
    rintro s t es - step (rfl | ⟨u, es', first, hs⟩)
    · exact .inr ⟨t, es, step, .here⟩
    · exact .inr ⟨u, es', first, .next hs step⟩
  rcases this with rfl | ⟨t, es, step, hs⟩
  · exact now
  · exact next t es step s hs

/-! ## The first sketch -/

/-- `Safe` as it was first written on the design page. -/
structure SketchSafe {Event : Type} (h : Hardware 64 Event) (handed : Word → Prop) (done : h.S → Prop) (start : h.S)
    (own : h.S → Word → Prop) : Prop where
  begins : ∀ a, own start a → handed a
  goesOn : ∀ s, h.Reaches start s → done s ∨ (h.step s).isSome
  alone  : ∀ s, h.Reaches start s → ∀ t es, h.step s = some (t, es) → ∀ a, ¬ own s a → t.2 a = s.2 a
  honest : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, own t a → (own s a ∧ ¬ h.gaveAway es a) ∨ h.given es a

def PassedTheSketch (prog : List Instr) : Prop := ∃ own, SketchSafe toy boxZero finished (start prog) own

/-- What the sketch asks of a single state. -/
def SketchAt (own : toy.S → Word → Prop) (s : toy.S) : Prop :=
  (finished s ∨ (toy.step s).isSome) ∧ ∀ t es, toy.step s = some (t, es) → ∀ a,
    (¬ own s a → t.2 a = s.2 a) ∧ (own t a → (own s a ∧ ¬ toy.gaveAway es a) ∨ toy.given es a)

theorem passed {prog : List Instr} (own : toy.S → Word → Prop) (begins : ∀ a, own (start prog) a → boxZero a)
    (all : ∀ s, toy.Reaches (start prog) s → SketchAt own s) : PassedTheSketch prog :=
  ⟨own, begins, fun s hs => (all s hs).1, fun s hs t es step a => ((all s hs).2 t es step a).1,
    fun s t es hs step a => ((all s hs).2 t es step a).2⟩

/-- Reading somebody else's memory and showing it to the world. -/
theorem sketch_reads_a_secret : PassedTheSketch [.load 1, .say] := by
  refine passed (fun _ => boxZero) (fun _ h => h) (each_state ⟨.inr rfl, ?_⟩ ?_)
  · intro t es step a; cases step; exact ⟨fun _ => rfl, fun mine => .inl ⟨mine, by simp [Hardware.gaveAway]⟩⟩
  intro t es step; cases step; refine each_state ⟨.inr rfl, ?_⟩ ?_
  · intro t es step a; cases step; exact ⟨fun _ => rfl, fun mine => .inl ⟨mine, by simp [toy, Hardware.gaveAway]⟩⟩
  intro t es step; cases step; exact each_state ⟨.inl rfl, nofun⟩ nofun

/-- Giving away what isn't yours. -/
theorem sketch_gives_what_it_lacks : PassedTheSketch [.give 1] := by
  refine passed (fun _ => boxZero) (fun _ h => h) (each_state ⟨.inr rfl, ?_⟩ ?_)
  · intro t es step a; cases step
    exact ⟨fun _ => rfl, fun (e : a = 0) => .inl ⟨e, by simp [toy, Hardware.gaveAway, e]⟩⟩
  intro t es step; cases step; exact each_state ⟨.inl rfl, nofun⟩ nofun

/-- Using somebody else's device. -/
theorem sketch_uses_a_foreign_device : PassedTheSketch [.use 1] := by
  refine passed (fun _ => boxZero) (fun _ h => h) (each_state ⟨.inr rfl, ?_⟩ ?_)
  · intro t es step a; cases step; exact ⟨fun _ => rfl, fun mine => .inl ⟨mine, by simp [toy, Hardware.gaveAway]⟩⟩
  intro t es step; cases step; exact each_state ⟨.inl rfl, nofun⟩ nofun

/-- Saying "somebody gave me this", and then writing there. -/
theorem sketch_claims_a_gift : PassedTheSketch [.get 1, .store 1] := by
  refine passed (fun s a => a = 1 ∧ s.1.1.length < 2) (fun a h => by simp [start] at h)
    (each_state ⟨.inr rfl, ?_⟩ ?_)
  · intro t es step a; cases step; simp [toy, Hardware.gaveAway, Hardware.given, start, eq_comm]
  intro t es step; cases step; refine each_state ⟨.inr rfl, ?_⟩ ?_
  · intro t es step a; cases step; simp [Hardware.gaveAway]; grind
  intro t es step; cases step; exact each_state ⟨.inl rfl, nofun⟩ nofun

/-! ## What still gets through

If whoever starts a program says that it may be given box 0 again later, the program can give box 0 away and then report, all
by itself, that it got it back. `Safe` looks at one program at a time, so it can't ask the other side whether that's true.
Closing this takes a rule about two programs together: every box that one of them gets is a box that the other one gives in
that same step. With `later := nothing` the gap isn't there. -/

theorem still_lies_about_getting_it_back : CanBeSafe [.give 0, .get 0, .store 0] (later := boxZero) := by
  let own : toy.S → Word → Prop := fun s a => a = 0 ∧ s.1.1.length ≠ 2
  have all : ∀ s, toy.Reaches (start [.give 0, .get 0, .store 0]) s →
      (finished s ∨ (toy.step s).isSome) ∧ (∀ s', toy.LooksSame (may (own s) boxTwo) s s' → toy.LeavesAlone (own s) s') ∧
      toy.LooksOnlyAt (may (own s) boxTwo) s ∧
      ∀ t es, toy.step s = some (t, es) → ∀ a, (toy.gaveAway es a → own s a) ∧
        (own t a → (own s a ∧ ¬ toy.gaveAway es a) ∨ toy.given es a) ∧ (toy.given es a → boxZero a) := by
    refine each_state ⟨.inr rfl, ?_, ?_, ?_⟩ ?_
    · rintro ⟨_, m⟩ ⟨rfl, -⟩ t es step a ha; cases step; exact ⟨id, rfl⟩
    · refine ⟨fun a _ h => h.elim, ?_⟩; rintro ⟨c, m⟩ ⟨rfl, same⟩; exact .inr ⟨_, _, _, rfl, rfl, rfl, same⟩
    · intro t es step a; cases step
      simp [own, toy, start, Hardware.gaveAway, Hardware.given]; exact Eq.symm
    intro t es step; cases step; refine each_state ⟨.inr rfl, ?_, ?_, ?_⟩ ?_
    · rintro ⟨_, m⟩ ⟨rfl, -⟩ t es step a ha; cases step; exact ⟨id, rfl⟩
    · refine ⟨fun a _ h => h.elim, ?_⟩; rintro ⟨c, m⟩ ⟨rfl, same⟩; exact .inr ⟨_, _, _, rfl, rfl, rfl, same⟩
    · intro t es step a; cases step
      simp [own, toy, boxZero, Hardware.gaveAway, Hardware.given]; exact ⟨Eq.symm, Eq.symm⟩
    intro t es step; cases step; refine each_state ⟨.inr rfl, ?_, ?_, ?_⟩ ?_
    · rintro ⟨_, m⟩ ⟨rfl, -⟩ t es step a ha; cases step
      exact ⟨fun (e : a = 0) => ha ⟨e, by simp⟩, ite_eq_right fun (e : a = 0) => ha ⟨e, by simp⟩⟩
    · refine ⟨fun a _ h => h.elim, ?_⟩; rintro ⟨c, m⟩ ⟨rfl, same⟩
      exact .inr ⟨_, _, _, rfl, rfl, rfl, fun a ha => by dsimp only; rw [show m a = 0 from (same a ha).symm]⟩
    · intro t es step a; cases step
      simp [own, Hardware.gaveAway, Hardware.given]
    intro t es step; cases step
    exact each_state ⟨.inl rfl, by rintro ⟨_, m⟩ ⟨rfl, -⟩; nofun, ⟨nofun, fun s' look => by
      obtain ⟨c, m⟩ := s'; obtain ⟨rfl, _⟩ := look; exact .inl ⟨rfl, rfl⟩⟩, nofun⟩ nofun
  exact ⟨own, fun a h => h.1, fun s hs => (all s hs).1, fun s hs => (all s hs).2.1, fun s hs => (all s hs).2.2.1,
    fun s t es hs step a => ((all s hs).2.2.2 t es step a).1,
    fun s t es hs step a => ((all s hs).2.2.2 t es step a).2.1,
    fun s t es hs step a => ((all s hs).2.2.2 t es step a).2.2⟩

/-- `done` is part of the claim. If it says that every state is a proper end, then running into garbage counts as one. -/
theorem anything_can_count_as_done : ∃ own, Safe toy boxZero nothing nothing (fun _ => True) (start [.garbage]) own := by
  have only : ∀ s, toy.Reaches (start [.garbage]) s → s = start [.garbage] := each_state rfl nofun
  refine ⟨fun _ => boxZero, fun _ h => h, fun _ _ => .inl trivial, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s hs ⟨c, m⟩ ⟨e, _⟩ t es step; cases only s hs; cases e; cases step
  · rintro s hs; cases only s hs
    refine ⟨nofun, ?_⟩; rintro ⟨c, m⟩ ⟨e, _⟩; cases e; exact .inl ⟨rfl, rfl⟩
  all_goals intro s t es hs step; cases only s hs; cases step

end Tests
theorem Tests.wrong : 1 + 1 = 3 := Tests.fake.elim
