import Leanlean.Hardware

/-! # Layer 4: what Safe means -/

namespace Leanlean
variable {Event : Type}

/-- No box at all. This is the default for everything that is handed over. -/
def nothing : Word → Prop := fun _ => False

/-- **English:** the program uses only memory it was given, never uses memory after giving it back, and never does something
that has no meaning. It can't claim to own what nobody gave it, and can't hand over what it doesn't own.

Whoever starts the program picks `handed`, `later` and `done`, so read those three in every claim. `own` is up to whoever
writes the proof, and the two theorems below show that no choice of it can cheat.

- `handed`: the boxes it gets at the start.
- `later`: the boxes it may be given while it runs. Usually `nothing`.
- `done`: which states count as a proper end. -/
structure Safe (h : Hardware Event) (handed later : Word → Prop) (done : h.S → Prop) (start : h.S)
    (own : h.S → Word → Prop) : Prop where
  /-- It starts with no more than it was handed. Math: own(start) ⊆ handed -/
  begins : ∀ a, own start a → handed a
  /-- It's properly finished, or it has a next step. -/
  goesOn : ∀ s, h.Reaches start s → done s ∨ (h.step s).isSome
  /-- It changes only what it owns. -/
  alone : ∀ s, h.Reaches start s → h.LeavesAlone (own s) s
  /-- It looks only at what it owns. -/
  blind : ∀ s, h.Reaches start s → h.LooksOnlyAt (own s) s
  /-- It hands over, and uses devices at, only addresses it owns. Math: gave ∪ touched ⊆ own(s) -/
  inside : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, h.gaveAway es a ∨ h.touched es a → own s a
  /-- It owns what it had, minus what it gave away, plus what it was given. Math: own(t) ⊆ (own(s) ∖ gave) ∪ given -/
  honest : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, own t a → (own s a ∧ ¬ h.gaveAway es a) ∨ h.given es a
  /-- It's given only what whoever started it allowed. Math: given ⊆ later -/
  allowed : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.given es a → later a

namespace Safe
variable {h : Hardware Event} {handed later : Word → Prop} {done : h.S → Prop} {start : h.S}
  {own : h.S → Word → Prop}

/-- Whatever a safe program owns was handed over by whoever started it. -/
theorem owns_only (safe : Safe h handed later done start own) {s : h.S} (hs : h.Reaches start s) :
    ∀ a, own s a → handed a ∨ later a := by
  refine hs.induct (motive := fun s => ∀ a, own s a → handed a ∨ later a) ?_ ?_
  · exact fun a ha => .inl (safe.begins a ha)
  · intro s t es hs step ih a ha
    rcases safe.honest _ _ _ hs step a ha with ⟨ha, _⟩ | ha
    · exact ih a ha
    · exact .inr (safe.allowed _ _ _ hs step a ha)

/-- **Math:** for every s that start can reach and every a ∉ handed ∪ later: mem(s)(a) = mem(start)(a)

**English:** however long a safe program runs, memory that nobody handed it stays as it was. -/
theorem never_damages (safe : Safe h handed later done start own) {s : h.S} (hs : h.Reaches start s) (a : Word)
    (now : ¬ handed a) (ever : ¬ later a) : s.2 a = start.2 a := by
  refine hs.induct (motive := fun s => s.2 a = start.2 a) rfl ?_
  · intro s t es hs step ih
    rw [← ih]
    exact safe.alone _ hs _ _ step a fun ha => (safe.owns_only hs a ha).elim now ever

/-- **Math:** let start and start' differ only outside handed. For every s that start can reach there is an s' that start' can
reach, with the same core, and the next step of both shows the same events.

**English:** change memory that nobody handed it, run it again, and it does the same. So it can't tell anyone what was in
there. This is for programs that aren't given more later. -/
theorem never_tells (safe : Safe h handed nothing done start own) {s : h.S} (hs : h.Reaches start s) (start' : h.S)
    (same : h.LooksSame handed start start') :
    ∃ s', h.Reaches start' s' ∧ s'.1 = s.1 ∧ (h.step s').map (·.2) = (h.step s).map (·.2) := by
  have key : ∃ s', h.Reaches start' s' ∧ h.LooksSame (own s) s s' := by
    refine hs.induct (motive := fun s => ∃ s', h.Reaches start' s' ∧ h.LooksSame (own s) s s') ?_ ?_
    · exact ⟨start', .here, same.1, fun a ha => same.2 a (safe.begins a ha)⟩
    · intro s t es hs step ih
      obtain ⟨s', hs', look⟩ := ih
      rcases safe.blind s hs s' look with ⟨stop, _⟩ | ⟨u, u', es', step₁, step₂, look'⟩
      · exact absurd (step.symm.trans stop) (by simp)
      · obtain ⟨rfl, rfl⟩ : t = u ∧ es = es' := by simpa using step.symm.trans step₁
        refine ⟨u', .next hs' step₂, look'.1, fun a ha => look'.2 a ?_⟩
        rcases safe.honest s t es hs step a ha with ⟨ha, _⟩ | ha
        · exact ha
        · exact (safe.allowed s t es hs step a ha).elim
  obtain ⟨s', hs', look⟩ := key
  refine ⟨s', hs', look.1.symm, ?_⟩
  rcases safe.blind s hs s' look with ⟨e, e'⟩ | ⟨_, _, _, e, e', _⟩ <;> simp [e, e']

end Safe
end Leanlean
