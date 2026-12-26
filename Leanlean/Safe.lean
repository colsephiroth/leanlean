import Leanlean.Hardware

/-! # Layer 4: what Safe means -/

namespace Leanlean
variable {bits : Nat} {Event : Type}

/-- No box at all. This is the default for everything that is handed over. -/
def nothing : Address bits → Prop := fun _ => False

/-- What a program may look at: what it owns, and what it was lent. -/
def may (own lent : Address bits → Prop) : Address bits → Prop := fun a => own a ∨ lent a

/-- **English:** the program writes only to memory it was given, looks only at that and at what it was lent, never uses memory after
giving it back, and never does something that has no meaning. It can't claim to own what nobody gave it, and can't hand over what it
doesn't own.

Whoever starts the program picks `handed`, `lent`, `later` and `done`, so read those four in every claim. `own` is up to whoever writes
the proof, and the theorems below show that no choice of it can cheat.

- `handed`: the boxes it gets at the start, to do with as it likes.
- `lent`: the boxes it may only look at. The loan lasts for the whole run, and then it's over. The program's own code belongs here.
- `later`: the boxes it may be given while it runs. Usually `nothing`.
- `done`: which states count as a proper end. -/
structure Safe (h : Hardware bits Event) (handed lent later : Address bits → Prop) (done : h.S → Prop) (start : h.S)
    (own : h.S → Address bits → Prop) : Prop where
  /-- It starts with no more than it was handed. Math: own(start) ⊆ handed -/
  begins : ∀ a, own start a → handed a
  /-- It's properly finished, or it has a next step. -/
  goesOn : ∀ s, h.Reaches start s → done s ∨ (h.step s).isSome
  /-- It writes only to what it owns, whatever is in the memory that it can't see. -/
  alone : ∀ s, h.Reaches start s → ∀ s', h.LooksSame (may (own s) lent) s s' → h.LeavesAlone (own s) s'
  /-- It looks only at what it owns and what it was lent. -/
  blind : ∀ s, h.Reaches start s → h.LooksOnlyAt (may (own s) lent) s
  /-- It hands over only what it owns. Math: gave ⊆ own(s) -/
  inside : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.gaveAway es a → own s a
  /-- It owns what it had, minus what it gave away, plus what it was given. Math: own(t) ⊆ (own(s) ∖ gave) ∪ given -/
  honest : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, own t a → (own s a ∧ ¬ h.gaveAway es a) ∨ h.given es a
  /-- It's given only what whoever started it allowed. Math: given ⊆ later -/
  allowed : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.given es a → later a

namespace Safe
variable {h : Hardware bits Event} {handed lent later : Address bits → Prop} {done : h.S → Prop} {start : h.S}
  {own : h.S → Address bits → Prop}

/-- Whatever a safe program owns was handed over by whoever started it. -/
theorem owns_only (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s) :
    ∀ a, own s a → handed a ∨ later a := by
  refine hs.induct (motive := fun s => ∀ a, own s a → handed a ∨ later a) ?_ ?_
  · exact fun a ha => .inl (safe.begins a ha)
  · intro s t es hs step ih a ha
    rcases safe.honest _ _ _ hs step a ha with ⟨ha, _⟩ | ha
    · exact ih a ha
    · exact .inr (safe.allowed _ _ _ hs step a ha)

/-- **Math:** for every s that start can reach and every a ∉ handed ∪ later: mem(s)(a) = mem(start)(a)

**English:** however long a safe program runs, memory that nobody handed it stays as it was. Memory that it was only lent counts as not
handed. So when the loan is over, whoever lent it has it back just as it was. -/
theorem never_damages (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s) (a : Address bits)
    (now : ¬ handed a) (ever : ¬ later a) : s.2 a = start.2 a := by
  refine hs.induct (motive := fun s => s.2 a = start.2 a) rfl ?_
  · intro s t es hs step ih
    rw [← ih]
    exact (safe.alone _ hs _ ⟨rfl, fun _ _ => rfl⟩ _ _ step a fun ha => (safe.owns_only hs a ha).elim now ever).2

/-- **Math:** for every step from an s that start can reach, writes(s) ⊆ handed ∪ later

**English:** it never even writes there. Putting back the byte that was there already isn't allowed either: somebody else may be looking at
that memory at the same time, or it may be a device. -/
theorem never_writes (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s)
    (goes : (h.step s).isSome) (a : Address bits) (writes : h.writes s a) : handed a ∨ later a := by
  obtain ⟨⟨t, es⟩, step⟩ := Option.isSome_iff_exists.1 goes
  refine safe.owns_only hs a (Classical.byContradiction fun no => ?_)
  exact (safe.alone _ hs _ ⟨rfl, fun _ _ => rfl⟩ _ _ step a no).1 writes

/-- **Math:** let start and start' differ only outside handed ∪ lent. For every s that start can reach there is an s' that start' can
reach, with the same core, and the next step of both shows the same events.

**English:** change memory that nobody handed or lent it, run it again, and it does the same. So it can't tell anyone what was in there.
This is for programs that aren't given more later. -/
theorem never_tells (safe : Safe h handed lent nothing done start own) {s : h.S} (hs : h.Reaches start s) (start' : h.S)
    (same : h.LooksSame (may handed lent) start start') :
    ∃ s', h.Reaches start' s' ∧ s'.1 = s.1 ∧ (h.step s').map (·.2) = (h.step s).map (·.2) := by
  have key : ∃ s', h.Reaches start' s' ∧ h.LooksSame (may (own s) lent) s s' := by
    refine hs.induct (motive := fun s => ∃ s', h.Reaches start' s' ∧ h.LooksSame (may (own s) lent) s s') ?_ ?_
    · exact ⟨start', .here, same.1, fun a ha => same.2 a (ha.imp_left (safe.begins a))⟩
    · intro s t es hs step ih
      obtain ⟨s', hs', look⟩ := ih
      rcases (safe.blind s hs).2 s' look with ⟨stop, _⟩ | ⟨u, u', es', step₁, step₂, look'⟩
      · exact absurd (step.symm.trans stop) (by simp)
      · obtain ⟨rfl, rfl⟩ : t = u ∧ es = es' := by simpa using step.symm.trans step₁
        refine ⟨u', .next hs' step₂, look'.1, fun a ha => look'.2 a (ha.imp_left fun ha => ?_)⟩
        rcases safe.honest s t es hs step a ha with ⟨ha, _⟩ | ha
        · exact ha
        · exact (safe.allowed s t es hs step a ha).elim
  obtain ⟨s', hs', look⟩ := key
  refine ⟨s', hs', look.1.symm, ?_⟩
  rcases (safe.blind s hs).2 s' look with ⟨e, e'⟩ | ⟨_, _, _, e, e', _⟩ <;> simp [e, e']

end Safe
end Leanlean
