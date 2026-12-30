import LeanLean.Machine.Hardware

/-! # Layer 4: what Safe means -/

namespace LeanLean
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

**English:** however long a safe program runs, memory that nobody handed it stays as it was. Memory that it was only lent counts as not handed. So when the loan is over, whoever lent it has it back
just as it was.

**Goal:** no claim goes by it. But every claim has `Safe` in it, and this is how you can see that it's strong enough for what we want from it.

**If:**
- `safe`: the program is safe.
- `hs`: `s` is a state that it gets to.
- `now`: at the start, nobody handed it the box `a`.
- `ever`: and nobody does later.

**Proof:** the program is safe. That's a list of things that hold in every state it can get to, and this proof takes four from it. `begins`: at the start it owns no more than it was handed. `alone`: a
step writes only to what the program owns. `honest`: after a step it owns only what it owned before or was just given. `allowed`: it's only given what whoever started it allows.
- `Hardware.Reaches.induct`: it's enough to look at one step.
  Why: every state that the program can get to is some number of steps away from the start. So if something is true at the start, and no step can make it false, it's true in all of them. The two
  halves of this proof both go this way.
- `Safe.owns_only`: the program only ever owns boxes that were handed to it, at the start or later.
  Why: at the start, `begins` says so. After a step, `honest` leaves two cases for each box that it owns. Either it owned the box before, and then we know it already. Or it was just given the box, and
  then `allowed` says that this was allowed.
  Math: `∀ a, own s a → handed a ∨ later a` is own(s) ⊆ handed ∪ later
- `next`: so no step changes a box that nobody hands it.
  Why: take a box `a` that isn't handed over, not at the start and not later. If the program owned it in some state, the step before says that somebody handed it over. `alone` says that a step leaves
  every box as it was, if the program doesn't own it.
  Math: `¬ own s a → t.2 a = s.2 a` is a ∉ own(s) ⇒ mem(t)(a) = mem(s)(a)
- `Hardware.LeavesAlone`: so no run changes it.
  Why: at the start, the box holds what it holds at the start. Each step leaves it alone. By the first step of this proof, that's enough for every state.
  Math: `s.2 a = start.2 a` is mem(s)(a) = mem(start)(a)

It's about every machine and every program at once, because nothing in it says which chip it is. Every step is written out by hand, and it needs none of Lean's axioms. That a certain program is safe
is another proof, and `compile_def` makes that one. -/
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

/-- **Math:** let start and start' differ only outside handed ∪ lent. For every s that start can reach there is an s' that start' can reach, with the same core, and the next step of both shows the same
events.

**English:** change memory that nobody handed or lent it, run it again, and it does the same. So it can't tell anyone what was in there. This is for programs that aren't given more later.

**Extra:** keeping secrets isn't part of compiling Lean, and no other proof goes by it. It shows one more thing that you get from `Safe`.

**If:**
- `safe`: the program is safe, and it isn't given anything later.
- `hs`: `s` is a state that the first run gets to.
- `same`: the two starts look the same to the program.

**Proof:** two starts that are the same, except in boxes that weren't handed or lent. A safe program that isn't given anything later. From the list of what safe means, the main one here is `blind`:
from two states that look the same to the program, it either stops in both, or it does the same in both, and what comes out looks the same again.
- `Hardware.LooksSame`: we show a bit more than we need.
  Why: we want to know that both runs do the same. But that alone says too little about a state to get us to the next one. So we show this: for each state of the first run, the second run gets to one
  that looks the same. That means the same registers, and the same bytes in every box that the program may look at.
- `key`: at the start they're the same, and a step keeps them the same.
  Why: the two starts are the same in every box that was handed or lent, and `begins` says that the program owns nothing else yet. They look the same, so by `blind` either both stop or both go on with
  the same events. The first one does go on. So the second one does too, and in every box that the program could look at before, the two are still the same. By `honest`, what it owns now it owned
  before, or it was just given. But this program isn't given anything, says `allowed`. So nothing new is in sight, and the two states still look the same.
  Math: `own t a → own s a` is own(t) ⊆ own(s)
- `Hardware.Reaches.induct`: so every state of the first run has a partner in the second one.
  Why: it's true at the start, and each step keeps it true. That's enough for every state.
- `part 3`: and from there, both do the same next.
  Why: use `blind` once more, on the state and its partner. Either both stop, or both show the same events.

At every moment of the first run, the second one can be at a moment with the same registers and the same next events. This says nothing about how long a step takes, because our machines don't say that
either. -/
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
end LeanLean
