import LeanLean.Machine.Safe

/-! # Layer 4: many programs at once

The rule for memory is: a piece of it has one writer or any number of readers, never both at once. `Safe` looks at one program at a
time. Here is what the rule is worth when many of them share one memory.
-/

namespace LeanLean
variable {bits : Nat} {Event ι : Type}

/-- **Math:** states are pairs (c, m) with a core cᵢ for every i ∈ ι. A step picks an i, and takes (cᵢ, m) to (cᵢ', m').

**English:** many programs, each with a core of its own, in one memory. They take turns in any order, one step at a time. `ι` is the set of
their names, and there can be any number of them. -/
inductive Together (h : ι → Hardware bits Event) (start : ((i : ι) → (h i).Core) × Mem bits) : ((i : ι) → (h i).Core) × Mem bits → Prop where
  | here : Together h start start
  | next {c c' : (i : ι) → (h i).Core} {m m' : Mem bits} {es : List Event} : Together h start (c, m) → (i : ι) →
      (h i).step (c i, m) = some ((c' i, m'), es) → (∀ j, j ≠ i → c' j = c j) → Together h start (c', m')

/-- **One writer or any number of readers.**

**Math:** let handedᵢ ∩ (handedⱼ ∪ lentⱼ) = ∅ for all i ≠ j. If the programs together reach (c, m), then each i alone reaches (cᵢ, mᵢ), for an mᵢ that agrees with m on lentᵢ and on what i owns.

**English:** start any number of safe programs in one memory. The same memory may be lent to as many of them as you like. But what one of them may write to, nobody else may write to or look at. Then
each one runs just as if it were alone, whatever order they take turns in.

**Extra:** our programs do one thing at a time, so no claim uses it.

**If:**
- `safe`: each of the programs is safe by itself, and none is given anything later.
- `rule`: what one of them was handed, no other one was handed or lent.
- `run`: together, they got from the start to `now`.

**Proof:** each program is safe by itself. The rule: what one was handed, no other one was handed or lent. And a run in which one of them takes a step, then maybe another one, and so on.
- `Hardware.LooksSame`: for each program, keep a second run in mind: the one that it has alone.
  Why: what we show is this. Wherever the programs are together, each one alone gets to a state with the same registers and the same bytes in every box that it may look at. The other boxes may be
  different. It can't see those.
- `here`: at the start, that's true.
  Why: nobody has taken a step yet, so both are the same state.
- `next`: after one more step, it's still true. So it is for any number of steps, in any order.
  Why: it's true at the start, and it doesn't matter who takes the next step.
  - `quiet`: now one of them takes a step. It changes only boxes that it was handed.
    Why: say that it's program `j`. It's safe, and to it this state looks like the one that it has alone. So it writes only to what it owns, and it owns only what it was handed.
    Math: `¬ handed j a → m' a = m a` is a ∉ handed(j) ⇒ m′(a) = m(a)
  - `i = j`: for `j`, the same step happens when it's alone.
    Why: the two states look the same to it, so it does the same in both, and they still look the same afterwards. And it can't look at more boxes than before, because it isn't given any.
  - `¬i = j`: all the others don't notice.
    Why: take another program. The step changed only boxes that `j` was handed. By the rule, this program doesn't own those and wasn't lent them, so it can't look at them. Its registers are its own.
    So nothing that it can see has changed.

Each program gets to exactly the states that it'd get to alone, as far as it can see. So whatever is proved about one of them still holds with all the others around. Every step here is written out by
hand. That the programs take turns, one step at a time, is what this proof assumes about the machine. Real cores don't always do that. -/
theorem side_by_side {h : ι → Hardware bits Event} {handed lent : ι → Address bits → Prop} {done : (i : ι) → (h i).S → Prop}
    {start : ((i : ι) → (h i).Core) × Mem bits} {own : (i : ι) → (h i).S → Address bits → Prop}
    (safe : ∀ i, Safe (h i) (handed i) (lent i) nothing (done i) (start.1 i, start.2) (own i))
    (rule : ∀ i j, i ≠ j → ∀ a, handed i a → ¬ handed j a ∧ ¬ lent j a)
    {now : ((i : ι) → (h i).Core) × Mem bits} (run : Together h start now) (i : ι) :
    ∃ m, (h i).Reaches (start.1 i, start.2) (now.1 i, m) ∧
      (h i).LooksSame (may (own i (now.1 i, m)) (lent i)) (now.1 i, m) (now.1 i, now.2) := by
  induction run generalizing i with
  | here => exact ⟨_, .here, rfl, fun _ _ => rfl⟩
  | @next c c' m m' es _ j step others ih =>
    obtain ⟨mj, rj, look⟩ := ih j
    -- Nobody else can see what `j` has written to.
    have quiet : ∀ a, ¬ handed j a → m' a = m a := fun a ha =>
      ((safe j).alone _ rj _ look _ _ step a fun o => ((safe j).owns_only rj a o).elim ha id).2
    by_cases e : i = j
    · subst e
      rcases ((safe i).blind _ rj).2 _ look with ⟨_, stop⟩ | ⟨⟨u, mu⟩, _, _, step₁, step₂, look'⟩
      · exact absurd (stop.symm.trans step) (by simp)
      · obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using step₂.symm.trans step
        obtain ⟨rfl, look'⟩ := look'
        refine ⟨mu, .next rj step₁, rfl, fun a ha => look' a (ha.imp_left fun ha => ?_)⟩
        rcases (safe i).honest _ _ _ rj step₁ a ha with ⟨ha, _⟩ | ha
        · exact ha
        · exact ((safe i).allowed _ _ _ rj step₁ a ha).elim
    · obtain ⟨mi, ri, look⟩ := ih i
      show ∃ m, (h i).Reaches _ (c' i, m) ∧ (h i).LooksSame (may (own i (c' i, m)) (lent i)) (c' i, m) (c' i, m')
      rw [others i e]
      refine ⟨mi, ri, rfl, fun a ha => (look.2 a ha).trans (quiet a fun hj => ?_).symm⟩
      have := rule j i (Ne.symm e) a hj
      exact ha.elim (fun o => ((safe i).owns_only ri a o).elim this.1 id) this.2

end LeanLean
