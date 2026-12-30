/-! # Layer 5: `for` is a function that calls itself

Lean's `for i in [a:b] do …` goes through the numbers from `a` on, one after the other, up to but not including `b`. This file says the same thing with a function that calls
itself, because that's what the compiler knows how to compile. `for_is_turns` proves that it's the same. Nothing here is about machine code. -/

namespace LeanLean.Compile

/-- The rest of a loop, from `i` on, with what it has by now. `turn` is what the loop does in one turn: it says if the loop goes on, and what it has then. -/
def turns {β : Type} (stop : Nat) (turn : Nat → β → ForInStep β) (i : Nat) (now : β) : β :=
  if i < stop then match turn i now with | .done now => now | .yield now => turns stop turn (i + 1) now else now
termination_by stop - i

/-- The same for a loop that knows where `i` is: `for h : i in [a:b] do …`. -/
def turnsIn {β : Type} (start stop : Nat) (turn : (i : Nat) → start ≤ i ∧ i < stop → β → ForInStep β) (i : Nat) (from_ : start ≤ i) (now : β) : β :=
  if h : i < stop then match turn i ⟨from_, h⟩ now with
    | .done now => now
    | .yield now => turnsIn start stop turn (i + 1) (Nat.le_succ_of_le from_) now
  else now
termination_by stop - i

/-- Going through a list of numbers that come one after the other. -/
theorem list_turns {β : Type} (start stop : Nat) (turn : (i : Nat) → start ≤ i ∧ i < stop → β → ForInStep β) (n i : Nat) (from_ : start ≤ i) (now : β) (left : i + n = max i stop)
    (l : List Nat) (is : l = List.range' i n) (inside : ∀ a ∈ l, start ≤ a ∧ a < stop) :
    (forIn' (m := Id) l now fun a h r => (turn a (inside a h) r : Id (ForInStep β))) = turnsIn start stop turn i from_ now := by
  induction n generalizing i now l with
  | zero => subst is; rw [turnsIn, dite_eq_right (by omega)]; rfl
  | succ n ih =>
    have h : i < stop := by omega
    cases l with
    | nil => simp [List.range'] at is
    | cons a l =>
      obtain ⟨rfl, is⟩ := List.cons.inj is
      rw [turnsIn, dite_eq_left h, List.forIn'_cons]
      show (match turn a ⟨from_, h⟩ now with | .done now => now | .yield now => (forIn' (m := Id) l now _ : Id β)) = _
      cases turn a ⟨from_, h⟩ now with
      | done => rfl
      | yield now => exact ih (a + 1) (Nat.le_succ_of_le from_) now (by omega) l is fun a h => inside a (.tail _ h)

/-- **Math:** `for h : i in [a:b] do …` = turnsIn(a, b, …)

**English:** a `for` loop is the same as a function that does one turn and then calls itself for the rest.

**Goal:** our proof is only about functions that call themselves, and people wrote Lean's source with `for`. This does it for loops that count, and others like it do it for lists and arrays.

**Proof:** how Lean says what a `for` loop is: it makes the list of numbers `a`, `a + 1`, …, and goes through that.
- `size`: there are `stop - start` numbers in that list.
  Why: it goes up by one each time.
- `end`: swap the loop for one over a list.
  Why: Lean's own library has the theorem that a `for` over a range goes through the list of its numbers.
- `Compile.list_turns`: the two do the same for a list of any length.
  Why: it's true for none left, and if it's true for some number left, it's true for one more.
  - `zero`: count how many numbers are left. If none are left, both stop.
    Why: the list is empty, and `turnsIn` sees that `i` isn't below the end any more. Both give what they have by now.
  - `succ`: if there's one more, both do the same turn.
    Why: the first number of the list is `i`. If the turn says stop, both stop with the same. If it says go on, both go on with the rest, and that's one number shorter.

The compiler only has to know functions that call themselves. A `for` becomes one of those, and nothing about it has to be trusted. -/
theorem for_in_is_turns {β : Type} (start stop : Nat) (init : β) (turn : (i : Nat) → i ∈ [start:stop] → β → Id (ForInStep β)) :
    (forIn' (m := Id) [start:stop] init turn) = turnsIn start stop (fun i h => turn i ⟨h.1, h.2, Nat.mod_one _⟩) start (Nat.le_refl _) init := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have size : [start:stop].size = stop - start := by simp [Std.Legacy.Range.size]
  exact list_turns start stop (fun i h => turn i ⟨h.1, h.2, Nat.mod_one _⟩) _ start (Nat.le_refl _) init (by rw [size]; omega) _ rfl
    fun a h => by have := List.mem_range'_1.1 h; rw [size] at this; omega

theorem rco_is_range' (a b n : Nat) (h : n = b - a) : (a...b).toList = List.range' a n := by
  induction n generalizing a with
  | zero => rw [Nat.toList_rco_eq_ite, ite_eq_right (by omega)]; rfl
  | succ n ih => rw [Nat.toList_rco_eq_ite, ite_eq_left (by omega), ih (a + 1) (by omega)]; rfl

/-- The same for the other way to write it, `a...b`. -/
theorem for_in_is_turns' {β : Type} (start stop : Nat) (init : β) (turn : (i : Nat) → i ∈ (start...stop) → β → Id (ForInStep β)) :
    (forIn' (m := Id) (start...stop) init turn) = turnsIn start stop (fun i h => turn i ⟨h.1, h.2⟩) start (Nat.le_refl _) init := by
  rw [Std.Rco.forIn'_eq_forIn'_toList]
  exact list_turns start stop (fun i h => turn i ⟨h.1, h.2⟩) (stop - start) start (Nat.le_refl _) init (by omega) _ (rco_is_range' _ _ _ rfl)
    fun a h => Std.Rco.mem_toList_iff_mem.1 h

/-- If a turn doesn't care where `i` is, neither does the loop. -/
theorem turnsIn_plain {β : Type} (start stop : Nat) (turn : Nat → β → ForInStep β) (i : Nat) (from_ : start ≤ i) (now : β) :
    turnsIn start stop (fun i _ => turn i) i from_ now = turns stop turn i now := by
  fun_induction turns stop turn i now <;> rw [turnsIn] <;> simp_all
  intro h; omega

theorem for_is_turns {β : Type} (start stop : Nat) (init : β) (turn : Nat → β → Id (ForInStep β)) :
    (forIn' (m := Id) [start:stop] init fun i _ => turn i) = turns stop turn start init :=
  (for_in_is_turns start stop init fun i _ => turn i).trans (turnsIn_plain start stop turn ..)
theorem for_is_turns' {β : Type} (start stop : Nat) (init : β) (turn : Nat → β → Id (ForInStep β)) :
    (forIn' (m := Id) (start...stop) init fun i _ => turn i) = turns stop turn start init :=
  (for_in_is_turns' start stop init fun i _ => turn i).trans (turnsIn_plain start stop turn ..)

/-! ## Going through an array

`for x in xs do …`, and what else Lean has for that, is a loop that knows where `i` is, and `x` is `xs[i]`. Lean's own loop starts with how many are left, so there's a bit to prove. -/

private theorem array_turns {α β : Type} (xs : Array α) (f : (a : α) → a ∈ xs → β → Id (ForInStep β)) (n : Nat) (now : β) (h : n ≤ xs.size) :
    Array.forIn'.loop (m := Id) xs f n h now = turnsIn 0 xs.size (fun i h => f (xs.getInternal i h.2) (Array.getElem_mem h.2)) (xs.size - n) (Nat.zero_le _) now := by
  induction n generalizing now with
  | zero => rw [turnsIn, dite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [turnsIn, dite_eq_left (by omega)]
    simp only [Array.forIn'.loop]
    have e : xs.size - 1 - n = xs.size - (n + 1) := by omega
    simp only [e]
    show (match (f _ _ now : ForInStep β) with | .done b => b | .yield b => Array.forIn'.loop (m := Id) xs f n _ b) = _
    split <;> rename_i b hb <;> rw [show f (xs.getInternal (xs.size - (n + 1)) _) _ now = _ from hb]
    rw [ih]; congr 1; omega

/-- **Math:** going through xs is the same as: for i in [0, size(xs)), do it with xs[i]

**English:** `for x in xs do …` is `for h : i in [0:xs.size] do …`, with `xs[i]` in the place of `x`.

**Goal:** going through an array with `for x in xs` is one of the most common loops in Lean's source. In a function that only looks, this makes it one that counts, and the compiler can do those.

**Proof:** how Lean itself goes through an array. It counts how many things are left, and starts with all of them.
- `Compile.for_in_is_turns`: turn the loop that counts into a function that calls itself.
  Why: that's proved under Loops, for any loop that counts.
- `array_turns`: say how many things are left, and show that the two loops do the same from there on.
  Why: it's true for nothing left, and if it's true for some number left, it's true for one more. So they're the same for an array of any size.
  - `zero`: if nothing's left, both stop.
    Why: Lean's loop is at 0. The other one is at the end of the array, because the place is always the size minus what's left. Both give what they have by now.
  - `succ`: if something's left, both look at the same thing, and then both do the same.
    Why: Lean's loop takes the one at the size minus what's left. That's `i`. If the turn says stop, both stop with that. If it says go on, both have one less to go.
- `end`: at the start, all of the things are left.
  Why: Lean's loop starts there, and the other one starts at `xs.size - xs.size`, and that's 0.

The compiler only has to know how to count and how to look at `xs[i]`. The place `i` is always inside the array, and that's part of the same proof, so there's nothing to check when the code runs. -/
theorem for_in_array {α β : Type} (xs : Array α) (init : β) (f : (a : α) → a ∈ xs → β → Id (ForInStep β)) :
    (forIn' (m := Id) xs init f) = forIn' (m := Id) [0:xs.size] init fun i (h : i ∈ [0:xs.size]) now => f (xs.getInternal i h.2.1) (Array.getElem_mem h.2.1) now := by
  rw [for_in_is_turns]
  exact (array_turns xs f xs.size init (Nat.le_refl _)).trans (by simp only [Nat.sub_self])

private theorem bytes_turns {β : Type} (b : ByteArray) (f : UInt8 → β → Id (ForInStep β)) (n : Nat) (now : β) (h : n ≤ b.size) :
    ByteArray.forIn.loop (m := Id) b f n h now = turnsIn 0 b.size (fun i h => f (b.get i h.2)) (b.size - n) (Nat.zero_le _) now := by
  induction n generalizing now with
  | zero => rw [turnsIn, dite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [turnsIn, dite_eq_left (by omega)]
    simp only [ByteArray.forIn.loop]
    have e : b.size - 1 - n = b.size - (n + 1) := by omega
    simp only [e]
    show (match (f _ now : ForInStep β) with | .done b => b | .yield now => ByteArray.forIn.loop (m := Id) b f n _ now) = _
    split <;> rename_i x hb <;> rw [show f (b.get (b.size - (n + 1)) _) now = _ from hb]
    rw [ih]; congr 1; omega

theorem for_in_bytes {β : Type} (b : ByteArray) (init : β) (f : UInt8 → β → Id (ForInStep β)) :
    (forIn (m := Id) b init f) = forIn' (m := Id) [0:b.size] init fun i (h : i ∈ [0:b.size]) now => f (b.get i h.2.1) now := by
  rw [for_in_is_turns]
  exact (bytes_turns b f b.size init (Nat.le_refl _)).trans (by simp only [Nat.sub_self])

theorem foldl_is_for {α β : Type} (f : β → α → β) (init : β) (xs : Array α) :
    xs.foldl f init = forIn' (m := Id) [0:xs.size] init fun i (h : i ∈ [0:xs.size]) now => (ForInStep.yield (f now (xs.getInternal i h.2.1)) : Id _) := by
  rw [← for_in_array xs init fun a _ now => (ForInStep.yield (f now a) : Id _)]
  have := Array.idRun_forIn_yield_eq_foldl (xs := xs) (f := fun a b => pure (f b a)) (init := init)
  exact this.symm

private theorem any_list {α : Type} (p : α → Bool) : ∀ l : List α, forIn (m := Id) l false (fun a _ => if p a then .done true else .yield false) = l.any p
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons, List.any_cons]
    cases h : p a
    · simp; exact any_list p l
    · simp; rfl
theorem any_is_for {α : Type} (p : α → Bool) (xs : Array α) :
    xs.any p = forIn' (m := Id) [0:xs.size] false fun i (h : i ∈ [0:xs.size]) _ => ((if p (xs.getInternal i h.2.1) then .done true else .yield false : ForInStep Bool) : Id _) := by
  rw [← for_in_array xs false fun a _ _ => ((if p a then .done true else .yield false : ForInStep Bool) : Id _)]
  show _ = forIn (m := Id) xs false fun a _ => _
  rw [← Array.any_toList, ← Array.forIn_toList]
  exact (any_list p _).symm
private theorem all_list {α : Type} (p : α → Bool) : ∀ l : List α, forIn (m := Id) l true (fun a _ => if p a then .yield true else .done false) = l.all p
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons, List.all_cons]
    cases h : p a
    · simp; rfl
    · simp; exact all_list p l
theorem all_is_for {α : Type} (p : α → Bool) (xs : Array α) :
    xs.all p = forIn' (m := Id) [0:xs.size] true fun i (h : i ∈ [0:xs.size]) _ => ((if p (xs.getInternal i h.2.1) then .yield true else .done false : ForInStep Bool) : Id _) := by
  rw [← for_in_array xs true fun a _ _ => ((if p a then .yield true else .done false : ForInStep Bool) : Id _)]
  show _ = forIn (m := Id) xs true fun a _ => _
  rw [← Array.all_toList, ← Array.forIn_toList]
  exact (all_list p _).symm
end LeanLean.Compile
