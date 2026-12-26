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

/-- **Math:** `for h : i in [a:b] do …` = turnsIn(a, b, …) -/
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

end LeanLean.Compile
