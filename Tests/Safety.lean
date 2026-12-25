import Tests.Toy

/-! Does `Safe` let the right programs through, and stop the wrong ones?

Each wrong program below does one kind of damage. "Not safe" always means: whatever the proof claims that it owns. -/

namespace Tests
open Leanlean

/-! ## Programs that are safe -/

/-- What a program may do with the boxes it owns, if it hands nothing over. -/
def Fine (mine : Word → Prop) : Instr → Prop
  | .load a | .store a | .use a => mine a
  | .say => True
  | .give _ | .get _ | .garbage => False

/-- A program that sticks to its own boxes is safe. -/
theorem sticks_to_its_own (prog : List Instr) (fine : ∀ i ∈ prog, Fine boxZero i) : CanBeSafe prog := by
  refine ⟨fun _ => boxZero, ?_⟩
  have key : ∀ s, toy.Reaches (start prog) s → ∀ i ∈ s.1.1, Fine boxZero i := by
    intro s hs
    refine hs.induct (motive := fun s : toy.S => ∀ i ∈ s.1.1, Fine boxZero i) fine ?_
    rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es - step ih
    · cases step
    · cases i <;> cases step <;> exact fun i hi => ih i (.tail _ hi)
  constructor
  · exact fun _ h => h
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs
    · exact .inl rfl
    · cases i <;> first | exact .inr rfl | exact (key _ hs .garbage (.head _)).elim
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs t es step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> first | rfl | exact ite_eq_right fun (e : a = _) => ha (e ▸ mine)
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs ⟨c, m'⟩ ⟨rfl, same⟩
    · exact .inl ⟨rfl, rfl⟩
    · have mine := key _ hs i (.head _)
      cases i with
      | garbage => exact mine.elim
      | load b => exact .inr ⟨_, _, _, rfl, rfl, by rw [show m b = m' b from same b mine], same⟩
      | store b => exact .inr ⟨_, _, _, rfl, rfl, rfl, fun a ha => by simp only [show m a = m' a from same a ha]⟩
      | _ => exact .inr ⟨_, _, _, rfl, rfl, rfl, same⟩
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.gaveAway, Hardware.touched]
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.gaveAway, Hardware.given]
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.given]

/-- Read box 0, show it, change it, and use it as a device. -/
example : CanBeSafe [.store 0, .load 0, .say, .use 0] := sticks_to_its_own _ (by simp [Fine, boxZero])

/-! ## Programs that aren't -/

/-- Writes to box 1, which nobody handed it. -/
theorem writes_outside : ¬ CanBeSafe [.store 1] := by
  rintro ⟨own, safe⟩
  have := safe.never_damages (.next .here rfl) 1 (by simp [boxZero]) (by simp [nothing])
  simp [start] at this

/-- Says that somebody gave it box 1, though whoever started it allows nothing more, and then writes there. -/
theorem claims_a_gift : ¬ CanBeSafe [.get 1, .store 1] := by
  rintro ⟨own, safe⟩
  have := safe.never_damages (.next (.next .here rfl) rfl) 1 (by simp [boxZero]) (by simp [nothing])
  simp [start] at this

/-- Reads box 1 and shows what's in it. -/
theorem reads_a_secret : ¬ CanBeSafe [.load 1, .say] := by
  rintro ⟨own, safe⟩
  have mine : ¬ own (start [.load 1, .say]) 1 := fun h => by simpa [boxZero] using safe.begins 1 h
  let other : toy.S := (([.load 1, .say], 7), fun a => if a = 1 then 5 else 0)
  have look : toy.LooksSame (own (start [.load 1, .say])) (start [.load 1, .say]) other :=
    ⟨rfl, fun a ha => (ite_eq_right fun (e : a = 1) => mine (e ▸ ha)).symm⟩
  rcases safe.blind _ .here other look with ⟨h, _⟩ | ⟨t, t', es, h, h', look⟩
  · cases h
  · cases h; cases h'
    exact absurd (congrArg Prod.snd look.1) (by decide)

/-- Gives box 0 away, and then writes there. -/
theorem uses_after_giving : ¬ CanBeSafe [.give 0, .store 0] := by
  rintro ⟨own, safe⟩
  have first : toy.step (start [.give 0, .store 0]) = some ((([.store 0], 7), fun _ => 0), [.gave 0]) := rfl
  have lost : ¬ own (([.store 0], 7), fun _ => 0) 0 := fun h => by
    simpa [Hardware.gaveAway, Hardware.given, toy] using safe.honest _ _ _ .here first 0 h
  have := safe.alone _ (.next .here first) _ _ rfl 0 lost
  simp at this

/-- Gives box 1 away, which was never its own. -/
theorem gives_what_it_lacks : ¬ CanBeSafe [.give 1] := by
  rintro ⟨own, safe⟩
  have := safe.begins 1 (safe.inside _ _ _ .here rfl 1 (.inl ⟨_, List.mem_singleton_self _, rfl⟩))
  simp [boxZero] at this

/-- Uses a device that nobody handed it. No byte of memory changes. -/
theorem uses_a_foreign_device : ¬ CanBeSafe [.use 1] := by
  rintro ⟨own, safe⟩
  have := safe.begins 1 (safe.inside _ _ _ .here rfl 1 (.inr ⟨_, List.mem_singleton_self _, rfl⟩))
  simp [boxZero] at this

/-- Runs into garbage. -/
theorem runs_into_garbage : ¬ CanBeSafe [.garbage] := by
  rintro ⟨own, safe⟩
  have := safe.goesOn _ .here
  simp [finished, start, toy] at this

end Tests
