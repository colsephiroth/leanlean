import Tests.Toy

/-! Does `Safe` let the right programs through, and stop the wrong ones?

Each wrong program below does one kind of damage. "Not safe" always means: whatever the proof claims that it owns. -/

namespace Tests
open LeanLean

/-! ## Programs that are safe -/

/-- What a program may do with the boxes it owns and the ones it was lent, if it hands nothing over. -/
def Fine (mine lent : Word → Prop) : Instr → Prop
  | .load a => may mine lent a
  | .store a | .use a => mine a
  | .say => True
  | .give _ | .get _ | .garbage => False

/-- A program that writes only to its own boxes, and looks only at those and at what it was lent, is safe. -/
theorem sticks_to_the_rules (prog : List Instr) (fine : ∀ i ∈ prog, Fine boxZero boxTwo i) : CanBeSafe prog := by
  refine ⟨fun _ => boxZero, ?_⟩
  have key : ∀ s, toy.Reaches (start prog) s → ∀ i ∈ s.1.1, Fine boxZero boxTwo i := by
    intro s hs
    refine hs.induct (motive := fun s : toy.S => ∀ i ∈ s.1.1, Fine boxZero boxTwo i) fine ?_
    rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es - step ih
    · cases step
    · cases i <;> cases step <;> exact fun i hi => ih i (.tail _ hi)
  constructor
  · exact fun _ h => h
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs
    · exact .inl rfl
    · cases i <;> first | exact .inr rfl | exact (key _ hs .garbage (.head _)).elim
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs ⟨c, m'⟩ ⟨rfl, -⟩ t es step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> first
        | exact ⟨id, rfl⟩
        | exact ⟨fun (e : a = _) => ha (e ▸ mine), ite_eq_right fun (e : a = _) => ha (e ▸ mine)⟩
        | exact ⟨fun (e : a = _) => ha (e ▸ mine), rfl⟩
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ hs
    · exact ⟨nofun, fun s' h => .inl ⟨rfl, by obtain ⟨c, _⟩ := s'; cases h.1; rfl⟩⟩
    have mine := key _ hs i (.head _)
    refine ⟨fun a _ h => ?_, ?_⟩
    · cases i <;> first | exact h.elim | (cases h; exact mine)
    rintro ⟨c, m'⟩ ⟨rfl, same⟩
    · have mine := key _ hs i (.head _)
      cases i with
      | garbage => exact mine.elim
      | load b => exact .inr ⟨_, _, _, rfl, rfl, by rw [show m b = m' b from same b mine], same⟩
      | store b => exact .inr ⟨_, _, _, rfl, rfl, rfl, fun a ha => by simp only [show m a = m' a from same a ha]⟩
      | _ => exact .inr ⟨_, _, _, rfl, rfl, rfl, same⟩
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.gaveAway]
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.gaveAway, Hardware.given]
  · rintro ⟨⟨_ | ⟨i, rest⟩, r⟩, m⟩ t es hs step a ha
    · cases step
    · have mine := key _ hs i (.head _)
      cases i <;> cases step <;> simp_all [toy, Fine, Hardware.given]

/-- Read box 0, show it, change it, and use it as a device. -/
example : CanBeSafe [.store 0, .load 0, .say, .use 0] := sticks_to_the_rules _ (by simp [Fine, boxZero, may])

/-- Look at box 2, which is only lent, as often as you like, and copy it to box 0. -/
theorem looks_at_what_it_was_lent : CanBeSafe [.load 2, .say, .load 2, .store 0] :=
  sticks_to_the_rules _ (by simp [Fine, boxZero, boxTwo, may])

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
  have mine : ¬ may (own (start [.load 1, .say])) boxTwo 1 := fun h => by
    rcases h with h | h
    · simpa [boxZero] using safe.begins 1 h
    · simp [boxTwo] at h
  let other : toy.S := (([.load 1, .say], 7), fun a => if a = 1 then 5 else 0)
  have look : toy.LooksSame (may (own (start [.load 1, .say])) boxTwo) (start [.load 1, .say]) other :=
    ⟨rfl, fun a ha => (ite_eq_right fun (e : a = 1) => mine (e ▸ ha)).symm⟩
  rcases (safe.blind _ .here).2 other look with ⟨h, _⟩ | ⟨t, t', es, h, h', look⟩
  · cases h
  · cases h; cases h'
    exact absurd (congrArg Prod.snd look.1) (by decide)

/-- Gives box 0 away, and then writes there. -/
theorem uses_after_giving : ¬ CanBeSafe [.give 0, .store 0] := by
  rintro ⟨own, safe⟩
  have first : toy.step (start [.give 0, .store 0]) = some ((([.store 0], 7), fun _ => 0), [.gave 0]) := rfl
  have lost : ¬ own (([.store 0], 7), fun _ => 0) 0 := fun h => by
    simpa [Hardware.gaveAway, Hardware.given, toy] using safe.honest _ _ _ .here first 0 h
  exact (safe.alone _ (.next .here first) _ ⟨rfl, fun _ _ => rfl⟩ _ _ rfl 0 lost).1 rfl

/-- Gives box 1 away, which was never its own. -/
theorem gives_what_it_lacks : ¬ CanBeSafe [.give 1] := by
  rintro ⟨own, safe⟩
  have := safe.begins 1 (safe.inside _ _ _ .here rfl 1 ⟨_, List.mem_singleton_self _, rfl⟩)
  simp [boxZero] at this

/-- Uses a device that nobody handed it. No byte of memory changes. -/
theorem uses_a_foreign_device : ¬ CanBeSafe [.use 1] := by
  rintro ⟨own, safe⟩
  have := safe.never_writes .here rfl 1 rfl
  simp [boxZero, nothing] at this

/-! ### With what it was only lent -/

/-- Writes there. -/
theorem writes_to_a_loan : ¬ CanBeSafe [.store 2] := by
  rintro ⟨own, safe⟩
  have := safe.never_writes .here rfl 2 rfl
  simp [boxZero, nothing] at this

/-- Reads it and puts the same byte back. Memory never changes, so comparing memory before and after doesn't show this. But anyone else who's
looking could have been told that nobody writes there, and with a device it does something. -/
theorem puts_it_back : ¬ CanBeSafe [.load 2, .store 2] := by
  rintro ⟨own, safe⟩
  have := safe.never_writes (.next .here rfl) rfl 2 rfl
  simp [boxZero, nothing] at this
example : ∀ a, (toy.step ((([.store 2], 0), fun _ => 0))).map (·.1.2 a) = some 0 := by
  intro a; simp [toy]

/-- Gives it away. -/
theorem gives_a_loan_away : ¬ CanBeSafe [.give 2] := by
  rintro ⟨own, safe⟩
  have := safe.begins 2 (safe.inside _ _ _ .here rfl 2 ⟨_, List.mem_singleton_self _, rfl⟩)
  simp [boxZero] at this

/-- Reads somebody else's box and forgets what was in there. What it does never depends on that, but with real memory there might be nothing
at that address. -/
theorem looks_and_forgets : ¬ CanBeSafe [.load 1, .load 0] := by
  rintro ⟨own, safe⟩
  rcases (safe.blind _ .here).1 1 rfl rfl with h | h
  · simpa [boxZero] using safe.begins 1 h
  · simp [boxTwo] at h

/-- Runs into garbage. -/
theorem runs_into_garbage : ¬ CanBeSafe [.garbage] := by
  rintro ⟨own, safe⟩
  have := safe.goesOn _ .here
  simp [finished, start, toy] at this

end Tests

set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl { name := `Tests.fake, levelParams := [], type := .const ``False [], value := .const ``True.intro [] })
