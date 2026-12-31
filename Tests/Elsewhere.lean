import Tests.Sizes

/-! # Code that isn't in memory

On both kinds of computer that there's code for, code lies in the same memory as everything else. On others it doesn't, and WebAssembly is one of them: a program there can't read or write its own code, and the place of a
byte of code has nothing to do with an address. Here's a small made-up machine like that. `Returns` holds for its code, word for word the same claim as on a PC. -/

namespace Tests.Elsewhere
open LeanLean Compile Sizes

variable {bits : Nat}

/-! ## A made-up machine

It's the one from `Sizes.lean`, but the code sits in the core. No instruction can get at it there. -/

structure Core (bits : Nat) extends Sizes.Core bits where
  /-- The byte of code at each place. -/
  code : Address bits → Byte

/-- 1 stores a 7 where the second register points to, and 2 goes back to the caller. Nothing else has a meaning. -/
def chip (bits : Nat) : Hardware bits Empty where
  Core := Core bits
  step s :=
    if s.1.code s.1.pc = 1 then some (({ s.1 with pc := s.1.pc + 1 }, put s.2 [(s.1.there, 7)]), [])
    else if s.1.code s.1.pc = 2 then some (({ s.1 with pc := s.1.back }, s.2), [])
    else none
  reads _ _ := False
  writes s a := s.1.code s.1.pc = 1 ∧ a = s.1.there
  gives := nofun
  gets := nofun

def machine (bits : Nat) : Target bits where
  chip := chip bits
  pc c := c.pc
  argument := [(·.x false), (·.x true)]
  answer := [(·.x false), (·.x true)]
  called _ _ back s := s.1.back = back
  slip _ _ := False
  stack _ _ _ := False
  kept _ _ := True
  elsewhere := some fun c => c.code
  stays := by
    rintro _ ⟨⟩ s t es st
    simp only [chip] at st
    split at st
    · cases st; rfl
    · split at st <;> cases st; rfl

/-! ## The same function, and the same code -/

/-- **Math:** Returns(machine, code, b, b[0 ↦ 7]), for every size of address

**English:** the same promise as in `Sizes.lean`, for the same bytes, on a machine that has them somewhere else. -/
theorem mark_returns (b : Buf bits) (h : 0 < b.size) : Returns (machine bits) Sizes.code b (Sizes.mark b h) := by
  refine Works.returns (far := False) ⟨?_, ?_, rfl⟩ rfl (.regs (Nat.le_refl 2)) (by decide) ⟨trivial, trivial⟩ trivial
  · rintro place back ⟨c, m⟩ ⟨loaded, begins, argument, called, -, -⟩ -
    have begins : c.pc = place := begins.trans (BitVec.add_zero _)
    have called : c.back = back := called
    have l₀ : c.code place = 1 := by
      have : c.code (place + BitVec.ofNat bits 0) = 1 := loaded 0 (by decide)
      rwa [show place + BitVec.ofNat bits 0 = place from BitVec.add_zero _] at this
    have l₁ : c.code (place + 1) = 2 := loaded 1 (by decide)
    have there : c.there = b.address := by
      have := Option.some.inj (argument.words 1 (show 1 < 2 by decide))
      show (c.x true).setWidth bits = _
      rw [show c.x true = b.address.setWidth 64 from this, BitVec.setWidth_setWidth_of_le _ b.short, BitVec.setWidth_eq]
    have mine : (Passed.memory b).Has b.address := (b.has_iff _).2 (by simpa [row] using h)
    have in₀ : row place Sizes.code.length place := by simp [row, Sizes.code]
    have in₁ : row place Sizes.code.length (place + 1) := in_row place 2 1 (by decide)
    let core : Nat → Core bits
      | 0 => c
      | 1 => { c with pc := place + 1 }
      | _ => { c with pc := back }
    let w : Nat → List (Store bits)
      | 0 => [(b.address, 7)]
      | _ => []
    have path := follow (T := machine bits) (code := row place Sizes.code.length) (mine := fun a => (Passed.memory b).Has a ∨ (machine bits).stack c 0 a)
      (lent := fun a => (machine bits).Takes place Sizes.code.length a ∨ Passed.Lends b a ∨ (machine bits).slip c a) (s := (c, m)) 2 core w rfl
      (fun k hk => by match k, hk with | 0, _ => exact begins ▸ in₀ | 1, _ => exact in₁)
      (fun k hk m' _ => by
        match k, hk with
        | 0, _ =>
          have f : c.code c.pc = 1 := begins ▸ l₀
          refine ⟨?_, nofun, fun a ha => .inl (ha.2 ▸ there ▸ mine)⟩
          show (chip bits).step (c, m') = some ((({ c with pc := place + 1 } : Core bits), put m' [(b.address, 7)]), [])
          simp only [chip, f, there]; simp [begins]
        | 1, _ =>
          refine ⟨?_, nofun, fun a ha => ?_⟩
          · show (chip bits).step (({ c with pc := place + 1 } : Core bits), m') = some ((({ c with pc := back } : Core bits), put m' []), [])
            simp only [chip, l₁]; simp [called, put]
          · exact absurd (l₁.symm.trans ha.1) (by decide))
      (fun k hk v hv => by
        match k, hk with
        | 0, _ => cases List.mem_singleton.1 hv; exact .inl mine
        | 1, _ => cases hv)
    refine ⟨_, path.mono (fun _ => .inl) (fun _ => .imp_right .inl) fun _ => .inr, rfl, ⟨fun i hi => match i, hi with | 0, _ => argument.words 0 (show 0 < 2 by decide) | 1, _ => argument.words 1 (show 1 < 2 by decide), fun a v hv => ?_, nofun⟩, fun a ha _ => ?_, trivial⟩
    · show put m [(b.address, 7)] a = v
      rcases mark_memory b h a v hv with ⟨rfl, rfl⟩ | ⟨ne, hv⟩
      · simp [put]
      · exact (put_other _ fun v hv e => ne (by cases List.mem_singleton.1 hv; exact e.symm)).trans (argument.memory a v hv)
    · exact put_other _ fun v hv e => ha (by cases List.mem_singleton.1 hv; exact e ▸ mine)
  · intro a ha
    exact (b.has_iff a).2 (((Sizes.mark b h).has_iff a).1 ha)

/-! ## What's different

The code is at 0 here, and so is the block. In one memory, that can't be: the function would write over its own code. On this machine they have nothing to do with each other, and somebody can call the code like that. -/

/-- The code is at 0 and the caller at 100. At address 0 there's a block with a single 1 in it. -/
def tryOut (code : List Byte) : (machine 32).chip.S :=
  ({ pc := 0, back := 100, x := fun second => if second then 0 else 1, code := fun a => code[a.toNat]?.getD 0 }, fun a => if a = 0 then 1 else 0)

theorem block_0 : ∃ b : Buf 32, b.size = 1 ∧ b.address = 0 ∧ ∀ h : 0 < b.size, b.items.out[0] = 1 := by
  refine ⟨?b, ?_⟩
  case b =>
    constructor
    case size => exact 1
    case ptr => exact ⟨0⟩
    case items => exact .mk #v[1]
    case fits | narrow => decide
    case own => constructor
  exact ⟨rfl, rfl, fun _ => by simp⟩

theorem is_a_call (code : List Byte) (short : code.length ≤ 2) :
    ∃ (b : Buf 32) (h : 0 < b.size), Call (machine 32) code 0 100 b (tryOut code) ∧ (Passed.memory (Sizes.mark b h)) (0 : Address 32) = some 7 := by
  obtain ⟨b, size, address, one⟩ := block_0
  have h : 0 < b.size := by omega
  have only (a : Address 32) (h : (a - b.address).toNat < b.size) : a = 0 := by
    rw [size, address, show a - 0 = a from BitVec.sub_zero a] at h
    exact BitVec.eq_of_toNat_eq (by rw [show a.toNat = 0 by omega]; rfl)
  have at_ : ((0 : Address 32) - b.address).toNat = 0 := by rw [address]; rfl
  refine ⟨b, h, ⟨fun i hi => ?_, rfl, ⟨fun i hi => ?_, fun a v hv => ?_, nofun⟩, rfl, fun a _ => ⟨id, (fun ⟨_, h, _⟩ => nomatch h), id⟩, ?_, nofun, fun _ _ => trivial, trivial⟩, ?_⟩
  · show code[(0 + BitVec.ofNat 32 i).toNat]?.getD 0 = _
    rw [show (0 + BitVec.ofNat 32 i).toNat = i by simp; omega, List.getElem?_eq_getElem hi]; rfl
  · match i, hi with
    | 0, _ => show some (1 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
    | 1, _ => show some (0 : Word) = some (b.address.setWidth 64); rw [address]; rfl
  · rw [Buf.memory_at] at hv
    split at hv
    · rename_i ha
      cases only a ha
      simp only [at_, one h] at hv
      cases hv; rfl
    · cases hv
  · unfold row; simp; omega
  · rw [Buf.memory_at]
    have e : ((0 : Address 32) - (Sizes.mark b h).address).toNat = 0 := at_
    simp only [e]
    exact (dite_eq_left (show 0 < (Sizes.mark b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) ((Buf.getElem_items_set b 0 0 7 h h).trans (ite_eq_left rfl)))

/-- **English:** nobody can call the code like that on the machine that has everything in one memory. -/
theorem not_in_one_memory (b : Buf 32) (h : 0 < b.size) (at_ : b.address = 0) (s : (Sizes.machine 32).chip.S) : ¬ Call (Sizes.machine 32) Sizes.code 0 100 b s := fun call =>
  (call.apart 0 ((b.has_iff _).2 (by simpa [row, at_] using h))).1 (show row (0 : Address 32) Sizes.code.length 0 by simp [row, Sizes.code])

/-- Going back without storing the 7 isn't good enough here either. -/
theorem not_enough : ¬ ∀ (b : Buf 32) (h : 0 < b.size), Returns (machine 32) [2] b (Sizes.mark b h) := by
  intro all
  obtain ⟨b, h, call, seven⟩ := is_a_call [2] (by decide)
  obtain ⟨t, run, back, has, -, -⟩ := (all b h).answers _ _ _ call
  have ends := one_end (h := (machine 32).until 100) (runFor_reaches (h := (machine 32).until 100) 1 (tryOut [2])) rfl run
  have stop : ((machine 32).until 100).step t = none := ite_eq_left (c := (machine 32).BackAt 100 t) back
  have same : t = runFor ((machine 32).until 100) 1 (tryOut [2]) := by
    refine (ends.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop] at st; cases st
  have : (1 : Byte) = 7 := by have := has.memory 0 7 seven; rw [same] at this; exact this
  exact absurd this (by decide)

/-- And it doesn't help to have the right bytes in memory: that's not where the code is. -/
example (b : Buf 32) (c : Core 32) (m : Mem 32) (other : c.code 0 = 2) (_ : m 0 = 1) : ¬ Call (machine 32) Sizes.code 0 100 b (c, m) := fun call =>
  absurd (other.symm.trans (show c.code (0 + BitVec.ofNat 32 0) = 1 from call.loaded 0 (by decide))) (by decide)

/-! ## No cheating with the description

`Returns` says that only the bytes you see get run. If a core could change its own code on the way, that would be worth nothing. So a `Target` has to come with a proof that no step changes the code, and nobody has one for a computer like that. -/

/-- The same machine, but storing a byte also changes the code. -/
def changing (bits : Nat) : Hardware bits Empty :=
  { chip bits with step := fun s => ((chip bits).step s).map fun (t, es) => (({ t.1 with code := fun _ => 2 }, t.2), es) }

theorem no_target : ¬ ∀ s t es, (changing 32).step s = some (t, es) → (t.1 : Core 32).code = (s.1 : Core 32).code := fun stays =>
  absurd (show (2 : Byte) = 1 from congrFun (stays (tryOut [1]) _ _ rfl) 0) (by decide)

end Tests.Elsewhere
