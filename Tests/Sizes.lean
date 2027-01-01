import Tests.X86.Compiled
import Tests.Arm.Compiled
import Tests.Tools
import Lean

/-! # Other sizes of address

An address has as many bits as the hardware says. So far both kinds of computer that there's code for say 64. Here it's checked that nothing in the shared parts counts on
that: a small made-up machine has addresses of any size up to 64 bits, and `Returns` holds for a piece of its code, word for word the same claim as on a PC. -/

namespace Tests.Sizes
open LeanLean Compile

variable {bits : Nat}

/-! ## A made-up machine

Every instruction is one byte. Registers have 64 bits, whatever size an address has. That's how WebAssembly will be too, with addresses of 32 bits. -/

structure Core (bits : Nat) where
  pc   : Address bits
  back : Address bits
  /-- The first two numbers of the argument, and of the answer. -/
  x    : Bool → Word

/-- Where the second register points to: only its lowest bits count. -/
def Core.there (c : Core bits) : Address bits := (c.x true).setWidth bits

/-- 1 stores a 7 where the second register points to, and 2 goes back to the caller. Nothing else has a meaning. -/
def chip (bits : Nat) : Hardware bits Empty where
  Core := Core bits
  step s :=
    if s.2 s.1.pc = 1 then some (({ s.1 with pc := s.1.pc + 1 }, put s.2 [(s.1.there, 7)]), [])
    else if s.2 s.1.pc = 2 then some (({ s.1 with pc := s.1.back }, s.2), [])
    else none
  reads s a := a = s.1.pc
  writes s a := s.2 s.1.pc = 1 ∧ a = s.1.there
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

/-! ## A function for every size, and its code -/

/-- `good`, for every size of address. -/
def mark {bits : Nat} (b : Buf bits) (h : 0 < b.size) : Buf bits := b.set 0 7

def code : List Byte := [1, 2]

theorem mark_memory (b : Buf bits) (h : 0 < b.size) (a : Address bits) (v : Byte) (hv : Passed.memory (mark b h) a = some v) :
    (a = b.address ∧ v = 7) ∨ (a ≠ b.address ∧ Passed.memory b a = some v) := by
  rw [Buf.memory_at] at hv ⊢
  split at hv
  · rename_i ha
    have ha : (a - b.address).toNat < b.size := ha
    by_cases e : a = b.address
    · subst e
      refine .inl ⟨rfl, ?_⟩
      have z : (b.address - (mark b h).address).toNat = 0 := by show (b.address - b.address).toNat = 0; simp
      simp only [z] at hv
      have := Buf.getElem_items_set b 0 0 7 h h
      simp only [mark] at hv
      exact (Option.some.inj hv).symm.trans (congrArg UInt8.toBitVec (this.trans (ite_eq_left rfl)))
    · refine .inr ⟨e, ?_⟩
      have ne : ¬ 0 = (a - b.address).toNat := fun z => e (by
        have : a - b.address = 0 := BitVec.eq_of_toNat_eq (z.symm.trans (by simp))
        have := congrArg (· + b.address) this
        simpa [BitVec.sub_add_cancel] using this)
      rw [dite_eq_left ha, ← hv]
      have := Buf.getElem_items_set b 0 (a - b.address).toNat 7 h ha
      exact congrArg (some ∘ UInt8.toBitVec) (this.trans (ite_eq_right ne)).symm
  · cases hv

/-- **Math:** Returns(machine, code, b, b[0 ↦ 7]), for every size of address

**English:** the promise itself, and everything that's needed to prove it, works for any size of address. -/
theorem mark_returns (b : Buf bits) (h : 0 < b.size) : Returns (machine bits) code b (mark b h) := by
  refine Works.returns (far := False) ⟨?_, ?_, rfl⟩ rfl (.regs (Nat.le_refl 2)) (by decide) ⟨trivial, trivial⟩ trivial
  · rintro place back ⟨c, m⟩ ⟨loaded, begins, argument, called, apart, -⟩ -
    replace begins : c.pc = place := begins.trans (BitVec.add_zero _)
    have called : c.back = back := called
    have l₀ : m place = 1 := by
      have := loaded 0 (by decide)
      rwa [show place + BitVec.ofNat bits 0 = place from BitVec.add_zero _] at this
    have l₁ : m (place + 1) = 2 := loaded 1 (by decide)
    have there : c.there = b.address := by
      have := Option.some.inj (argument.words 1 (show 1 < 2 by decide))
      show (c.x true).setWidth bits = _
      rw [show c.x true = b.address.setWidth 64 from this, BitVec.setWidth_setWidth_of_le _ b.short, BitVec.setWidth_eq]
    have mine : (Passed.memory b).Has b.address := (b.has_iff _).2 (by simpa [row] using h)
    have in₀ : row place code.length place := by simp [row, code]
    have in₁ : row place code.length (place + 1) := in_row place 2 1 (by decide)
    let core : Nat → Core bits
      | 0 => c
      | 1 => { c with pc := place + 1 }
      | _ => { c with pc := back }
    let w : Nat → List (Store bits)
      | 0 => [(b.address, 7)]
      | _ => []
    have path := follow (T := machine bits) (code := row place code.length) (mine := fun a => (Passed.memory b).Has a ∨ (machine bits).stack c 0 a)
      (lent := fun a => row place code.length a ∨ Passed.Lends b a ∨ (machine bits).slip c a) (s := (c, m)) 2 core w rfl
      (fun k hk => by match k, hk with | 0, _ => exact begins ▸ in₀ | 1, _ => exact in₁)
      (fun k hk m' same => by
        match k, hk with
        | 0, _ =>
          have f : m' c.pc = 1 := (same _ (.inr (.inl (begins ▸ in₀)))).trans (begins ▸ l₀)
          refine ⟨?_, fun a ha => .inr (.inl (ha ▸ begins ▸ in₀)), fun a ha => .inl (ha.2 ▸ there ▸ mine)⟩
          show (chip bits).step (c, m') = some ((({ c with pc := place + 1 } : Core bits), put m' [(b.address, 7)]), [])
          simp only [chip, f, there]; simp [begins]
        | 1, _ =>
          have f : m' (place + 1) = 2 := by
            refine (same _ (.inr (.inl in₁))).trans ((put_other _ fun v hv => ?_).trans l₁)
            cases List.mem_singleton.1 hv
            exact fun e => (apart _ mine).1 ((show b.address = place + 1 from e).symm ▸ in₁)
          refine ⟨?_, fun a ha => .inr (.inl (ha ▸ in₁)), fun a ha => ?_⟩
          · show (chip bits).step (({ c with pc := place + 1 } : Core bits), m') = some ((({ c with pc := back } : Core bits), put m' []), [])
            simp only [chip, f]; simp [called, put]
          · exact absurd (f.symm.trans ha.1) (by decide))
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
    exact (b.has_iff a).2 (((mark b h).has_iff a).1 ha)

/-! So here's the claim with addresses of 32 bits, of 16 bits and of 64 bits. -/

example (b : Buf 32) (h : 0 < b.size) : Returns (machine 32) code b (mark b h) := mark_returns b h
example (b : Buf 16) (h : 0 < b.size) : Returns (machine 16) code b (mark b h) := mark_returns b h
example (b : Buf) (h : 0 < b.size) : Returns (machine 64) code b (mark b h) := mark_returns b h

/-! That isn't an empty promise: somebody can call the code, with addresses of 32 bits. And code that does something else can't have it. -/

/-- The code is at 0 and the caller at 100. At 200 there's a block with a single 1 in it. -/
def tryOut (code : List Byte) : (machine 32).chip.S :=
  (⟨0, 100, fun second => if second then 200 else 1⟩, fun a => if a = 200 then 1 else code[a.toNat]?.getD 0)

theorem block_32 : ∃ b : Buf 32, b.size = 1 ∧ b.address = 200 ∧ ∀ h : 0 < b.size, b.items.out[0] = 1 := by
  refine ⟨?b, ?_⟩
  case b =>
    constructor
    case size => exact 1
    case ptr => exact ⟨200⟩
    case items => exact .mk #v[1]
    case fits | narrow => decide
    case own => constructor
  exact ⟨rfl, rfl, fun _ => by simp⟩

theorem is_a_call (code : List Byte) (short : code.length ≤ 2) :
    ∃ (b : Buf 32) (h : 0 < b.size), Call (machine 32) code 0 100 b (tryOut code) ∧ (Passed.memory (mark b h)) (200 : Address 32) = some 7 := by
  obtain ⟨b, size, address, one⟩ := block_32
  have h : 0 < b.size := by omega
  have only (a : Address 32) (h : (a - b.address).toNat < b.size) : a = 200 := by
    rw [size, address] at h
    have := BitVec.eq_of_toNat_eq (x := a - 200) (y := 0) (by rw [show (a - 200).toNat = 0 by omega]; rfl)
    rw [← BitVec.sub_add_cancel a 200, this]; rfl
  have at_ : ((200 : Address 32) - b.address).toNat = 0 := by rw [address]; rfl
  refine ⟨b, h, ⟨fun i hi => ?_, rfl, ⟨fun i hi => ?_, fun a v hv => ?_, nofun⟩, rfl, fun a ha => ⟨?_, (fun ⟨_, h, _⟩ => nomatch h), id⟩, ?_, nofun, fun _ _ => trivial, trivial⟩, ?_⟩
  · have e : (0 + BitVec.ofNat 32 i).toNat = i := by simp; omega
    have ne : (0 : Address 32) + BitVec.ofNat 32 i ≠ 200 := fun h => by rw [h] at e; simp at e; omega
    exact (ite_eq_right ne).trans (by rw [e, List.getElem?_eq_getElem hi]; rfl)
  · match i, hi with
    | 0, _ => show some (1 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
    | 1, _ => show some (200 : Word) = some (b.address.setWidth 64); rw [address]; rfl
  · rw [Buf.memory_at] at hv
    split at hv
    · rename_i ha
      cases only a ha
      simp only [at_, one h] at hv
      cases hv; rfl
    · cases hv
  · rw [Buf.has_iff] at ha
    cases only a ha; show ¬ row (0 : Address 32) code.length 200; unfold row; simp; omega
  · unfold row; simp; omega
  · rw [Buf.memory_at]
    have e : ((200 : Address 32) - (mark b h).address).toNat = 0 := at_
    simp only [e]
    exact (dite_eq_left (show 0 < (mark b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) ((Buf.getElem_items_set b 0 0 7 h h).trans (ite_eq_left rfl)))

/-- Going back without storing the 7 isn't good enough. -/
theorem not_enough : ¬ ∀ (b : Buf 32) (h : 0 < b.size), Returns (machine 32) [2] b (mark b h) := by
  intro all
  obtain ⟨b, h, call, seven⟩ := is_a_call [2] (by decide)
  obtain ⟨t, run, back, has, -, -⟩ := (all b h).answers _ _ _ call
  have ends := one_end (h := (machine 32).until 100) (runFor_reaches (h := (machine 32).until 100) 1 (tryOut [2])) rfl run
  have stop : ((machine 32).until 100).step t = none := ite_eq_left (c := (machine 32).BackAt 100 t) back
  have same : t = runFor ((machine 32).until 100) 1 (tryOut [2]) := by
    refine (ends.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop] at st; cases st
  have : (1 : Byte) = 7 := by have := has.memory 200 7 seven; rw [same] at this; exact this
  exact absurd this (by decide)

/-! ## The heap

It hands out memory on any of these computers, and it's the same Lean code. What's proved about it is said for every size at once. -/

/-- Two blocks that you ask for one after the other share no box, whatever size an address has. -/
theorem never_the_same_block (h : Heap bits) (n m : Nat) (b : {b : Buf bits // b.New n}) (c : {c : Buf bits // c.New m}) (first : (h.new n).answer = .ok b)
    (second : ((h.new n).heap.new m).answer = .ok c) (a : Address bits) : ¬ ((Passed.memory b.1).Has a ∧ (Passed.memory c.1).Has a) := by
  rintro ⟨hb, hc⟩
  have r := (h.new_right n).2; rw [first] at r
  have r' := ((h.new n).heap.new_right m).2; rw [second] at r'
  exact (r.2 a).elim (fun e => (r'.1 a).2 (.inr hc) e) (hb ·)

/-- If a heap with addresses of 32 bits has enough free boxes in a row, then whoever asks gets a block. -/
example (h : Heap 32) (n : Nat) (a : Address 32) (room : ∀ b, row a (max n 16 + 16) b → h.Free b) : ∃ b, (h.new n).answer = .ok b := h.new_works n a room

/-- And that's where such a heap comes from. -/
example (b : Buf 32) (big : 24 ≤ b.size) (there : 1 ≤ b.address.toNat) (inside : b.address.toNat + b.size < 2 ^ 32) : Heap 32 := .make b big there inside

/-! ## Lean functions for every size

`Buf` alone means a block on a computer with addresses of 64 bits, so everything that was there before means what it meant. `Buf bits` is a block on any computer. -/

/-- Put `v` in every box from `i` on. -/
def fillAll (b : Buf bits) (v : UInt8) (i : Nat) : Buf bits := if h : i < b.size then fillAll (b.set i v) v (i + 1) else b
termination_by b.size - i

def sevens (n : Nat) : New (Buf bits) bits := do
  let b ← Buf.new n
  return fillAll b.1 7 0

/-! `compile_def` makes code for one computer, so there it takes the size of that one. The code is the same as if the function had been written for that size only. -/

compile_def mark
compile_def mark for arm
compile_def fillAll
compile_def sevens

example : mark.code = good.code ∧ mark.arm.code = good.arm.code := ⟨rfl, rfl⟩
example (b : Buf) (h : 0 < b.size) : Returns X86.linux mark.code b (mark b h) := mark.compiled b h
example (b : Buf) (h : 0 < b.size) : Returns Arm.bare mark.arm.code b (mark b h) := mark.arm.compiled b h
example (n : Nat) (h : Heap) (small : n < 2 ^ 64) : Runs X86.linux sevens.code n (sevens n) h 120 := sevens.compiled n h small

/-- info: Tests.Sizes.fillAll.compiled (b : Buf) (v : UInt8) (i : Nat) (i_fits : i < 2 ^ 64) (b_size_fits : b.size < 2 ^ 64) :
  Returns X86.linux fillAll.code (b, v, i) (fillAll b v i) -/
#guard_msgs in
#check fillAll.compiled

/-! ## What isn't possible -/

/-- A block with addresses of 32 bits isn't a block on a PC. -/
def firstOf32 (b : @& Buf 32) (h : 0 < b.size) : UInt8 := b[0]

/--
error: I don't know yet how a function gets or gives back something of type
  Lent (Buf 32)
-/
#guard_msgs in
compile_def firstOf32

/--
error: `b` is used twice.
It was already used up on this line. There's only one: a `Buf bits` may not be copied.
-/
#guard_msgs in
def twice (b : Buf bits) : Buf bits × Buf bits := (b, b)

/-- An address always fits in a register. So if there were an address with more bits than that, there would be no blocks at all. -/
theorem no_block_beyond_a_register (b : Buf 65) : False := absurd b.short (by decide)

/-! Which byte of a number comes first? Chips don't agree, so nobody can look at a number's bytes without saying which order they mean. -/

/--
error: failed to synthesize instance of type class
  Stored UInt64
-/
#guard_msgs (substring := true) in
example (p : Ptr UInt64 bits) {x : Erased UInt64} (own : Owns p x) : UInt64 := p.read own

attribute [local instance] lowestFirst in
def readsLowestFirst (p : Ptr UInt64 bits) {x : Erased UInt64} (own : Owns p x) : UInt64 := p.read own

/-! ## The shared parts never say how big an address is

Everything that takes the size of an address has it as an argument called `bits`. This goes through all that's defined or proved in the files that every kind of computer shares, and
stops the build if one of them fills in a number there. -/

open Lean in
/-- The files that know nothing about any particular computer. -/
def shared : List Name :=
  [`Memory, `Hardware, `Safe, `Together, `Permission, `Buf, `Call, `Account, `Run, `Layout, `LeanLayout].map (`LeanLean.Machine ++ ·) ++
  [`Core.Loop, `Alloc.Heap, `Alloc.New].map (`LeanLean.Runtime ++ ·) ++ [`Middle, `Glue, `Look].map (`LeanLean.Compiler ++ ·)

open Lean Meta in
/-- The constants in `e` that get a plain number for `bits`. -/
partial def fixesASize (e : Expr) : StateRefT (Std.HashSet Expr) (StateRefT (Array Name) MetaM) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app .. =>
    let args := e.getAppArgs
    if let .const f _ := e.getAppFn then
      let mut type := (← getConstInfo f).type
      for a in args do
        let .forallE n d b _ := type | break
        if n == `bits && !a.hasLooseBVars && !a.hasFVar && !a.hasMVar && (d.isConstOf ``Nat || d.isAppOf ``optParam) then
          (modify (·.push f) : StateRefT (Array Name) MetaM Unit)
        type := b
    else fixesASize e.getAppFn
    for a in args do fixesASize a
  | .lam _ d b _ | .forallE _ d b _ => fixesASize d; fixesASize b
  | .letE _ t v b _ => fixesASize t; fixesASize v; fixesASize b
  | .mdata _ e | .proj _ _ e => fixesASize e
  | _ => return

set_option linter.panic false in
open Lean Meta in
def whoFixesASize (files : List Name) : MetaM (Nat × Array (Name × Name)) := do
  let env ← getEnv
  let mut bad := #[]
  let mut checked := 0
  for (name, info) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? name | continue
    unless files.contains env.header.moduleNames[i.toNat]! do continue
    checked := checked + 1
    for e in [info.type] ++ (info.value? (allowOpaque := true)).toList do
      let (_, found) ← ((fixesASize e).run' {}).run #[]
      for f in found do bad := bad.push (name, f)
  return (checked, bad)

open Lean Elab Command in
run_cmd liftTermElabM do
  let (checked, bad) ← whoFixesASize shared
  if checked < 1000 then throwError "only {checked} definitions and proofs were found, so this check isn't looking in the right place"
  if let some (name, f) := bad[0]? then throwError "{name} says how big an address is, for {f}. {bad.map (·.1)}"
  -- The check does find such a thing where there is one: the files about a PC say 64 everywhere.
  let (_, there) ← whoFixesASize [`LeanLean.Machine.X86.Target]
  if there.isEmpty then throwError "this check finds nothing at all"

end Tests.Sizes
