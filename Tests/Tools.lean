import Tests.Functions

/-! What the tests for each chip share. -/

namespace Tests
open Leanlean Compile

/-- There are blocks: any bytes, at any address. A program can't make one yet, so whoever calls it has to have one. -/
theorem block_exists {n : Nat} (items : Vector UInt8 n) (address : Word) (fits : n ≤ 2 ^ 64) :
    ∃ b : Buf, b.size = n ∧ b.address = address ∧ HEq b.items.out items := by
  refine ⟨?b, ?_⟩
  case b =>
    constructor
    case size => exact n
    case ptr => exact ⟨address⟩
    case items => exact .mk items
    case fits => exact fits
    case own => constructor
  exact ⟨rfl, rfl, by simp⟩

theorem there_and_back (a block : Word) : a = block + BitVec.ofNat 64 (a - block).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A block of two bytes, at any address, and everything the tests need to know about it. -/
theorem small_block (block : Word) (x y : UInt8) : ∃ b : Buf, b.size = 2 ∧ b.address = block ∧ (∀ h : 0 < b.size, b.items.out[0] = x) ∧
    (∀ h : 1 < b.size, b.items.out[1] = y) ∧ (∀ m : Mem, m block = x.toBitVec → m (block + 1) = y.toBitVec → (Passed.memory b).In m) ∧
    ∀ a, (Passed.memory b).Has a ↔ (a - block).toNat < 2 := by
  obtain ⟨b, size, address, items⟩ := block_exists #v[x, y] block (by decide)
  have each : ∀ (n : Nat) (xs : Vector UInt8 n), n = 2 → HEq xs #v[x, y] → ∀ i (hi : i < n), xs[i] = if i = 0 then x else y := by
    rintro _ _ rfl ⟨⟩ i hi
    match i, hi with | 0, _ | 1, _ => rfl
  have each := each _ _ size items
  refine ⟨b, size, address, each 0, each 1, fun m hx hy a v hv => ?_, fun a => ?_⟩
  · rw [Buf.memory_at, address] at hv
    split at hv
    · rename_i ha
      rw [each] at hv; cases hv
      have at_ := there_and_back a block
      generalize (a - block).toNat = n at *
      rw [at_]
      match n, size ▸ ha with
      | 0, _ => rw [show block + BitVec.ofNat 64 0 = block from BitVec.add_zero _]; exact hx
      | 1, _ => exact hy
    · cases hv
  · rw [Piece.Has, Buf.memory_at, address]; split <;> rename_i h <;> rw [size] at h
    · exact ⟨fun _ => h, nofun⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- The same block, after `good`. -/
theorem small_good {b : Buf} (h : 0 < b.size) (size : b.size = 2) (address : b.address = 200) (second : ∀ h : 1 < b.size, b.items.out[1] = 2) :
    Passed.words (good b h) = [2, 200] ∧ Passed.memory (good b h) 200 = some 7 ∧ Passed.memory (good b h) 201 = some 2 := by
  refine ⟨by show [BitVec.ofNat 64 b.size, b.address] = _; rw [size, address]; rfl, ?_, ?_⟩
  · rw [Buf.memory_at]
    have e : (200 - (good b h).address).toNat = 0 := by show (200 - b.address).toNat = 0; rw [address]; rfl
    simp only [e]
    exact (dite_eq_left (show 0 < (good b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) (good_first b h))
  · rw [Buf.memory_at]
    have e : (201 - (good b h).address).toNat = 1 := by show (201 - b.address).toNat = 1; rw [address]; rfl
    simp only [e]
    refine (dite_eq_left (show 1 < b.size by omega)).trans (congrArg (some ∘ UInt8.toBitVec) ?_)
    exact (good_others b h 1 (by omega) (by decide)).trans (second (by omega))

/-- The memory that we try code out in. The code is at address 0. At 200 there's a block with 1 and 2 in it, and after it comes a 0 that belongs
to somebody else. At 300 it says to go back to 100, for chips that keep that in memory. -/
def testMem (code : List Byte) : Mem := fun a =>
  if a = 200 then 1 else if a = 201 then 2 else if a = 300 then 100 else code[a.toNat]?.getD 0

theorem testMem_loaded {code : List Byte} (short : code.length ≤ 100) : ∀ i (h : i < code.length), testMem code (0 + BitVec.ofNat 64 i) = code[i] := by
  intro i hi
  have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
  have (n : Nat) (hn : 100 ≤ n) (hn' : n < 2 ^ 64) : 0 + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := by
    intro h; have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_ofNat] at this; omega
  refine (ite_eq_right (this 200 (by decide) (by decide))).trans ((ite_eq_right (this 201 (by decide) (by decide))).trans
    ((ite_eq_right (this 300 (by decide) (by decide))).trans ?_))
  rw [e, List.getElem?_eq_getElem hi]; rfl

/-- The block isn't where the code is. -/
theorem apart_from_code {code : List Byte} (short : code.length ≤ 100) {a : Word} (ha : (a - 200).toNat < 2) : ¬ row 0 code.length a := by
  intro h; unfold row at h; rw [BitVec.toNat_sub] at ha h; simp at ha h; omega

theorem outside_code {code : List Byte} (short : code.length ≤ 100) : ¬ row 0 code.length 100 := by unfold row; simp; omega

/-- Run a machine for at most `n` steps. -/
def runFor {Event : Type} (h : Hardware Event) : Nat → h.S → h.S
  | 0, s => s
  | n + 1, s => match h.step s with
    | some (t, _) => runFor h n t
    | none => s

theorem runFor_reaches {Event : Type} {h : Hardware Event} (n : Nat) (s : h.S) : h.Reaches s (runFor h n s) := by
  suffices ∀ s', h.Reaches s s' → h.Reaches s (runFor h n s') from this s .here
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s' r
    show h.Reaches s (match h.step s' with | some (t, _) => runFor h n t | none => s')
    split
    · rename_i t es st; exact ih _ (.next r st)
    · exact r

/-- A machine only has one place to stop. -/
theorem one_end {Event : Type} {h : Hardware Event} {s t u : h.S} (ht : h.Reaches s t) (stop : h.step t = none) (hu : h.Reaches s u) :
    h.Reaches u t := by
  refine hu.induct (motive := fun u => h.Reaches u t) ht ?_
  intro v w es _ st hv
  have : v = t ∨ ∃ w' es', h.step v = some (w', es') ∧ h.Reaches w' t := by
    refine hv.induct (motive := fun x => v = x ∨ ∃ w' es', h.step v = some (w', es') ∧ h.Reaches w' x) (.inl rfl) ?_
    rintro x y es' - st' (rfl | ⟨w', es'', st'', r⟩)
    · exact .inr ⟨_, _, st', .here⟩
    · exact .inr ⟨_, _, st'', .next r st'⟩
  rcases this with rfl | ⟨w', es', st', r⟩
  · rw [st] at stop; cases stop
  · rw [st] at st'; cases st'; exact r

/-! ## Nobody can hand back what isn't theirs

A function could say that it gives back a block, when the memory belongs to somebody else, or is its own code. No code can promise that, on any
kind of computer. -/

theorem gives_back_only_what_came {T : Target} {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {stack : Nat}
    (r : Returns T code x y stack) (a : Word) (has : (Passed.memory y).Has a) : (Passed.memory x).Has a := r.yours a has

/-- A block as big as all of memory would show up as length 0. But there's no room left for the code, so nobody can call it that
way. -/
theorem no_room_for_the_code (b : Buf) (all : b.size = 2 ^ 64) {T : Target} {code : List Byte} (some_ : 0 < code.length) {place back : Word}
    {s : T.chip.S} : ¬ Call T code place back b s := by
  intro call
  refine (call.apart place ?_).1 (by simpa [row] using some_)
  rw [Piece.Has, Buf.memory_at, dite_eq_left (by rw [all]; exact BitVec.isLt _)]; nofun

/-- **Nobody can keep a loan.** `ret` alone leaves the block's numbers in the registers and its bytes in memory. So it would seem to give the
block back as its own. But no code can promise that. -/
theorem nobody_keeps_a_loan (T : Target) (code : List Byte) (b : Buf) (h : 0 < b.size) : ¬ Returns T code (Lent.mk b) b := by
  intro r
  refine r.yours b.address ?_ rfl
  have : (b.address - b.address).toNat = 0 := by simp
  rw [Piece.Has, Buf.memory_at, dite_eq_left (by rw [this]; exact h)]; nofun

/-- It can't be given back as a loan either, because the loan is over by then. -/
theorem nobody_lends_it_on (T : Target) (code : List Byte) (b : Buf) (h : 0 < b.size) : ¬ Returns T code (Lent.mk b) (Lent.mk b) := by
  intro r
  have : Passed.memory b b.address = none := congrFun r.over b.address
  have e : (b.address - b.address).toNat = 0 := by simp
  rw [Buf.memory_at, dite_eq_left (by rw [e]; exact h)] at this; cases this

/-- **Math:** for every s that a call can reach, writes(s) ∩ (code ∪ lent(x) ∪ slip) = ∅

**English:** whatever has been compiled, it never writes to its own code, to what it was lent, or to the
place in memory that says where to go back to, not even the bytes that are there already. -/
theorem never_writes_to_a_loan {T : Target} {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {stack : Nat}
    (r : Returns T code x y stack) {place back : Word} {s t : T.chip.S} (call : Call T code place back x s stack) (run : (T.until back).Reaches s t)
    (goes : ((T.until back).step t).isSome) (a : Word) (loan : row place code.length a ∨ (Passed.lent x).Has a ∨ T.slip s.1 a) : ¬ T.chip.writes t a := by
  intro writes
  obtain ⟨own, safe⟩ := r.safe _ _ _ call
  have mine := (safe.never_writes run goes a writes).elim id False.elim
  have : ¬ row place code.length a ∧ ¬ (Passed.lent x).Has a ∧ ¬ T.slip s.1 a :=
    mine.elim (call.apart a) fun h => ⟨(call.room a h).1, (call.room a h).2.1, (call.room a h).2.2.1⟩
  exact loan.elim this.1 (·.elim this.2.1 this.2.2)

end Tests
