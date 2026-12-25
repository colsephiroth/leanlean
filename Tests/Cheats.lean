import Tests.Compiled

/-! Wrong and harmful machine code, and functions that use memory twice. None of it gets past the promise that `good` has.

"Not `Returns`" always means: nobody can prove it, whatever they try. -/

namespace Tests
open Leanlean Compile

/-! ## A way to try code out -/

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

/-- What `good.code` has: it keeps the promise for every block. -/
def KeepsThePromise (code : List Byte) : Prop := ∀ (b : Buf) (h : 0 < b.size), Returns code b (good b h)

theorem good_keeps_it : KeepsThePromise good.code := good_compiled

/-- One way to call the code: it's at address 0 and the caller at 100. The block is at 200, and has 1 and 2 in it. After it
comes a 0 that belongs to somebody else. The other registers hold 100. -/
def tryOut (code : List Byte) : arm.S :=
  (⟨fun r => if r = 0 then 2 else if r = 1 then 200 else 100, 0, fun _ => false⟩,
    fun a => if a = 200 then 1 else if a = 201 then 2 else code[a.toNat]?.getD 0)

/-- That's a proper call, for a block that exists. And this is what `good` should make of it. -/
theorem is_a_call (code : List Byte) (short : code.length ≤ 100) : ∃ (b : Buf) (h : 0 < b.size), Call code 0 100 b (tryOut code) ∧
    Passed.words (good b h) = [2, 200] ∧ Passed.memory (good b h) 200 = some 7 ∧ Passed.memory (good b h) 201 = some 2 ∧
    ¬ (Passed.memory b).Has 202 := by
  obtain ⟨b, size, address, items⟩ := block_exists #v[1, 2] 200 (by decide)
  have h : 0 < b.size := by omega
  have word : ∀ a : Word, (a - 200).toNat < 2 → a = 200 ∨ a = 201 := by
    intro a ha
    have := a.isLt; rw [BitVec.toNat_sub] at ha
    rcases (by simp at ha ⊢; omega : a.toNat = 200 ∨ a.toNat = 201) with e | e
    · exact .inl (BitVec.eq_of_toNat_eq e)
    · exact .inr (BitVec.eq_of_toNat_eq e)
  have first : ∀ (n : Nat) (xs : Vector UInt8 n), n = 2 → HEq xs #v[(1 : UInt8), 2] →
      ∀ i (hi : i < n), xs[i] = if i = 0 then 1 else 2 := by
    rintro _ _ rfl ⟨⟩ i hi
    match i, hi with | 0, _ | 1, _ => rfl
  have at_ := fun a => Buf.memory_at b a
  have first := first _ _ size items
  refine ⟨b, h, ⟨?_, fun _ _ => rfl, rfl, rfl, ⟨?_, ?_⟩, ?_, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
    have (n : Nat) (hn : 100 ≤ n) (hn' : n < 2 ^ 64) : 0 + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := by
      intro h; have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_ofNat] at this; omega
    refine (ite_eq_right (this 200 (by decide) (by decide))).trans ((ite_eq_right (this 201 (by decide) (by decide))).trans ?_)
    rw [e, List.getElem?_eq_getElem hi]; rfl
  · intro i hi
    match i, hi with
    | 0, _ => show (2 : Word) = BitVec.ofNat 64 b.size; rw [size]; rfl
    | 1, _ => exact address.symm
  · intro a v hv
    rw [at_, address] at hv
    split at hv
    · rename_i ha
      rw [first] at hv; cases hv
      rcases word a (by omega) with rfl | rfl <;> rfl
    · cases hv
  · intro a ha row
    rw [Piece.Has, at_, address] at ha
    split at ha
    · rename_i lt
      unfold Leanlean.row at row
      rcases word a (by omega) with rfl | rfl <;> simp at row <;> omega
    · exact ha rfl
  · unfold Leanlean.row; simp; omega
  · show [BitVec.ofNat 64 b.size, b.address] = _; rw [size, address]; rfl
  · rw [Buf.memory_at]
    have e : (200 - (good b h).address).toNat = 0 := by show (200 - b.address).toNat = 0; rw [address]; rfl
    simp only [e]
    exact (dite_eq_left (show 0 < (good b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) (good_first b h))
  · rw [Buf.memory_at]
    have e : (201 - (good b h).address).toNat = 1 := by show (201 - b.address).toNat = 1; rw [address]; rfl
    simp only [e]
    refine (dite_eq_left (show 1 < b.size by omega)).trans (congrArg (some ∘ UInt8.toBitVec) ?_)
    exact (good_others b h 1 (by omega) (by decide)).trans (first 1 (by omega))
  · intro ha; rw [Piece.Has, at_, address] at ha; exact ha (dite_eq_right (by rw [size]; decide))

/-- Run it for at most `n` steps. -/
def runFor : Nat → arm.S → arm.S
  | 0, s => s
  | n + 1, s => match (armUntil 100).step s with
    | some (t, _) => runFor n t
    | none => s

theorem runFor_reaches (n : Nat) (s : arm.S) : (armUntil 100).Reaches s (runFor n s) := by
  suffices ∀ s', (armUntil 100).Reaches s s' → (armUntil 100).Reaches s (runFor n s') from this s .here
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro s' h
    show (armUntil 100).Reaches s (match (armUntil 100).step s' with | some (t, _) => runFor n t | none => s')
    split
    · rename_i t es st; exact ih _ (.next h st)
    · exact h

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

/-- Does this state have what `good` should leave behind? The last two are a byte of somebody else's, and a register that a
function has to leave alone. -/
def LooksRight (t : arm.S) : Prop :=
  t.1.pc = 100 ∧ t.1.x 0 = 2 ∧ t.1.x 1 = 200 ∧ t.2 200 = 7 ∧ t.2 201 = 2 ∧ t.2 202 = 0 ∧ t.1.x 19 = 100
instance (t : arm.S) : Decidable (LooksRight t) := by unfold LooksRight; infer_instance

/-- If the code stops in a state that doesn't look right, then it breaks the promise. -/
theorem caught {code : List Byte} (n : Nat) (short : code.length ≤ 100) (stop : ((armUntil 100).step (runFor n (tryOut code))).isNone)
    (wrong : ¬ LooksRight (runFor n (tryOut code))) : ¬ KeepsThePromise code := by
  intro keeps
  obtain ⟨b, h, call, words, m200, m201, m202⟩ := is_a_call code short
  obtain ⟨t, run, back, has, rest, kept⟩ := (keeps b h).answers _ _ _ call
  have stop' : (armUntil 100).step t = none := ite_eq_left (c := BackAt 100 t) back
  have same : t = runFor n (tryOut code) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  refine wrong (same ▸ ⟨back, ?_, ?_, has.memory _ _ m200, has.memory _ _ m201, ?_, ?_⟩)
  · have := has.words 0 (by rw [words]; decide); simpa [words] using this
  · have := has.words 1 (by rw [words]; decide); simpa [words] using this
  · refine (rest 202 m202).trans ?_
    show (if (202 : Word) = 200 then (1 : Byte) else if (202 : Word) = 201 then 2 else code[(202 : Word).toNat]?.getD 0) = _
    rw [ite_eq_right (by decide), ite_eq_right (by decide), List.getElem?_eq_none (by simp; omega)]; rfl
  · exact kept 19 (by decide) (by decide)

def assemble (is : List Instr) : List Byte := is.flatMap Instr.bytes

/-- The way we try things out lets the right code through. -/
example : LooksRight (runFor 9 (tryOut good.code)) := by decide +kernel

/-! ## Wrong answers -/

theorem does_nothing : ¬ KeepsThePromise (assemble [.ret 30]) := caught 9 (by decide) (by decide +kernel) (by decide +kernel)
theorem writes_an_8 : ¬ KeepsThePromise (assemble [.mov 9 8, .strb 9 1 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- The second byte is part of the block too, so this is Safe. It's still not what `good` does. -/
theorem changes_too_much : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 1 1, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It says that the block is one byte further on. -/
theorem moves_the_block : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 1, .add 1 1 9, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)

/-! ## Harm -/

/-- The right answer, and a byte past the end of the block. This is the classic way to break into a program. -/
theorem writes_past_the_end : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 1 2, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It uses a register that belongs to the caller. -/
theorem breaks_the_callers_register : ¬ KeepsThePromise (assemble [.mov 19 7, .strb 19 1 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It goes off to memory that nobody handed it, and runs what's there. -/
theorem runs_away : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 400, .ret 9]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- It writes over its own next instruction. The new byte is the one that was there already, so nothing seems to change. But a
real core may have read that instruction before or after, so running it has no meaning. -/
theorem rewrites_itself : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .mov 9 0xc0, .mov 10 20, .strb 9 10 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
/-- Number 31 is the stack pointer here, which isn't described yet. -/
theorem writes_at_the_stack_pointer : ¬ KeepsThePromise (assemble [.mov 9 7, .strb 9 1 0, .strb 9 31 0, .ret 30]) :=
  caught 9 (by decide) (by decide +kernel) (by decide +kernel)
theorem runs_garbage : ¬ KeepsThePromise [0, 0, 0, 0] := caught 9 (by decide) (by decide +kernel) (by decide +kernel)

theorem one_step {x : Reg → Word} {pc : Word} {m : Mem} {i : Instr} (there : pc ≠ 100) (even : pc.toNat % 4 = 0)
    (is : Instr.decode (fetch m pc) = some i) (quiet : stores ⟨x, pc, fun _ => false⟩ i = []) :
    (armUntil 100).step (⟨x, pc, fun _ => false⟩, m) = some ((next ⟨x, pc, fun _ => false⟩ i, m), []) := by
  refine (ite_eq_right there).trans ((ite_eq_left ⟨even, rfl, rfl, rfl, rfl⟩).trans ?_)
  show Option.map _ (Option.bind (Instr.decode (fetch m pc)) _) = _
  rw [is]; cases i <;> first | rfl | cases quiet

/-- It goes around in circles, so it never comes back. -/
theorem never_comes_back : ¬ KeepsThePromise (assemble [.mov 9 0, .ret 9]) := by
  intro keeps
  let s := tryOut (assemble [.mov 9 0, .ret 9])
  obtain ⟨b, h, call, -⟩ := is_a_call (assemble [.mov 9 0, .ret 9]) (by decide)
  obtain ⟨t, run, back, -⟩ := (keeps b h).answers _ _ _ call
  have circle : (t.1.pc = 0 ∨ t.1.pc = 4 ∧ t.1.x 9 = 0) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2 := by
    refine run.induct (h := armUntil 100)
      (motive := fun t => (t.1.pc = 0 ∨ t.1.pc = 4 ∧ t.1.x 9 = 0) ∧ t.1.wrote = (fun _ => false) ∧ t.2 = s.2)
      ⟨.inl rfl, rfl, rfl⟩ ?_
    rintro ⟨⟨x, pc, wrote⟩, m⟩ u es - st ⟨here, rfl, rfl⟩
    rcases here with rfl | ⟨rfl, x9⟩
    · rw [one_step (i := .mov 9 0) (by decide) rfl (by decide +kernel) rfl] at st; cases st; exact ⟨.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [one_step (i := .ret 9) (by decide) rfl (by decide +kernel) rfl] at st; cases st; exact ⟨.inl x9, rfl, rfl⟩
  have back : t.1.pc = 100 := back
  rcases circle.1 with e | ⟨e, _⟩ <;> rw [back] at e <;> exact absurd e (by decide)

/-! ## Nobody can hand back what isn't theirs

A function could say that it gives back a block, when the memory belongs to somebody else. The promise rules that out for any
function: what comes back is part of what came in. -/

theorem gives_back_only_what_came {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (r : Returns code x y)
    {place back : Word} {s : arm.S} (call : Call code place back x s) (a : Word) (off : ¬ row place code.length a)
    (has : (Passed.memory y).Has a) : (Passed.memory x).Has a := by
  apply Classical.byContradiction; intro no
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 has
  -- Somebody else's box can hold anything. So let it hold something else than the answer says.
  let m : Mem := fun b => if b = a then v + 1 else s.2 b
  have same {b : Word} (h : b ≠ a) : m b = s.2 b := ite_eq_right h
  have call' : Call code place back x (s.1, m) := {
    call with
    loaded := fun i hi => (same fun e => off (e ▸ in_row place _ i hi)).trans (call.loaded i hi)
    argument := ⟨call.argument.words, fun b u hu =>
      (same fun e => no (by rw [← e, Piece.Has, hu]; nofun)).trans (call.argument.memory b u hu)⟩ }
  obtain ⟨t, -, -, holds, rest, -⟩ := r.answers _ _ _ call'
  have h1 : t.2 a = v := holds.memory a v hv
  have h2 : t.2 a = v + 1 := (rest a no).trans (ite_eq_left rfl)
  rw [h1] at h2; revert h2; generalize v = v; revert v; decide

/-- A block as big as all of memory would show up as length 0. But there's no room left for the code, so nobody can call it that
way. -/
theorem no_room_for_the_code (b : Buf) (all : b.size = 2 ^ 64) {code : List Byte} (some_ : 0 < code.length) {place back : Word}
    {s : arm.S} : ¬ Call code place back b s := by
  intro call
  refine call.apart place ?_ (by simpa [row] using some_)
  rw [Piece.Has, Buf.memory_at, dite_eq_left (by rw [all]; exact BitVec.isLt _)]; nofun

/-! ## Functions that cheat

The use-it-once check refuses these, but the functions are still there after the error. The compiler keeps its own account of the
permissions, so it says no as well, without asking the check. -/

/-- error: `b` is used twice. -/
#guard_msgs (substring := true) in
def takesItBack (b : Buf) (h : 0 < b.size) : Buf :=
  let _changed := b.set 0 7
  b
/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def takesItBack

#guard_msgs (drop error) in
def fromNothing (_b : Buf) : Buf := by
  constructor
  case size => exact 1
  case ptr => exact ⟨100⟩
  case items => exact .mk #v[0]
  case fits => decide
  case own => constructor
/--
error: I can't turn this into Arm code yet:
  { }
This makes up a permission out of nothing.
-/
#guard_msgs in
compile_def fromNothing

/--
error: This was already used up, permission and all:
  b
There's only one, because a permission may not be copied.
-/
#guard_msgs in
compile_def bad

end Tests
