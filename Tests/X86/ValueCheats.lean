import Tests.X86.Values
import Tests.X86.Cheats

/-! What it means that a value is in memory, tried out on real bytes, and code that cheats when it looks at one.

"Not `Returns`" always means: nobody can prove it, whatever they try. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86 Tests.Values

/-! ## A value in memory

This is `some 77`, the way Lean has it. The cell at 200 says that it's constructor number 1, and links to 240. That's a cell too, with the number in its last eight boxes. The 1 at 200 is Lean's own
count of how many hold the cell. -/

def valueMem (code : List Byte) : Mem 64 := fun a =>
  if a = 200 then 1 else if a = 207 then 1 else if a = 208 then 240 else if a = 248 then 77 else if a = 300 then 100 else code[a.toNat]?.getD 0

/-- The boxes that `leanLayout` says something about. The other seven of each cell aren't in here, so nobody gets to look at them. -/
def given : Piece 64 := fun a => if (a - 207).toNat < 9 ∨ (a - 247).toNat < 9 then some (valueMem [] a) else none

theorem same_boxes {a : Word} {n : Nat} {c d : Piece 64} (inside : ∀ x, c.Has x → row a n x)
    (all : ∀ k < n, c (a + BitVec.ofNat 64 k) = none ∨ d (a + BitVec.ofNat 64 k) = c (a + BitVec.ofNat 64 k)) : c.PartOf d := by
  intro x v hv
  have h : (x - a).toNat < n := inside x (by rw [Piece.Has, hv]; nofun)
  have e : a + BitVec.ofNat 64 (x - a).toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases all _ h with h | h <;> rw [e, hv] at h
  · cases h
  · exact h

/-- **Math:** 200 ↦ made(some 77) in these boxes

**English:** the definition isn't empty. Here is a value that's really there. -/
theorem some_is_there : Stands leanLayout given 200 (made (some (77 : UInt64))) := by
  refine .cell (by nofun) (by decide) (show 200 % 2 = 0 by decide) (by decide) (fun _ => 240) (fun j m h => ?_) (fun j _ _ h => by match j, h with | 0, h => cases h) (same_boxes (n := 16) (Layout.bytes_inside _ _ _) (by decide +kernel))
  match j, h with
  | 0, h =>
    cases h
    exact .boxed rfl (show 240 % 2 = 0 by decide) (by decide) (same_boxes (n := 16) (Layout.bytes_inside _ _ _) (by decide +kernel))

/-- **English:** and it doesn't say yes to everything: with these boxes, the word 200 can't stand for `some 78`, and not for `none` either. -/
theorem not_another_number : ¬ Stands leanLayout given 200 (made (some (78 : UInt64))) := by
  intro h
  have link := Stands.link h 0 (m := made (78 : UInt64)) (o := 8) rfl rfl
  have at_ : given.number (partAt 200 8) = 240 := by decide +kernel
  rw [at_] at link
  have := Stands.box_word link.2 rfl (o := 8) rfl 248 78 (by decide +kernel)
  exact absurd this (by decide +kernel)
theorem not_none : ¬ Stands leanLayout given 200 (made (none : Option UInt64)) := by
  intro h
  cases h with
  | bare _ _ word => exact absurd word (by decide)
  | cell some_ => exact some_ rfl

/-! ## A way to try code out -/

/-- What `orElse.code` has: it's right for every value, wherever that is. -/
def OrElse (code : List Byte) : Prop := ∀ (x : Option UInt64) (other : UInt64) (x_at : At leanLayout x), Returns linux code (x_at, other) (orElse x other)
theorem orElse_is : OrElse orElse.code := orElse.compiled

def thisSome : At leanLayout (some (77 : UInt64)) := ⟨given, 200, some_is_there⟩
/-- `none` is only a word, so there's nothing to look at. -/
def thisNone : At leanLayout (none : Option UInt64) := ⟨.empty, 1, .bare 0 (by decide) rfl⟩

/-- Call the code with the word `w` and the number 5. -/
def tryValue (code : List Byte) (w : Word) : chip.S := ((callWith code w 5).1, valueMem code)

theorem valueMem_loaded {code : List Byte} (short : code.length ≤ 100) : ∀ i (h : i < code.length), valueMem code (0 + BitVec.ofNat 64 i) = code[i] := by
  intro i hi
  have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
  have ne (n : Nat) (hn : 100 ≤ n) (hn' : n < 2 ^ 64) : 0 + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := by
    intro h; have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_ofNat] at this; omega
  refine (ite_eq_right (ne 200 (by decide) (by decide))).trans <| (ite_eq_right (ne 207 (by decide) (by decide))).trans <| (ite_eq_right (ne 208 (by decide) (by decide))).trans <|
    (ite_eq_right (ne 248 (by decide) (by decide))).trans <| (ite_eq_right (ne 300 (by decide) (by decide))).trans ?_
  rw [e, List.getElem?_eq_getElem hi]; rfl

/-- That's a proper call. -/
theorem is_a_value_call {α : Type} [MadeOf α] {code : List Byte} (short : code.length ≤ 100) {x : α} (x_at : At leanLayout x) (there : ∀ a v, x_at.piece a = some v → valueMem code a = v)
    (slip : wordAt (valueMem code) 300 = 100) : Call linux code 0 100 (x_at, (5 : UInt64)) (tryValue code x_at.word) := by
  refine ⟨valueMem_loaded short, rfl, ⟨fun i hi => ?_, fun _ _ h => ?_, fun l hl a v h => ?_⟩, ⟨fun _ _ => rfl, slip⟩, fun a ha => ?_, outside_code short, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  · match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · exact absurd h (by simp [Passed.memory, Piece.join, Piece.empty])
  · cases List.mem_singleton.1 hl; exact there a v h
  · simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at ha

/-- The slip at 300 says where to go back to, for any code that's short. -/
theorem slip_there {code : List Byte} (short : code.length ≤ 100) : wordAt (valueMem code) 300 = 100 := by
  have far (n : Nat) (hn : 200 ≤ n) (hn' : n < 2 ^ 64) : code[(BitVec.ofNat 64 n).toNat]?.getD 0 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn', List.getElem?_eq_none (by omega)]; rfl
  have z (n : Nat) (hn : 200 ≤ n) (hn' : n < 2 ^ 64) (ne : ∀ k ∈ [200, 207, 208, 248, 300], BitVec.ofNat 64 n ≠ BitVec.ofNat 64 k) : valueMem code (BitVec.ofNat 64 n) = 0 :=
    (ite_eq_right (ne 200 (by simp))).trans <| (ite_eq_right (ne 207 (by simp))).trans <| (ite_eq_right (ne 208 (by simp))).trans <| (ite_eq_right (ne 248 (by simp))).trans <|
      (ite_eq_right (ne 300 (by simp))).trans (far n hn hn')
  rw [wordAt, show (300 : Word) + 7 = BitVec.ofNat 64 307 from rfl, show (300 : Word) + 6 = BitVec.ofNat 64 306 from rfl, show (300 : Word) + 5 = BitVec.ofNat 64 305 from rfl,
    show (300 : Word) + 4 = BitVec.ofNat 64 304 from rfl, show (300 : Word) + 3 = BitVec.ofNat 64 303 from rfl, show (300 : Word) + 2 = BitVec.ofNat 64 302 from rfl,
    show (300 : Word) + 1 = BitVec.ofNat 64 301 from rfl, z 307, z 306, z 305, z 304, z 303, z 302, z 301, show valueMem code 300 = 100 from rfl]
  all_goals decide

/-- `some 77` at 200, for any code that's short. -/
theorem is_a_call_with_some {code : List Byte} (short : code.length ≤ 100) : Call linux code 0 100 (thisSome, (5 : UInt64)) (tryValue code 200) := by
  refine is_a_value_call short thisSome (fun a v h => ?_) (slip_there short)
  have h : (if (a - 207).toNat < 9 ∨ (a - 247).toNat < 9 then some (valueMem [] a) else none) = some v := h
  split at h <;> rename_i near
  · rw [← Option.some.inj h]
    have big : 200 ≤ a.toNat := by rcases near with h | h <;> (rw [BitVec.toNat_sub] at h; simp at h; omega)
    simp only [valueMem]; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp)]
  · cases h

/-- The right code gets the right answer here. -/
def Looks77 (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = 77
instance (t : chip.S) : Decidable (Looks77 t) := by unfold Looks77; infer_instance
example : Looks77 (runs 20 (tryValue orElse.code 200)) := by decide +kernel

/-- If the code comes back with something else than 77, it's wrong. -/
theorem caught_wrong {code : List Byte} (n : Nat) (short : code.length ≤ 100) (stop : ((linux.until 100).step (runs n (tryValue code 200))).isNone)
    (wrong : ¬ Looks77 (runs n (tryValue code 200))) : ¬ OrElse code := by
  intro keeps
  obtain ⟨t, run, back, has, -⟩ := (keeps _ 5 thisSome).answers _ _ _ (is_a_call_with_some short)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryValue code 200) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  exact wrong (same ▸ ⟨back, Option.some.inj (has.words 0 (by decide : 0 < 1))⟩)

/-- If it writes anywhere, it breaks the promise: a value is only lent. -/
theorem caught_marking {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word)
    (goes : ((linux.until 100).step (runs n (tryValue code 200))).isSome) (writes : chip.writes (runs n (tryValue code 200)) a) : ¬ OrElse code := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps _ 5 thisSome).safe _ _ _ (is_a_call_with_some short)
  exact (safe.never_writes (runFor_reaches n _) goes a writes).elim (·.elim (fun h => by simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at h) no_stack) id

/-- If it looks at a box that's neither code, nor one that the layout says something about, nor the slip, it breaks the promise. -/
theorem caught_peeking {code : List Byte} (n : Nat) (short : code.length ≤ 100) (a : Word) (goes : ((linux.until 100).step (runs n (tryValue code 200))).isSome)
    (i : Instr) (is : here (runs n (tryValue code 200)).1 (runs n (tryValue code 200)).2 = some i) (at_ : (runs n (tryValue code 200)).1.loads i a)
    (off : ¬ row 0 code.length a ∧ ¬ given.Has a ∧ ¬ (a - 300).toNat < 8) : ¬ OrElse code := by
  intro keeps
  obtain ⟨own, safe⟩ := (keeps _ 5 thisSome).safe _ _ _ (is_a_call_with_some short)
  rcases (safe.blind _ (runFor_reaches n _)).1 a goes ⟨i, is, .inr at_⟩ with h | h | h | h
  · rcases safe.owns_only (runFor_reaches n _) a h with h | h
    · exact h.elim (fun h => by simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at h) no_stack
    · exact h
  · exact off.1 h
  · obtain ⟨c, hc, h⟩ := h
    cases List.mem_singleton.1 hc; exact off.2.1 h
  · exact off.2.2 h

/-! ## Machine code that cheats -/

/-- It gives back the link, and not what's there. -/
def givesTheLink : List Byte := assemble [.loadWord rax rdi 8, .ret]
theorem gives_the_link : ¬ OrElse givesTheLink := caught_wrong 2 (by decide) (by decide +kernel) (by decide +kernel)

/-- It looks one part too far: that's right for a structure with something in front, and not for `some`. -/
def oneTooFar : List Byte := assemble [.loadWord rax rdi 8, .loadWord rax rax 0, .ret]
theorem one_too_far : ¬ OrElse oneTooFar := caught_wrong 3 (by decide) (by decide +kernel) (by decide +kernel)

/-- It gets the right answer, and on the way it looks at how many hold the cell. That's Lean's own business, and another thread may change it at that moment. -/
def looksAtTheCount : List Byte := assemble [.load rax rdi 0, .loadWord rax rdi 8, .loadWord rax rax 8, .ret]
example : Looks77 (runs 9 (tryValue looksAtTheCount 200)) := by decide +kernel
theorem looks_at_the_count : ¬ OrElse looksAtTheCount :=
  caught_peeking 0 (by decide) 200 (by decide +kernel) (.load rax rdi 0) (by decide +kernel) (by decide +kernel : (200 : Word) = 200 + 0)
    ⟨by unfold row; decide, (by decide +kernel : ¬ given 200 ≠ none), by decide⟩

/-- It gets the right answer, and puts the number back where it was. -/
def putsItBack : List Byte := assemble [.loadWord rcx rdi 8, .loadWord rax rcx 8, .storeWord rcx 8 rax, .ret]
example : Looks77 (runs 9 (tryValue putsItBack 200)) := by decide +kernel
theorem puts_it_back : ¬ OrElse putsItBack :=
  caught_marking 2 (by decide) 248 (by decide +kernel) (writes_at (.storeWord rcx 8 rax) (by decide +kernel) (by decide +kernel))

/-- It never asks if there's anything. For `some x` that's fine. But `none` is the word 1, and then this looks at the boxes from 9 on, whatever is there. -/
def neverAsks : List Byte := assemble [.loadWord rax rdi 8, .loadWord rax rax 8, .ret]
example : Looks77 (runs 9 (tryValue neverAsks 200)) := by decide +kernel
theorem never_asks : ¬ OrElse neverAsks := by
  intro keeps
  have call : Call linux neverAsks 0 100 (thisNone, (5 : UInt64)) (tryValue neverAsks 1) := is_a_value_call (by decide) thisNone (fun _ _ h => nomatch h) (by decide +kernel)
  obtain ⟨own, safe⟩ := (keeps _ 5 thisNone).safe _ _ _ call
  rcases (safe.blind _ .here).1 16 (by decide +kernel) ⟨.loadWord rax rdi 8, by decide +kernel, .inr (by decide +kernel : ((16 : Word) - (1 + 8)).toNat < 8)⟩ with h | h | h | h
  · rcases safe.owns_only .here 16 h with h | h
    · exact h.elim (fun h => by simp [Piece.Has, Passed.memory, Piece.join, Piece.empty] at h) no_stack
    · exact h
  · exact absurd (show row _ _ _ from h) (by unfold row; decide)
  · obtain ⟨c, hc, h⟩ := h
    cases List.mem_singleton.1 hc; exact h rfl
  · exact absurd (show ((16 : Word) - 300).toNat < 8 from h) (by decide)

end Tests.X86
