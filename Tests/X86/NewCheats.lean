import Tests.X86.New
import Tests.X86.Cheats

/-! Attempts to cheat with new memory. Each one breaks the promise.

Some of them are wrong for any code: a function can't even say that it wants them. For the others there's machine code here, and Lean runs it. "Not `Runs`" always means: nobody can
prove it, whatever they try. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

variable {T : Target 64} {code : List Byte} {stack : Nat}

/-! ## For any code -/

theorem not_empty (b : Buf) (keep : Heap.Keepable b.address b.size) : (Passed.memory b).Has b.address :=
  (b.has_iff _).2 (by have := keep.2.1; simp [row]; omega)

/-- A block that's in the heap already can't go back. -/
theorem goes_nowhere {β : Type} {all : Word → Prop} {b : Buf} {m : New β} {h h' : Heap} {r : Except OutOfMemory β} (g : (Asks.back b m).Goes all h r h')
    (there : ∀ a, (Passed.memory b).Has a → (Passed.memory h).Has a) : False := by
  generalize e : Asks.back b m = m' at g
  induction g with
  | back apart keep _ _ =>
    cases e
    exact (apart b.address).elim (there _ (not_empty b keep)) (not_empty b keep)
  | forget c _ apart keep _ ih => exact ih (fun a ha => ((Heap.back_right _ c apart keep).2 a).2 (.inl (there a ha))) e
  | _ => cases e

/-- **Giving a block back twice.** Without the check on `do` blocks, this could be written, so here it is without one. There's no code that does it, on any kind of computer. -/
theorem nobody_gives_it_back_twice (b : Buf) (h : Heap) : ¬ Runs T code b (.back b (.back b (.done ())) : New Unit) h stack := by
  rintro ⟨r, h', g₀, -⟩
  have g := g₀; clear g₀; revert g
  have go : ∀ {all : Word → Prop} {m : New Unit} {h : Heap}, m.Goes all h r h' → m = .back b (.back b (.done ())) → False := by
    intro all m h g
    induction g with
    | back apart keep go _ => intro e; cases e; exact goes_nowhere go fun a ha => ((Heap.back_right _ b apart keep).2 a).2 (.inr ha)
    | forget _ _ _ _ _ ih => exact ih
    | _ => intro e; cases e
  exact fun g => go g rfl

/-- A heap only gets bigger, until somebody asks. -/
theorem has_it {β : Type} {all : Word → Prop} {b : Buf} {a : β} {h h' : Heap} {r : Except OutOfMemory β} (g : (Asks.back b (.done a)).Goes all h r h') :
    r = .ok a ∧ ∀ x, (Passed.memory b).Has x → (Passed.memory h').Has x := by
  revert g
  have grows : ∀ {m : New β} {h : Heap}, m.Goes all h r h' → m = .done a → r = .ok a ∧ ∀ x, (Passed.memory h).Has x → (Passed.memory h').Has x := by
    intro m h g
    induction g with
    | done => intro e; cases e; exact ⟨rfl, fun _ h => h⟩
    | forget c _ apart keep _ ih => intro e; exact ⟨(ih e).1, fun x hx => (ih e).2 x (((Heap.back_right _ c apart keep).2 x).2 (.inl hx))⟩
    | _ => intro e; cases e
  intro g
  generalize e : Asks.back b (.done a) = m at g
  induction g with
  | back apart keep go _ => cases e; exact ⟨(grows go rfl).1, fun x hx => (grows go rfl).2 x (((Heap.back_right _ b apart keep).2 x).2 (.inr hx))⟩
  | forget _ _ _ _ _ ih => exact ih grows e
  | _ => cases e

/-- **Using a block after it's been given back**: here the function hands it to somebody else. No code can do that, because then two would have it, the heap and whoever called. -/
theorem nobody_uses_it_after (b : Buf) (h : Heap) : ¬ Runs T code b (.back b (.done b) : New Buf) h stack := by
  rintro ⟨r, h', g, returns, -⟩
  obtain ⟨rfl, all⟩ := has_it g
  obtain ⟨-, whole⟩ := returns.whole
  have keep : Heap.Keepable b.address b.size := whole.1.2
  exact (whole.2 b.address).elim (not_empty b keep) (all _ (not_empty b keep))

/-- **Handing out a block that's still free.** Whatever code says that this is its answer, it's wrong. So nobody can get a block that somebody else gets later. -/
theorem nobody_gets_what_is_free {α : Type} [Passed α] (x : α) (b : Buf) (h : Heap) (a : Word) (mine : (Passed.memory b).Has a) (free : (Passed.memory h).Has a) :
    ¬ Returns T code x (WithHeap.mk (Except.ok b : Except OutOfMemory Buf) h) stack := fun r => (r.whole.2.2 a).elim mine free

/-- **Handing out memory from nowhere.** What the function gives back was its own or the heap's. -/
theorem nothing_from_nowhere {β : Type} [Passed β] [CanFail β] [CanFail.Tells β] {x : Nat} {m : New β} {h : Heap} (r : Runs T code x m h stack) :
    ∃ (y : Except OutOfMemory β) (h' : Heap), Returns T code (x, h) (WithHeap.mk y h') stack ∧ ∀ a, (Passed.memory y).Has a → (Passed.memory h).Has a := by
  obtain ⟨y, h', -, returns, -⟩ := r
  refine ⟨y, h', returns, fun a ha => ?_⟩
  exact ((Piece.has_join a).1 (returns.yours a ((Piece.has_join a).2 (.inl ha)))).resolve_left fun h => h rfl

/-- **Saying that memory ran out when it didn't.** If the answer to `Buf.new n` is the error, then the heap really had no block of that size.

**Math:** if new(n), h ⇝ error, h', then new(h, n) = error -/
theorem no_excuse (n k : Nat) (h h' : Heap) (e : OutOfMemory) (g : (Buf.new n).Goes (Passed.memory (k, h)).Has h (.error e) h') : (h.new n).answer = .error e := by
  -- There's nothing that could go back first, because a number has no memory.
  generalize em : Buf.new n = m at g
  cases g with
  | ask go =>
    cases em
    match e' : (h.new n).answer with
    | .error x => rw [e'] at go
    | .ok b => rw [e'] at go; cases go.of_done
  | forget b mine apart keep _ =>
    have := ((Piece.has_join _).1 (mine _ (not_empty b keep))).resolve_left fun h => h rfl
    exact ((apart b.address).elim this (not_empty b keep)).elim
  | _ => cases em

/-- So with enough memory left, there's always a block. That's `n + 16` free boxes in a row, or more. -/
theorem always_works_with_enough (n k : Nat) (h h' : Heap) (r : Except OutOfMemory {b : Buf // b.New n}) (g : (Buf.new n).Goes (Passed.memory (k, h)).Has h r h')
    (a : Word) (room : ∀ b, row a (max n 16 + 16) b → h.Free b) : ∃ b, r = .ok b := by
  cases r with
  | ok b => exact ⟨b, rfl⟩
  | error e =>
    obtain ⟨b, is⟩ := h.new_works n a room
    rw [no_excuse n k h h' e g] at is; cases is

/-! ## Real machine code, and Lean runs it

One small world: the code is at 0. At 200 there's a block of 16 zeros. At 300 it says to go back to 100. The heap is at 400: eight boxes that say 500, and at 500 there are 32 free
boxes with the two notes in them. -/

def newMem (code : List Byte) : Mem 64 := fun a =>
  if a = 300 then 100 else if a = 400 then 0xf4 else if a = 401 then 1 else if a = 508 then 32 else code[a.toNat]?.getD 0

/-- Which boxes are the heap's. -/
def heapsBoxes (a : Word) : Prop := (a - 400).toNat < 8 ∨ (a - 500).toNat < 32
instance (a : Word) : Decidable (heapsBoxes a) := by unfold heapsBoxes; infer_instance
def heapsPiece : Piece := fun a => if heapsBoxes a then some (newMem [] a) else none

theorem word_in {c : Piece} {m : Mem 64} (in_ : c.In m) (a : Word) (h : ∀ i : Fin 8, c.Has (a + BitVec.ofNat 64 i)) : c.word a = wordAt m a := by
  have (i : Fin 8) : (c (a + BitVec.ofNat 64 i)).getD 0 = m (a + BitVec.ofNat 64 i) := by
    cases e : c (a + BitVec.ofNat 64 i) with
    | none => exact absurd e (h i)
    | some v => exact (in_ _ v e).symm
  unfold Piece.word Piece.number; rw [BitVec.setWidth_eq]; simp only [this]; simp [Stored.ofBytes, wordAt]; rfl

theorem heapsPiece_word (a : Word) (h : ∀ i : Fin 8, heapsBoxes (a + BitVec.ofNat 64 i)) : heapsPiece.word a = wordAt (newMem []) a :=
  word_in (fun a v hv => by unfold heapsPiece at hv; split at hv <;> simp_all) a fun i => by unfold Piece.Has heapsPiece; rw [ite_eq_left (h i)]; nofun

theorem heap_is_good : Heap.Good 400 heapsPiece [⟨500, 32⟩] := by
  have w₁ : heapsPiece.word 400 = 500 := (heapsPiece_word 400 (by decide)).trans (by decide +kernel)
  have w₂ : heapsPiece.word 500 = 0 := (heapsPiece_word 500 (by decide)).trans (by decide +kernel)
  have w₃ : heapsPiece.word (500 + 8) = 32 := (heapsPiece_word (500 + 8) (by decide)).trans (by decide +kernel)
  refine ⟨by decide, by decide, by decide, ⟨w₁, w₃, w₂⟩, ⟨by decide, by decide, by decide, trivial⟩, ?_, fun a => ?_⟩
  · intro x hx a ha; cases List.mem_singleton.1 hx
    simp only [row, Chunk.Has, BitVec.toNat_sub] at *; simp at *; omega
  · have : heapsPiece.Has a ↔ heapsBoxes a := by unfold Piece.Has heapsPiece; split <;> simp_all
    rw [this]; simp only [heapsBoxes, row, Chunk.Has, BitVec.toNat_sub, List.mem_singleton, exists_eq_left]; simp; omega

theorem the_heap : ∃ h : Heap, h.head = 400 ∧ Passed.memory h = heapsPiece := by
  refine ⟨?h, ?_⟩
  case h =>
    constructor
    case raw => exact { head := 400, bytes := .mk heapsPiece, own := by constructor, good := ⟨_, (Erased.out_mk heapsPiece).symm ▸ heap_is_good⟩ }
    case tight => exact ⟨[⟨500, 32⟩], by show Heap.Good 400 (Erased.mk heapsPiece).out _; rw [Erased.out_mk]; exact heap_is_good, trivial⟩
  exact ⟨rfl, Erased.out_mk _⟩

/-- The block at 200. -/
theorem the_block : ∃ b : Buf, b.size = 16 ∧ b.address = 200 ∧ (∀ a v, Passed.memory b a = some v → v = 0) ∧ ∀ a, (Passed.memory b).Has a ↔ (a - 200).toNat < 16 := by
  obtain ⟨b, size, address, items⟩ := block_exists (Vector.replicate 16 0) 200 (by decide)
  have zero : ∀ (n : Nat) (xs : Vector UInt8 n), n = 16 → HEq xs (Vector.replicate 16 (0 : UInt8)) → ∀ i (hi : i < n), xs[i] = 0 := by
    rintro _ _ rfl ⟨⟩ i hi; simp
  refine ⟨b, size, address, fun a v hv => ?_, fun a => (b.has_iff a).trans (by rw [size, address]; rfl)⟩
  rw [Buf.memory_at] at hv
  split at hv
  · rw [zero _ _ size items] at hv; cases hv; rfl
  · cases hv

/-- Call the code with the numbers 16, 200 and 400: that's the block and the heap. -/
def tryNew (code : List Byte) : chip.S :=
  (⟨fun q => if q = rsp then 300 else if q = rdi then 16 else if q = rsi then 200 else if q = rdx then 400 else 0, 0, .ofAdd 0 0, fun _ => false, fun _ => 0, fun _ => 0⟩, newMem code)

theorem newMem_loaded {code : List Byte} (short : code.length ≤ 100) : ∀ i (h : i < code.length), newMem code (0 + BitVec.ofNat 64 i) = code[i] := by
  intro i hi
  have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
  have (n : Nat) (hn : 100 ≤ n) (hn' : n < 2 ^ 64) : 0 + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := by
    intro h; have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_ofNat] at this; omega
  refine (ite_eq_right (this 300 (by decide) (by decide))).trans ((ite_eq_right (this 400 (by decide) (by decide))).trans
    ((ite_eq_right (this 401 (by decide) (by decide))).trans ((ite_eq_right (this 508 (by decide) (by decide))).trans ?_)))
  rw [e, List.getElem?_eq_getElem hi]; rfl

/-- Outside its first 100 boxes, the code makes no difference. -/
theorem newMem_far {code : List Byte} (short : code.length ≤ 100) (a : Word) (h : 100 ≤ a.toNat) : newMem code a = newMem [] a := by
  unfold newMem; rw [List.getElem?_eq_none (by omega : code.length ≤ a.toNat)]; rfl

theorem is_a_new_call (code : List Byte) (short : code.length ≤ 100) : ∃ (b : Buf) (h : Heap), b.size = 16 ∧ Heap.Keepable b.address b.size ∧ h.head = 400 ∧ Passed.memory h = heapsPiece ∧
    (∀ a, (Passed.memory b).Has a ↔ (a - 200).toNat < 16) ∧ Call linux code 0 100 (b, h) (tryNew code) := by
  obtain ⟨b, size, address, zero, boxes⟩ := the_block
  obtain ⟨h, head, memory⟩ := the_heap
  have hboxes (a : Word) : heapsPiece.Has a ↔ heapsBoxes a := by unfold Piece.Has heapsPiece; split <;> simp_all
  refine ⟨b, h, size, by rw [address, size]; exact ⟨by decide, by decide, by decide⟩, head, memory, boxes, newMem_loaded short, rfl, ⟨?_, ?_, nofun⟩, ⟨fun _ _ => rfl, ?_⟩, fun a ha => ?_, ?_, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  · intro i hi
    match i, hi with
    | 0, _ => show some (16 : Word) = some (BitVec.ofNat 64 b.size); rw [size]; rfl
    | 1, _ => exact congrArg some address.symm
    | 2, _ => exact congrArg some head.symm
  · intro a v hv
    rcases (Piece.has_join a).1 (show ((Passed.memory b).join (Passed.memory h)).Has a by rw [Piece.Has, show ((Passed.memory b).join (Passed.memory h)) a = some v from hv]; nofun) with hb | hh
    · have e : (Passed.memory b) a = some v := by
        cases e : Passed.memory b a with
        | none => exact absurd e hb
        | some w => simpa [Piece.join, e] using (show ((Passed.memory b).join (Passed.memory h)) a = some v from hv)
      show newMem code a = v
      rw [zero a v e, newMem_far short a (by have := (boxes a).1 hb; rw [BitVec.toNat_sub] at this; simp at this; omega)]
      have := (boxes a).1 hb
      have other (n : Word) (h : ¬ (n - 200).toNat < 16) : a ≠ n := by rintro rfl; exact h this
      exact (ite_eq_right (other 300 (by decide))).trans ((ite_eq_right (other 400 (by decide))).trans ((ite_eq_right (other 401 (by decide))).trans ((ite_eq_right (other 508 (by decide))).trans rfl)))
    · have hh' : heapsBoxes a := (hboxes a).1 (memory ▸ hh)
      have none_ : Passed.memory b a = none := by
        refine Classical.byContradiction fun h => ?_
        have := (boxes a).1 h
        simp only [heapsBoxes, BitVec.toNat_sub] at this hh'; simp at this hh'; omega
      have e : heapsPiece a = some v := by
        rw [← memory]; simpa [Piece.join, none_] using (show ((Passed.memory b).join (Passed.memory h)) a = some v from hv)
      rw [heapsPiece, ite_eq_left hh'] at e
      show newMem code a = v
      rw [newMem_far short a (by simp only [heapsBoxes, BitVec.toNat_sub] at hh'; simp at hh'; omega)]; exact Option.some.inj e
  · show wordAt (newMem code) 300 = 100
    have far (k : Nat) (h : k < 8) : newMem code (300 + BitVec.ofNat 64 k) = newMem [] (300 + BitVec.ofNat 64 k) := newMem_far short _ (by simp; omega)
    have := far 0 (by decide); have := far 1 (by decide); have := far 2 (by decide); have := far 3 (by decide)
    have := far 4 (by decide); have := far 5 (by decide); have := far 6 (by decide); have := far 7 (by decide)
    simp only [wordAt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *; simp only [*]; decide +kernel
  · have : (a - 200).toNat < 16 ∨ heapsBoxes a := ((Piece.has_join a).1 ha).imp (boxes a).1 fun h => (hboxes a).1 (memory ▸ h)
    refine ⟨?_, (fun ⟨_, h, _⟩ => nomatch h), fun slip => ?_⟩
    · show ¬ row (0 : Word) code.length a
      simp only [heapsBoxes, row, BitVec.toNat_sub] at *; simp at *; omega
    · have slip : (a - 300).toNat < 8 := slip
      simp only [heapsBoxes, BitVec.toNat_sub] at *; simp at *; omega
  · unfold row; simp; omega

/-- What the code has done after `n` steps, or when it's back. -/
def after (n : Nat) (code : List Byte) : chip.S := runs n (tryNew code)

/-- If the code keeps its promise, then this is what it leaves behind: the answer in two registers, and a heap that's really in memory. -/
theorem left_behind {β : Type} [Passed β] [CanFail β] [CanFail.Tells β] (f : Buf → New β) (code : List Byte) (n : Nat) (short : code.length ≤ 100)
    (stop : ((linux.until 100).step (after n code)).isNone) (keeps : ∀ b h, Heap.Keepable b.address b.size → (Passed.memory b).Apart (Passed.memory h) → Runs linux code b (f b) h) :
    ∃ (b : Buf) (h : Heap) (r : Except OutOfMemory β) (h' : Heap), b.size = 16 ∧ (∀ a, (Passed.memory b).Has a ↔ (a - 200).toNat < 16) ∧ h.head = 400 ∧ Passed.memory h = heapsPiece ∧
      (f b).Goes (Passed.memory (b, h)).Has h r h' ∧ h'.head = 400 ∧ (Passed.memory h').In (after n code).2 ∧ Passed.words 64 r = [(after n code).1.r rax, (after n code).1.r rdx] ∧
      (∀ a, (Passed.memory b).Has a → (Passed.memory r).Has a ∨ (Passed.memory h').Has a) ∧ (Passed.memory r).Apart (Passed.memory h') := by
  obtain ⟨b, h, size, keep, head, memory, boxes, call⟩ := is_a_new_call code short
  have apart : (Passed.memory b).Apart (Passed.memory h) := fun a => Classical.or_iff_not_imp_right.2 fun hh => Classical.not_not.1 fun hb => by
    have hb := (boxes a).1 hb
    have hh : heapsBoxes a := by rw [memory] at hh; unfold heapsPiece at hh; split at hh <;> simp_all
    simp only [heapsBoxes, BitVec.toNat_sub] at hb hh; simp at hb hh; omega
  obtain ⟨r, h', goes, returns, head', kept⟩ := keeps b h keep apart
  obtain ⟨t, run, back, has, -, -⟩ := returns.answers _ _ _ call
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = after n code := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  subst same
  refine ⟨b, h, r, h', size, boxes, head, memory, goes, head'.trans head, fun a v hv => has.memory a v ?_, ?_, fun a ha => kept a (.inl ha), returns.whole.2.2⟩
  · -- The heap's boxes aren't in the answer.
    have := returns.whole.2.2 a
    rcases this with none_ | none_
    · show ((Passed.memory r).join (Passed.memory h')) a = some v; simp [Piece.join, none_, hv]
    · rw [none_] at hv; cases hv
  · have w0 := has.words 0 (show 0 < 2 by decide)
    have w1 := has.words 1 (show 1 < 2 by decide)
    show [orZero CanFail.first r, orZero CanFail.second r] = _
    exact congr (congrArg List.cons (Option.some.inj w0).symm) (congrArg (· :: []) (Option.some.inj w1).symm)

/-- If the notes say what they said at the start, then the heap has just what it had. -/
theorem same_notes {h : Heap} {m : Mem 64} (head : h.head = 400) (in_ : (Passed.memory h).In m) (w₁ : wordAt m 400 = 500) (w₂ : wordAt m 500 = 0) (w₃ : wordAt m 508 = 32) (a : Word) :
    (Passed.memory h).Has a ↔ heapsBoxes a := by
  obtain ⟨l, g, -⟩ := h.notes
  rw [head] at g
  have first_ : (Passed.memory h).word 400 = 500 := (word_in in_ 400 fun i => (g.has _).2 (.inl (by simp only [row, BitVec.toNat_sub]; simp; omega))).trans w₁
  match l, g with
  | [], g => have := first_.symm.trans g.linked; exact absurd this (by decide)
  | x :: l, g =>
    have start : x.start = 500 := g.linked.1.symm.trans first_
    have k := g.rising.2.1
    have in_x (d : Nat) (hd : d < 16) : (Passed.memory h).Has (500 + BitVec.ofNat 64 d) := (g.has _).2 (.inr ⟨x, .head _, by rw [Chunk.Has, start]; simp; omega⟩)
    have size : x.size = 32 := by
      have := g.linked.2.1
      rw [start, word_in in_ (500 + 8) (fun i => by
        have := in_x (8 + i) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)] at this
      have := congrArg BitVec.toNat (w₃.symm.trans this)
      have := g.rising.2.2.1; simp at *; omega
    have last : (Passed.memory h).word x.start = 0 := by rw [start]; exact (word_in in_ 500 fun i => in_x i (by omega)).trans w₂
    have none_ : l = [] := by
      match l, g with
      | [], _ => rfl
      | y :: _, g =>
        have e := g.linked.2.2.1; rw [last] at e
        have := g.rising.2.2.2.1; rw [← e] at this; simp at this; omega
    subst none_
    rw [g.has]; simp only [List.mem_singleton, exists_eq_left, Chunk.Has, start, size, heapsBoxes, row, BitVec.toNat_sub]; simp; omega

/-- `sizeOnly` gets a block and only gives back a number. So the block has to go back to the heap. -/
theorem size_only_keeps_it (b : Buf) (h : Heap) (keep : Heap.Keepable b.address b.size) (apart : (Passed.memory b).Apart (Passed.memory h)) : Runs linux sizeOnly.code b (sizeOnly b) h 104 :=
  sizeOnly.compiled b h apart keep

/-- **A leak.** This code gives the right number, writes nowhere, and says nothing about the block. Nobody would notice, until there's no memory left. -/
def leaks : List Byte := assemble [.mov rax rdi, .num rdx 1, .ret]
example : (after 9 leaks).1.pc = 100 ∧ (after 9 leaks).1.r rax = 16 ∧ (after 9 leaks).1.r rdx = 1 := by decide +kernel
theorem leaking_breaks_it : ¬ ∀ b h, Heap.Keepable b.address b.size → (Passed.memory b).Apart (Passed.memory h) → Runs linux leaks b (sizeOnly b) h := by
  intro keeps
  obtain ⟨b, h, r, h', -, boxes, -, -, goes, head, in_, -, kept, -⟩ := left_behind sizeOnly leaks 9 (by decide) (by decide +kernel) keeps
  obtain rfl := goes.of_done
  have := (kept 200 ((boxes 200).2 (by decide))).resolve_left fun h => h rfl
  exact absurd ((same_notes head in_ (by decide +kernel) (by decide +kernel) (by decide +kernel) 200).1 this) (by decide)

/-- **Always out of memory.** That would be the easiest way to keep a promise that lets a function fail. This function asks for nothing, so there's no error to blame. -/
def givesUp : List Byte := assemble [.num rax 0, .num rdx 0, .ret]
theorem giving_up_breaks_it : ¬ ∀ b h, Heap.Keepable b.address b.size → (Passed.memory b).Apart (Passed.memory h) → Runs linux givesUp b (sizeOnly b) h := by
  intro keeps
  obtain ⟨b, h, r, h', -, -, -, -, goes, -, -, words, -, -⟩ := left_behind sizeOnly givesUp 9 (by decide) (by decide +kernel) keeps
  obtain rfl := goes.of_done
  have : [BitVec.ofNat 64 b.size, (1 : Word)] = [(after 9 givesUp).1.r rax, (after 9 givesUp).1.r rdx] := words
  have := Option.some.inj (congrArg (·[1]?) this)
  revert this; decide +kernel

/-- This one does ask. -/
def another (b : Buf) : New Buf := do
  let _ := b
  let ⟨c, _⟩ ← Buf.new 16
  return c
compile_def another

/-- With 32 free boxes in a row there's no reason to say that memory ran out, and the promise knows that. -/
theorem no_reason_to_give_up : ¬ ∀ b h, Heap.Keepable b.address b.size → (Passed.memory b).Apart (Passed.memory h) → Runs linux givesUp b (another b) h := by
  intro keeps
  obtain ⟨b, h, r, h', -, -, head, memory, goes, -, -, words, -, -⟩ := left_behind another givesUp 9 (by decide) (by decide +kernel) keeps
  obtain ⟨h₁, head₁, more, go⟩ := Asks.Goes.of_ask (n := 16) goes
  obtain ⟨c, is⟩ := h₁.new_works 16 500 fun x hx => ⟨more x (by
      rw [memory]; unfold Piece.Has heapsPiece; rw [ite_eq_left (by right; exact hx)]; nofun), by
    rw [head₁, head]; simp only [row, BitVec.toNat_sub] at *; simp at *; omega⟩
  rw [is] at go
  obtain rfl := go.of_done
  have second : c.1.address = 0 := (Option.some.inj (congrArg (·[1]?) words)).trans (by decide +kernel)
  exact CanFail.there c.1 c.2.keep second

/-- **Handing out a block and keeping it too.** The answer looks fine: 16 zeros that nobody uses, at 516. But the notes still say that they're free, so the next one who asks gets
the same block. -/
def keepsItToo : List Byte := assemble [.num rax 16, .num rdx 516, .ret]
theorem keeping_it_too_breaks_it : ¬ ∀ b h, Heap.Keepable b.address b.size → (Passed.memory b).Apart (Passed.memory h) → Runs linux keepsItToo b (another b) h := by
  intro keeps
  obtain ⟨b, h, r, h', -, -, -, -, -, head, in_, words, -, apart⟩ := left_behind another keepsItToo 9 (by decide) (by decide +kernel) keeps
  have second : orZero CanFail.second r = 516 := (Option.some.inj (congrArg (·[1]?) words)).trans (by decide +kernel)
  have first : orZero CanFail.first r = 16 := (Option.some.inj (congrArg (·[0]?) words)).trans (by decide +kernel)
  match r with
  | .error _ => exact absurd (show (0 : Word) = 516 from second) (by decide)
  | .ok c =>
    have address : c.address = 516 := second
    have size : c.size % 2 ^ 64 = 16 := congrArg BitVec.toNat first
    have mine : (Passed.memory c).Has 516 := (c.has_iff 516).2 (by rw [address]; simp [row]; omega)
    exact (apart 516).elim mine ((same_notes head in_ (by decide +kernel) (by decide +kernel) (by decide +kernel) 516).2 (by decide))

end Tests.X86
