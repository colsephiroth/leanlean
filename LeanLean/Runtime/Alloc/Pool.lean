import LeanLean.Runtime.Alloc.Books

/-! # Layer 5: a pool of cells

All the values that a program makes live in one pool. The functions in here take an empty cell from it, give one back, and let go of a whole value. They're ordinary Lean functions, like the heap's,
and the compiler turns them into machine code.

`Fine` says what's true of a pool between two steps, and it's what the claims about functions that make values promise. -/

namespace LeanLean

variable {bits : Nat} {L : Layout}

attribute [local instance] lowestFirst

/-- One piece of memory with all the cells in it, and one permission for all of it. -/
structure Pool (bits : Nat := 64) where
  bytes : Erased (Piece bits)
  own   : Permission bytes

instance : NoCopy (Pool bits) where

/-- **Math:** words(p) = () and memory(p) = the piece

**English:** a pool has no numbers of its own, because all of it is in memory. Where its desk is, is a number that you hand over next to it. So no register says which boxes belong to the pool, and that's what
`known` is for. The claim about a function that makes values says that too: they're still the same boxes. -/
noncomputable instance : Passed (Pool bits) bits where
  words _ := []
  memory p := p.bytes.out
  known p q := ∀ a, p.bytes.out.Has a ↔ q.bytes.out.Has a
  one {p q _} _ _ _ k mp mq _ _ := by
    obtain ⟨c, ⟨⟩⟩ := p; obtain ⟨d, ⟨⟩⟩ := q
    obtain rfl : c = d := Erased.out_inj <| funext fun a => by
      cases hc : c.out a with
      | none => cases hd : d.out a with
        | none => rfl
        | some v => exact absurd ((k a).2 (show Piece.Has _ _ by rw [Piece.Has, hd]; nofun)) (by rw [Piece.Has, hc]; simp)
      | some v => cases hd : d.out a with
        | none => exact absurd ((k a).1 (show Piece.Has _ _ by rw [Piece.Has, hc]; nofun)) (by rw [Piece.Has, hd]; simp)
        | some w => rw [← mp a v hc, ← mq a w hd]
    rfl

/-! ## Eight boxes of a pool -/

/-- **Math:** n ≤ 64, w + o + 8 ≤ 2ⁿ, and c has the boxes from w + o to w + o + 7

**English:** the eight boxes at `w + o` are there. -/
structure Can (c : Piece bits) (w : Word) (o : Nat) : Prop where
  narrow : bits ≤ 64
  room   : w.toNat + o + 8 ≤ 2 ^ bits
  has    : ∀ y, Tile.Has (w.toNat + o, 8) y → c.Has y

namespace Can
variable {c : Piece bits} {w : Word} {o : Nat}

theorem at_ (h : Can c w o) : w.setWidth bits + BitVec.ofNat bits o = BitVec.ofNat bits (w.toNat + o) := box_at h.narrow (by have := h.room; omega)
theorem row (h : Can c w o) : ∀ x, LeanLean.row (w.setWidth bits + BitVec.ofNat bits o) 8 x → c.Has x := fun x hx => h.has x (by rw [h.at_] at hx; exact (row_tile h.room (by decide)).1 hx)
end Can

namespace Pool

/-- **Math:** at(p, a) = the number that p has at a, where a is box n -/
def getAt (p : @& Pool bits) (a : Address bits) (n : Nat) (h : a = BitVec.ofNat bits n ∧ ∀ x, row a 8 x → p.bytes.out.Has x) : Word :=
  ((⟨a⟩ : Ptr UInt64 bits).readIn (.mk ⟨p.bytes.out.num n⟩) p.own (by
    simp only [Erased.out_mk, Piece.num, ← h.1]; exact Piece.word_part h.2)).toBitVec

/-- **Math:** p becomes p[a ↦ v], where a is box n -/
def setAt (p : Pool bits) (a : Address bits) (n : Nat) (v : Word) (h : a = BitVec.ofNat bits n ∧ ∀ x, row a 8 x → p.bytes.out.Has x) : Pool bits :=
  let q : Ptr UInt64 bits := ⟨a⟩
  let (one, rest) := p.own.cut (.mk (q.holds ⟨p.bytes.out.num n⟩)) (by simp only [Erased.out_mk, Piece.num, ← h.1]; exact Piece.word_part h.2)
  let one := q.write (x := .mk ⟨p.bytes.out.num n⟩) (one.as _ (by simp)) ⟨v⟩
  ⟨.mk (p.bytes.out.putNum (BitVec.ofNat bits n) v), (one.join rest (by
    intro x
    simp only [Erased.out_mk, Piece.without, Ptr.holds]
    split <;> simp_all)).as _ (by
    funext x
    simp only [Erased.out_mk, Piece.join, Piece.without, Piece.putNum, Ptr.holds, ← h.1]
    by_cases hx : (x - a).toNat < 8
    · have : (x - q.addr).toNat < Stored.size UInt64 := hx
      simp only [this, hx, dite_true, ite_true]; rfl
    · have : ¬ (x - q.addr).toNat < Stored.size UInt64 := hx
      simp only [this, hx, dite_false, ite_false, Option.none_or, Option.isSome_none, Bool.false_eq_true])⟩

@[simp] theorem getAt_eq (p : Pool bits) (a : Address bits) (n : Nat) (h) : p.getAt a n h = p.bytes.out.num n := by simp [getAt, Ptr.readIn]
@[simp] theorem setAt_bytes (p : Pool bits) (a : Address bits) (n : Nat) (v : Word) (h) : (p.setAt a n v h).bytes = .mk (p.bytes.out.putNum (BitVec.ofNat bits n) v) := rfl

/-- **Math:** get(p, w, o) = the number that p has at w + o -/
def get (p : @& Pool bits) (w : Word) (o : Nat) (h : Can p.bytes.out w o) : Word := p.getAt (w.setWidth bits + BitVec.ofNat bits o) (w.toNat + o) ⟨h.at_, h.row⟩

@[simp] theorem get_eq (p : Pool bits) (w : Word) (o : Nat) (h : Can p.bytes.out w o) : p.get w o h = p.bytes.out.num (w.toNat + o) := by simp [get]

/-- **Math:** p becomes p[w + o ↦ v] -/
def set (p : Pool bits) (w : Word) (o : Nat) (v : Word) (h : Can p.bytes.out w o) : Pool bits := p.setAt (w.setWidth bits + BitVec.ofNat bits o) (w.toNat + o) v ⟨h.at_, h.row⟩

@[simp] theorem set_bytes (p : Pool bits) (w : Word) (o : Nat) (v : Word) (h : Can p.bytes.out w o) : (p.set w o v h).bytes = .mk (p.bytes.out.putNum (BitVec.ofNat bits (w.toNat + o)) v) := rfl
theorem set_out (p : Pool bits) (w : Word) (o : Nat) (v : Word) (h : Can p.bytes.out w o) : (p.set w o v h).bytes.out = p.bytes.out.putNum (BitVec.ofNat bits (w.toNat + o)) v := by simp

end Pool

/-! ## Who holds what -/

/-- Somebody who has something of a pool: a value, or an empty cell of `n` boxes. If the address of the cell is 0, then it's nothing at all.
Or somebody who knows what the note at the end of the desk says. There's only one note, so only one of them can be there.
Or somebody who knows what's in all the references of this pool. Only one can know that too. A pool belongs to one thread, so these are the references that no other thread can get to.
Or somebody who knows which cells stay for good: only ones in `K`. They also know that all boxes of the pool lie in a row of `n`. -/
inductive Holder where
  | value (w : Word) (m : Made)
  | room (a : Word) (n : Nat)
  | note (s : Word)
  | store (S : List Made)
  | forGood (K : Word → Prop) (n : Nat)

namespace Holder
def words : Holder → List Word
  | value w _ => [w]
  | room .. | note _ | store _ | forGood .. => []
def rooms : Holder → List (Word × Nat)
  | value .. | note _ | store _ | forGood .. => []
  | room a n => if a = 0 then [] else [(a, n)]
def notes : Holder → List Note
  | note s => [.word s]
  | store S => [.store S]
  | forGood K n => [.forGood K n]
  | _ => []
end Holder

/-- **Math:** there are a set M of cells, some free cells and an unused row such that the memory c says just that, every count is right, and for every (w, m) in R, w stands for m. For every forGood(K, n) in R, all boxes of c lie in a row
of n, and every cell in M that has no count is in K.

**English:** the pool is fine, and `R` are all who hold something of it. Each of them has the value that it says there. Every count says how many hold the cell, and every box of the pool is either on the desk,
unused, in a free cell, in an empty cell that somebody in `R` has, or in a cell with something in it. If that one has a count, then somebody holds it. If it has none, then it stays for good, and `.forGood K n` in `R` says
that only the cells in `K` do. So whoever knows that knows that no box is lost. And nothing is given back twice. A reference that leads to itself holds itself, so that one stays too. -/
def Fine (C : Counts L) (desk : Word) (c : Piece bits) (R : List Holder) : Prop :=
  ∃ M free lo hi, Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) ∧ Right L M (R.flatMap Holder.words) ∧ ∀ w m, .value w m ∈ R → Is L M w m

/-- **Math:** max(b - a, 0), where a is the number at desk and b the one at desk + 8

**English:** how many boxes are left that nobody has ever used. -/
noncomputable def Piece.left (c : Piece bits) (desk : Word) : Nat := (c.num (desk.toNat + 8)).toNat.saturatingSub (c.num desk.toNat).toNat

/-! ### Which cells stay for good

A count has only so many bits. If a cell gets more holders than that, then nobody can count them any more, and the cell stays for good. Each holder is a link in the pool or a value that somebody in `R` has. So that can't
happen as long as there are fewer places than that. -/

/-- **Math:** how many (w, m) there are in R

**English:** how many values they have, all together. -/
def held (R : List Holder) : Nat := (R.flatMap Holder.words).length

/-- **Math:** R without every forGood(K, n) for which n + 8 · (held(R) + stack + 1024) > 8 · most

**English:** who still knows which cells stay for good, after a call that needs `stack` boxes of the stack. Everybody does, unless one cell could get more holders than a count can say. A link takes 8 boxes, so the pool has
places for `n / 8` of them. The values in `R` are others, and a function can have some on the stack, and up to 1024 in registers. A value on the stack takes 8 boxes, and this counts one for each box. So a call that may use
1 GB of the stack takes 8 GB off the size of the pool, and not 1. -/
def still (C : Counts L) (R : List Holder) (stack : Nat) : List Holder := R.filter fun
  | .forGood _ n => decide (n + 8 * (held R + stack + 1024) ≤ 8 * C.most)
  | _ => true

/-- **Math:** for every forGood(K, n) in R, n + 8 · (held(R) + d) ≤ 8 · most

**English:** if somebody in `R` knows which cells stay for good, then `d` more values are no problem: no cell can get more holders than a count can say. -/
def Few (C : Counts L) (R : List Holder) (d : Nat) : Prop := ∀ K n, .forGood K n ∈ R → n + 8 * (held R + d) ≤ 8 * C.most

/-- **Math:** for every forGood(K, n) in R, n + 8 · (held(R) + d) ≤ 8 · most + (all boxes of the empty cells in R)

**English:** the same, and there are no links in an empty cell, so each 8 boxes of one make room for one more. -/
def Space (C : Counts L) (R : List Holder) (d : Nat) : Prop := ∀ K n, .forGood K n ∈ R → n + 8 * (held R + d) ≤ 8 * C.most + ((R.flatMap Holder.rooms).map (·.2)).sum

variable {C : Counts L} {desk : Word} {c d : Piece bits} {R : List Holder} {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note}

namespace Few
variable {k l n : Nat} {w : Word} {m : Made}

theorem less (h : Few C R l) (le : k ≤ l) : Few C R k := fun K n i => by have := h K n i; omega
theorem space (h : Few C R k) : Space C R k := fun K n i => by have := h K n i; omega
theorem value (h : Few C R (k + 1)) : Few C (.value w m :: R) k := fun K n i => by
  have := h K n ((List.mem_cons.1 i).resolve_left nofun)
  simp only [held, List.flatMap_cons, Holder.words, List.length_append, List.length_singleton] at *; omega
theorem room (h : Few C R k) : Few C (.room w n :: R) k := fun K n i => h K n ((List.mem_cons.1 i).resolve_left nofun)
theorem store {S : List Made} (h : Few C R k) : Few C (.store S :: R) k := fun K n i => h K n ((List.mem_cons.1 i).resolve_left nofun)
theorem note (h : Few C R k) : Few C (.note w :: R) k := fun K n i => h K n ((List.mem_cons.1 i).resolve_left nofun)
theorem ghost (h : Few C R k) : Few C (Erased.mk R).out k := by rwa [Erased.out_mk]
/-- An empty cell makes room for as many values as it has links. -/
theorem block (h : Few C R k) (ne : w ≠ 0) (le : 8 * l ≤ n) : Space C (.room w n :: R) (k + l) := fun K i m => by
  have := h K i ((List.mem_cons.1 m).resolve_left nofun)
  simp only [held, List.flatMap_cons, Holder.words, Holder.rooms, List.length_append, List.length_nil, List.map_append, List.sum_append, ne, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega
end Few
theorem Space.less {k l : Nat} (h : Space C R l) (le : k ≤ l) : Space C R k := fun K n i => by have := h K n i; omega

theorem still_parts (C : Counts L) (R : List Holder) (stack : Nat) : (still C R stack).flatMap Holder.words = R.flatMap Holder.words ∧ (still C R stack).flatMap Holder.rooms = R.flatMap Holder.rooms := by
  unfold still
  generalize held R = k
  induction R with
  | nil => exact ⟨rfl, rfl⟩
  | cons h R ih =>
    cases h with
    | forGood K n =>
      by_cases ok : n + 8 * (k + stack + 1024) ≤ 8 * C.most <;> simp [ok, Holder.words, Holder.rooms, ih]
    | _ => simp only [List.filter_cons, List.flatMap_cons, ih, ite_true, and_self]

/-- **After a call, there are still few enough.** -/
theorem Few.still {stack k : Nat} (le : k ≤ stack + 1024) : Few C (LeanLean.still C R stack) k := fun K n i => by
  have := of_decide_eq_true (List.mem_filter.1 i).2
  have e : held (LeanLean.still C R stack) = held R := congrArg List.length (still_parts C R stack).1
  rw [e]; omega

/-- If there's little enough memory, everybody still knows it. -/
theorem still_all {stack : Nat} (h : ∀ K n, .forGood K n ∈ R → n + 8 * (held R + stack + 1024) ≤ 8 * C.most) : still C R stack = R :=
  List.filter_eq_self.2 fun h' i => by cases h' with | forGood K n => exact decide_eq_true (h K n i) | _ => rfl
theorem Few.still_all {stack k : Nat} (h : Few C R k) (le : stack + 1024 ≤ k) : LeanLean.still C R stack = R :=
  LeanLean.still_all fun K n i => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left le _)) n) (h K n i)

/-- With more stack, somebody may know less. -/
theorem still_still (C : Counts L) (R : List Holder) {less more : Nat} (le : less ≤ more) : still C (still C R less) more = still C R more := by
  have e : held (still C R less) = held R := congrArg List.length (still_parts C R less).1
  unfold still at *
  rw [List.filter_filter, e]
  refine List.filter_congr fun h _ => ?_
  cases h with
  | forGood K n => simp only [← Bool.decide_and]; exact decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.add_le_add_left le _) _)) _) h⟩⟩
  | _ => rfl
theorem still_note (C : Counts L) (s : Word) (R : List Holder) (stack : Nat) : still C (.note s :: R) stack = .note s :: still C R stack := rfl
theorem still_store (C : Counts L) (S : List Made) (R : List Holder) (stack : Nat) : still C (.store S :: R) stack = .store S :: still C R stack := rfl

theorem Good.left (g : Good C desk c M free rooms lo hi notes) : c.left desk = hi - lo := by
  have := g.new_in; have := g.order; have := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  rw [Piece.left, Nat.saturatingSub_eq, g.low, g.high, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Math:** if c is exactly the n boxes from desk on, at(c, desk) = desk + 4096, at(c, desk + 8) = desk + n, and at(c, desk + s) = 0 for every other s on the desk, then the pool is fine and nobody holds
anything of it, no cell in it stays for good, and left(c) = n - 4096

**English:** this is how a pool begins. The first number on the desk says that everything after the desk is unused, the second one where that ends, and there are no free cells yet. -/
theorem Fine.start {n : Nat} (narrow : bits ≤ 64) (d8 : desk.toNat % 8 = 0) (d1 : 1 ≤ desk.toNat) (n8 : n % 8 = 0) (long : deskSize ≤ n) (room : desk.toNat + n < 2 ^ bits)
    (has : ∀ y, c.Has y ↔ Tile.Has (desk.toNat, n) y) (low : c.num desk.toNat = desk + BitVec.ofNat 64 deskSize) (high : c.num (desk.toNat + 8) = desk + BitVec.ofNat 64 n)
    (empty : ∀ s, s % 8 = 0 → 16 ≤ s → s < deskSize → c.num (desk.toNat + s) = 0) : Fine C desk c [.forGood (fun _ => False) n] ∧ c.left desk = n - deskSize := by
  have small := Nat.pow_le_pow_right (n := 2) (by decide) narrow
  have e : ∀ k, k ≤ n → desk + BitVec.ofNat 64 k = BitVec.ofNat 64 (desk.toNat + k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have g : Good C desk c [] [] [] (desk.toNat + deskSize) (desk.toNat + n) [.forGood (fun _ => False) n] := by
    refine ⟨narrow, ⟨fun y => ?_, ?_, ?_⟩, by omega, by rw [low, e _ long], by rw [high, e _ (Nat.le_refl _)], fun s h => have k := h.spot; empty _ k.2.2.2.2 k.2.2.1 (by omega), nofun, nofun, fun s i => ?_, ⟨Nat.zero_le _, Nat.zero_le _⟩, nofun⟩
    rotate_right
    · cases List.mem_singleton.1 i; exact ⟨⟨desk.toNat, fun y hy => (has y).1 hy⟩, nofun⟩
    · rw [has]; simp only [tiles, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Tile.Has]; omega
    · simp only [tiles, List.map_nil, List.append_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, Tile.Apart, List.Pairwise.nil, and_true]
      exact ⟨fun _ h => h ▸ .inl (Nat.le_refl _), nofun⟩
    · simp only [tiles, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
      have : deskSize % 8 = 0 := by decide
      rintro t (rfl | rfl)
      · exact ⟨d1, d8, this, by simp only; omega⟩
      · exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  exact ⟨⟨[], [], _, _, g, ⟨.nil, nofun, nofun, by simp [uses, Holder.words], nofun⟩, by simp⟩, by rw [g.left]; omega⟩

/-! A function that gets functions asks for somebody who knows how much of the stack is left, with `.note s` in `R`, and one that works with references for somebody who knows what's in those, with `.store S`. This is
where the first one comes from. -/

/-- **Math:** if the pool is fine, and nobody in R says what the note says, then it's fine with a `.note s` more, where s is the number that's there

**English:** whoever has the pool can look at the note. -/
theorem Fine.first_note (h : Fine C desk c R) (none_ : (R.flatMap Holder.notes).filterMap Note.word? = []) : Fine C desk c (.note (c.num (desk.toNat + noteAt)) :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, { g with noted := fun s i => ?_, one := ?_, known := fun o m k => let ⟨t, i, j⟩ := g.known o m k; ⟨t, .tail _ i, j⟩ }, r, fun w m i => v w m ((List.mem_cons.1 i).resolve_left nofun)⟩
  · rcases List.mem_cons.1 i with rfl | i
    · rfl
    · exact g.noted s i
  · refine ⟨?_, g.one.2⟩
    show (_ :: (R.flatMap Holder.notes).filterMap Note.word?).length ≤ 1
    rw [none_]; exact Nat.le_refl _
/-- **Math:** if the pool is fine, and nobody in R knows of any references, then it's fine with a `.store []` more

**English:** if nobody knows of a reference, there is none. -/
theorem Fine.first_store (h : Fine C desk c R) (none_ : ¬ Note.Refs (R.flatMap Holder.notes)) : Fine C desk c (.store [] :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have no (o : Obj) (m : o ∈ M) (i : Nat) (e : o.form = .ref i) : False := none_ (g.known o m (by rw [e]; rfl))
  refine ⟨M, free, lo, hi, { g with noted := fun s i => ?_, one := ?_, known := fun o m k => (none_ (g.known o m k)).elim }, r, fun w m i => v w m ((List.mem_cons.1 i).resolve_left nofun)⟩
  · rcases List.mem_cons.1 i with rfl | i
    · exact ⟨fun o m i e => (no o m i e).elim, fun o m _ _ i e _ => (no o m i e).elim⟩
    · exact g.noted s i
  · have : (R.flatMap Holder.notes).filterMap Note.store? = [] := List.filterMap_eq_nil_iff.2 fun n i => by cases n <;> first | rfl | exact (none_ ⟨_, i, rfl⟩).elim
    refine ⟨g.one.1, ?_⟩
    show (_ :: (R.flatMap Holder.notes).filterMap Note.store?).length ≤ 1
    rw [this]; exact Nat.le_refl _

/-- **Somebody may know less.** -/
theorem Fine.less {R' : List Holder} (words : R'.flatMap Holder.words = R.flatMap Holder.words) (rooms : R'.flatMap Holder.rooms = R.flatMap Holder.rooms) (few : Note.Fewer (R'.flatMap Holder.notes) (R.flatMap Holder.notes))
    (vals : ∀ w m, .value w m ∈ R' → .value w m ∈ R) (h : Fine C desk c R) : Fine C desk c R' := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  exact ⟨M, free, lo, hi, by rw [rooms]; exact g.fewer few, by rw [words]; exact r, fun w m i => v w m (vals w m i)⟩

private theorem notes_sublist {R' : List Holder} (h : R'.Sublist R) : (R'.flatMap Holder.notes).Sublist (R.flatMap Holder.notes) := by
  induction h with
  | slnil => exact .slnil
  | cons h _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right ..)
  | cons_cons h _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (List.Sublist.refl _).append ih

theorem Fine.still {A : List Holder} {stack : Nat} (h : Fine C desk c (A ++ R)) : Fine C desk c (A ++ LeanLean.still C R stack) := by
  have sub : (LeanLean.still C R stack).Sublist R := List.filter_sublist
  have notes := notes_sublist ((List.Sublist.refl A).append sub)
  refine h.less (by rw [List.flatMap_append, List.flatMap_append, (still_parts C R stack).1]) (by rw [List.flatMap_append, List.flatMap_append, (still_parts C R stack).2])
    ⟨fun t i => .inl (notes.subset i), (notes.filterMap _).length_le, (notes.filterMap _).length_le, ?_⟩ fun w m i => ((List.Sublist.refl A).append sub).subset i
  rintro ⟨t, i, k⟩
  obtain ⟨h, i, j⟩ := List.mem_flatMap.1 i
  refine ⟨t, List.mem_flatMap.2 ⟨h, ?_, j⟩, k⟩
  rcases List.mem_append.1 i with i | i
  · exact List.mem_append_left _ i
  · refine List.mem_append_right _ (List.mem_filter.2 ⟨i, ?_⟩)
    cases h with
    | forGood K n => cases List.mem_singleton.1 j; cases k
    | _ => rfl

/-- **For every pool there's a set of cells that stay for good.** Whoever has the pool can say so from now on. -/
theorem Fine.forGood {n : Nat} (h : Fine C desk c R) (row : ∃ s, ∀ y, c.Has y → s ≤ y.toNat ∧ y.toNat < s + n) : ∃ K, Fine C desk c (.forGood K n :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨fun a => ∃ o ∈ M, o.count = none ∧ o.at_ = a, M, free, lo, hi, { g with noted := fun s i => ?_, one := g.one, known := fun o m k => let ⟨t, i, j⟩ := g.known o m k; ⟨t, .tail _ i, j⟩ }, r, fun w m i => v w m ((List.mem_cons.1 i).resolve_left nofun)⟩
  rcases List.mem_cons.1 i with rfl | i
  · exact ⟨row, fun o m e => ⟨o, m, e, rfl⟩⟩
  · exact g.noted s i

/-- The boxes on the desk are there. -/
theorem Good.can_desk (g : Good C desk c M free rooms lo hi notes) {o : Nat} (h : o + 8 ≤ deskSize) : Can c desk o :=
  ⟨g.narrow, by have := g.desk_in; omega, fun y hy => g.desk_has (by simp only [Tile.Has] at *; omega)⟩
theorem Fine.can_desk (h : Fine C desk c R) {o : Nat} (ho : o + 8 ≤ deskSize) : Can c desk o := let ⟨_, _, _, _, g, _⟩ := h; g.can_desk ho

theorem Good.shelf_first (g : Good C desk c M free rooms lo hi notes) {n : Nat} (size : IsSize n) (ne : c.num (desk.toNat + slotOf n) ≠ 0) :
    (c.num (desk.toNat + slotOf n), n) ∈ free := by
  have := g.shelf n size
  cases h : LeanLean.shelf free n with
  | nil => rw [h] at this; exact absurd this ne
  | cons a l => rw [h] at this; exact Good.mem_shelf (by rw [h, this.1]; exact .head _)

theorem Fine.can_first (h : Fine C desk c R) {n : Nat} (size : IsSize n) (ne : c.num (desk.toNat + slotOf n) ≠ 0) : Can c (c.num (desk.toNat + slotOf n)) 0 := by
  obtain ⟨_, _, _, _, g, _⟩ := h
  have m := g.shelf_first size ne
  have k := g.free_in m; have := size.spot
  simp only at k
  exact ⟨g.narrow, by omega, fun y hy => g.free_has m (by simp only [Tile.Has] at *; omega)⟩

theorem rooms_cons {a : Word} {n : Nat} (ne : a ≠ 0) : (Holder.room a n :: R).flatMap Holder.rooms = (a, n) :: R.flatMap Holder.rooms := by
  rw [List.flatMap_cons, Holder.rooms, ite_eq_right ne]; rfl
theorem rooms_none {n : Nat} : (Holder.room 0 n :: R).flatMap Holder.rooms = R.flatMap Holder.rooms := by simp [Holder.rooms]

/-- An empty cell that isn't there is as good as none. -/
theorem Fine.nothing {n : Nat} : Fine C desk c (.room 0 n :: R) ↔ Fine C desk c R := by
  simp only [Fine, rooms_none, show (Holder.room 0 n :: R).flatMap Holder.words = R.flatMap Holder.words from rfl, show (Holder.room 0 n :: R).flatMap Holder.notes = R.flatMap Holder.notes from rfl]
  simp

theorem Fine.pop {n : Nat} (h : Fine C desk c R) (size : IsSize n) (ne : c.num (desk.toNat + slotOf n) ≠ 0) :
    Fine C desk (c.putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) (c.num (c.num (desk.toNat + slotOf n)).toNat)) (.room (c.num (desk.toNat + slotOf n)) n :: R) ∧
      (c.putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) (c.num (c.num (desk.toNat + slotOf n)).toNat)).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  obtain ⟨free', g'⟩ := g.pop size rfl ne
  exact ⟨⟨M, free', lo, hi, by rw [rooms_cons ne]; exact g', r, fun w m k => v w m (by simpa using k)⟩, g'.left.trans g.left.symm⟩

theorem Fine.bump {n : Nat} (h : Fine C desk c R) (n8 : n % 8 = 0) (fits : n ≤ c.left desk) :
    c.num desk.toNat ≠ 0 ∧ Fine C desk (c.putNum (BitVec.ofNat bits desk.toNat) (c.num desk.toNat + BitVec.ofNat 64 n)) (.room (c.num desk.toNat) n :: R) ∧
      (c.putNum (BitVec.ofNat bits desk.toNat) (c.num desk.toNat + BitVec.ofNat 64 n)).left desk + n = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  rw [g.left] at fits
  have := g.new_in; have := g.order; have := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have g' := g.bump n8 fits
  rw [g.low, ← BitVec.ofNat_add]
  have ne : BitVec.ofNat 64 lo ≠ 0 := fun e => by have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  exact ⟨ne, ⟨M, free, lo + n, hi, by rw [rooms_cons ne]; exact g', r, fun w m k => v w m (by simpa using k)⟩, by rw [g'.left, g.left]; omega⟩

theorem Fine.push {n : Nat} {a : Word} (h : Fine C desk c (.room a n :: R)) (ne : a ≠ 0) (size : IsSize n) :
    Fine C desk ((c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))).putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) a) R ∧
      ((c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))).putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) a).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  rw [rooms_cons ne] at g
  exact ⟨⟨M, _, lo, hi, g.push size, r, fun w m k => v w m (.tail _ k)⟩, (g.push size).left.trans g.left.symm⟩

/-- The boxes of an empty cell are there. -/
theorem Fine.can_room {n o : Nat} {a : Word} (h : Fine C desk c (.room a n :: R)) (ne : a ≠ 0) (ho : o + 8 ≤ n) : Can c a o := by
  obtain ⟨_, _, _, _, g, _⟩ := h
  rw [rooms_cons ne] at g
  have := g.room_in (.head _)
  simp only at this
  exact ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩

/-- Put something in one place, and everything else can still be found. -/
theorem Can.put {w w' v : Word} {o o' : Nat} (h : Can c w o) (h' : Can c w' o') : Can (c.putNum (BitVec.ofNat bits (w'.toNat + o')) v) w o :=
  ⟨h.narrow, h.room, fun y hy => (Piece.has_putNum h'.room h'.has y).2 (h.has y hy)⟩

/-! ## The note at the end of the desk -/

theorem Fine.noted {s : Word} {A B : List Holder} (h : Fine C desk c (A ++ .note s :: B)) : c.num (desk.toNat + noteAt) = s := by
  obtain ⟨M, free, lo, hi, g, -⟩ := h
  exact g.noted (.word s) (List.mem_flatMap.2 ⟨.note s, List.mem_append_right _ (.head _), .head _⟩)

/-- Whoever doesn't know what the note says doesn't care. -/
theorem Note.others (t : Word) : ∀ {notes : List Note}, notes.filterMap Note.word? = [] → notes.map (Note.write t) = notes
  | [], _ => rfl
  | .store S :: _, h => congrArg (Note.store S :: ·) (Note.others t h)
  | .refs :: _, h => congrArg (Note.refs :: ·) (Note.others t h)
  | .forGood K n :: _, h => congrArg (Note.forGood K n :: ·) (Note.others t h)

/-- **Write something else down.** Whoever knows what the note says knows it afterwards too, and nothing else changes. -/
theorem Fine.renote {s : Word} (t : Word) {A B : List Holder} (h : Fine C desk c (A ++ .note s :: B)) :
    Fine C desk (c.putNum (BitVec.ofNat bits (desk.toNat + noteAt)) t) (A ++ .note t :: B) ∧ (c.putNum (BitVec.ofNat bits (desk.toNat + noteAt)) t).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have g' := g.renote t
  have none_ : (A ++ .note t :: B).flatMap Holder.notes = ((A ++ .note s :: B).flatMap Holder.notes).map (Note.write t) := by
    have one := g.one.1
    rw [List.flatMap_append, List.flatMap_cons, List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, show ((Holder.note s).notes.filterMap Note.word?).length = 1 from rfl] at one
    have a : (A.flatMap Holder.notes).filterMap Note.word? = [] := List.eq_nil_of_length_eq_zero (by omega)
    have b : (B.flatMap Holder.notes).filterMap Note.word? = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, Note.others t a, Note.others t b]; rfl
  refine ⟨⟨M, free, lo, hi, ?_, ?_, fun w m k => v w m ?_⟩, g'.left.trans g.left.symm⟩
  · rw [none_, show (A ++ .note t :: B).flatMap Holder.rooms = (A ++ .note s :: B).flatMap Holder.rooms by simp only [List.flatMap_append, List.flatMap_cons, Holder.rooms]]; exact g'
  · rw [show (A ++ .note t :: B).flatMap Holder.words = (A ++ .note s :: B).flatMap Holder.words by simp only [List.flatMap_append, List.flatMap_cons, Holder.words]]; exact r
  · rcases List.mem_append.1 k with k | k
    · exact List.mem_append_left _ k
    · rcases List.mem_cons.1 k with k | k
      · cases k
      · exact List.mem_append_right _ (.tail _ k)

/-- What's true after somebody wrote f(s) where it said s. -/
structure Renoted (C : Counts L) (desk : Word) (f : Word → Word) (P P' : Pool bits) : Prop where
  fine : ∀ {A : List Holder} {s : Word} {B : List Holder}, Fine C desk P.bytes.out (A ++ .note s :: B) → Fine C desk P'.bytes.out (A ++ .note (f s) :: B)
  left : P'.bytes.out.left desk = P.bytes.out.left desk

/-- **Take 256 off** the number in the note. -/
def spendNote (C : Counts L) (desk : Word) (P : Pool bits) (h : ∃ A s B, Fine C desk P.bytes.out (A ++ .note s :: B)) : {P' : Pool bits // Renoted C desk (· - 256) P P'} :=
  have can : Can P.bytes.out desk noteAt := by obtain ⟨_, _, _, h⟩ := h; exact h.can_desk (by decide)
  ⟨P.set desk noteAt (P.get desk noteAt can - 256) can, fun h => by
    rw [Pool.set_out, Pool.get_eq, h.noted]; exact (h.renote _).1, by
    obtain ⟨_, _, _, h⟩ := h; rw [Pool.set_out]; exact (h.renote _).2⟩

/-- **Put them back.** -/
def restoreNote (C : Counts L) (desk : Word) (P : Pool bits) (h : ∃ A s B, Fine C desk P.bytes.out (A ++ .note s :: B)) : {P' : Pool bits // Renoted C desk (· + 256) P P'} :=
  have can : Can P.bytes.out desk noteAt := by obtain ⟨_, _, _, h⟩ := h; exact h.can_desk (by decide)
  ⟨P.set desk noteAt (P.get desk noteAt can + 256) can, fun h => by
    rw [Pool.set_out, Pool.get_eq, h.noted]; exact (h.renote _).1, by
    obtain ⟨_, _, _, h⟩ := h; rw [Pool.set_out]; exact (h.renote _).2⟩

/-! ## Taking a cell, and giving it back -/

/-- What `take` promises. -/
structure Taken (C : Counts L) (desk : Word) (n : Nat) (P : Pool bits) (R : List Holder) (a : Word) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out (.room a n :: R)
  left : a ≠ 0 → P.bytes.out.left desk ≤ P'.bytes.out.left desk + n
  full : a = 0 → P.bytes.out.left desk < n

/-- **Take an empty block** of `n` boxes, and get its address. 0 means that there's no room. `s` is the block's place on the desk.

First it looks for one that somebody gave back. If there's none, it takes boxes that nobody has ever used. -/
def takeAt (C : Counts L) (desk : Word) (n s : Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out R.out ∧ IsSize n ∧ s = slotOf n) :
    {r : Word × Pool bits // Taken C desk n P R.out r.1 r.2} :=
  have spot := h.2.1.spot
  have can : Can P.bytes.out desk s := h.1.can_desk (by rw [h.2.2]; exact spot.2.2.2.1)
  let a := P.get desk s can
  have ha : a = P.bytes.out.num (desk.toNat + slotOf n) := (P.get_eq ..).trans (by rw [h.2.2])
  if ne : a = 0 then
    let lo := P.get desk 0 (h.1.can_desk (by decide))
    let hi := P.get desk 8 (h.1.can_desk (by decide))
    have hl : (hi - lo).toNat = P.bytes.out.left desk := by
      obtain ⟨⟨_, _, l, u, g, _⟩, _⟩ := h
      have := g.new_in; have := g.order; have := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
      simp only [lo, hi, Pool.get_eq, g.left, Nat.add_zero, g.low, g.high]
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    if few : (hi - lo).toNat < n then
      ⟨(0, P), ⟨Fine.nothing.2 h.1, fun h => absurd rfl h, fun _ => by rw [← hl]; exact few⟩⟩
    else
      have k := h.1.bump spot.1 (by rw [← hl]; exact Nat.le_of_not_lt few)
      ⟨(lo, P.set desk 0 (lo + BitVec.ofNat 64 n) (h.1.can_desk (by decide))), by
        simp only [lo, Pool.get_eq, Nat.add_zero]
        exact ⟨by simpa using k.2.1, fun _ => by simpa using Nat.le_of_eq k.2.2.symm, fun e => absurd e k.1⟩⟩
  else
    let next := P.get a 0 (by rw [ha]; exact h.1.can_first h.2.1 (ha ▸ ne))
    ⟨(a, P.set desk s next can), by
      have k := h.1.pop h.2.1 (ha ▸ ne)
      simp only [next, Pool.get_eq, Nat.add_zero, ha, h.2.2]
      exact ⟨by simpa using k.1, fun _ => by simpa using Nat.le_trans (Nat.le_of_eq k.2.symm) (Nat.le_add_right ..), fun e => absurd e (ha ▸ ne)⟩⟩

theorem small_size {n : Nat} (h : n % 8 = 0 ∧ 16 ≤ n ∧ n < cellTop) : IsSize n := .inl h

/-- **Take an empty cell** of `n` boxes. -/
def take (C : Counts L) (desk : Word) (n : Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out R.out ∧ n % 8 = 0 ∧ 16 ≤ n ∧ n < cellTop) :
    {r : Word × Pool bits // Taken C desk n P R.out r.1 r.2} := takeAt C desk n n R P ⟨h.1, small_size h.2, (slotOf_small h.2.2.2).symm⟩

/-- What `back` promises. -/
structure Same (C : Counts L) (desk : Word) (P : Pool bits) (R : List Holder) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out R
  left : P.bytes.out.left desk ≤ P'.bytes.out.left desk

/-- **Give an empty block back.** If it's 0, there's nothing to do. `s` is its place on the desk. -/
def backAt (C : Counts L) (desk a : Word) (n : Erased Nat) (s : Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out (.room a n.out :: R.out) ∧ IsSize n.out ∧ s = slotOf n.out) :
    {P' : Pool bits // Same C desk P R.out P'} :=
  if ne : a = 0 then ⟨P, Fine.nothing.1 (ne ▸ h.1), Nat.le_refl _⟩ else
    have spot := h.2.1.spot
    have can : Can P.bytes.out desk s := h.1.can_desk (by rw [h.2.2]; exact spot.2.2.2.1)
    have can' : Can P.bytes.out a 0 := h.1.can_room ne (by omega)
    let P₁ := P.set a 0 (P.get desk s can) can'
    ⟨P₁.set desk s a (by simpa [P₁] using can.put can'), by
      have k := h.1.push ne h.2.1
      simp only [P₁, Pool.get_eq, h.2.2]
      exact ⟨by simpa using k.1, by simpa using Nat.le_of_eq k.2.symm⟩⟩

/-- **Give an empty cell back.** -/
def back (C : Counts L) (desk a : Word) (n : Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out (.room a n :: R.out) ∧ n % 8 = 0 ∧ 16 ≤ n ∧ n < cellTop) :
    {P' : Pool bits // Same C desk P R.out P'} := backAt C desk a (.mk n) n R P (by rw [Erased.out_mk]; exact ⟨h.1, small_size h.2, (slotOf_small h.2.2.2).symm⟩)

end LeanLean
