import LeanLean.Machine.Buf
import LeanLean.Machine.Account

/-! # Layer 5: the heap

This is the part that hands out memory and takes it back. It's a normal Lean function on memory that it owns, and it's compiled like any other one. So there's nothing
here that anybody has to trust.

Whoever starts the program hands over a block, and `Heap.make` turns that into a heap. The heap keeps its notes in the free memory itself: each free chunk says in its first
eight bytes where the next one is, and in the next eight how big it is. The chunks are in order, and no two of them touch. So which boxes are free says all there is to say
about a heap: give back everything that you took, and it's just as good as before.
-/

namespace LeanLean

variable {bits : Nat}

-- The heap writes its notes with the lowest byte first.
attribute [local instance] lowestFirst

/-! ## Reading and writing eight bytes somewhere in a piece -/

namespace Piece

/-- **Math:** Σ c(a + k) · 2⁸ᵏ for k from 0 to 7

**English:** the number that's in these eight boxes. -/
noncomputable def number (c : Piece bits) (a : Address bits) : Word := (Stored.ofBytes (α := UInt64) fun i => (c (a + BitVec.ofNat bits i)).getD 0).toBitVec

/-- **Math:** number(c, a) mod 2ⁿ, if addresses have n bits

**English:** the address that's in these eight boxes. A note is always eight boxes long, also when an address needs fewer. So `Buf.new` gives the same number of boxes on every computer. -/
noncomputable def word (c : Piece bits) (a : Address bits) : Address bits := (c.number a).setWidth bits

/-- **Math:** c[a + k ↦ byte k of w] for k from 0 to 7 -/
def putWord (c : Piece bits) (a w : Address bits) : Piece bits := fun x => if (x - a).toNat < 8 then some ((w.setWidth 64).extractLsb' (8 * (x - a).toNat) 8) else c x

/-- **Math:** c restricted to {a, …, a + n - 1} -/
def only (c : Piece bits) (a : Address bits) (n : Nat) : Piece bits := fun x => if (x - a).toNat < n then c x else none

private theorem in_the_row {a x : Address bits} {n : Nat} (h : row a n x) : ∃ i < n, i < 2 ^ bits ∧ x = a + BitVec.ofNat bits i :=
  ⟨_, h, (x - a).isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

private theorem from_start (a : Address bits) {i : Nat} (h : i < 2 ^ bits) : (a + BitVec.ofNat bits i - a).toNat = i := Address.from_start a h

private theorem apart (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : let w := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧ w.extractLsb' 8 8 = b1 ∧ w.extractLsb' 16 8 = b2 ∧ w.extractLsb' 24 8 = b3 ∧ w.extractLsb' 32 8 = b4 ∧
      w.extractLsb' 40 8 = b5 ∧ w.extractLsb' 48 8 = b6 ∧ w.extractLsb' 56 8 = b7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem word_part {c : Piece bits} {a : Address bits} (h : ∀ x, row a 8 x → c.Has x) : ((⟨a⟩ : Ptr UInt64 bits).holds ⟨c.number a⟩).PartOf c := by
  intro x v hv
  simp only [Ptr.holds] at hv
  split at hv <;> rename_i hx
  · cases hv
    obtain ⟨i, hi, hi', rfl⟩ := in_the_row hx
    have e := from_start a hi'
    simp only [e]
    have := h _ hx
    cases hc : c (a + BitVec.ofNat bits i) with
    | none => exact absurd hc this
    | some b =>
      congr 1
      have sz : i < Stored.size UInt64 := hi
      -- Take the number apart again.
      have back : ∀ f : Fin 8 → Byte, ∀ k : Fin 8, (Stored.ofBytes (α := UInt64) f).toBitVec.extractLsb' (8 * k) 8 = f k := by
        intro f k
        have := apart (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
        match k with
        | 0 => exact this.1
        | 1 => exact this.2.1
        | 2 => exact this.2.2.1
        | 3 => exact this.2.2.2.1
        | 4 => exact this.2.2.2.2.1
        | 5 => exact this.2.2.2.2.2.1
        | 6 => exact this.2.2.2.2.2.2.1
        | 7 => exact this.2.2.2.2.2.2.2
      have := back (fun i => (c (a + BitVec.ofNat bits i)).getD 0) ⟨i, hi⟩
      simp only [hc, Option.getD_some] at this
      exact this.symm
  · cases hv

theorem word_congr {c d : Piece bits} {a : Address bits} (h : ∀ x, row a 8 x → c x = d x) : c.word a = d.word a := by
  unfold word number; congr 3; funext i
  have hi : i.val < 8 := i.2
  rw [h _ (Nat.lt_of_le_of_lt ?_ hi)]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_le ..

theorem has_putWord {c : Piece bits} {a w : Address bits} (h : ∀ x, row a 8 x → c.Has x) (x : Address bits) : (c.putWord a w).Has x ↔ c.Has x := by
  simp only [Has, putWord]; split <;> rename_i hx
  · exact ⟨fun _ => h x hx, fun _ => nofun⟩
  · exact Iff.rfl

/-- What was put there is there, if an address fits in eight boxes, and if there are eight boxes. -/
theorem word_putWord (narrow : bits ≤ 64) (room : 8 ≤ 2 ^ bits) (c : Piece bits) (a w : Address bits) : (c.putWord a w).word a = w := by
  have e (i : Nat) (hi : i < 8) : (c.putWord a w (a + BitVec.ofNat bits i)).getD 0 = (w.setWidth 64).extractLsb' (8 * i) 8 := by
    simp only [putWord, from_start a (show i < 2 ^ bits by omega), hi, ite_true, Option.getD_some]
  have : (fun i : Fin 8 => (c.putWord a w (a + BitVec.ofNat bits i)).getD 0) = Stored.toBytes (⟨w.setWidth 64⟩ : UInt64) := funext fun i => e i i.2
  have number : (c.putWord a w).number a = w.setWidth 64 := congrArg UInt64.toBitVec ((congrArg _ this).trans (Stored.back (⟨w.setWidth 64⟩ : UInt64)))
  rw [word, number]
  apply BitVec.eq_of_toNat_eq
  have := w.isLt; have := Nat.pow_le_pow_right (n := 2) (by decide) narrow
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := w.toNat) (by omega), Nat.mod_eq_of_lt w.isLt]

theorem word_putWord_other {c : Piece bits} {a b w : Address bits} (h : ∀ x, row b 8 x → ¬ row a 8 x) : (c.putWord a w).word b = c.word b :=
  word_congr fun x hx => ite_eq_right (h x hx)

theorem only_part (c : Piece bits) (a : Address bits) (n : Nat) : (c.only a n).PartOf c := by intro x v h; simp only [only] at h; split at h <;> simp_all
theorem has_only {c : Piece bits} {a : Address bits} {n : Nat} (x : Address bits) : (c.only a n).Has x ↔ row a n x ∧ c.Has x := by
  simp only [Has, only]; split <;> rename_i h
  · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.1 h⟩
theorem has_without {c a : Piece bits} (x : Address bits) : (c.without a).Has x ↔ c.Has x ∧ ¬ a.Has x := by
  simp only [Has, without]; cases a x <;> simp
theorem has_join {a b : Piece bits} (x : Address bits) : (a.join b).Has x ↔ a.Has x ∨ b.Has x := by
  simp only [Has, join]; cases a x <;> simp

end Piece

/-- **Math:** loadWord(own, a) = the number that c has at a

**English:** load an address from somewhere in a piece that you have, or that somebody lent you. It's in eight boxes, the lowest byte first. -/
def Permission.loadWord {c : Erased (Piece bits)} (own : @& Permission c) (a : Address bits) (h : ∀ x, row a 8 x → c.out.Has x) : Address bits :=
  ((⟨a⟩ : Ptr UInt64 bits).readIn (.mk ⟨c.out.number a⟩) own (by simpa using Piece.word_part h)).toBitVec.setWidth bits

@[simp] theorem Permission.loadWord_eq {c : Erased (Piece bits)} (own : Permission c) (a : Address bits) (h : ∀ x, row a 8 x → c.out.Has x) :
    own.loadWord a h = c.out.word a := by simp [loadWord, Ptr.readIn, Piece.word]

/-- **Math:** c becomes c[a ↦ w]

**English:** store an address somewhere in a piece that you have. It takes eight boxes, with zeros at the end if it's shorter than that. -/
def Permission.storeWord {c : Erased (Piece bits)} (own : Permission c) (a w : Address bits) (h : ∀ x, row a 8 x → c.out.Has x) : Permission (.mk (c.out.putWord a w)) :=
  let p : Ptr UInt64 bits := ⟨a⟩
  let (one, rest) := own.cut (.mk (p.holds ⟨c.out.number a⟩)) (by simpa using Piece.word_part h)
  let one := p.write (x := .mk ⟨c.out.number a⟩) (one.as _ (by simp)) ⟨w.setWidth 64⟩
  (one.join rest (by
    intro x
    simp only [Erased.out_mk, Piece.without, Ptr.holds]
    split <;> simp_all)).as _ (by
    funext x
    simp only [Erased.out_mk, Piece.join, Piece.without, Piece.putWord, Ptr.holds]
    by_cases hx : (x - a).toNat < 8
    · have : (x - p.addr).toNat < Stored.size UInt64 := hx
      simp only [this, hx, dite_true, ite_true]; rfl
    · have : ¬ (x - p.addr).toNat < Stored.size UInt64 := hx
      simp only [this, hx, dite_false, ite_false, Option.none_or, Option.isSome_none, Bool.false_eq_true])

/-! ## Chunks -/

/-- A row of free boxes: where it starts, and how long it is. -/
structure Chunk (bits : Nat) where
  start : Address bits
  size  : Nat

namespace Heap

/-- **English:** this box is one of the chunk's. -/
def _root_.LeanLean.Chunk.Has (x : Chunk bits) (a : Address bits) : Prop := x.start.toNat ≤ a.toNat ∧ a.toNat < x.start.toNat + x.size

theorem row_iff {a x : Address bits} {n : Nat} (h : a.toNat + n ≤ 2 ^ bits) : row a n x ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  have := a.isLt; have := x.isLt; have := Address.sub_either x a
  simp only [row]; omega

/-- **Math:** f →ᶜ x₁ →ᶜ x₂ →ᶜ … →ᶜ g

**English:** the notes in memory say: the first chunk is at `f`, each one says where the next one is and how big it is itself, and the last one says `g`. -/
def Linked (c : Piece bits) : Address bits → List (Chunk bits) → Address bits → Prop
  | f, [], g => f = g
  | f, x :: l, g => f = x.start ∧ c.word (x.start + 8) = BitVec.ofNat bits x.size ∧ Linked c (c.word x.start) l g

/-- **Math:** lo ≤ x₁, x₁ + |x₁| ≤ x₂, x₂ + |x₂| ≤ x₃, …, and all of it is below 2ⁿ, if addresses have n bits, and every |xᵢ| ≥ 16

**English:** the chunks are in order, they share no box, and each one has room for its notes. -/
def Rising : Nat → List (Chunk bits) → Prop
  | _, [] => True
  | lo, x :: l => lo ≤ x.start.toNat ∧ 16 ≤ x.size ∧ x.start.toNat + x.size < 2 ^ bits ∧ Rising (x.start.toNat + x.size) l

/-- **English:** no chunk ends where the next one starts. Otherwise the two would be one. -/
def Tight : List (Chunk bits) → Prop
  | x :: y :: l => x.start.toNat + x.size ≠ y.start.toNat ∧ Tight (y :: l)
  | _ => True

/-- Where it says where the chunk after these starts: in the last one of them, or in the heap's own eight boxes. -/
def lastCell (head : Address bits) : List (Chunk bits) → Address bits
  | [] => head
  | x :: l => lastCell x.start l

/-- Where the first one is. 0 means that there's none. -/
def first : List (Chunk bits) → Address bits
  | [] => 0
  | x :: _ => x.start

/-- What has to be true of a heap's memory. -/
structure Good (head : Address bits) (c : Piece bits) (l : List (Chunk bits)) : Prop where
  /-- An address fits in a note, and there's room for a note. -/
  narrow : bits ≤ 64
  room   : 8 ≤ 2 ^ bits
  there  : head ≠ 0
  linked : Linked c (c.word head) l 0
  rising : Rising 1 l
  off    : ∀ x ∈ l, ∀ a, row head 8 a → ¬ x.Has a
  has    : ∀ a, c.Has a ↔ row head 8 a ∨ ∃ x ∈ l, x.Has a

theorem linked_append {c : Piece bits} {f g : Address bits} {l k : List (Chunk bits)} : Linked c f (l ++ k) g ↔ ∃ m, Linked c f l m ∧ Linked c m k g := by
  induction l generalizing f with
  | nil => exact ⟨fun h => ⟨f, rfl, h⟩, fun ⟨m, h, h'⟩ => by rw [show f = m from h]; exact h'⟩
  | cons x l ih =>
    simp only [List.cons_append, Linked, ih]
    exact ⟨fun ⟨a, b, m, h, h'⟩ => ⟨m, ⟨a, b, h⟩, h'⟩, fun ⟨m, ⟨a, b, h⟩, h'⟩ => ⟨a, b, m, h, h'⟩⟩

theorem linked_first {c : Piece bits} {f : Address bits} {l : List (Chunk bits)} (h : Linked c f l 0) : f = first l := by
  cases l with | nil => exact h | cons x l => exact h.1

theorem linked_last {c : Piece bits} {head m : Address bits} {l : List (Chunk bits)} (h : Linked c (c.word head) l m) : c.word (lastCell head l) = m := by
  induction l generalizing head with
  | nil => exact h
  | cons x l ih => exact ih h.2.2

theorem rising_low {lo lo' : Nat} {l : List (Chunk bits)} (h : Rising lo l) (le : lo' ≤ lo) : Rising lo' l := by
  cases l with | nil => trivial | cons x l => exact ⟨Nat.le_trans le h.1, h.2⟩

theorem rising_mem {lo : Nat} {l : List (Chunk bits)} (h : Rising lo l) {x : Chunk bits} (hx : x ∈ l) :
    lo ≤ x.start.toNat ∧ 16 ≤ x.size ∧ x.start.toNat + x.size < 2 ^ bits := by
  induction l generalizing lo with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · have := ih h.2.2.2 hx; have := h.1; have := h.2.1; omega

/-- Everything before the middle ends before the middle starts, and the other way around. -/
theorem rising_append {lo : Nat} {l k : List (Chunk bits)} : Rising lo (l ++ k) ↔ Rising lo l ∧ Rising lo k ∧ ∀ x ∈ l, ∀ y ∈ k, x.start.toNat + x.size ≤ y.start.toNat := by
  induction l generalizing lo with
  | nil => simp [Rising]
  | cons x l ih =>
    simp only [List.cons_append, Rising, ih]
    constructor
    · rintro ⟨a, b, c, h, h', h''⟩
      refine ⟨⟨a, b, c, h⟩, rising_low h' (by omega), fun z hz y hy => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact (rising_mem h' hy).1
      · exact h'' z hz y hy
    · rintro ⟨⟨a, b, c, h⟩, h', h''⟩
      refine ⟨a, b, c, h, ?_, fun z hz y hy => h'' z (.tail _ hz) y hy⟩
      cases k with
      | nil => trivial
      | cons y k => exact ⟨h'' x (.head _) y (.head _), h'.2⟩

theorem lastCell_mem (head : Address bits) (l : List (Chunk bits)) : (l = [] ∧ lastCell head l = head) ∨ ∃ x ∈ l, lastCell head l = x.start := by
  induction l generalizing head with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x l ih =>
    rcases ih x.start with ⟨-, h⟩ | ⟨y, hy, h⟩
    · exact .inr ⟨x, .head _, h⟩
    · exact .inr ⟨y, .tail _ hy, h⟩

theorem lastCell_append (head : Address bits) (l : List (Chunk bits)) (x : Chunk bits) : lastCell head (l ++ [x]) = x.start := by
  induction l generalizing head with
  | nil => rfl
  | cons y l ih => exact ih y.start

/-- The first and the second note of a chunk are its own. -/
theorem note₁ {x : Chunk bits} (h : 16 ≤ x.size) (h' : x.start.toNat + x.size < 2 ^ bits) {a : Address bits} (ha : row x.start 8 a) : x.Has a ∧ a.toNat < x.start.toNat + 8 := by
  rw [row_iff (by omega)] at ha; exact ⟨⟨ha.1, by omega⟩, ha.2⟩
theorem plus8 {w : Address bits} (h : w.toNat + 8 < 2 ^ bits) : (w + 8).toNat = w.toNat + 8 :=
  Address.add_ofNat h
theorem note₂ {x : Chunk bits} (h : 16 ≤ x.size) (h' : x.start.toNat + x.size < 2 ^ bits) {a : Address bits} (ha : row (x.start + 8) 8 a) :
    x.Has a ∧ x.start.toNat + 8 ≤ a.toNat ∧ a.toNat < x.start.toNat + 16 := by
  have e := plus8 (w := x.start) (by omega)
  rw [row_iff (by omega), e] at ha; exact ⟨⟨by omega, by omega⟩, ha⟩

/-- If nothing changes in the chunks' notes, they still say the same. -/
theorem linked_same {c d : Piece bits} {f g : Address bits} {l : List (Chunk bits)} {lo : Nat} (r : Rising lo l) (same : ∀ x ∈ l, ∀ a, x.Has a → d a = c a) (h : Linked c f l g) :
    Linked d f l g := by
  induction l generalizing f lo with
  | nil => exact h
  | cons x l ih =>
    have s := same x (.head _)
    refine ⟨h.1, ?_, ?_⟩
    · rw [Piece.word_congr fun a ha => s a (note₂ r.2.1 r.2.2.1 ha).1]; exact h.2.1
    · rw [Piece.word_congr fun a ha => s a (note₁ r.2.1 r.2.2.1 ha).1]; exact ih r.2.2.2 (fun y hy => same y (.tail _ hy)) h.2.2

/-- If only the last one of them changes where it says that the next one is, then they lead there. -/
theorem relink {c d : Piece bits} {head m : Address bits} {l : List (Chunk bits)} {lo : Nat} (r : Rising lo l) (off : ∀ x ∈ l, ∀ a, row head 8 a → ¬ x.Has a)
    (same : ∀ a, (row head 8 a ∨ ∃ x ∈ l, x.Has a) → ¬ row (lastCell head l) 8 a → d a = c a) (h : Linked c (c.word head) l m) :
    Linked d (d.word head) l (d.word (lastCell head l)) := by
  induction l generalizing head lo with
  | nil => rfl
  | cons x l ih =>
    have mem := lastCell_mem x.start l
    -- The cell that changes is the first note of one of the chunks.
    have cell : ∃ y ∈ x :: l, lastCell x.start l = y.start := by
      rcases mem with ⟨-, h⟩ | ⟨y, hy, h⟩
      · exact ⟨x, .head _, h⟩
      · exact ⟨y, .tail _ hy, h⟩
    obtain ⟨y, hy, e⟩ := cell
    have ry := rising_mem r hy
    have r₂ := (rising_append (l := [x]) (k := l)).1 r
    refine ⟨?_, ?_, ih r.2.2.2 (fun z hz a ha h' => ?_) (fun a ha no => same a ?_ no) h.2.2⟩
    · rw [Piece.word_congr (d := c) fun a ha => same a (.inl ha) fun h' => off y hy a ha ?_]
      · exact h.1
      · have h' : row (lastCell x.start l) 8 a := h'
        rw [e] at h'; exact (note₁ ry.2.1 ry.2.2 h').1
    · rw [Piece.word_congr (d := c) fun a ha => ?_]
      · exact h.2.1
      · have n := note₂ r.2.1 r.2.2.1 ha
        refine same a (.inr ⟨x, .head _, n.1⟩) fun h' => ?_
        have h' : row (lastCell x.start l) 8 a := h'
        rw [e] at h'
        have k := note₁ ry.2.1 ry.2.2 h'
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := r₂.2.2 x (.head _) y hy; have := n.1.2; have := k.1.1; omega
    · have := r₂.2.2 x (.head _) z hz
      have k := (note₁ r.2.1 r.2.2.1 ha).1.2; have := h'.1; omega
    · rcases ha with ha | ⟨z, hz, ha⟩
      · exact .inr ⟨x, .head _, (note₁ r.2.1 r.2.2.1 ha).1⟩
      · exact .inr ⟨z, .tail _ hz, ha⟩

/-- The boxes of the cell that leads to what comes next. -/
theorem cell_has {head : Address bits} {lo : Nat} {l : List (Chunk bits)} (r : Rising lo l) {a : Address bits} (h : row (lastCell head l) 8 a) : row head 8 a ∨ ∃ x ∈ l, x.Has a := by
  rcases lastCell_mem head l with ⟨-, e⟩ | ⟨x, hx, e⟩
  · exact .inl (e ▸ h)
  · have := rising_mem r hx
    exact .inr ⟨x, hx, (note₁ this.2.1 this.2.2 (e ▸ h)).1⟩

/-- **Swap the middle of the list for something else.** Everything that isn't in the middle stays as it is, apart from the one place that says where the middle starts. -/
theorem Good.splice {head : Address bits} {c : Piece bits} {before mid after : List (Chunk bits)} (g : Good head c (before ++ (mid ++ after))) (d : Piece bits) (mid' : List (Chunk bits))
    (same : ∀ a, c.Has a → (∀ x ∈ mid, ¬ x.Has a) → ¬ row (lastCell head before) 8 a → d a = c a)
    (linked : Linked d (d.word (lastCell head before)) mid' (first after)) (rising : Rising 1 (before ++ (mid' ++ after)))
    (off : ∀ x ∈ mid', ∀ a, row head 8 a → ¬ x.Has a) (has : ∀ a, d.Has a ↔ row head 8 a ∨ ∃ x ∈ before ++ (mid' ++ after), x.Has a) :
    Good head d (before ++ (mid' ++ after)) := by
  obtain ⟨narrow, room, there, l, r, o, h⟩ := g
  have ⟨r₁, r₂, r₃⟩ := rising_append.1 r
  have ⟨r₄, r₅, r₆⟩ := rising_append.1 r₂
  obtain ⟨m, l₁, l₂⟩ := linked_append.1 l
  obtain ⟨m', l₃, l₄⟩ := linked_append.1 l₂
  -- What's in the middle is in nothing else.
  have out {a : Address bits} (ha : row head 8 a ∨ ∃ x ∈ before, x.Has a) : ∀ x ∈ mid, ¬ x.Has a := by
    intro x hx h'
    rcases ha with ha | ⟨y, hy, ha⟩
    · exact o x (by simp [hx]) a ha h'
    · have := r₃ y hy x (by simp [hx]); have := ha.2; have := h'.1; omega
  refine ⟨narrow, room, there, ?_, rising, fun x hx a ha => ?_, has⟩
  · refine linked_append.2 ⟨_, relink (c := c) (m := m) r₁ (fun x hx => o x (by simp [hx])) (fun a ha no => same a ?_ (out ha) no) l₁, linked_append.2 ⟨_, linked, ?_⟩⟩
    · exact (h a).2 (ha.imp id fun ⟨x, hx, k⟩ => ⟨x, by simp [hx], k⟩)
    · rw [← linked_first l₄]
      refine linked_same r₅ (fun x hx a ha => same a ((h a).2 (.inr ⟨x, by simp [hx], ha⟩)) (fun y hy k => ?_) fun k => ?_) l₄
      · have := r₆ y hy x hx; have := ha.1; have := k.2; omega
      · rcases cell_has r₁ k with k | ⟨y, hy, k⟩
        · exact o x (by simp [hx]) a k ha
        · have := r₃ y hy x (by simp [hx]); have := ha.1; have := k.2; omega
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact o x (by simp [hx]) a ha
    · exact off x hx a ha
    · exact o x (by simp [hx]) a ha

/-! ### What the notes say, and where they are -/

section
variable {head : Address bits} {c : Piece bits} {before after : List (Chunk bits)} {x : Chunk bits}

theorem Good.chunk (g : Good head c (before ++ x :: after)) : 1 ≤ x.start.toNat ∧ 16 ≤ x.size ∧ x.start.toNat + x.size < 2 ^ bits :=
  rising_mem g.rising (by simp)

theorem Good.owns (g : Good head c (before ++ x :: after)) {a : Address bits} (h : x.Has a) : c.Has a := (g.has a).2 (.inr ⟨x, by simp, h⟩)

theorem Good.has₁ (g : Good head c (before ++ x :: after)) : ∀ a, row x.start 8 a → c.Has a := fun _ h => g.owns (note₁ g.chunk.2.1 g.chunk.2.2 h).1
theorem Good.has₂ (g : Good head c (before ++ x :: after)) : ∀ a, row (x.start + 8) 8 a → c.Has a := fun _ h => g.owns (note₂ g.chunk.2.1 g.chunk.2.2 h).1

theorem Good.cell_has (g : Good head c (before ++ after)) : ∀ a, row (lastCell head before) 8 a → c.Has a := fun a h =>
  (g.has a).2 ((Heap.cell_has (rising_append.1 g.rising).1 h).imp id fun ⟨x, hx, k⟩ => ⟨x, by simp [hx], k⟩)

theorem Good.cell_says (g : Good head c (before ++ after)) : c.word (lastCell head before) = first after := by
  obtain ⟨m, l, l'⟩ := linked_append.1 g.linked
  rw [linked_last l, linked_first l']

theorem Good.says₁ (g : Good head c (before ++ x :: after)) : c.word x.start = first after := by
  obtain ⟨m, -, l⟩ := linked_append.1 g.linked
  exact linked_first l.2.2

theorem Good.says₂ (g : Good head c (before ++ x :: after)) : c.word (x.start + 8) = BitVec.ofNat bits x.size := by
  obtain ⟨m, -, l⟩ := linked_append.1 g.linked
  exact l.2.1

theorem Good.size_is (g : Good head c (before ++ x :: after)) : (c.word (x.start + 8)).toNat = x.size := by
  rw [g.says₂]; have := g.chunk; exact Address.ofNat_small (by omega)

theorem Good.cell_ne (g : Good head c (before ++ after)) : lastCell head before ≠ 0 := by
  rcases lastCell_mem head before with ⟨-, e⟩ | ⟨y, hy, e⟩
  · rw [e]; exact g.there
  · rw [e]; intro h; have := (rising_mem g.rising (x := y) (by simp [hy])).1; rw [h] at this; simp at this

/-- The cell that leads to the middle isn't in the middle, or in anything after it. -/
theorem Good.cell_off (g : Good head c (before ++ after)) {a : Address bits} (h : row (lastCell head before) 8 a) : ∀ y ∈ after, ¬ y.Has a := by
  intro y hy k
  have ⟨r, _, r'⟩ := rising_append.1 g.rising
  rcases Heap.cell_has r h with h | ⟨z, hz, h⟩
  · exact g.off y (by simp [hy]) a h k
  · have := r' z hz y hy; have := h.2; have := k.1; omega

/-! ### Four ways to change a heap -/

/-- Take a chunk out of the list. -/
theorem Good.unlink (g : Good head c (before ++ x :: after)) :
    let u := c.putWord (lastCell head before) (first after)
    Good head (u.without (u.only x.start x.size)) (before ++ after) := by
  intro u
  have k := g.chunk
  have cellHas := g.cell_has (after := x :: after)
  have inx (a : Address bits) : (u.only x.start x.size).Has a ↔ x.Has a := by
    rw [Piece.has_only, Piece.has_putWord cellHas, row_iff (by omega)]; exact ⟨fun h => h.1, fun h => ⟨h, g.owns h⟩⟩
  have off (a : Address bits) (h : ¬ x.Has a) : u.without (u.only x.start x.size) a = u a := by
    have : u.only x.start x.size a = none := Classical.not_not.1 fun h' => h ((inx a).1 h')
    simp [Piece.without, this]
  refine Good.splice (mid := [x]) (mid' := []) g _ (fun a _ no no' => ?_) ?_ ?_ nofun fun a => ?_
  · rw [off a (no x (.head _))]; exact ite_eq_right no'
  · show Piece.word _ _ = _
    rw [Piece.word_congr (d := u) fun a h => off a (g.cell_off h x (.head _))]; exact Piece.word_putWord g.narrow g.room ..
  · have ⟨r, r', r''⟩ := rising_append.1 g.rising
    exact rising_append.2 ⟨r, rising_low r'.2.2.2 (by omega), fun y hy z hz => r'' y hy z (.tail _ hz)⟩
  · rw [Piece.has_without, inx, Piece.has_putWord cellHas, g.has]
    constructor
    · rintro ⟨h | ⟨y, hy, h⟩, no⟩
      · exact .inl h
      · refine .inr ⟨y, ?_, h⟩
        simp only [List.mem_append, List.mem_cons, List.nil_append] at hy ⊢
        rcases hy with hy | rfl | hy
        · exact .inl hy
        · exact absurd h no
        · exact .inr hy
    · have ⟨r, r', r''⟩ := rising_append.1 g.rising
      rintro (h | ⟨y, hy, h⟩)
      · exact ⟨.inl h, g.off x (by simp) a h⟩
      · simp only [List.mem_append, List.nil_append] at hy
        refine ⟨.inr ⟨y, by simp only [List.mem_append, List.mem_cons]; exact hy.imp id .inr, h⟩, fun h' => ?_⟩
        rcases hy with hy | hy
        · have := r'' y hy x (.head _); have := h.2; have := h'.1; omega
        · have := (rising_mem r'.2.2.2 hy).1; have := h.1; have := h'.2; omega

/-- Cut the last `n` boxes off a chunk. -/
theorem Good.shrink (g : Good head c (before ++ x :: after)) {n : Nat} (fits : n + 16 ≤ x.size) :
    let u := c.putWord (x.start + 8) (BitVec.ofNat bits (x.size - n))
    Good head (u.without (u.only (x.start + BitVec.ofNat bits (x.size - n)) n)) (before ++ ⟨x.start, x.size - n⟩ :: after) := by
  intro u
  have k := g.chunk
  have at_ : (x.start + BitVec.ofNat bits (x.size - n)).toNat = x.start.toNat + (x.size - n) := Address.add_ofNat (by omega)
  have cut (a : Address bits) : (u.only (x.start + BitVec.ofNat bits (x.size - n)) n).Has a ↔ x.start.toNat + (x.size - n) ≤ a.toNat ∧ a.toNat < x.start.toNat + x.size := by
    rw [Piece.has_only, Piece.has_putWord g.has₂, row_iff (by omega), at_]
    exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, g.owns ⟨by omega, h.2⟩⟩⟩
  have off (a : Address bits) (h : ¬ (x.start.toNat + (x.size - n) ≤ a.toNat ∧ a.toNat < x.start.toNat + x.size)) :
      u.without (u.only (x.start + BitVec.ofNat bits (x.size - n)) n) a = u a := by
    have : u.only (x.start + BitVec.ofNat bits (x.size - n)) n a = none := Classical.not_not.1 fun h' => h ((cut a).1 h')
    simp [Piece.without, this]
  have ⟨r, r', r''⟩ := rising_append.1 g.rising
  refine Good.splice (mid := [x]) (mid' := [⟨x.start, x.size - n⟩]) g _ (fun a _ no no' => ?_) ⟨?_, ?_, ?_⟩ ?_ ?_ fun a => ?_
  · have no := no x (.head _)
    rw [off a fun h => no ⟨by omega, h.2⟩]
    exact ite_eq_right fun h => no (note₂ k.2.1 k.2.2 h).1
  · rw [Piece.word_congr (d := c) fun a h => ?_]
    · exact g.cell_says
    · have no := g.cell_off h x (.head _)
      rw [off a fun h => no ⟨by omega, h.2⟩]
      exact ite_eq_right fun h => no (note₂ k.2.1 k.2.2 h).1
  · rw [Piece.word_congr (d := u) fun a h => off a fun h' => ?_]
    · exact Piece.word_putWord g.narrow g.room ..
    · have := (note₂ k.2.1 k.2.2 h).2; omega
  · show Piece.word _ _ = _
    rw [Piece.word_congr (d := c) fun a h => ?_]
    · exact g.says₁
    · have h₁ := note₁ k.2.1 k.2.2 h
      rw [off a fun h' => by omega]
      exact ite_eq_right fun h => by have := note₂ k.2.1 k.2.2 h; omega
  · refine rising_append.2 ⟨r, ⟨r'.1, by dsimp only; omega, by dsimp only; omega, rising_low r'.2.2.2 (by dsimp only; omega)⟩, fun y hy z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact r'' y hy x (.head _)
    · exact r'' y hy z (.tail _ hz)
  · intro y hy a ha h
    obtain rfl := List.mem_singleton.1 hy
    exact g.off x (by simp) a ha ⟨h.1, by have := h.2; dsimp only at this; omega⟩
  · rw [Piece.has_without, cut, Piece.has_putWord g.has₂, g.has]
    constructor
    · rintro ⟨h | ⟨y, hy, h⟩, no⟩
      · exact .inl h
      · simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hy | rfl | hy
        · exact .inr ⟨y, by simp [hy], h⟩
        · exact .inr ⟨⟨y.start, y.size - n⟩, by simp, h.1, by have := h.2; dsimp only; omega⟩
        · exact .inr ⟨y, by simp [hy], h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨.inl h, fun h' => g.off x (by simp) a h ⟨by omega, h'.2⟩⟩
      · simp only [List.mem_append, List.mem_cons, List.cons_append, List.nil_append] at hy
        rcases hy with hy | rfl | hy
        · exact ⟨.inr ⟨y, by simp [hy], h⟩, fun h' => by have := r'' y hy x (.head _); have := h.2; omega⟩
        · have := h.1; have := h.2; dsimp only at *
          exact ⟨.inr ⟨x, by simp, h.1, by omega⟩, by omega⟩
        · exact ⟨.inr ⟨y, by simp [hy], h⟩, fun h' => by have := (rising_mem r'.2.2.2 hy).1; have := h.1; omega⟩

/-- Put a row of boxes in the list, at the right place. -/
theorem Good.insert (g : Good head c (before ++ after)) {p : Piece bits} {n : Nat} (has : ∀ a, p.Has a ↔ x.Has a) (apart : c.Apart p) (low : 1 ≤ x.start.toNat) (big : 16 ≤ x.size)
    (high : x.start.toNat + x.size < 2 ^ bits) (is : n = x.size) (left : ∀ y ∈ before, y.start.toNat ≤ x.start.toNat) (right : ∀ y ∈ after, x.start.toNat ≤ y.start.toNat) :
    Good head ((((c.join p).putWord x.start (first after)).putWord (x.start + 8) (BitVec.ofNat bits n)).putWord (lastCell head before) x.start) (before ++ x :: after) := by
  subst is
  have two {a : Address bits} (h : c.Has a) (h' : x.Has a) : False := (apart a).elim h ((has a).2 h')
  have hj (a : Address bits) : (c.join p).Has a ↔ c.Has a ∨ x.Has a := by rw [Piece.has_join, has]
  have h₁ (a : Address bits) (h : row x.start 8 a) : (c.join p).Has a := (hj a).2 (.inr (note₁ big high h).1)
  have h₂ (a : Address bits) (h : row (x.start + 8) 8 a) : ((c.join p).putWord x.start (first after)).Has a := (Piece.has_putWord h₁ a).2 ((hj a).2 (.inr (note₂ big high h).1))
  have h₃ (a : Address bits) (h : row (lastCell head before) 8 a) :
      (((c.join p).putWord x.start (first after)).putWord (x.start + 8) (BitVec.ofNat bits x.size)).Has a :=
    (Piece.has_putWord h₂ a).2 ((Piece.has_putWord h₁ a).2 ((hj a).2 (.inl (g.cell_has a h))))
  have ⟨r, r', r''⟩ := rising_append.1 g.rising
  -- It really fits in between, because nobody has the same box twice.
  have low₁ (y : Chunk bits) (hy : y ∈ before) : y.start.toNat + y.size ≤ x.start.toNat := by
    have := left y hy
    exact Classical.byContradiction fun no => two (a := x.start) ((g.has _).2 (.inr ⟨y, by simp [hy], this, by omega⟩)) ⟨Nat.le_refl _, by omega⟩
  have high₁ (y : Chunk bits) (hy : y ∈ after) : x.start.toNat + x.size ≤ y.start.toNat := by
    have := right y hy; have := (rising_mem r' hy).2.1
    exact Classical.byContradiction fun no => two (a := y.start) ((g.has _).2 (.inr ⟨y, by simp [hy], Nat.le_refl _, by omega⟩)) ⟨by omega, by omega⟩
  refine Good.splice (mid := []) (mid' := [x]) g _ (fun a ha _ no => ?_) ⟨?_, ?_, ?_⟩ ?_ (fun y hy a ha h => ?_) fun a => ?_
  · have no₁ : ¬ row x.start 8 a := fun h => two ha (note₁ big high h).1
    have no₂ : ¬ row (x.start + 8) 8 a := fun h => two ha (note₂ big high h).1
    refine (ite_eq_right no).trans ((ite_eq_right no₂).trans ((ite_eq_right no₁).trans ?_))
    simp only [Piece.join]; cases e : c a with
    | none => exact absurd e ha
    | some v => rfl
  · exact Piece.word_putWord g.narrow g.room ..
  · rw [Piece.word_putWord_other fun a h h' => two (g.cell_has a h') (note₂ big high h).1]; exact Piece.word_putWord g.narrow g.room ..
  · show Piece.word _ _ = _
    rw [Piece.word_putWord_other fun a h h' => two (g.cell_has a h') (note₁ big high h).1, Piece.word_putWord_other fun a h h' => by
      have := note₁ big high h; have := note₂ big high h'; omega]
    exact Piece.word_putWord g.narrow g.room ..
  · refine rising_append.2 ⟨r, ⟨low, big, high, ?_⟩, fun y hy z hz => ?_⟩
    · cases after with
      | nil => trivial
      | cons y l => exact ⟨high₁ y (.head _), r'.2⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact low₁ y hy
      · exact r'' y hy z hz
  · obtain rfl := List.mem_singleton.1 hy
    exact two ((g.has a).2 (.inl ha)) h
  · rw [Piece.has_putWord h₃, Piece.has_putWord h₂, Piece.has_putWord h₁, hj, g.has]
    simp only [List.mem_append, List.mem_cons, List.cons_append, List.nil_append]
    constructor
    · rintro ((h | ⟨y, hy, h⟩) | h)
      · exact .inl h
      · exact .inr ⟨y, hy.imp id .inr, h⟩
      · exact .inr ⟨x, .inr (.inl rfl), h⟩
    · rintro (h | ⟨y, hy | rfl | hy, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨y, .inl hy, h⟩)
      · exact .inr h
      · exact .inl (.inr ⟨y, .inr hy, h⟩)

/-- Make one chunk out of two that touch. -/
theorem Good.merge {y : Chunk bits} (g : Good head c (before ++ x :: y :: after)) (touch : x.start.toNat + x.size = y.start.toNat) :
    Good head ((c.putWord (x.start + 8) (BitVec.ofNat bits (x.size + y.size))).putWord x.start (first after)) (before ++ ⟨x.start, x.size + y.size⟩ :: after) := by
  have k := g.chunk
  have g' : Good head c ((before ++ [x]) ++ y :: after) := by simpa using g
  have k' := g'.chunk
  have h₁ (a : Address bits) (h : row x.start 8 a) : (c.putWord (x.start + 8) (BitVec.ofNat bits (x.size + y.size))).Has a := (Piece.has_putWord g.has₂ a).2 (g.has₁ a h)
  have ⟨r, r', r''⟩ := rising_append.1 g.rising
  refine Good.splice (mid := [x, y]) (mid' := [⟨x.start, x.size + y.size⟩]) g _ (fun a _ no _ => ?_) ⟨?_, ?_, ?_⟩ ?_ (fun z hz a ha h => ?_) fun a => ?_
  · have no := no x (.head _)
    exact (ite_eq_right fun h => no (note₁ k.2.1 k.2.2 h).1).trans (ite_eq_right fun h => no (note₂ k.2.1 k.2.2 h).1)
  · have no (a : Address bits) (h : row (lastCell head before) 8 a) := g.cell_off h x (.head _)
    rw [Piece.word_putWord_other fun a h h' => no a h (note₁ k.2.1 k.2.2 h').1, Piece.word_putWord_other fun a h h' => no a h (note₂ k.2.1 k.2.2 h').1]
    exact g.cell_says
  · rw [Piece.word_putWord_other fun a h h' => by have := note₁ k.2.1 k.2.2 h'; have := note₂ k.2.1 k.2.2 h; omega]
    exact Piece.word_putWord g.narrow g.room ..
  · exact Piece.word_putWord g.narrow g.room ..
  · refine rising_append.2 ⟨r, ⟨r'.1, by dsimp only; omega, by dsimp only; omega, rising_low r'.2.2.2.2.2.2 (by dsimp only; omega)⟩, fun z hz w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact r'' z hz x (.head _)
    · exact r'' z hz w (.tail _ (.tail _ hw))
  · obtain rfl := List.mem_singleton.1 hz
    have := h.1; have := h.2; dsimp only at *
    by_cases l : a.toNat < x.start.toNat + x.size
    · exact g.off x (by simp) a ha ⟨h.1, l⟩
    · exact g.off y (by simp) a ha ⟨by omega, by omega⟩
  · rw [Piece.has_putWord h₁, Piece.has_putWord g.has₂, g.has]
    simp only [List.mem_append, List.mem_cons, List.cons_append, List.nil_append]
    constructor
    · rintro (h | ⟨z, hz | rfl | rfl | hz, h⟩)
      · exact .inl h
      · exact .inr ⟨z, .inl hz, h⟩
      · exact .inr ⟨_, .inr (.inl rfl), h.1, by have := h.2; dsimp only; omega⟩
      · exact .inr ⟨_, .inr (.inl rfl), by have := h.1; dsimp only; omega, by have := h.2; dsimp only; omega⟩
      · exact .inr ⟨z, .inr (.inr hz), h⟩
    · rintro (h | ⟨z, hz | rfl | hz, h⟩)
      · exact .inl h
      · exact .inr ⟨z, .inl hz, h⟩
      · have := h.1; have := h.2; dsimp only at *
        by_cases l : a.toNat < x.start.toNat + x.size
        · exact .inr ⟨x, .inr (.inl rfl), h.1, l⟩
        · exact .inr ⟨y, .inr (.inr (.inl rfl)), by omega, by omega⟩
      · exact .inr ⟨z, .inr (.inr (.inr hz)), h⟩

end

/-! ## The functions -/

/-- The free memory and the notes in it. Two chunks may touch here: that's how it is for a moment while the heap takes something back. -/
structure Raw (bits : Nat) where
  head  : Address bits
  bytes : Erased (Piece bits)
  own   : Permission bytes
  good  : ∃ l, Good head bytes.out l

/-- **One state, one heap.** The notes in memory say where all the chunks are, so in the same memory, two heaps that start at the same place have the same chunks. -/
theorem linked_once {m : Mem bits} {c d : Piece bits} (hc : c.In m) (hd : d.In m) {f : Address bits} {lo lo' : Nat} {l k : List (Chunk bits)} (r : Rising lo l) (r' : Rising lo' k)
    (pos : 1 ≤ lo) (pos' : 1 ≤ lo') (all : ∀ x ∈ l, ∀ a, x.Has a → c.Has a) (all' : ∀ x ∈ k, ∀ a, x.Has a → d.Has a) (h : Linked c f l 0) (h' : Linked d f k 0) : l = k := by
  have zero : (0 : Address bits).toNat = 0 := BitVec.toNat_zero
  induction l generalizing k f lo lo' with
  | nil =>
    cases k with
    | nil => rfl
    | cons y k => have e : y.start = 0 := h'.1.symm.trans h; have := r'.1; rw [e, zero] at this; omega
  | cons x l ih =>
    cases k with
    | nil => have e : x.start = 0 := h.1.symm.trans h'; have := r.1; rw [e, zero] at this; omega
    | cons y k =>
      obtain ⟨s, n⟩ := x; obtain ⟨s', n'⟩ := y
      obtain rfl : s = s' := h.1.symm.trans h'.1
      have sz : 16 ≤ n := r.2.1; have sz' : 16 ≤ n' := r'.2.1; have up : s.toNat + n < 2 ^ bits := r.2.2.1; have up' : s.toNat + n' < 2 ^ bits := r'.2.2.1
      have in₁ (a : Address bits) (ha : row s 8 a) : c.Has a := all _ (.head _) a (note₁ (x := ⟨s, n⟩) sz up ha).1
      have in₂ (a : Address bits) (ha : row (s + 8) 8 a) : c.Has a := all _ (.head _) a (note₂ (x := ⟨s, n⟩) sz up ha).1
      have in₁' (a : Address bits) (ha : row s 8 a) : d.Has a := all' _ (.head _) a (note₁ (x := ⟨s, n'⟩) sz' up' ha).1
      have in₂' (a : Address bits) (ha : row (s + 8) 8 a) : d.Has a := all' _ (.head _) a (note₂ (x := ⟨s, n'⟩) sz' up' ha).1
      have same {a : Address bits} (h₁ : c.Has a) (h₂ : d.Has a) : c a = d a := by
        cases e : c a with
        | none => exact absurd e h₁
        | some v => cases e' : d a with
          | none => exact absurd e' h₂
          | some w => rw [← hc a v e, ← hd a w e']
      have next : c.word s = d.word s := Piece.word_congr fun a ha => same (in₁ a ha) (in₁' a ha)
      have long : c.word (s + 8) = d.word (s + 8) := Piece.word_congr fun a ha => same (in₂ a ha) (in₂' a ha)
      rw [h.2.1, h'.2.1] at long
      have long := congrArg BitVec.toNat long
      rw [Address.ofNat_small (show n < 2 ^ bits by omega), Address.ofNat_small (show n' < 2 ^ bits by omega)] at long
      subst long
      have rest : Linked d (c.word s) k 0 := next ▸ h'.2.2
      have r₁ : Rising (s.toNat + n) l := r.2.2.2
      have r₂ : Rising (s.toNat + n) k := r'.2.2.2
      have low : 1 ≤ s.toNat + n := by omega
      exact congrArg _ (ih r₁ r₂ low low (fun x hx => all x (.tail _ hx)) (fun x hx => all' x (.tail _ hx)) h.2.2 rest)

theorem Good.once {m : Mem bits} {head : Address bits} {c d : Piece bits} {l k : List (Chunk bits)} (g : Good head c l) (g' : Good head d k) (hc : c.In m) (hd : d.In m) : c = d := by
  have at_ {a : Address bits} (h₁ : c.Has a) (h₂ : d.Has a) : c a = d a := by
    cases e : c a with
    | none => exact absurd e h₁
    | some v => cases e' : d a with
      | none => exact absurd e' h₂
      | some w => rw [← hc a v e, ← hd a w e']
  have first : c.word head = d.word head := Piece.word_congr fun a ha => at_ ((g.has a).2 (.inl ha)) ((g'.has a).2 (.inl ha))
  obtain rfl := linked_once hc hd g.rising g'.rising (Nat.le_refl _) (Nat.le_refl _) (fun x hx a ha => (g.has a).2 (.inr ⟨x, hx, ha⟩)) (fun x hx a ha => (g'.has a).2 (.inr ⟨x, hx, ha⟩))
    g.linked (first ▸ g'.linked)
  funext a
  by_cases h : c.Has a
  · exact at_ h ((g'.has a).2 ((g.has a).1 h))
  · rw [Classical.not_not.1 h, Classical.not_not.1 fun h' => h ((g.has a).2 ((g'.has a).1 h'))]

/-- An address fits in a register, so it survives going there. -/
theorem address_once (narrow : bits ≤ 64) {a b : Address bits} (h : [a.setWidth 64] = [b.setWidth 64]) : a = b := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) narrow
  have := a.isLt; have := b.isLt
  have h := congrArg BitVec.toNat (List.cons.inj h).1
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact BitVec.eq_of_toNat_eq h

theorem Raw.once {r r' : Raw bits} {m : Mem bits} (head : r.head = r'.head) (h : r.bytes.out.In m) (h' : r'.bytes.out.In m) : r = r' := by
  obtain ⟨hd, c, own, l, g⟩ := r
  obtain ⟨_, d, own', k, g'⟩ := r'
  cases head
  obtain rfl : c = d := Erased.out_inj (g.once g' h h')
  rfl

/-- Inside the heap's own functions it's the same: one number, and the memory comes along. -/
noncomputable instance : Passed (Raw bits) bits where
  words r := [r.head.setWidth 64]
  memory r := r.bytes.out
  one {x _ _} _ _ h _ mx my _ _ := let ⟨_, g⟩ := x.good; Raw.once (address_once g.narrow h) mx my

/-- **English:** the heap is at this point of its list: `before` has gone by, and `after` is still to come. `cell` is where it says where the next chunk is, and that's `cur`. -/
def Raw.At (r : Raw bits) (cell cur : Address bits) (before after : List (Chunk bits)) : Prop :=
  Good r.head r.bytes.out (before ++ after) ∧ lastCell r.head before = cell ∧ first after = cur

theorem Raw.At.more {r : Raw bits} {cell cur : Address bits} {before after : List (Chunk bits)} (h : r.At cell cur before after) (ne : cur ≠ 0) :
    ∃ x l, after = x :: l ∧ x.start = cur ∧ Good r.head r.bytes.out (before ++ x :: l) := by
  obtain ⟨g, -, e⟩ := h
  cases after with
  | nil => exact absurd e.symm ne
  | cons x l => exact ⟨x, l, rfl, e, g⟩

theorem Raw.At.next {r : Raw bits} {cell cur : Address bits} {before l : List (Chunk bits)} {x : Chunk bits} (h : r.At cell cur before (x :: l)) :
    r.At cur (r.bytes.out.word cur) (before ++ [x]) l := by
  obtain ⟨g, -, rfl⟩ := h
  exact ⟨by simpa using g, lastCell_append .., g.says₁.symm⟩

theorem Raw.At.has₁ {r : Raw bits} {cell cur : Address bits} (h : ∃ before after, r.At cell cur before after) (ne : cur ≠ 0) : ∀ a, row cur 8 a → r.bytes.out.Has a := by
  obtain ⟨before, after, h⟩ := h; obtain ⟨x, l, rfl, rfl, g⟩ := h.more ne; exact g.has₁
theorem Raw.At.has₂ {r : Raw bits} {cell cur : Address bits} (h : ∃ before after, r.At cell cur before after) (ne : cur ≠ 0) : ∀ a, row (cur + 8) 8 a → r.bytes.out.Has a := by
  obtain ⟨before, after, h⟩ := h; obtain ⟨x, l, rfl, rfl, g⟩ := h.more ne; exact g.has₂

/-- How far it is to the end of memory. The addresses in the list go up, so this goes down. -/
def toGo (w : Address bits) : Nat := if w = 0 then 0 else 2 ^ bits - w.toNat

theorem Raw.At.less {r : Raw bits} {cell cur : Address bits} (h : ∃ before after, r.At cell cur before after) (ne : cur ≠ 0) : toGo (r.bytes.out.word cur) < toGo cur := by
  obtain ⟨before, after, h⟩ := h
  obtain ⟨x, l, rfl, rfl, g⟩ := h.more ne
  have := x.start.isLt
  rw [g.says₁]
  cases l with
  | nil => simp only [toGo, first, ite_true, ne, ite_false]; omega
  | cons y l =>
    rw [show first (y :: l) = y.start from rfl]
    have := (rising_append.1 g.rising).2.1.2.2.2.1
    have := g.chunk
    simp only [toGo, ne, ite_false]
    by_cases h : y.start = 0
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega

/-- **English:** a chunk is right for `n` boxes if it's exactly that big, or if what's left over has room for its notes. -/
def Fits (n size : Nat) : Prop := size = n ∨ n ≤ size ∧ 16 ≤ size - n

/-- Look for the first chunk that's right for `n` boxes. The answer is where it says where that chunk is, and 0 if there's none. -/
def Raw.find (r : @& Raw bits) (n : Nat) (cell cur : Address bits) (at_ : ∃ before after, r.At cell cur before after) : Address bits :=
  if ne : cur = 0 then 0
  else
    have less : toGo (r.own.loadWord cur (Raw.At.has₁ at_ ne)) < toGo cur := by rw [Permission.loadWord_eq]; exact Raw.At.less at_ ne
    let size := (r.own.loadWord (cur + 8) (Raw.At.has₂ at_ ne)).toNat
    if size = n ∨ n ≤ size ∧ 16 ≤ size - n then cell
    else r.find n cur (r.own.loadWord cur (Raw.At.has₁ at_ ne)) (by
      obtain ⟨before, after, h⟩ := at_
      obtain ⟨x, l, rfl, -, -⟩ := h.more ne
      exact ⟨_, _, by rw [Permission.loadWord_eq]; exact h.next⟩)
termination_by toGo cur
decreasing_by exact less

theorem Raw.find_none {r : Raw bits} {n : Nat} {cell cur : Address bits} {before after : List (Chunk bits)} (h : r.At cell cur before after) (none_ : r.find n cell cur ⟨_, _, h⟩ = 0) :
    ∀ x ∈ after, ¬ Fits n x.size := by
  induction after generalizing cell cur before with
  | nil => nofun
  | cons x l ih =>
    have g := h.1
    have ne : cur ≠ 0 := by rw [← h.2.2]; intro e; have := g.chunk.1; rw [show x.start = 0 from e] at this; simp at this
    rw [find, dite_eq_right ne] at none_
    simp only [Permission.loadWord_eq] at none_
    have size : (r.bytes.out.word (cur + 8)).toNat = x.size := by rw [← h.2.2]; exact g.size_is
    rw [size] at none_
    split at none_
    · exact absurd (h.2.1.trans none_) g.cell_ne
    · rename_i no
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact no
      · exact ih h.next none_ y hy

theorem Raw.find_some {r : Raw bits} {n : Nat} {cell cur : Address bits} {before after : List (Chunk bits)} (h : r.At cell cur before after) (some_ : r.find n cell cur ⟨_, _, h⟩ ≠ 0) :
    ∃ before x after, Good r.head r.bytes.out (before ++ x :: after) ∧ lastCell r.head before = r.find n cell cur ⟨_, _, h⟩ ∧ Fits n x.size := by
  induction after generalizing cell cur before with
  | nil => rw [find, dite_eq_left (show cur = 0 from h.2.2.symm)] at some_; exact absurd rfl some_
  | cons x l ih =>
    have g := h.1
    have ne : cur ≠ 0 := by rw [← h.2.2]; intro e; have := g.chunk.1; rw [show x.start = 0 from e] at this; simp at this
    have size : (r.bytes.out.word (cur + 8)).toNat = x.size := by rw [← h.2.2]; exact g.size_is
    have eq := find.eq_def r n cell cur ⟨_, _, h⟩
    rw [dite_eq_right ne] at eq
    simp only [Permission.loadWord_eq, size] at eq
    rw [eq] at some_ ⊢
    split
    · exact ⟨before, x, l, g, h.2.1, ‹_›⟩
    · rename_i no
      rw [ite_eq_right no] at some_
      exact ih h.next some_

theorem Raw.At.start (r : Raw bits) : ∃ before after, r.At r.head (r.bytes.out.word r.head) before after :=
  let ⟨l, g⟩ := r.good; ⟨[], l, g, rfl, (linked_first g.linked).symm⟩

theorem Raw.head_has (r : Raw bits) : ∀ a, row r.head 8 a → r.bytes.out.Has a := fun a h => let ⟨_, g⟩ := r.good; (g.has a).2 (.inl h)

/-- What `find` found. -/
def Raw.Found (r : Raw bits) (n : Nat) (cell : Address bits) : Prop := ∃ before x after, Good r.head r.bytes.out (before ++ x :: after) ∧ lastCell r.head before = cell ∧ Fits n x.size

theorem Raw.Found.narrow {r : Raw bits} {n : Nat} {cell : Address bits} (f : r.Found n cell) : bits ≤ 64 := let ⟨_, _, _, g, _⟩ := f; g.narrow
theorem Raw.Found.cell_has {r : Raw bits} {n : Nat} {cell : Address bits} (f : r.Found n cell) : ∀ a, row cell 8 a → r.bytes.out.Has a := by
  obtain ⟨before, x, after, g, rfl, -⟩ := f; exact g.cell_has
theorem Raw.Found.chunk {r : Raw bits} {n : Nat} {cell : Address bits} (f : r.Found n cell) : ∃ before x after, Good r.head r.bytes.out (before ++ x :: after) ∧ lastCell r.head before = cell ∧
    Fits n x.size ∧ r.bytes.out.word cell = x.start ∧ (r.bytes.out.word (x.start + 8)).toNat = x.size ∧ r.bytes.out.word x.start = first after := by
  obtain ⟨before, x, after, g, rfl, h⟩ := f
  exact ⟨before, x, after, g, rfl, h, g.cell_says, g.size_is, g.says₁⟩

/-- Take `n` boxes out of the chunk that `find` found: all of it, or its last `n`. -/
def Raw.takeAt (r : Raw bits) (n : Nat) (cell : Address bits) (f : r.Found n cell) : Buf bits × Raw bits :=
  let cur := r.own.loadWord cell f.cell_has
  have is : cur = r.bytes.out.word cell := Permission.loadWord_eq ..
  let size := (r.own.loadWord (cur + 8) (by obtain ⟨_, x, _, g, _, _, e, _⟩ := f.chunk; rw [is, e]; exact g.has₂)).toNat
  have is' : size = (r.bytes.out.word (cur + 8)).toNat := by simp only [size, Permission.loadWord_eq]
  if all : size = n then
    let next := r.own.loadWord cur (by obtain ⟨_, x, _, g, _, _, e, _⟩ := f.chunk; rw [is, e]; exact g.has₁)
    have is'' : next = r.bytes.out.word cur := Permission.loadWord_eq ..
    let (mine, rest) := (r.own.storeWord cell next f.cell_has).cut (.mk ((r.bytes.out.putWord cell next).only cur n)) (by rw [Erased.out_mk, Erased.out_mk]; exact Piece.only_part _ _ _)
    (Buf.ofRow f.narrow cur n (by obtain ⟨_, x, _, g, _, _, e, e', _⟩ := f.chunk; rw [← all, is', is, e, e']; have := g.chunk; omega) mine (by
        obtain ⟨_, x, _, g, e₀, _, e, e', _⟩ := f.chunk
        have k := g.chunk
        intro a
        rw [Erased.out_mk, Piece.has_only, Piece.has_putWord f.cell_has]
        refine ⟨And.left, fun h => ⟨h, g.owns ?_⟩⟩
        rw [← all, is', is, e, e'] at h
        rwa [row_iff (by omega)] at h),
      { head := r.head, bytes := _, own := rest, good := by
          obtain ⟨before, x, after, g, e₀, _, e, e', e''⟩ := f.chunk
          refine ⟨before ++ after, ?_⟩
          have := g.unlink
          simp only [Erased.out_mk]
          rwa [is'', ← all, is', is, e, e', e'', ← e₀] })
  else
    have : n ≤ size := by obtain ⟨_, x, _, _, _, h, e, e', _⟩ := f.chunk; have s : size = x.size := (by rw [is', is, e, e']); rcases h with h | h <;> omega
    let left := size - n
    let own := r.own.storeWord (cur + 8) (BitVec.ofNat bits left) (by obtain ⟨_, x, _, g, _, _, e, _⟩ := f.chunk; rw [is, e]; exact g.has₂)
    let (mine, rest) := own.cut (.mk ((r.bytes.out.putWord (cur + 8) (BitVec.ofNat bits left)).only (cur + BitVec.ofNat bits left) n)) (by rw [Erased.out_mk, Erased.out_mk]; exact Piece.only_part _ _ _)
    have some_ : ∃ before x after, Good r.head r.bytes.out (before ++ x :: after) ∧ cur = x.start ∧ size = x.size ∧ n + 16 ≤ x.size := by
      obtain ⟨before, x, after, g, e₀, h, e, e', e''⟩ := f.chunk
      have s : size = x.size := by rw [is', is, e, e']
      refine ⟨before, x, after, g, is.trans e, s, ?_⟩
      rcases h with h | h
      · exact absurd (s.trans h) all
      · omega
    (Buf.ofRow f.narrow (cur + BitVec.ofNat bits left) n (by obtain ⟨_, x, _, g, _, _, _⟩ := some_; have := g.chunk; omega) mine (by
        obtain ⟨_, x, _, g, e, e', _⟩ := some_
        have k := g.chunk
        have at_ : (cur + BitVec.ofNat bits left).toNat = x.start.toNat + (x.size - n) := by simp only [left]; rw [e, e']; exact Address.add_ofNat (by omega)
        intro a
        rw [Erased.out_mk, Piece.has_only, Piece.has_putWord (e ▸ g.has₂)]
        refine ⟨And.left, fun h => ⟨h, g.owns ?_⟩⟩
        rw [row_iff (by omega), at_] at h
        exact ⟨by omega, by omega⟩),
      { head := r.head, bytes := _, own := rest, good := by
          obtain ⟨before, x, after, g, e, e', h⟩ := some_
          refine ⟨before ++ ⟨x.start, x.size - n⟩ :: after, ?_⟩
          have := g.shrink h
          simp only [Erased.out_mk, left]
          rwa [e, e'] })

/-- Look for the place in the list where a row that starts at `to` belongs. The answer is where it says where the chunk after it is. -/
def Raw.spot (r : @& Raw bits) (to cell cur : Address bits) (at_ : ∃ before after, r.At cell cur before after) : Address bits :=
  if ne : cur = 0 then cell
  else if to.toNat < cur.toNat then cell
  else
    have less : toGo (r.own.loadWord cur (Raw.At.has₁ at_ ne)) < toGo cur := by rw [Permission.loadWord_eq]; exact Raw.At.less at_ ne
    r.spot to cur (r.own.loadWord cur (Raw.At.has₁ at_ ne)) (by
    obtain ⟨before, after, h⟩ := at_
    obtain ⟨x, l, rfl, -, -⟩ := h.more ne
    exact ⟨_, _, by rw [Permission.loadWord_eq]; exact h.next⟩)
termination_by toGo cur
decreasing_by exact less

theorem Raw.spot_right {r : Raw bits} {to cell cur : Address bits} {before after : List (Chunk bits)} (h : r.At cell cur before after) (low : ∀ y ∈ before, y.start.toNat ≤ to.toNat) :
    ∃ b a, b ++ a = before ++ after ∧ lastCell r.head b = r.spot to cell cur ⟨_, _, h⟩ ∧ (∀ y ∈ b, y.start.toNat ≤ to.toNat) ∧ ∀ y ∈ a, to.toNat ≤ y.start.toNat := by
  induction after generalizing cell cur before with
  | nil => rw [spot, dite_eq_left (show cur = 0 from h.2.2.symm)]; exact ⟨before, [], rfl, h.2.1, low, nofun⟩
  | cons x l ih =>
    have g := h.1
    have ne : cur ≠ 0 := by rw [← h.2.2]; intro e; have := g.chunk.1; rw [show x.start = 0 from e] at this; simp at this
    have eq := spot.eq_def r to cell cur ⟨_, _, h⟩
    rw [dite_eq_right ne] at eq
    simp only [Permission.loadWord_eq] at eq
    rw [eq]
    have e : cur = x.start := h.2.2.symm
    split <;> rename_i lt
    · rw [e] at lt
      refine ⟨before, x :: l, rfl, h.2.1, low, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := (rising_mem (rising_append.1 g.rising).2.1.2.2.2 hy).1; omega
    · rw [e] at lt
      obtain ⟨b, a, e, rest⟩ := ih h.next fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact low y hy
        · obtain rfl := List.mem_singleton.1 hy; omega
      exact ⟨b, a, by simpa using e, rest⟩

/-- **English:** the heap can take back a row like this: it isn't at address 0, there's room in it for the notes, and it doesn't go up to the very last box of all. -/
def Keepable (a : Address bits) (n : Nat) : Prop := 1 ≤ a.toNat ∧ 16 ≤ n ∧ a.toNat + n < 2 ^ bits

/-- **English:** a block that has the same boxes as before is at the same place and just as long. So if it could go back before, it still can. -/
theorem _root_.LeanLean.Buf.same_place {b c : Buf bits} (k : 1 ≤ b.size ∧ b.size < 2 ^ bits) (h : ∀ a : Address bits, (Passed.memory c).Has a ↔ (Passed.memory b).Has a) :
    c.address = b.address ∧ c.size = b.size := by
  have h (x : Address bits) : (x - c.address).toNat < c.size ↔ (x - b.address).toNat < b.size := (c.has_iff x).symm.trans ((h x).trans (b.has_iff x))
  have most : c.size < 2 ^ bits := c.size_lt
  generalize c.address = a' at *; generalize b.address = a at *; generalize c.size = n' at *; generalize b.size = n at *
  have in_ (k : Nat) (hk : k < 2 ^ bits) : (a + BitVec.ofNat bits k - a).toNat = k := Address.from_start a hk
  have ha := a.isLt; have ha' := a'.isLt
  have e : a' = a := by
    refine Classical.byContradiction fun ne => ?_
    have ne : a'.toNat ≠ a.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
    have one : (1 : Address bits).toNat = 1 := Address.ofNat_small (n := 1) (by omega)
    have h₁ := h a; have h₂ := h a'; have h₃ := h (a' - 1); have h₄ := h (a - 1)
    have := Address.sub_either a a'; have := Address.sub_either a a; have := Address.sub_either a' a; have := Address.sub_either a' a'
    have := Address.sub_either a 1; have := Address.sub_either a' 1; rw [one] at *
    have := Address.sub_either (a' - 1) a; have := Address.sub_either (a' - 1) a'; have := Address.sub_either (a - 1) a; have := Address.sub_either (a - 1) a'
    omega
  subst e
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy n' n with l | l | l
  · have := h (a' + BitVec.ofNat bits n'); rw [in_ _ (by omega)] at this; omega
  · exact l
  · have := h (a' + BitVec.ofNat bits n); rw [in_ _ (by omega)] at this; omega

theorem Keepable.small {a : Address bits} {n : Nat} (k : Keepable a n) : n < 2 ^ bits := by have := k.2.2; omega

theorem Keepable.of_same {b c : Buf bits} (k : Keepable b.address b.size) (h : ∀ a : Address bits, (Passed.memory c).Has a → (Passed.memory b).Has a)
    (h' : ∀ a : Address bits, (Passed.memory b).Has a → (Passed.memory c).Has a) : Keepable c.address c.size := by
  obtain ⟨k₁, k₂, k₃⟩ := k
  obtain ⟨e, e'⟩ := Buf.same_place (b := b) (c := c) ⟨by omega, by omega⟩ fun a => ⟨h a, h' a⟩
  rw [e, e']; exact ⟨k₁, k₂, k₃⟩

/-- `spot` found this place for a row that starts at `to`. -/
def Raw.Place (r : Raw bits) (to cell : Address bits) (before after : List (Chunk bits)) : Prop :=
  Good r.head r.bytes.out (before ++ after) ∧ lastCell r.head before = cell ∧ (∀ y ∈ before, y.start.toNat ≤ to.toNat) ∧ ∀ y ∈ after, to.toNat ≤ y.start.toNat

theorem Raw.Place.cell_has {r : Raw bits} {to cell : Address bits} (h : ∃ b a, r.Place to cell b a) : ∀ a, row cell 8 a → r.bytes.out.Has a := by
  obtain ⟨b, a, g, rfl, -⟩ := h; exact g.cell_has

theorem keep_row₁ {to : Address bits} {n : Nat} (k : Keepable to n) {a : Address bits} (h : row to 8 a) : row to n a := by
  have := k.2.1; unfold row at *; omega
theorem keep_row₂ {to : Address bits} {n : Nat} (k : Keepable to n) {a : Address bits} (h : row (to + 8) 8 a) : row to n a := by
  obtain ⟨k₁, k₂, k₃⟩ := k
  have := plus8 (w := to) (by omega)
  rw [row_iff (by omega)] at *; omega

/-- Put a row in the list. -/
def Raw.insert (r : Raw bits) (to : Address bits) (n : Nat) (cell : Address bits) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ a, c.out.Has a ↔ row to n a) (apart : r.bytes.out.Apart c.out)
    (keep : Keepable to n) (place : ∃ b a, r.Place to cell b a) : Raw bits :=
  let next := r.own.loadWord cell (Raw.Place.cell_has place)
  have is' : next = r.bytes.out.word cell := Permission.loadWord_eq ..
  have h₁ (a : Address bits) (h : row to 8 a) : (r.bytes.out.join c.out).Has a := (Piece.has_join a).2 (.inr ((is a).2 (keep_row₁ keep h)))
  have h₂ (a : Address bits) (h : row (to + 8) 8 a) : ((r.bytes.out.join c.out).putWord to next).Has a :=
    (Piece.has_putWord h₁ a).2 ((Piece.has_join a).2 (.inr ((is a).2 (keep_row₂ keep h))))
  have h₃ (a : Address bits) (h : row cell 8 a) : (((r.bytes.out.join c.out).putWord to next).putWord (to + 8) (BitVec.ofNat bits n)).Has a :=
    (Piece.has_putWord h₂ a).2 ((Piece.has_putWord h₁ a).2 ((Piece.has_join a).2 (.inl (Raw.Place.cell_has place a h))))
  { head := r.head
    bytes := .mk ((((r.bytes.out.join c.out).putWord to next).putWord (to + 8) (BitVec.ofNat bits n)).putWord cell to)
    own := ((((r.own.join own apart).storeWord to next (by simpa using h₁)).storeWord (to + 8) (BitVec.ofNat bits n) (by simpa using h₂)).storeWord cell to (by simpa using h₃)).as _ (by simp)
    good := by
      obtain ⟨before, after, g, rfl, left, right⟩ := place
      refine ⟨before ++ ⟨to, n⟩ :: after, ?_⟩
      have := g.insert (x := ⟨to, n⟩) (p := c.out) (n := n) (fun a => by rw [is, row_iff (by have := keep.2.2; omega)]; rfl) apart keep.1 keep.2.1 keep.2.2 rfl left right
      rwa [Erased.out_mk, is', g.cell_says] }

theorem Raw.insert_right (r : Raw bits) (to : Address bits) (n : Nat) (cell : Address bits) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ a, c.out.Has a ↔ row to n a) (apart : r.bytes.out.Apart c.out)
    (keep : Keepable to n) {b a : List (Chunk bits)} (place : r.Place to cell b a) :
    Good (r.insert to n cell own is apart keep ⟨b, a, place⟩).head (r.insert to n cell own is apart keep ⟨b, a, place⟩).bytes.out (b ++ ⟨to, n⟩ :: a) := by
  obtain ⟨g, rfl, left, right⟩ := place
  have := g.insert (x := ⟨to, n⟩) (p := c.out) (n := n) (fun a => by rw [is, row_iff (by have := keep.2.2; omega)]; rfl) apart keep.1 keep.2.1 keep.2.2 rfl left right
  simp only [insert, Erased.out_mk, Permission.loadWord_eq]
  rwa [g.cell_says]

/-- The chunk at `x` and the one after it touch. -/
def Raw.Touch (r : Raw bits) (x : Address bits) : Prop := ∃ before a b after, Good r.head r.bytes.out (before ++ a :: b :: after) ∧ a.start = x ∧ a.start.toNat + a.size = b.start.toNat

theorem Raw.Touch.has {r : Raw bits} {x : Address bits} (t : r.Touch x) :
    (∀ a, row x 8 a → r.bytes.out.Has a) ∧ (∀ a, row (x + 8) 8 a → r.bytes.out.Has a) ∧
      (∀ a, row (r.bytes.out.word x) 8 a → r.bytes.out.Has a) ∧ ∀ a, row (r.bytes.out.word x + 8) 8 a → r.bytes.out.Has a := by
  obtain ⟨before, a, b, after, g, rfl, -⟩ := t
  have g' : Good r.head r.bytes.out ((before ++ [a]) ++ b :: after) := by simpa using g
  rw [show r.bytes.out.word a.start = b.start from g.says₁]
  exact ⟨g.has₁, g.has₂, g'.has₁, g'.has₂⟩

/-- Make one chunk out of those two. -/
def Raw.merge (r : Raw bits) (x : Address bits) (t : r.Touch x) : Raw bits :=
  let y := r.own.loadWord x t.has.1
  have is : y = r.bytes.out.word x := Permission.loadWord_eq ..
  let size := r.own.loadWord (x + 8) t.has.2.1
  let more := r.own.loadWord (y + 8) (by rw [is]; exact t.has.2.2.2)
  let next := r.own.loadWord y (by rw [is]; exact t.has.2.2.1)
  { head := r.head
    bytes := .mk ((r.bytes.out.putWord (x + 8) (size + more)).putWord x next)
    own := ((r.own.storeWord (x + 8) (size + more) t.has.2.1).storeWord x next (by simpa using fun a h => (Piece.has_putWord t.has.2.1 a).2 (t.has.1 a h))).as _ (by simp)
    good := by
      obtain ⟨before, a, b, after, g, rfl, touch⟩ := t
      have g' : Good r.head r.bytes.out ((before ++ [a]) ++ b :: after) := by simpa using g
      refine ⟨before ++ ⟨a.start, a.size + b.size⟩ :: after, ?_⟩
      have := g.merge touch
      simp only [Erased.out_mk, next, size, more, Permission.loadWord_eq, is]
      rwa [show r.bytes.out.word a.start = b.start from g.says₁, g'.says₁, g.says₂, g'.says₂, ← BitVec.ofNat_add] }

theorem Raw.merge_right (r : Raw bits) {before after : List (Chunk bits)} {a b : Chunk bits} (g : Good r.head r.bytes.out (before ++ a :: b :: after)) (touch : a.start.toNat + a.size = b.start.toNat) :
    Good (r.merge a.start ⟨_, _, _, _, g, rfl, touch⟩).head (r.merge a.start ⟨_, _, _, _, g, rfl, touch⟩).bytes.out (before ++ ⟨a.start, a.size + b.size⟩ :: after) := by
  have g' : Good r.head r.bytes.out ((before ++ [a]) ++ b :: after) := by simpa using g
  have := g.merge touch
  simp only [merge, Erased.out_mk, Permission.loadWord_eq]
  rwa [show r.bytes.out.word a.start = b.start from g.says₁, g'.says₁, g.says₂, g'.says₂, ← BitVec.ofNat_add]

/-! ### Chunks that touch -/

/-- The end of the last chunk. -/
def endOf : List (Chunk bits) → Option Nat
  | [] => none
  | [x] => some (x.start.toNat + x.size)
  | _ :: y :: l => endOf (y :: l)

theorem tight_append {l k : List (Chunk bits)} : Tight (l ++ k) ↔ Tight l ∧ Tight k ∧ ∀ e x, endOf l = some e → k.head? = some x → e ≠ x.start.toNat := by
  induction l with
  | nil => simp [Tight, endOf]
  | cons x l ih =>
    cases l with
    | nil =>
      cases k with
      | nil => simp [Tight, endOf]
      | cons y k => simp [Tight, endOf, and_comm]
    | cons y l => simp only [List.cons_append, Tight, endOf] at ih ⊢; rw [ih, and_assoc]

theorem endOf_le {lo b : Nat} {l : List (Chunk bits)} (r : Rising lo l) (h : ∀ x ∈ l, x.start.toNat + x.size ≤ b) {e : Nat} (he : endOf l = some e) : e ≤ b := by
  induction l generalizing lo with
  | nil => cases he
  | cons x l ih =>
    cases l with
    | nil => cases he; exact h x (.head _)
    | cons y l => exact ih r.2.2.2 (fun z hz => h z (.tail _ hz)) he

theorem endOf_append (l : List (Chunk bits)) (x : Chunk bits) : endOf (l ++ [x]) = some (x.start.toNat + x.size) := by
  induction l with
  | nil => rfl
  | cons y l ih => cases l with | nil => rfl | cons z l => exact ih

theorem tight_remove {lo : Nat} {l k : List (Chunk bits)} {x : Chunk bits} (r : Rising lo (l ++ x :: k)) (t : Tight (l ++ x :: k)) : Tight (l ++ k) := by
  obtain ⟨r₁, r₂, r₃⟩ := rising_append.1 r
  obtain ⟨t₁, t₂, -⟩ := tight_append.1 t
  refine tight_append.2 ⟨t₁, ?_, fun e y he hy => ?_⟩
  · cases k with | nil => trivial | cons y k => exact t₂.2
  · cases k with
    | nil => cases hy
    | cons z k =>
      cases hy
      have := endOf_le r₁ (fun w hw => r₃ w hw x (.head _)) he
      have := r₂.2.1; have := r₂.2.2.2.1; omega

theorem tight_shrink {lo : Nat} {l k : List (Chunk bits)} {x : Chunk bits} {n : Nat} (r : Rising lo (l ++ x :: k)) (t : Tight (l ++ x :: k)) (h : 1 ≤ n ∧ n ≤ x.size) :
    Tight (l ++ ⟨x.start, x.size - n⟩ :: k) := by
  obtain ⟨r₁, r₂, r₃⟩ := rising_append.1 r
  obtain ⟨t₁, t₂, t₃⟩ := tight_append.1 t
  refine tight_append.2 ⟨t₁, ?_, fun e y he hy => ?_⟩
  · cases k with
    | nil => trivial
    | cons y k => refine ⟨?_, t₂.2⟩; have := r₂.2.2.2.1; dsimp only; omega
  · cases hy; exact t₃ e x he rfl

/-! ## The heap -/

end Heap

/-- All the free memory, as one thing that you own. Asking it for a block gives you the block and what's left of the heap.

**Math:** a set of boxes, with the notes in them that say which rows are free

**English:** there's a permission inside, for all of its boxes. Eight of them, at `head`, say where the first free row is. They stay where they are. Everything else in it is free. -/
structure Heap (bits : Nat := 64) where
  private raw   : Heap.Raw bits
  private tight : ∃ l, Heap.Good raw.head raw.bytes.out l ∧ Heap.Tight l

namespace Heap

instance : NoCopy (Heap bits) where

/-- Where the heap's first note is. That's only a number. -/
def head (h : @& Heap bits) : Address bits := h.raw.head

/-- **Math:** words(h) = (head h) and memory(h) = all its boxes

**English:** when a program runs, a heap is a single number, and all the free memory comes along. -/
@[default_instance 10] noncomputable instance : Passed (Heap bits) bits where
  words h := [h.head.setWidth 64]
  memory h := h.raw.bytes.out
  one {x y _} _ _ h _ mx my _ _ := by
    obtain ⟨r, l, g, _⟩ := x; obtain ⟨r', _⟩ := y
    cases Raw.once (r := r) (r' := r') (address_once g.narrow h) mx my; rfl

/-- The notes are always right: they say exactly which boxes the heap has. -/
theorem notes (h : Heap bits) : ∃ l, Good h.head (Passed.memory h) l ∧ Tight l := h.tight

/-- **English:** this box is free. The heap's own eight aren't. -/
def Free (h : Heap bits) (a : Address bits) : Prop := (Passed.memory h).Has a ∧ ¬ row h.head 8 a

/-- Where there's a chunk that's right for `n` boxes, or 0. -/
@[noinline] def look (h : @& Heap bits) (n : Nat) : Address bits :=
  h.raw.find n h.raw.head (h.raw.own.loadWord h.raw.head h.raw.head_has) (by rw [Permission.loadWord_eq]; exact Raw.At.start h.raw)

private theorem look_none (h : Heap bits) (n : Nat) (no : h.look n = 0) {l : List (Chunk bits)} (g : Good h.raw.head h.raw.bytes.out l) : ∀ x ∈ l, ¬ Fits n x.size := by
  have at_ : h.raw.At h.raw.head (h.raw.bytes.out.word h.raw.head) [] l := ⟨g, rfl, (linked_first g.linked).symm⟩
  refine Raw.find_none at_ ?_
  simp only [look, Permission.loadWord_eq] at no; exact no

private theorem look_some (h : Heap bits) (n : Nat) (yes : h.look n ≠ 0) : h.raw.Found n (h.look n) := by
  obtain ⟨l, g, -⟩ := h.tight
  have at_ : h.raw.At h.raw.head (h.raw.bytes.out.word h.raw.head) [] l := ⟨g, rfl, (linked_first g.linked).symm⟩
  simp only [look, Permission.loadWord_eq] at yes ⊢
  exact Raw.find_some at_ yes

/-! ### Two heaps with the same free boxes are the same -/

theorem in_first {lo : Nat} {x : Chunk bits} {l : List (Chunk bits)} (r : Rising lo (x :: l)) {a : Address bits} (h : ∃ y ∈ x :: l, y.Has a) : x.start.toNat ≤ a.toNat := by
  obtain ⟨y, hy, h⟩ := h
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h.1
  · have := (rising_mem r.2.2.2 hy).1; have := h.1; omega

private theorem size_le {lo lo' : Nat} {x y : Chunk bits} {l k : List (Chunk bits)} (r : Rising lo (x :: l)) (r' : Rising lo' (y :: k)) (t : Tight (x :: l)) (e : x.start = y.start)
    (same : ∀ a, (∃ z ∈ y :: k, z.Has a) → ∃ z ∈ x :: l, z.Has a) : y.size ≤ x.size := by
  refine Classical.byContradiction fun no => ?_
  have := r'.2.2.1
  have at_ : (BitVec.ofNat bits (x.start.toNat + x.size)).toNat = x.start.toNat + x.size := Address.ofNat_small r.2.2.1
  obtain ⟨z, hz, h⟩ := same (BitVec.ofNat bits (x.start.toNat + x.size)) ⟨y, .head _, by rw [at_, e]; omega, by rw [at_, e]; omega⟩
  have h₁ := h.1; have h₂ := h.2; rw [at_] at h₁ h₂
  rcases List.mem_cons.1 hz with rfl | hz
  · omega
  · cases l with
    | nil => cases hz
    | cons w l =>
      have := t.1; have := r.2.2.2.1
      have := in_first r.2.2.2 ⟨z, hz, h⟩; rw [at_] at this; omega

/-- **English:** which boxes are free decides what the list looks like. -/
theorem same_list {lo lo' : Nat} {l k : List (Chunk bits)} (r : Rising lo l) (r' : Rising lo' k) (t : Tight l) (t' : Tight k)
    (same : ∀ a, (∃ z ∈ l, z.Has a) ↔ ∃ z ∈ k, z.Has a) : l = k := by
  induction l generalizing k lo lo' with
  | nil =>
    cases k with
    | nil => rfl
    | cons y k => obtain ⟨z, hz, -⟩ := (same y.start).2 ⟨y, .head _, Nat.le_refl _, by have := r'.2.1; omega⟩; cases hz
  | cons x l ih =>
    cases k with
    | nil => obtain ⟨z, hz, -⟩ := (same x.start).1 ⟨x, .head _, Nat.le_refl _, by have := r.2.1; omega⟩; cases hz
    | cons y k =>
      have e : x.start = y.start := by
        apply BitVec.eq_of_toNat_eq
        have := in_first r' ((same x.start).1 ⟨x, .head _, Nat.le_refl _, by have := r.2.1; omega⟩)
        have := in_first r ((same y.start).2 ⟨y, .head _, Nat.le_refl _, by have := r'.2.1; omega⟩)
        omega
      have s := Nat.le_antisymm (size_le r' r t' e.symm fun a => (same a).1) (size_le r r' t e fun a => (same a).2)
      obtain rfl : x = y := by cases x; cases y; simp_all
      congr 1
      have rest {lo : Nat} {l : List (Chunk bits)} (r : Rising lo (x :: l)) (a : Address bits) : (∃ z ∈ l, z.Has a) ↔ (∃ z ∈ x :: l, z.Has a) ∧ ¬ x.Has a := by
        constructor
        · rintro ⟨z, hz, h⟩
          refine ⟨⟨z, .tail _ hz, h⟩, fun h' => ?_⟩
          have := (rising_mem r.2.2.2 hz).1; have := h.1; have := h'.2; omega
        · rintro ⟨⟨z, hz, h⟩, no⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd h no
          · exact ⟨z, hz, h⟩
      refine ih r.2.2.2 r'.2.2.2 (by cases l with | nil => trivial | cons => exact t.2) (by cases k with | nil => trivial | cons => exact t'.2) fun a => ?_
      rw [rest r, rest r', same]

theorem free_iff (h : Heap bits) {l : List (Chunk bits)} (g : Good h.raw.head h.raw.bytes.out l) (a : Address bits) : h.Free a ↔ ∃ x ∈ l, x.Has a := by
  show h.raw.bytes.out.Has a ∧ ¬ row h.raw.head 8 a ↔ _
  rw [g.has]
  exact ⟨fun ⟨h, no⟩ => h.resolve_left no, fun ⟨x, hx, h⟩ => ⟨.inr ⟨x, hx, h⟩, fun h' => g.off x hx a h' h⟩⟩

/-- A row of free boxes is all in one chunk. -/
private theorem in_one {lo : Nat} {l : List (Chunk bits)} (r : Rising lo l) (t : Tight l) {a n : Nat} (pos : 0 < n) (all : ∀ b : Address bits, a ≤ b.toNat → b.toNat < a + n → ∃ x ∈ l, x.Has b)
    (high : a + n ≤ 2 ^ bits) : ∃ x ∈ l, x.start.toNat ≤ a ∧ a + n ≤ x.start.toNat + x.size := by
  have num (k : Nat) (h : k < 2 ^ bits) : (BitVec.ofNat bits k).toNat = k := Address.ofNat_small h
  induction l generalizing lo with
  | nil => obtain ⟨x, hx, -⟩ := all (BitVec.ofNat bits a) (by rw [num _ (by omega)]; omega) (by rw [num _ (by omega)]; omega); cases hx
  | cons x l ih =>
    by_cases h : a < x.start.toNat + x.size
    · refine ⟨x, .head _, ?_, Classical.byContradiction fun no => ?_⟩
      · have := in_first r (all (BitVec.ofNat bits a) (by rw [num _ (by omega)]; omega) (by rw [num _ (by omega)]; omega))
        rwa [num _ (by omega)] at this
      · -- The box right after it would have to be in another chunk, and that one would touch.
        have e := num (x.start.toNat + x.size) r.2.2.1
        obtain ⟨z, hz, k⟩ := all (BitVec.ofNat bits (x.start.toNat + x.size)) (by omega) (by omega)
        rcases List.mem_cons.1 hz with rfl | hz
        · have := k.2; omega
        · cases l with
          | nil => cases hz
          | cons y l =>
            have := in_first r.2.2.2 ⟨z, hz, k⟩
            have := r.2.2.2.1; have := t.1; omega
    · obtain ⟨y, hy, k⟩ := ih r.2.2.2 (by cases l with | nil => trivial | cons => exact t.2) fun b hb hb' => by
        obtain ⟨z, hz, k⟩ := all b hb hb'
        rcases List.mem_cons.1 hz with rfl | hz
        · have := k.2; omega
        · exact ⟨z, hz, k⟩
      exact ⟨y, .tail _ hy, k⟩

/-- The notes can be read in only one way. -/
theorem Good.unique {head : Address bits} {c : Piece bits} {l k : List (Chunk bits)} (g : Good head c l) (g' : Good head c k) : l = k := by
  have go : ∀ {f : Address bits} {lo lo' : Nat} {l k : List (Chunk bits)}, 1 ≤ lo → 1 ≤ lo' → Linked c f l 0 → Linked c f k 0 → Rising lo l → Rising lo' k → l = k := by
    intro f lo lo' l
    induction l generalizing f lo lo' with
    | nil =>
      intro k _ h' l l' _ r'
      cases k with
      | nil => rfl
      | cons y k => have := r'.1; rw [← l'.1, show f = 0 from l] at this; simp at this; omega
    | cons x l ih =>
      intro k h h' ln ln' r r'
      cases k with
      | nil => have := r.1; rw [← ln.1, show f = 0 from ln'] at this; simp at this; omega
      | cons y k =>
        have e : x.start = y.start := ln.1.symm.trans ln'.1
        have s := congrArg BitVec.toNat (ln.2.1.symm.trans ((congrArg (fun w => c.word (w + 8)) e).trans ln'.2.1))
        have := r.2.2.1; have := r'.2.2.1
        rw [Address.ofNat_small (by omega), Address.ofNat_small (by omega)] at s
        obtain rfl : x = y := by
          cases x; cases y; simp only [Chunk.mk.injEq] at e ⊢; exact ⟨e, s⟩
        have := r.2.1
        rw [ih (by omega) (by omega) ln.2.2 ln'.2.2 r.2.2.2 r'.2.2.2]
  exact go (Nat.le_refl _) (Nat.le_refl _) g.linked g'.linked g.rising g'.rising

/-! ### Asking for a block -/

/-- Everything there is to say about `takeAt`. -/
theorem Raw.takeAt_right (r : Raw bits) (n : Nat) (cell : Address bits) (f : r.Found n cell) (big : 16 ≤ n) (tight : ∃ l, Good r.head r.bytes.out l ∧ Tight l) :
    let t := r.takeAt n cell f
    t.1.size = n ∧ Keepable t.1.address n ∧ t.2.head = r.head ∧ (∃ l, Good t.2.head t.2.bytes.out l ∧ Tight l) ∧
      (∀ a, r.bytes.out.Has a ↔ t.2.bytes.out.Has a ∨ row t.1.address n a) ∧ ∀ a, row t.1.address n a → ¬ t.2.bytes.out.Has a := by
  intro t
  obtain ⟨before, x, after, g, e₀, h, e, e', e''⟩ := f.chunk
  obtain ⟨l, gl, tl⟩ := tight
  obtain rfl := gl.unique g
  have k := g.chunk
  by_cases all : x.size = n
  · have is : t = r.takeAt n cell f := rfl
    unfold takeAt at is
    simp only [Permission.loadWord_eq, e, e', all, dite_true] at is
    have address : t.1.address = x.start := by rw [is]; rfl
    have bytes : t.2.bytes.out = (r.bytes.out.putWord cell (first after)).without ((r.bytes.out.putWord cell (first after)).only x.start n) := by rw [is]; simp only [Erased.out_mk, Permission.loadWord_eq, e, e'']
    have g₂ := g.unlink
    simp only [e₀, all] at g₂
    rw [address, bytes]
    refine ⟨by rw [is]; rfl, ⟨k.1, big, by omega⟩, by rw [is], ⟨_, by rw [is]; simpa using g₂, tight_remove g.rising tl⟩, fun a => ?_, fun a ha h => ?_⟩
    · rw [Piece.has_without, Piece.has_only, Piece.has_putWord f.cell_has]
      by_cases m : row x.start n a
      · exact ⟨fun _ => .inr m, fun _ => g.owns ((row_iff (by omega)).1 (all ▸ m))⟩
      · exact ⟨fun h => .inl ⟨h, fun h' => m h'.1⟩, fun h => h.elim And.left fun h => absurd h m⟩
    · rw [Piece.has_without, Piece.has_only] at h; exact h.2 ⟨ha, h.1⟩
  · have fit : n ≤ x.size ∧ 16 ≤ x.size - n := h.resolve_left all
    have is : t = r.takeAt n cell f := rfl
    unfold takeAt at is
    simp only [Permission.loadWord_eq, e, e', all, dite_false] at is
    have address : t.1.address = x.start + BitVec.ofNat bits (x.size - n) := by rw [is]; rfl
    have bytes : t.2.bytes.out = (r.bytes.out.putWord (x.start + 8) (BitVec.ofNat bits (x.size - n))).without
        ((r.bytes.out.putWord (x.start + 8) (BitVec.ofNat bits (x.size - n))).only (x.start + BitVec.ofNat bits (x.size - n)) n) := by rw [is]; simp only [Erased.out_mk, Permission.loadWord_eq, e, e']
    have g₂ := g.shrink (n := n) (by omega)
    have at_ : (x.start + BitVec.ofNat bits (x.size - n)).toNat = x.start.toNat + (x.size - n) := Address.add_ofNat (by omega)
    rw [address, bytes]
    refine ⟨by rw [is]; rfl, ⟨by omega, big, by omega⟩, by rw [is], ⟨_, by rw [is]; simpa using g₂, tight_shrink g.rising tl (by omega)⟩, fun a => ?_, fun a ha h => ?_⟩
    · rw [Piece.has_without, Piece.has_only, Piece.has_putWord g.has₂]
      by_cases m : row (x.start + BitVec.ofNat bits (x.size - n)) n a
      · exact ⟨fun _ => .inr m, fun _ => g.owns (by rw [row_iff (by omega), at_] at m; exact ⟨by omega, by omega⟩)⟩
      · exact ⟨fun h => .inl ⟨h, fun h' => m h'.1⟩, fun h => h.elim And.left fun h => absurd h m⟩
    · rw [Piece.has_without, Piece.has_only] at h; exact h.2 ⟨ha, h.1⟩

end Heap

/-- What asking for memory says when there isn't enough of it. It's an ordinary error, like any other one in Lean. -/
inductive OutOfMemory where
  | outOfMemory
  deriving Repr, DecidableEq, Inhabited

/-- What a function answers if it used a heap: the answer, and the heap as it is now.

**Math:** words(a, h) = words(a), memory(a, h) = memory(a) ∪ memory(h), and whole(a, h) says that those share no box

**English:** when a program runs, only the answer goes in registers. The heap is still at the place where it was before, and whoever called knows that place. That's what `known` says. -/
structure WithHeap (α : Type) (bits : Nat := 64) where
  answer : α
  heap   : Heap bits

attribute [app_delab WithHeap.answer, app_delab WithHeap.heap] withoutSize

noncomputable instance {α : Type} [Passed α bits] : Passed (WithHeap α bits) bits where
  words x := Passed.words bits x.answer
  memory x := (Passed.memory x.answer).join (Passed.memory x.heap)
  lent x := Passed.lent x.answer
  whole x := Passed.whole bits x.answer ∧ (Passed.memory x.answer : Piece bits).Apart (Passed.memory x.heap)
  known x y := Passed.known bits x.answer y.answer ∧ x.heap.head = y.heap.head
  long x y := Passed.long x.answer y.answer
  one {x y _} hx hy h k mx my lx ly := by
    have a := Passed.one hx.1 hy.1 h k.1 mx.left my.left lx ly
    have b := Passed.one (bits := bits) (x := x.heap) (y := y.heap) trivial trivial (congrArg (fun a : Address bits => [a.setWidth 64]) k.2) trivial (mx.right hx.2) (my.right hy.2) rfl rfl
    cases x; cases y; cases a; cases b; rfl

/-- Something that can come back from a function that may also run out of memory. Two registers have to say which of the two it is.

**Math:** two maps first, second : α → Word and a condition good on α, such that good(a) ⇒ second(a) ≠ 0

**English:** a block is never at address 0, so 0 in its place means that memory ran out. A number uses the second register only for that: 1 is yes, and 0 is no. -/
class CanFail (α : Type) where
  first  : α → Word
  second : α → Word
  good   : α → Prop
  there  : ∀ a, good a → second a ≠ 0

/-- **English:** a block that a function gives back in the place of an error has to be one that can go back to the heap. All blocks that come from there can. -/
instance : CanFail (Buf bits) where
  first b := BitVec.ofNat 64 b.size
  second b := b.address.setWidth 64
  good b := Heap.Keepable b.address b.size
  there b h e := by
    have := h.1; have := b.address.isLt; have := Nat.pow_le_pow_right (n := 2) (by decide) b.short
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), show (0 : Word).toNat = 0 from rfl] at e; omega

instance {α : Type} [CanFail α] {p : α → Prop} : CanFail {x : α // p x} where
  first x := CanFail.first x.1
  second x := CanFail.second x.1
  good x := CanFail.good x.1
  there x h := CanFail.there x.1 h

instance : CanFail Unit := ⟨fun _ => 0, fun _ => 1, fun _ => True, fun _ _ => by decide⟩
instance : CanFail UInt64 := ⟨fun x => x.toBitVec, fun _ => 1, fun _ => True, fun _ _ => by decide⟩
instance : CanFail UInt8 := ⟨fun x => x.toBitVec.setWidth 64, fun _ => 1, fun _ => True, fun _ _ => by decide⟩
instance : CanFail Bool := ⟨fun x => if x then 1 else 0, fun _ => 1, fun _ => True, fun _ _ => by decide⟩
instance : CanFail Nat := ⟨fun n => BitVec.ofNat 64 n, fun _ => 1, fun _ => True, fun _ _ => by decide⟩

/-- Those two numbers have to say as much as the ones that go in registers when nothing can fail. Otherwise a part of the answer would get lost, and no claim would say so.

**Math:** if good(a), good(b), first(a) = first(b) and second(a) = second(b), then words(a) = words(b) -/
class CanFail.Tells (α : Type) (bits : Nat := 64) [Passed α bits] [CanFail α] : Prop where
  tells : ∀ {a b : α}, CanFail.good a → CanFail.good b → CanFail.first a = CanFail.first b → CanFail.second a = CanFail.second b → Passed.words bits a = Passed.words bits b

instance : CanFail.Tells (Buf bits) bits := ⟨fun {a b} _ _ h h' => show [CanFail.first a, CanFail.second a] = [CanFail.first b, CanFail.second b] by rw [h, h']⟩
instance {α : Type} [Passed α bits] [CanFail α] [CanFail.Tells α bits] {p : α → Prop} : CanFail.Tells {x : α // p x} bits := ⟨fun {_ _} g g' => CanFail.Tells.tells (α := α) g g'⟩
instance : CanFail.Tells Unit bits := ⟨fun {_ _} _ _ _ _ => rfl⟩
instance : CanFail.Tells UInt64 bits := ⟨fun {_ _} _ _ h _ => congrArg (· :: []) h⟩
instance : CanFail.Tells UInt8 bits := ⟨fun {_ _} _ _ h _ => congrArg (· :: []) h⟩
instance : CanFail.Tells Bool bits := ⟨fun {_ _} _ _ h _ => congrArg (· :: []) h⟩
instance : CanFail.Tells Nat bits := ⟨fun {_ _} _ _ h _ => congrArg (· :: []) h⟩

/-- The word that `f` gives for the answer, or 0 if there's none. -/
def orZero {α : Type} (f : α → Word) : Except OutOfMemory α → Word
  | .ok a => f a
  | .error _ => 0

/-- **Math:** words(ok a) = (first(a), second(a)), words(out of memory) = (0, 0), memory(ok a) = memory(a) and memory(out of memory) = ∅ -/
instance {α : Type} [Passed α bits] [CanFail α] [CanFail.Tells α bits] : Passed (Except OutOfMemory α) bits where
  words r := [orZero CanFail.first r, orZero CanFail.second r]
  memory r := match r with | .ok a => Passed.memory a | .error _ => .empty
  lent r := match r with | .ok a => Passed.lent a | .error _ => []
  whole r := match r with | .ok a => Passed.whole bits a ∧ CanFail.good a | .error _ => True
  known r r' := match r, r' with | .ok a, .ok b => Passed.known bits a b | _, _ => True
  one {r r' _} hr hr' h k mr mr' lr lr' := by
    obtain ⟨h, h'⟩ := List.cons.inj h
    have h' := (List.cons.inj h').1
    match r, r' with
    | .ok a, .ok b => exact congrArg _ (Passed.one hr.1 hr'.1 (CanFail.Tells.tells hr.2 hr'.2 h h') k mr mr' lr lr')
    | .ok a, .error _ => exact absurd h' (CanFail.there a hr.2)
    | .error _, .ok b => exact absurd h'.symm (CanFail.there b hr'.2)
    | .error .outOfMemory, .error .outOfMemory => rfl

/-- What came back, if the second number isn't 0. -/
def valueOf {α : Type} [CanFail α] (r : Except OutOfMemory α) (h : ¬ orZero CanFail.second r = 0) : α :=
  match r, h with
  | .ok a, _ => a
  | .error _, h => absurd rfl h

theorem is_ok {α : Type} [CanFail α] {r : Except OutOfMemory α} (h : ¬ orZero CanFail.second r = 0) : r = .ok (valueOf r h) := by
  cases r with | ok a => rfl | error _ => exact absurd rfl h
theorem is_error {α : Type} [Passed α bits] [CanFail α] [CanFail.Tells α bits] {r : Except OutOfMemory α} (whole : Passed.whole bits r) (h : orZero CanFail.second r = 0) : r = .error .outOfMemory := by
  cases r with | ok a => exact absurd h (CanFail.there a whole.2) | error _ => rfl
theorem valueOf_first {α : Type} [CanFail α] {r : Except OutOfMemory α} (h : ¬ orZero CanFail.second r = 0) : orZero CanFail.first r = CanFail.first (valueOf r h) := by
  cases r with | ok a => rfl | error _ => exact absurd rfl h
theorem valueOf_second {α : Type} [CanFail α] {r : Except OutOfMemory α} (h : ¬ orZero CanFail.second r = 0) : orZero CanFail.second r = CanFail.second (valueOf r h) := by
  cases r with | ok a => rfl | error _ => exact absurd rfl h
theorem with_answer {α : Type} (y : WithHeap α bits) {r : α} (h : y.answer = r) : y = ⟨r, y.heap⟩ := h ▸ rfl
theorem same_memory {β : Type} [Passed β bits] {y y' : β} (h : y = y') : (Erased.mk (Passed.memory y : Piece bits)).out = (Erased.mk (Passed.memory y')).out := h ▸ rfl
theorem whole_is {β : Type} [Passed β bits] {y y' : β} (h : y = y') (w : Passed.whole bits y) : Passed.whole bits y' := h ▸ w

/-- Put a zero in every box, from box `i` on. -/
def Buf.wipe (b : Buf bits) (i : Nat) : Buf bits := if h : i < b.size then (b.set i 0).wipe (i + 1) else b
termination_by b.size - i

theorem Buf.wipe_right (b : Buf bits) (i : Nat) : (b.wipe i).size = b.size ∧ (b.wipe i).address = b.address ∧
    ∀ j (h : j < (b.wipe i).size) (h' : j < b.size), (b.wipe i)[j] = if i ≤ j then 0 else b[j] := by
  fun_induction wipe b i with
  | case1 b i h ih =>
    obtain ⟨s, a, all⟩ := ih
    refine ⟨s, a, fun j hj hj' => ?_⟩
    rw [all j hj hj']
    by_cases e : i = j
    · subst e; rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _)]
      exact (Buf.getElem_set b i i 0 h h).trans (ite_eq_left rfl)
    · by_cases l : i ≤ j
      · rw [ite_eq_left (by omega), ite_eq_left l]
      · rw [ite_eq_right (by omega), ite_eq_right l]
        exact (Buf.getElem_set b i j 0 h hj').trans (ite_eq_right e)
  | case2 b i h => exact ⟨rfl, rfl, fun j hj hj' => (ite_eq_right (by omega)).symm⟩

/-- **Math:** |b| = max(n, 16), bᵢ = 0 for every i, and b can go back

**English:** what you get when you ask for `n` boxes: a block of zeros, so nobody can see what was there before. It's never smaller than 16 boxes, because when it's free the heap keeps
its notes in there. -/
structure Buf.New (n : Nat) (b : Buf bits) : Prop where
  size : b.size = max n 16
  zero : ∀ i (h : i < b.size), b[i] = 0
  keep : Heap.Keepable b.address b.size

namespace Heap

/-- Take a block of `size` boxes, if there's a chunk that's right for it. -/
private def take (h : Heap bits) (n size : Nat) (is : size = max n 16) : WithHeap (Except OutOfMemory {b : Buf bits // b.New n}) bits :=
  let cell := h.look size
  if no : cell = 0 then ⟨.error .outOfMemory, h⟩
  else
    have right := h.raw.takeAt_right size cell (h.look_some size no) (is ▸ Nat.le_max_right ..) h.tight
    let t := h.raw.takeAt size cell (h.look_some size no)
    ⟨.ok ⟨t.1.wipe 0, by
        have ⟨s, a, z⟩ := t.1.wipe_right 0
        refine ⟨s.trans (right.1.trans is), fun i hi => (z i hi (by omega)).trans (ite_eq_left (Nat.zero_le _)), ?_⟩
        rw [s, a, right.1]; exact right.2.1⟩,
      { raw := t.2, tight := right.2.2.2.1 }⟩

/-- **Ask for `n` boxes.** You get a block of zeros or an error, and what's left of the heap either way. -/
def new (h : Heap bits) (n : Nat) : WithHeap (Except OutOfMemory {b : Buf bits // b.New n}) bits :=
  if big : 16 ≤ n then h.take n n (by omega) else h.take n 16 (by omega)

private theorem new_is (h : Heap bits) (n : Nat) : h.new n = h.take n (max n 16) rfl := by
  unfold new
  split
  · have : ∀ m (e : m = max n 16), h.take n m e = h.take n (max n 16) rfl := by rintro _ rfl; rfl
    exact this ..
  · have : ∀ m (e : m = max n 16), h.take n m e = h.take n (max n 16) rfl := by rintro _ rfl; rfl
    exact this ..

/-! ### Giving one back -/

theorem Raw.insert_has {r : Raw bits} {to : Address bits} {n : Nat} {cell : Address bits} {c : Erased (Piece bits)} {own : Permission c} {is : ∀ a, c.out.Has a ↔ row to n a} {apart : r.bytes.out.Apart c.out}
    {keep : Keepable to n} {place : ∃ b a, r.Place to cell b a} (a : Address bits) :
    (r.insert to n cell own is apart keep place).bytes.out.Has a ↔ r.bytes.out.Has a ∨ row to n a := by
  have j (a : Address bits) : (r.bytes.out.join c.out).Has a ↔ r.bytes.out.Has a ∨ row to n a := by rw [Piece.has_join, is]
  have h₁ (a : Address bits) (h : row to 8 a) := (j a).2 (.inr (keep_row₁ keep h))
  have h₂ (a : Address bits) (h : row (to + 8) 8 a) := (j a).2 (.inr (keep_row₂ keep h))
  simp only [insert, Erased.out_mk, Permission.loadWord_eq]
  rw [Piece.has_putWord, Piece.has_putWord, Piece.has_putWord h₁, j]
  · exact fun a h => (Piece.has_putWord h₁ a).2 (h₂ a h)
  · exact fun a h => (Piece.has_putWord (fun a h => (Piece.has_putWord h₁ a).2 (h₂ a h)) a).2 ((Piece.has_putWord h₁ a).2 ((j a).2 (.inl (Raw.Place.cell_has place a h))))

theorem Raw.merge_has {r : Raw bits} {x : Address bits} {t : r.Touch x} (a : Address bits) : (r.merge x t).bytes.out.Has a ↔ r.bytes.out.Has a := by
  simp only [merge, Erased.out_mk, Permission.loadWord_eq]
  rw [Piece.has_putWord fun a h => (Piece.has_putWord t.has.2.1 a).2 (t.has.1 a h), Piece.has_putWord t.has.2.1]

/-- There's a chunk at `x`. Everything before it is tight, and `before` says what's before it. -/
def Raw.ChunkAt (r : Raw bits) (x : Address bits) (before : List (Chunk bits)) : Prop := ∃ m l, Good r.head r.bytes.out (before ++ ⟨x, m⟩ :: l) ∧ Tight l

theorem Raw.ChunkAt.has {r : Raw bits} {x : Address bits} (h : ∃ b, r.ChunkAt x b) : (∀ a, row x 8 a → r.bytes.out.Has a) ∧ ∀ a, row (x + 8) 8 a → r.bytes.out.Has a := by
  obtain ⟨b, m, l, g, -⟩ := h; exact ⟨g.has₁, g.has₂⟩

/-- The machine adds words, and for the end of a chunk that's the same as adding numbers. -/
theorem Raw.ChunkAt.ends {r : Raw bits} {x : Address bits} (h : ∃ b, r.ChunkAt x b) :
    x + r.bytes.out.word (x + 8) = r.bytes.out.word x ↔ x.toNat + (r.bytes.out.word (x + 8)).toNat = (r.bytes.out.word x).toNat := by
  obtain ⟨b, m, l, g, -⟩ := h
  have k := g.chunk
  have s : (r.bytes.out.word (x + 8)).toNat = m := g.size_is
  dsimp only at k
  rw [← BitVec.toNat_inj, Address.add_small (by omega)]

theorem Raw.ChunkAt.touch {r : Raw bits} {x : Address bits} (h : ∃ b, r.ChunkAt x b) (e : x + r.bytes.out.word (x + 8) = r.bytes.out.word x) : r.Touch x := by
  replace e := (Raw.ChunkAt.ends h).1 e
  obtain ⟨b, m, l, g, -⟩ := h
  have k := g.chunk
  rw [show (r.bytes.out.word (x + 8)).toNat = m from g.size_is, show r.bytes.out.word x = first l from g.says₁] at e
  cases l with
  | nil => simp only [first] at e; dsimp only at k; simp at e; omega
  | cons y l => exact ⟨b, ⟨x, m⟩, y, l, g, rfl, e⟩

/-- If the chunk at `x` and the next one touch, make them one. The machine code of `give` calls this twice. -/
@[noinline] def Raw.close (r : Raw bits) (x : Address bits) (h : ∃ b, r.ChunkAt x b) : Raw bits :=
  if touch : x + r.own.loadWord (x + 8) (Raw.ChunkAt.has h).2 = r.own.loadWord x (Raw.ChunkAt.has h).1 then
    r.merge x (Raw.ChunkAt.touch h (by simpa only [Permission.loadWord_eq] using touch))
  else r

theorem Raw.close_right {r : Raw bits} {x : Address bits} {b : List (Chunk bits)} (h : r.ChunkAt x b) : (r.close x ⟨b, h⟩).head = r.head ∧ (∀ a, (r.close x ⟨b, h⟩).bytes.out.Has a ↔ r.bytes.out.Has a) ∧
    ∃ m l, Good r.head (r.close x ⟨b, h⟩).bytes.out (b ++ ⟨x, m⟩ :: l) ∧ Tight (⟨x, m⟩ :: l) := by
  have h' := h
  obtain ⟨m, l, g, t⟩ := h
  have k := g.chunk
  have e₁ : (r.bytes.out.word (x + 8)).toNat = m := g.size_is
  have e₂ : r.bytes.out.word x = first l := g.says₁
  unfold close
  split <;> rename_i touch
  · refine ⟨rfl, Raw.merge_has, ?_⟩
    simp only [Permission.loadWord_eq] at touch
    replace touch := (Raw.ChunkAt.ends ⟨b, h'⟩).1 touch
    rw [e₁, e₂] at touch
    cases l with
    | nil => simp only [first] at touch; dsimp only at k; simp at touch; omega
    | cons y l =>
      refine ⟨m + y.size, l, r.merge_right g touch, ?_⟩
      cases l with
      | nil => trivial
      | cons z l => refine ⟨?_, t.2⟩; have := t.1; have touch : x.toNat + m = y.start.toNat := touch; dsimp only; omega
  · refine ⟨rfl, fun _ => Iff.rfl, m, l, g, ?_⟩
    simp only [Permission.loadWord_eq] at touch
    replace touch := fun e => touch ((Raw.ChunkAt.ends ⟨b, h'⟩).2 e)
    rw [e₁, e₂] at touch
    cases l with
    | nil => trivial
    | cons y l => exact ⟨touch, t⟩

theorem Raw.close_head (r : Raw bits) (x : Address bits) (h : ∃ b, r.ChunkAt x b) : (r.close x h).head = r.head := let ⟨_, k⟩ := h; (Raw.close_right k).1
theorem Raw.close_has (r : Raw bits) (x : Address bits) (h : ∃ b, r.ChunkAt x b) (a : Address bits) : (r.close x h).bytes.out.Has a ↔ r.bytes.out.Has a :=
  let ⟨_, k⟩ := h; (Raw.close_right k).2.1 a

/-- **Give a row of boxes back.** The heap puts it where it belongs in its list. If it touches a chunk before it or after it, they become one. -/
def give (h : Heap bits) (to : Address bits) (n : Nat) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ a, c.out.Has a ↔ row to n a) (apart : (Passed.memory h : Piece bits).Apart c.out)
    (keep : Keepable to n) : Heap bits :=
  let head := h.raw.head
  let cell := h.raw.spot to head (h.raw.own.loadWord head h.raw.head_has) (by rw [Permission.loadWord_eq]; exact Raw.At.start h.raw)
  have found : ∃ b a, h.raw.Place to cell b a ∧ Tight (b ++ a) := by
    obtain ⟨l, g, t⟩ := h.tight
    have at_ : h.raw.At h.raw.head (h.raw.bytes.out.word h.raw.head) [] l := ⟨g, rfl, (linked_first g.linked).symm⟩
    obtain ⟨b, a, e, e', left, right⟩ := Raw.spot_right (to := to) at_ nofun
    refine ⟨b, a, ⟨by rw [e]; exact g, ?_, left, right⟩, by rw [e]; exact t⟩
    simp only [cell, Permission.loadWord_eq]; exact e'
  let r := h.raw.insert to n cell own is apart keep (let ⟨b, a, p, _⟩ := found; ⟨b, a, p⟩)
  have first_ : ∃ b, r.ChunkAt to b ∧ Tight b ∧ lastCell head b = cell := by
    obtain ⟨b, a, p, t⟩ := found
    have t := tight_append.1 t
    exact ⟨b, ⟨n, a, h.raw.insert_right to n cell own is apart keep p, t.2.1⟩, t.1, p.2.1⟩
  let r' := r.close to (let ⟨b, k, _⟩ := first_; ⟨b, k⟩)
  have second : r'.head = head ∧ ∃ b m l, Good r'.head r'.bytes.out (b ++ ⟨to, m⟩ :: l) ∧ Tight (⟨to, m⟩ :: l) ∧ Tight b ∧ lastCell head b = cell := by
    obtain ⟨b, k, t, e⟩ := first_
    obtain ⟨e', -, m, l, g, t'⟩ := Raw.close_right k
    exact ⟨e', b, m, l, by rw [e']; exact g, t', t, e⟩
  if none_ : cell = head then
    { raw := r', tight := by
        obtain ⟨hd, b, m, l, g, t, t', e⟩ := second
        rcases lastCell_mem head b with ⟨rfl, -⟩ | ⟨y, hy, e'⟩
        · exact ⟨_, g, t⟩
        · -- The heap's own boxes aren't in a chunk.
          have k := rising_mem g.rising (x := y) (by simp [hy])
          have e₁ : r'.head = y.start := hd.trans (none_.symm.trans (e.symm.trans e'))
          refine absurd ⟨Nat.le_refl _, by omega⟩ (g.off y (by simp [hy]) y.start (e₁ ▸ ?_))
          simp [row] }
  else
    have last : ∃ b s m l, Good r'.head r'.bytes.out (b ++ ⟨cell, s⟩ :: ⟨to, m⟩ :: l) ∧ Tight (⟨to, m⟩ :: l) ∧ Tight (b ++ [⟨cell, s⟩]) := by
      obtain ⟨-, b, m, l, g, t, t', e⟩ := second
      rcases List.eq_nil_or_concat b with rfl | ⟨b, y, rfl⟩
      · exact absurd e.symm none_
      · rw [List.concat_eq_append] at *
        rw [lastCell_append] at e
        exact ⟨b, y.size, m, l, by rw [← e]; simpa using g, t, by rw [← e]; exact t'⟩
    { raw := r'.close cell (let ⟨b, s, _, _, g, t, _⟩ := last; ⟨b, s, _, g, t⟩)
      tight := by
        obtain ⟨b, s, m, l, g, t, t'⟩ := last
        obtain ⟨hd, -, m', l', g', t''⟩ := Raw.close_right (r := r') (x := cell) (b := b) ⟨s, _, g, t⟩
        refine ⟨_, by rw [hd]; exact g', ?_⟩
        obtain ⟨t₁, -, t₂⟩ := tight_append.1 t'
        exact tight_append.2 ⟨t₁, t'', fun e x he hx => by cases hx; exact t₂ e ⟨cell, s⟩ he rfl⟩ }

/-- The heap has what it had, and the row that it got back. It stays where it is. -/
theorem give_right {h : Heap bits} {to : Address bits} {n : Nat} {c : Erased (Piece bits)} {own : Permission c} {is : ∀ a, c.out.Has a ↔ row to n a} {apart : (Passed.memory h : Piece bits).Apart c.out}
    {keep : Keepable to n} : (h.give to n own is apart keep).head = h.head ∧
      ∀ a : Address bits, (Passed.memory (h.give to n own is apart keep)).Has a ↔ (Passed.memory h).Has a ∨ row to n a := by
  unfold give
  dsimp only
  split
  all_goals
    refine ⟨?_, fun a => ?_⟩
    · show (Heap.raw _).head = h.raw.head
      simp only [Raw.close_head]; rfl
    · show (Heap.raw _).bytes.out.Has a ↔ h.raw.bytes.out.Has a ∨ _
      simp only [Raw.close_has, Raw.insert_has]

/-- **Give a block back.** It has to be one that can go back, like all the blocks that come from a heap. -/
def back (h : Heap bits) (b : Buf bits) (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Keepable b.address b.size) : Heap bits :=
  let start := b.address
  let size := b.size
  h.give start size b.permission (fun a => by rw [Erased.out_mk]; exact b.has_iff a) (by rw [Erased.out_mk]; exact apart) keep

theorem back_right (h : Heap bits) (b : Buf bits) (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Keepable b.address b.size) :
    (h.back b apart keep).head = h.head ∧ ∀ a : Address bits, (Passed.memory (h.back b apart keep)).Has a ↔ (Passed.memory h).Has a ∨ (Passed.memory b).Has a :=
  ⟨give_right.1, fun a => give_right.2 a |>.trans (or_congr Iff.rfl (b.has_iff a).symm)⟩

/-! ### A new heap -/

/-- **Make a heap out of one block.** The first eight boxes are the heap's own, and all the others are free. The program that starts everything asks Linux for that block. -/
def make (b : Buf bits) (big : 24 ≤ b.size) (there : 1 ≤ b.address.toNat) (inside : b.address.toNat + b.size < 2 ^ bits) : Heap bits :=
  let start := b.address
  let size := b.size
  have small : ∀ a, row b.address 8 a → (Passed.memory b).Has a := fun a h => (b.has_iff a).2 (Nat.lt_of_lt_of_le h (by omega))
  have has (a : Address bits) : ((Passed.memory b).putWord b.address 0).Has a ↔ row b.address b.size a := (Piece.has_putWord small a).trans (b.has_iff a)
  let (mine, rest) := (b.permission.storeWord start 0 (by simpa using small)).cut (.mk (((Passed.memory b).putWord b.address 0).only b.address 8))
    (by rw [Erased.out_mk, Erased.out_mk, Erased.out_mk]; exact Piece.only_part _ _ _)
  have none_ : Good b.address (((Passed.memory b).putWord b.address 0).only b.address 8) [] := by
    have room : 8 ≤ 2 ^ bits := by omega
    refine ⟨b.short, room, fun e => by rw [e] at there; simp at there, ?_, trivial, nofun, fun a => ?_⟩
    · exact (Piece.word_congr (d := (Passed.memory b).putWord b.address 0) fun x h => ite_eq_left h).trans (Piece.word_putWord b.short room ..)
    · rw [Piece.has_only, has]
      exact ⟨fun h => .inl h.1, fun h => h.elim (fun h => ⟨h, Nat.lt_of_lt_of_le h (by omega)⟩) nofun⟩
  let empty : Heap bits := { raw := { head := start, bytes := _, own := mine, good := ⟨[], by rw [Erased.out_mk]; exact none_⟩ }, tight := ⟨[], (Erased.out_mk (((Passed.memory b).putWord b.address 0).only b.address 8)).symm ▸ none_, trivial⟩ }
  have at_ : (b.address + 8).toNat = b.address.toNat + 8 := plus8 (by omega)
  have apart : (((Passed.memory b).putWord b.address 0).only b.address 8).Apart (((Passed.memory b).putWord b.address 0).without (((Passed.memory b).putWord b.address 0).only b.address 8)) :=
    Piece.apart_without _ _
  empty.give (start + 8) (size - 8) rest (fun a => by
      simp only [Erased.out_mk, Piece.has_without, Piece.has_only, size, start]
      rw [has]
      rw [row_iff (by omega), row_iff (by omega), row_iff (by omega), at_]; omega)
    (by
      show Piece.Apart (Erased.mk (((Passed.memory b).putWord b.address 0).only b.address 8)).out _
      simp only [Erased.out_mk]; exact apart) ⟨by show 1 ≤ (b.address + 8).toNat; omega, by omega, by show (b.address + 8).toNat + (b.size - 8) < 2 ^ bits; omega⟩

/-! ### What asking comes to -/

/-- **English:** asking takes no more than the block, and says so if there's none. Whatever it says, the heap stays where it is, and no box gets lost or is in two places. -/
theorem new_right (h : Heap bits) (n : Nat) : (h.new n).heap.head = h.head ∧
    match (h.new n).answer with
    | .ok b => (∀ a : Address bits, (Passed.memory h).Has a ↔ (Passed.memory (h.new n).heap).Has a ∨ (Passed.memory b.1).Has a) ∧ (Passed.memory (h.new n).heap : Piece bits).Apart (Passed.memory b.1)
    | .error _ => (h.new n).heap = h := by
  simp only [new_is, take]
  split <;> rename_i no
  · exact ⟨rfl, rfl⟩
  · obtain ⟨s, k, hd, t, all, off⟩ := h.raw.takeAt_right (max n 16) _ (h.look_some _ no) (Nat.le_max_right ..) h.tight
    obtain ⟨s', a', -⟩ := (h.raw.takeAt (max n 16) _ (h.look_some _ no)).1.wipe_right 0
    refine ⟨hd, fun a => ?_, fun a => ?_⟩
    · rw [Buf.has_iff, s', a', s]; exact all a
    · refine Classical.or_iff_not_imp_right.2 fun h' => Classical.not_not.1 fun h'' => off a ?_ h''
      have := (Buf.has_iff _ a).1 h'
      rwa [s', a', s] at this

/-- **When asking works.** If there are `n + 16` free boxes in a row somewhere, asking for `n` gives you a block. (With `n` at least 16.) So nobody can say that memory ran out when it didn't.

**Math:** (∃a: {a, …, a + max(n, 16) + 15} is free) ⇒ new(h, n) = ok b for some b

**English:** if there are `n + 16` free bytes in a row somewhere, asking for `n` gives you a block, for `n` of 16 or more. So nobody can say that memory ran out when it didn't.

**Extra:** it's about blocks from `Buf.new`. The claims for Lean's values say something else: how much memory that nobody has used yet is always enough.

**If:**
- `room`: there are `n + 16` free boxes in a row, from `a` on. (For fewer than 16, `n` counts as 16.)

**Proof:** a heap, and a row of free boxes in it. The heap comes with a proof that its notes are in order: each free chunk says how big it is and where the next one is, the chunks go upwards and share
no box, and no chunk ends right where the next one starts.
- `Heap.free_iff`: a box is free exactly if it's in one of the chunks.
  Why: the notes list all the memory that the heap has, apart from the eight boxes that say where the first chunk is.
  Math: `h.Free a ↔ ∃ x ∈ l, x.Has a` is free(h) = x₁ ∪ x₂ ∪ … ∪ xₖ
- `none_at_0`, `small`: the row doesn't run over the end of memory.
  Why: addresses start again at 0 after the last one. So a row that runs over the end would have box 0 in it. But box 0 is never free, because each chunk starts at 1 or higher.
- `x, hx, k₁, k₂`: the whole row is in a single chunk.
  Why: take the chunk that has the first box of the row. If the row went on past its end, the box right after the chunk would be free too, so it'd be in another chunk. That one would have to start
  right there, and no two chunks touch. So the row ends before the chunk does.
  Math: `x.start.toNat ≤ a ∧ a + (n + 16) ≤ x.start.toNat + x.size` is {a, …, a + n + 15} ⊆ x
- `Heap.Fits`: that chunk is right for the block.
  Why: a chunk is right if it's exactly as big as the block, or if at least 16 boxes are left over, because those need notes of their own. The row has 16 boxes more than the block, so at least 16 are
  left.
  Math: `size = n ∨ n ≤ size ∧ 16 ≤ size - n` is size = n or size ≥ n + 16
- `h.look (max n 16) = 0`: the search doesn't miss it.
  Why: the heap goes from chunk to chunk and stops at the first one that's right. If it gets to the end without one, then it has looked at each chunk, and none was right. But this one is. So it does
  find one.
- `¬h.look (max n 16) = 0`: and if it finds one, you get a block.
  Why: that's how `new` is written: the only way to an error is a search that found nothing.

Asking works. All this is about the Lean function. That the machine code of the heap does the same is the claim that `compile_def` proved for it, like for any other function. Lean's `omega` does the
small sums with addresses by itself. -/
theorem new_works (h : Heap bits) (n : Nat) (a : Address bits) (room : ∀ b, row a (max n 16 + 16) b → h.Free b) : ∃ b, (h.new n).answer = .ok b := by
  obtain ⟨l, g, t⟩ := h.tight
  have none_at_0 : ¬ h.Free 0 := fun f => by
    obtain ⟨x, hx, k⟩ := (free_iff h g 0).1 f
    have := (rising_mem g.rising hx).1; have := k.1; simp at this; omega
  have small : a.toNat + (max n 16 + 16) ≤ 2 ^ bits := Classical.byContradiction fun no => none_at_0 (room 0 (by
    have := a.isLt; have := Address.sub_either 0 a; have : (0 : Address bits).toNat = 0 := BitVec.toNat_zero; simp only [row]; omega))
  obtain ⟨x, hx, k₁, k₂⟩ := in_one g.rising t (a := a.toNat) (n := max n 16 + 16) (by omega)
    (fun b hb hb' => (free_iff h g b).1 (room b ((row_iff small).2 ⟨hb, hb'⟩))) small
  simp only [new_is, take]
  split <;> rename_i no
  · exact absurd (.inr ⟨by omega, by omega⟩) (look_none h _ no g x hx)
  · exact ⟨_, rfl⟩

/-- And if it works, then there really were so many free boxes in a row: the ones that you get.

**Math:** if new(h, n) = ok b, then every box of b was free in h

**English:** a new block is made only of boxes that nobody had.

**Extra:** no other proof goes by it. It says in one line what you'd want to know about the heap.

**If:**
- `is`: asking for `n` gave the block `b`.
- `ha`: the block has the box `a`.

**Proof:** asking for `n` gave the block `b`.
- `hd, r`: the heap from before is split in two: what's left of it, and your block. No box is in both.
  Why: there are two ways to take a block out of a chunk. If it's exactly as big, the chunk before it now points to the one after it. If it's bigger, you get the end of it, and its note says the new
  size. For both, the proof goes through the boxes: each one is in the rest or in the block, and never in both.
  Math: `(memory h).Has a ↔ (memory h').Has a ∨ (memory b).Has a` is memory(h) = memory(h′) ∪ memory(b), and memory(h′) ∩ memory(b) = ∅
- `Heap.Raw.takeAt_right`: so each box of the block was the heap's.
  Why: that's one half of what this says about both ways: what's left and the block together are what was there.
- `part 2`: and it isn't one of the eight boxes that say where the first chunk is.
  Why: those stay where they are, so they're in what's left of the heap. If the block had one of them too, it'd be in both.

A box is free if the heap has it and it isn't one of those eight. Both are true for each box of the block, so all of them were free. -/
theorem new_free (h : Heap bits) (n : Nat) (b : {b : Buf bits // b.New n}) (is : (h.new n).answer = .ok b) (a : Address bits) (ha : (Passed.memory b.1).Has a) : h.Free a := by
  have ⟨hd, r⟩ := h.new_right n
  rw [is] at r
  refine ⟨(r.1 a).2 (.inr ha), fun h' => ?_⟩
  obtain ⟨l, g, -⟩ := (h.new n).heap.tight
  have hd : (h.new n).heap.raw.head = h.raw.head := hd
  exact (r.2 a).elim (absurd · ((g.has a).2 (.inl (by rw [hd]; exact h')))) ha

/-- **Two heaps with the same free boxes are as good as each other**: asking either of them for anything gives the same answer. So if everything that somebody took comes back,
the heap is just as good as before. -/
theorem same_answers (h h' : Heap bits) (same : ∀ a, h.Free a ↔ h'.Free a) (n : Nat) :
    (∃ b, (h.new n).answer = .ok b) ↔ ∃ b, (h'.new n).answer = .ok b := by
  have go (h h' : Heap bits) (same : ∀ a, h.Free a ↔ h'.Free a) (yes : ∃ b, (h.new n).answer = .ok b) : ∃ b, (h'.new n).answer = .ok b := by
    obtain ⟨l, g, t⟩ := h.tight
    obtain ⟨l', g', t'⟩ := h'.tight
    obtain rfl := same_list g.rising g'.rising t t' fun a => (free_iff h g a).symm.trans ((same a).trans (free_iff h' g' a))
    simp only [new_is, take] at yes ⊢
    split at yes <;> rename_i no
    · obtain ⟨b, e⟩ := yes; cases e
    · split <;> rename_i no'
      · obtain ⟨b, x, k, gx, -, f⟩ := h.look_some _ no
        obtain rfl := g.unique gx
        exact absurd f (look_none h' _ no' g' x (by simp))
      · exact ⟨_, rfl⟩
  exact ⟨go h h' same, go h' h fun a => (same a).symm⟩

end Heap

namespace Compile

/-- What's in eight boxes is the number that `number` says. -/
theorem number_is {c : Piece bits} {a : Address bits} {x : Word} (room : 8 ≤ 2 ^ bits) (part : ((⟨a⟩ : Ptr UInt64 bits).holds ⟨x⟩).PartOf c) : c.number a = x := by
  have at_ (i : Nat) (hi : i < 8) : (c (a + BitVec.ofNat bits i)).getD 0 = x.extractLsb' (8 * i) 8 := by
    have := Account.at_word part (b := a + BitVec.ofNat bits i) (by show (_ : Address bits).toNat < 8; rw [Address.from_start a (by omega)]; exact hi)
    rw [this, Address.from_start a (by omega)]; rfl
  have : (fun i : Fin 8 => (c (a + BitVec.ofNat bits i)).getD 0) = Stored.toBytes (⟨x⟩ : UInt64) := funext fun i => at_ i i.2
  exact congrArg UInt64.toBitVec ((congrArg _ this).trans (Stored.back (⟨x⟩ : UInt64)))

end Compile

end LeanLean
