import LeanLean.Pool

/-! # Layer 5: one holder more, and one less

Sharing a value is one more in the count of its first cell. Letting go is one less. If that was the last holder, the cell is given back, and with it goes one holder of everything that it links to. That can
be a whole tree, and this file has the loop that goes through all of it without any memory of its own: a cell that's on its way out has room for the list of what's still to do. -/

namespace LeanLean

variable {bits : Nat} {L : Layout} {C : Counts L} {desk : Word} {c d : Piece bits} {R : List Holder} {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj}

attribute [local instance] lowestFirst

/-! ## Where things are in a cell -/

private theorem link_index (ps : List (Part Word)) : ∀ i (h : i < (ps.filterMap Part.link?).length),
    ∃ k, ps[k]? = some (.linked (ps.filterMap Part.link?)[i]) ∧ linksBefore (ps.map Part.kind) k = i := by
  induction ps with
  | nil => intro i h; simp at h
  | cons p ps ih =>
    intro i h
    cases p with
    | inside s n =>
      have e : (Part.inside s n :: ps).filterMap Part.link? = ps.filterMap Part.link? := rfl
      obtain ⟨k, a, b⟩ := ih i (by rwa [e] at h)
      exact ⟨k + 1, by simpa only [e, List.getElem?_cons_succ] using a, by simpa [linksBefore, Part.kind] using b⟩
    | linked w =>
      cases i with
      | zero => exact ⟨0, by simp [Part.link?], by simp [linksBefore]⟩
      | succ i =>
        obtain ⟨k, a, b⟩ := ih i (by simpa [Part.link?] using h)
        exact ⟨k + 1, by simpa [Part.link?] using a, by simp only [linksBefore, List.map_cons, List.take_succ_cons, List.count_cons, Part.kind] at *; simp [b]⟩

theorem Obj.room_cell (form : o.form = .cell) : o.room L = L.room o.kinds := by rw [Obj.room, form]
theorem Obj.marks_cell (C : Counts L) (form : o.form = .cell) : o.marks C = (o.links.length, o.room L) := by rw [Obj.marks, Obj.room, form]
/-- What's in a cell for a constructor. -/
theorem Shown.cell (s : Shown C c o) (form : o.form = .cell) :
    (L.bytes (o.at_.setWidth bits) ⟨o.tag, o.parts⟩).PartOf c ∧ o.parts ≠ [] ∧ (∀ s, Kind.inside s ∈ o.kinds → s ≤ 8) ∧ L.room o.kinds < cellTop ∧ o.tag ≠ C.refTag := by
  have := s.in_; simpa only [Obj.In, form] using this
/-- What's in a reference: one link, and it's where every cell has its first one. -/
theorem Shown.ref (s : Shown C c o) {i : Nat} (form : o.form = .ref i) (narrow : bits ≤ 64) (fits : o.at_.toNat + o.room L ≤ 2 ^ bits) :
    o.tag = C.refTag ∧ o.links = [c.num (o.at_.toNat + C.linkAt)] ∧ o.parts = [.linked (c.num (o.at_.toNat + C.linkAt))] ∧ C.linkAt + 8 ≤ o.room L ∧ (C.headAt + 8 ≤ C.linkAt ∨ C.linkAt + 8 ≤ C.headAt) ∧
      L.room o.kinds < cellTop ∧ o.room L = L.room o.kinds := by
  have in_ := s.in_; simp only [Obj.In, form] at in_
  obtain ⟨h, tag, ⟨w, parts⟩, small⟩ := in_
  have room : o.room L = L.room o.kinds := by rw [Obj.room, form]
  rw [room] at fits
  have kinds : o.kinds = [.linked] := by rw [Obj.kinds, parts]; rfl
  have kind : o.kinds[0]? = some .linked := by rw [kinds]; rfl
  have e := C.link_at o.kinds 0 (by rw [kinds]; intro s h; cases h with | tail _ h => cases h) kind
  rw [show linksBefore o.kinds 0 = 0 by simp [linksBefore], Nat.mul_zero, Nat.add_zero] at e
  have ins := L.part_inside o.kinds 0 _ kind
  have ap := C.head_apart o.kinds 0 _ kind
  have le := L.size_le_room o.kinds
  rw [e] at ins ap
  simp only [Kind.size] at ins ap
  have h := h
  have there := L.word_there (o.at_.setWidth bits) ⟨o.tag, o.parts⟩ (by show L.size o.kinds ≤ _; omega) (i := 0) (by show o.parts[0]? = some (.linked w); rw [parts]; rfl) rfl
  simp only [Part.number, BitVec.ofNat_toNat, BitVec.setWidth_eq] at there
  rw [show o.parts.map Part.kind = o.kinds from rfl, e, box_at narrow (by omega)] at there
  have is : c.num (o.at_.toNat + C.linkAt) = w := Compile.number_is (by omega) fun x v hv => h x v (there x v hv)
  rw [is]
  exact ⟨tag, by rw [Obj.links, parts]; rfl, parts, by omega, by omega, small, room⟩

/-- **Math:** link i is at linkAt + 8i, inside the cell and off its head

**English:** where a cell's links are, for whoever doesn't know its type. -/
theorem Shown.link (s : Shown C c o) (form : o.form = .cell) (narrow : bits ≤ 64) (room : o.at_.toNat + o.room L ≤ 2 ^ bits) {i : Nat} (hi : i < o.links.length) :
    c.num (o.at_.toNat + (C.linkAt + 8 * i)) = o.links[i] ∧ C.linkAt + 8 * i + 8 ≤ o.room L ∧ (C.headAt + 8 ≤ C.linkAt + 8 * i ∨ C.linkAt + 8 * i + 8 ≤ C.headAt) := by
  obtain ⟨k, at_, n⟩ := link_index o.parts i hi
  obtain ⟨parts, _, small, _, _⟩ := s.cell form
  rw [Obj.room_cell form] at *
  have kind : o.kinds[k]? = some .linked := by rw [Obj.kinds, List.getElem?_map, at_]; rfl
  have e := C.link_at o.kinds k small kind
  rw [show linksBefore o.kinds k = i from n] at e
  have ins := L.part_inside o.kinds k _ kind
  have ap := C.head_apart o.kinds k _ kind
  have le := L.size_le_room o.kinds
  rw [e] at ins ap
  simp only [Kind.size] at ins ap
  refine ⟨?_, by omega, by omega⟩
  have h := L.word_there (o.at_.setWidth bits) ⟨o.tag, o.parts⟩ (by show L.size o.kinds ≤ _; omega) at_ rfl
  simp only [Part.number, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [show o.parts.map Part.kind = o.kinds from rfl, e, box_at narrow (by omega)] at h
  exact Compile.number_is (by omega) fun x v hv => parts x v (h x v hv)

/-- **Math:** 8 · |links| ≤ room

**English:** every link has eight boxes of its own. -/
theorem Shown.links_fit (s : Shown C c o) (narrow : bits ≤ 64) (fits : o.at_.toNat + o.room L ≤ 2 ^ bits) : 8 * o.links.length ≤ o.room L := by
  cases form : o.form with
  | cell =>
    cases len : o.links.length with
    | zero => exact Nat.zero_le _
    | succ i => have := (s.link form narrow fits (i := i) (by omega)).2.1; omega
  | ref => have := s.ref form narrow fits; rw [this.2.1]; simp only [List.length_singleton]; omega
  | array r => have in_ := s.in_; simp only [Obj.In, form] at in_; simp only [Obj.room, form]; omega
  | bytes | text | big => have in_ := s.in_; simp only [Obj.In, form] at in_; rw [Obj.links, in_.2.1]; exact Nat.zero_le _

/-! ### No cell can have more holders than there are places

Rows that share no box can't have more boxes, all together, than there are. So the pool has a place for only so many links. -/

private theorem count_or {l : List Nat} {p q : Nat → Bool} (off : ∀ x, p x = true → q x = true → False) : l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    cases hp : p x <;> cases hq : q x
    · simp
    · simp; omega
    · simp; omega
    · exact (off x hp hq).elim

private theorem count_row {s n a b : Nat} (le : s ≤ a) (le' : a + b ≤ s + n) : (List.range' s n).countP (fun y => decide (a ≤ y ∧ y < a + b)) = b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨j, rfl⟩ : ∃ j, n = i + (b + j) := ⟨n - i - b, by omega⟩
  rw [← List.range'_append_1, ← List.range'_append_1, List.countP_append, List.countP_append, List.countP_eq_zero.2 (by simp [List.mem_range'_1]; omega), List.countP_eq_length.2 (by simp [List.mem_range'_1]),
    List.countP_eq_zero.2 (by simp [List.mem_range'_1]; omega), List.length_range']
  omega

private theorem rows_fit {s n : Nat} : ∀ {ts : List Tile}, ts.Pairwise Tile.Apart → (∀ t ∈ ts, 0 < t.2 → s ≤ t.1 ∧ t.1 + t.2 ≤ s + n) →
    (ts.map (·.2)).sum = (List.range' s n).countP fun y => ts.any fun t => decide (t.1 ≤ y ∧ y < t.1 + t.2)
  | [], _, _ => by simp
  | t :: ts, h, in_ => by
    have ⟨a, h⟩ := List.pairwise_cons.1 h
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    rw [count_or, ← rows_fit h fun u i => in_ u (.tail _ i)]
    · by_cases z : 0 < t.2
      · have := in_ t (.head _) z
        rw [count_row this.1 this.2]
      · rw [List.countP_eq_zero.2 (by simp; omega)]; omega
    · intro y p q
      obtain ⟨u, i, q⟩ := List.any_eq_true.1 q
      have := a u i; have := of_decide_eq_true p; have := of_decide_eq_true q
      simp only [Tile.Apart] at *; omega

/-- **Math:** 8 · uses(M, a) + (all boxes of the empty cells) + 4096 ≤ n, if all boxes lie in a row of n -/
theorem Good.places (g : Good C desk c M free rooms lo hi notes) {n : Nat} (row : ∃ s, ∀ y, c.Has y → s ≤ y.toNat ∧ y.toNat < s + n) (a : Word) : 8 * uses M a + (rooms.map (·.2)).sum + deskSize ≤ n := by
  obtain ⟨s, row⟩ := row
  have all := rows_fit (s := s) (n := n) g.tiled.apart fun t i pos => by
    have in_ := g.tiled.inside t i
    have at_ (k : Nat) (h : k < t.2) := row (BitVec.ofNat bits (t.1 + k)) ((g.tiled.has _).2 ⟨t, i, by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega⟩)
    have x := at_ 0 pos; have y := at_ (t.2 - 1) (by omega)
    rw [Address.ofNat_small (by omega)] at x y; omega
  have le := List.countP_le_length (p := fun y => (tiles L desk M free rooms lo hi).any fun t => decide (t.1 ≤ y ∧ y < t.1 + t.2)) (l := List.range' s n)
  rw [← all, List.length_range'] at le
  simp only [tiles, List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append] at le
  have links : 8 * uses M a ≤ (M.map ((·.2) ∘ Obj.tile L)).sum := by
    have fit : ∀ o ∈ M, 8 * o.links.count a ≤ o.room L := fun o i => by
      have in_ := g.cell_in i
      have := (g.shown o i).links_fit g.narrow (by omega); have := List.count_le_length (a := a) (l := o.links); omega
    clear all le g
    induction M with
    | nil => exact Nat.le_refl _
    | cons o M ih =>
      have := ih fun o i => fit o (.tail _ i)
      have := fit o (.head _)
      simp only [uses, List.map_cons, List.sum_cons, Function.comp_apply, Obj.tile] at *; omega
  have : (rooms.map ((·.2) ∘ place)).sum = (rooms.map (·.2)).sum := rfl
  omega

/-- **English:** if there are few enough places, then the count of a cell isn't as high as it can get. -/
theorem Good.not_full {R : List Holder} (g : Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes)) (r : Right L M (R.flatMap Holder.words)) (few : Space C R 0) {K : Word → Prop} {n : Nat}
    (known : Note.forGood K n ∈ R.flatMap Holder.notes) (i : o ∈ M) : o.count ≠ some C.most := fun e => by
  obtain ⟨h, m, k⟩ := List.mem_flatMap.1 known
  obtain rfl : h = .forGood K n := by cases h <;> simp [Holder.notes] at k; obtain ⟨rfl, rfl⟩ := k; rfl
  have := few K n m
  have := g.places (g.noted _ known).1 o.at_
  have := (r.right o i _ e).2
  have := List.count_le_length (a := o.at_) (l := R.flatMap Holder.words)
  have : deskSize = 4096 := rfl
  simp only [held] at *; omega

/-- The boxes of a cell are there. -/
theorem Good.can_cell (g : Good C desk c M free rooms lo hi notes) (m : o ∈ M) {i : Nat} (h : i + 8 ≤ o.room L) : Can c o.at_ i := by
  have := g.cell_in m
  exact ⟨g.narrow, by omega, fun y hy => g.cell_has m (by simp only [Tile.Has, Obj.tile] at *; omega)⟩
theorem Good.can_head (g : Good C desk c M free rooms lo hi notes) (m : o ∈ M) : Can c o.at_ C.headAt := g.can_cell m (g.shown o m).heads

/-- **Is this word an address?** The bits of the mask say so. -/
theorem Counts.real_test (C : Counts L) {w : Word} : w &&& BitVec.ofNat 64 C.mask = 0 ↔ L.real w := (C.real_iff w).symm

/-- What somebody holds, taken apart: if it's an address, then there's a cell. -/
theorem Fine.cell {w : Word} {m : Made} (h : Fine C desk c (.value w m :: R)) (real : L.real w) :
    ∃ (o : Obj) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat), o.at_ = w ∧ Good C desk c (o :: M) free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) ∧
      Right L (o :: M) (w :: R.flatMap Holder.words) ∧ Is L (o :: M) w m ∧ ∀ v n, .value v n ∈ R → Is L (o :: M) v n := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have r : Right L M (w :: R.flatMap Holder.words) := r
  obtain ⟨o, M', e, p⟩ := r.find (r.holds (.head _) real)
  exact ⟨o, M', free, lo, hi, e, g.perm p (.refl _), r.perm p, (v w m (.head _)).grow (.perm p), fun x n k => (v x n (.tail _ k)).grow (.perm p)⟩

theorem Fine.can_head {w : Word} {m : Made} (h : Fine C desk c (.value w m :: R)) (real : L.real w) : Can c w C.headAt := by
  obtain ⟨o, M, free, lo, hi, rfl, g, -⟩ := h.cell real
  exact g.can_head (.head _)

/-! ## The count -/

/-- The number in the count's place, for a cell in the books. -/
theorem Shown.count_is (s : Shown C c o) : C.count.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 (o.count.getD 0) := by rw [s.head]; exact Counts.get_count s.fit

private theorem small_count (C : Counts L) {n : Nat} (h : n < 2 ^ C.count.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.count.fits; omega))
private theorem same_count {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm]

/-- What the count says, for a cell in the books. -/
theorem Shown.none_ (s : Shown C c o) (pos : ∀ n, o.count = some n → 0 < n) : C.count.get (c.num (o.at_.toNat + C.headAt)) = 0 ↔ o.count = none := by
  rw [s.count_is]
  refine (same_count (m := 0) (small_count C s.fit.count) (by decide)).trans ?_
  cases e : o.count with
  | none => simp
  | some n => have := pos n e; simp; omega
theorem Shown.says (s : Shown C c o) {n : Nat} (pos : 0 < n) (small : n ≤ C.most) : C.count.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 n ↔ o.count = some n := by
  rw [s.count_is]
  refine (same_count (small_count C s.fit.count) (small_count C (Nat.lt_of_le_of_lt small C.most_fits))).trans ?_
  cases e : o.count with
  | none => simp; omega
  | some n => simp

/-! ## Looking at more than you hold

If you hold a list, you can also look at its first element, and at that one's parts. You don't hold those yourself, but they're there as long as you hold the list. -/

/-- **English:** what `Fine` says, for these books. Also every word in `S` stands for the value that's next to it. -/
structure SeenAt (C : Counts L) (desk : Word) (c : Piece bits) (R : List Holder) (S : List (Word × Made)) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat) : Prop where
  good  : Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes)
  right : Right L M (R.flatMap Holder.words)
  vals  : ∀ w m, .value w m ∈ R → Is L M w m
  seen  : ∀ p ∈ S, Is L M p.1 p.2 ∧ (L.real p.1 → p.1 ∈ M.map Obj.at_)

/-- **Math:** Fine(c, R), and for every (w, m) in S, w stands for m

**English:** the pool is fine, `R` are all who hold something of it, and the values in `S` are there too. -/
def Seen (C : Counts L) (desk : Word) (c : Piece bits) (R : List Holder) (S : List (Word × Made)) : Prop := ∃ M free lo hi, SeenAt C desk c R S M free lo hi

/-- Where part `j` of a cell is, and what it leads to, if it's a link. -/
def slot? (L : Layout) (ks : List Kind) : Part Made × Nat → Option (Nat × Made)
  | (.linked m, j) => some (L.partAt ks j, m)
  | (.inside .., _) => none

/-- Where a cell has its links, and what each one leads to. -/
def Made.slots (L : Layout) : Made → List (Nat × Made)
  | .cell _ ps => ps.zipIdx.filterMap (slot? L (ps.map Part.kind))
  | _ => []

/-- **Math:** row(array(…)) = row(bytes(…)) = row(text(…)) = row(nat(…)) = row(int(…)) = row(fn(…)) = row(ref(…)) = true

**English:** can the block that it's in be something else than a cell for a constructor? A big `Nat` or `Int` has a row of words. For a function there is such a cell, but what's in it is nobody's business who only has the function. And what's in a reference can change. -/
def Made.row : Made → Bool
  | .array _ | .bytes _ | .text .. | .nat _ | .int _ | .fn _ | .ref _ => true
  | _ => false

/-- How many boxes a pool gives to the first cell of this value. -/
def Made.room (L : Layout) : Made → Nat
  | .cell _ ps => L.room (ps.map Part.kind)
  | .number s _ => L.room [.inside s]
  | _ => 0

theorem Made.not_row {m : Made} (h : m.slots L ≠ []) : m.row = false := by cases m <;> first | rfl | exact absurd rfl h

variable {S S' : List (Word × Made)} {w : Word} {m : Made}

namespace SeenAt

/-- The cell of something in `S`, in front of the others. -/
theorem cell (h : SeenAt C desk c R S M free lo hi) (s : (w, m) ∈ S) (real : L.real w) : ∃ (o : Obj) (M' : List Obj), o.at_ = w ∧ SeenAt C desk c R S (o :: M') free lo hi ∧ Is L (o :: M') w m := by
  obtain ⟨o, M', e, p⟩ := h.right.find ((h.seen _ s).2 real)
  exact ⟨o, M', e, ⟨h.good.perm p (.refl _), h.right.perm p, fun x n k => (h.vals x n k).grow (.perm p), fun q k => ⟨(h.seen q k).1.grow (.perm p), fun r => (p.map _).mem_iff.1 ((h.seen q k).2 r)⟩⟩, (h.seen _ s).1.grow (.perm p)⟩

/-- Change the count, and with it who holds the cell. Nothing else changes. -/
theorem recount {R' : List Holder} {k : Option Nat} (h : SeenAt C desk c R S (o :: M) free lo hi) (is : Is L (o :: M) o.at_ m) (sub : ∀ h ∈ R', h ∈ Holder.value o.at_ m :: R)
    (rooms : R'.flatMap Holder.rooms = R.flatMap Holder.rooms ∧ R'.flatMap Holder.notes = R.flatMap Holder.notes) (most : ∀ n, k = some n → n ≤ C.most)
    (good : k = none → ∀ K n, Note.forGood K n ∈ R.flatMap Holder.notes → K o.at_)
    (own : ∀ n, k = some n → 0 < n ∧ n = uses (o :: M) o.at_ + (R'.flatMap Holder.words).count o.at_) (rest : ∀ b, b ≠ o.at_ → (R'.flatMap Holder.words).count b = (R.flatMap Holder.words).count b) :
    Seen C desk (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag (o.marks C).1 (o.marks C).2 (k.getD 0))) R' S ∧
      (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag (o.marks C).1 (o.marks C).2 (k.getD 0))).left desk = c.left desk := by
  have g' := h.good.recount most good
  refine ⟨⟨_, free, lo, hi, by rw [rooms.1, rooms.2]; exact g', h.right.recounted own rest, fun v n k => ?_, fun p k => ⟨(h.seen p k).1.grow LeanLean.recount, (h.seen p k).2⟩⟩, g'.left.trans h.good.left.symm⟩
  rcases List.mem_cons.1 (sub _ k) with e | k
  · cases e; exact is.grow LeanLean.recount
  · exact (h.vals v n k).grow LeanLean.recount

end SeenAt

theorem linkedTo_cons (words : Nat → Word) (p : Part Made) (ps : List (Part Made)) :
    linkedTo words (p :: ps) = (match p with | .inside s n => .inside s n | .linked _ => .linked (words 0)) :: linkedTo (fun j => words (j + 1)) ps := by
  unfold linkedTo; rw [List.mapIdx_cons]
  refine congr (congrArg _ (by cases p <;> rfl)) (congrArg (List.mapIdx · ps) ?_)
  funext j p; cases p <;> rfl

private theorem slot_words (L : Layout) (ks : List Kind) (f : Nat → Word) (ps : List (Part Made)) : ∀ (words : Nat → Word) (n : Nat),
    (∀ (j : Nat) (m : Made), ps[j]? = some (.linked m) → f (L.partAt ks (n + j)) = words j) →
    (linkedTo words ps).filterMap Part.link? = ((ps.zipIdx n).filterMap (slot? L ks)).map fun s => f s.1 := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro words n h
    have rest := ih (fun j => words (j + 1)) (n + 1) fun j m e => by have := h (j + 1) m (by simpa using e); rwa [show n + (j + 1) = n + 1 + j by omega] at this
    rw [linkedTo_cons, List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
    cases p with
    | inside s k => exact rest
    | linked m => simp only [Part.link?, slot?, List.map_cons, rest]; rw [show f (L.partAt ks n) = words 0 from h 0 m rfl]

theorem mem_slots {i : Nat} {ps : List (Part Made)} {s : Nat × Made} (h : s ∈ (Made.cell i ps).slots L) : ∃ j : Nat, ps[j]? = some (.linked s.2) ∧ s.1 = L.partAt (ps.map Part.kind) j := by
  obtain ⟨⟨p, j⟩, a, b⟩ := List.mem_filterMap.1 h
  have a := List.mem_zipIdx_iff_getElem?.1 a
  cases p with
  | inside => cases b
  | linked m => cases b; exact ⟨j, a, rfl⟩

private theorem slot_order (C : Counts L) (ks : List Kind) (small : ∀ s, Kind.inside s ∈ ks → s ≤ 8) (ps : List (Part Made)) : ∀ n, ks.drop n = ps.map Part.kind → ∀ i (h : i < ((ps.zipIdx n).filterMap (slot? L ks)).length),
    ((ps.zipIdx n).filterMap (slot? L ks))[i].1 = C.linkAt + 8 * (linksBefore ks n + i) := by
  induction ps with
  | nil => intro n _ i h; simp at h
  | cons p ps ih =>
    intro n e i h
    have at_ : ks[n]? = some p.kind := by have := congrArg (·[0]?) e; simpa using this
    have rest : ks.drop (n + 1) = ps.map Part.kind := by rw [← List.drop_drop, e]; rfl
    have more : linksBefore ks (n + 1) = linksBefore ks n + if p.kind = .linked then 1 else 0 := by
      rw [linksBefore, linksBefore, List.take_add_one, at_, List.count_append]; simp [List.count_cons]
    cases p with
    | inside s k =>
      have := ih (n + 1) rest i h
      rw [more] at this; exact this
    | linked m =>
      cases i with
      | zero => simp only [List.zipIdx_cons, List.filterMap_cons, slot?, List.getElem_cons_zero]; rw [C.link_at ks n small at_]; omega
      | succ i =>
        have := ih (n + 1) rest i (Nat.lt_of_succ_lt_succ h)
        rw [more] at this; simp only [List.zipIdx_cons, List.filterMap_cons, slot?, List.getElem_cons_succ, this]; simp [Part.kind]; omega

/-- **A cell in the books, seen as a value.** Its links are where the layout says, they're the links in the books, and they stand for what the value has there. -/
theorem Good.slots (g : Good C desk c M free rooms lo hi notes) (r : Right L M (R.flatMap Holder.words)) (mem : o ∈ M) (is : Is L M o.at_ m) (row : m.row = false) :
    o.form = .cell ∧ o.room L = m.room L ∧ (o.links = (m.slots L).map fun s => c.num (o.at_.toNat + s.1)) ∧ (∀ i (h : i < (m.slots L).length), (m.slots L)[i].1 = C.linkAt + 8 * i) ∧
      (∀ s ∈ m.slots L, s.1 + 8 ≤ o.room L ∧ (s.1 + 8 ≤ C.headAt ∨ C.headAt + 8 ≤ s.1) ∧ Is L M (c.num (o.at_.toNat + s.1)) s.2) := by
  have sh := g.shown o mem
  have bound := g.cell_in mem
  obtain ⟨w, hw⟩ : ∃ w, w = o.at_ := ⟨_, rfl⟩
  rw [← hw] at is; have hw := hw.symm
  cases is with
  | number i is _ word => exact absurd (hw ▸ r.real o mem) (word ▸ C.alone_unreal _ i _ is ‹_›)
  | nat | big | int | bigInt => cases row
  | bare i small word => exact absurd (hw ▸ r.real o mem) (word ▸ L.bare_unreal i small)
  | array => cases row
  | bytes => cases row
  | text => cases row
  | fn => cases row
  | ref => cases row
  | boxed o' mem' is at_' tag form parts =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    exact ⟨form, by rw [Obj.room_cell form, Obj.kinds, parts]; rfl, by rw [Obj.links, parts]; rfl, nofun, nofun⟩
  | @cell _ i ps o' mem' some_ at_' tag form words parts links =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    have shc := sh.cell form
    rw [Obj.room_cell form] at *
    have kinds : o.kinds = ps.map Part.kind := by rw [Obj.kinds, parts, linkedTo_kinds]
    have there (j : Nat) (m : Made) (h : ps[j]? = some (.linked m)) : c.num (o.at_.toNat + L.partAt (ps.map Part.kind) j) = words j ∧ L.partAt (ps.map Part.kind) j + 8 ≤ L.room o.kinds ∧
        (L.partAt (ps.map Part.kind) j + 8 ≤ C.headAt ∨ C.headAt + 8 ≤ L.partAt (ps.map Part.kind) j) := by
      have kind : (ps.map Part.kind)[j]? = some .linked := by rw [List.getElem?_map, h]; rfl
      have ins := L.part_inside _ j _ kind; have ap := C.head_apart _ j _ kind; have le := L.size_le_room o.kinds
      rw [kinds] at le ⊢; rw [kinds] at bound
      simp only [Kind.size] at ins ap
      refine ⟨?_, by omega, by omega⟩
      have at_ : (linkedTo words ps)[j]? = some (.linked (words j)) := by rw [linkedTo_at, h]; rfl
      have h := L.word_there (o.at_.setWidth bits) ⟨o.tag, o.parts⟩ (by show L.size o.kinds ≤ _; rw [kinds]; omega) (by show o.parts[j]? = _; rw [parts]; exact at_) rfl
      simp only [Part.number, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      rw [show o.parts.map Part.kind = o.kinds from rfl, kinds, box_at g.narrow (by omega)] at h
      exact Compile.number_is (by omega) fun x v hv => shc.1 x v (h x v hv)
    refine ⟨form, by rw [kinds]; rfl, ?_, fun k h => ?_, fun s h => ?_⟩
    · rw [Obj.links, parts]
      exact slot_words L _ (fun n => c.num (o.at_.toNat + n)) ps words 0 fun j m h => by rw [Nat.zero_add]; exact (there j m h).1
    · have := slot_order C (ps.map Part.kind) (kinds ▸ shc.2.2.1) ps 0 rfl k h
      rw [show linksBefore (ps.map Part.kind) 0 = 0 by simp [linksBefore], Nat.zero_add] at this; exact this
    · obtain ⟨j, a, b⟩ := mem_slots h
      have t := there j _ a
      rw [b, t.1]; exact ⟨t.2.1, t.2.2, links j _ a⟩

/-! ## Sharing -/

theorem Seen.of_fine (h : Fine C desk c R) (mem : .value w m ∈ R) : Seen C desk c R [(w, m)] := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, g, r, v, fun p k => ?_⟩
  obtain rfl := List.mem_singleton.1 k
  exact ⟨v w m mem, r.holds (List.mem_flatMap.2 ⟨_, mem, .head _⟩)⟩

/-- **You can look at what a cell links to**, if you hold the cell. -/
theorem Seen.of_slot (h : Fine C desk c R) (mem : .value w m ∈ R) (s : Nat × Made) (hs : s ∈ m.slots L) : Seen C desk c R [(c.num (w.toNat + s.1), s.2)] := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have is := v w m mem
  have mem' : ∃ o ∈ M, o.at_ = w := by
    cases is with
    | cell o there _ at_ => exact ⟨o, there, at_⟩
    | _ => cases hs
  obtain ⟨o, hm, rfl⟩ := mem'
  have k := (g.slots r hm is (Made.not_row (List.ne_nil_of_mem hs))).2
  refine ⟨M, free, lo, hi, g, r, v, fun p q => ?_⟩
  obtain rfl := List.mem_singleton.1 q
  have at_ : c.num (o.at_.toNat + s.1) ∈ o.links := by rw [k.2.1]; exact List.mem_map.2 ⟨s, hs, rfl⟩
  exact ⟨(k.2.2.2 s hs).2.2, r.closed o hm _ at_⟩

namespace Seen
variable {w : Word} {m : Made}

theorem can_head (h : Seen C desk c R [(w, m)]) (real : L.real w) : Can c w C.headAt := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  obtain ⟨o, M', rfl, h, -⟩ := h.cell (.head _) real
  exact h.good.can_head (.head _)

theorem share_number (h : Seen C desk c R [(w, m)]) (n : ¬ L.real w) : Fine C desk c (.value w m :: R) := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  refine ⟨M, free, lo, hi, h.good, (Right.number (a := w) n).2 h.right, fun x k e => ?_⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact (h.seen _ (.head _)).1
  · exact h.vals x k e

theorem share_none (h : Seen C desk c R [(w, m)]) (real : L.real w) (n0 : C.count.get (c.num (w.toNat + C.headAt)) = 0) : Fine C desk c (.value w m :: R) := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  obtain ⟨o, M', rfl, h, is⟩ := h.cell (.head _) real
  have none_ := ((h.good.shown o (.head _)).none_ fun n e => (h.right.right o (.head _) n e).1).1 n0
  refine ⟨_, free, lo, hi, h.good, ?_, fun v n k => ?_⟩
  · have := h.right.recounted (c := none) (R' := o.at_ :: R.flatMap Holder.words) nofun fun b hb => by rw [List.count_cons_of_ne hb.symm]
    rwa [show ({ o with count := none } : Obj) = o by rw [← none_]] at this
  · rcases List.mem_cons.1 k with e | k
    · cases e; exact is
    · exact h.vals v n k

/-- That only happens to somebody who doesn't know which cells stay for good. -/
theorem share_most (h : Seen C desk c R [(w, m)]) (few : Space C R 0) (real : L.real w) (full : C.count.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 C.most) :
    Fine C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put C.most)) (.value w m :: R) ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put C.most)).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  obtain ⟨o, M', rfl, h, is⟩ := h.cell (.head _) real
  have s := h.good.shown o (.head _)
  have z := (s.says C.most_pos (Nat.le_refl _)).1 full
  have f := s.fit; rw [z] at f
  have := h.recount (R' := .value o.at_ m :: R) (k := none) is (fun _ h => h) ⟨rfl, rfl⟩ nofun (fun _ K n i => absurd z (h.good.not_full h.right few i (.head _))) nofun fun b hb => List.count_cons_of_ne (l := R.flatMap Holder.words) hb.symm
  rw [show c.num (o.at_.toNat + C.headAt) - C.count.put C.most = C.head o.tag (o.marks C).1 (o.marks C).2 ((none : Option Nat).getD 0) by
    rw [s.head, z]; exact Counts.head_zero f]
  exact ⟨let ⟨M, free, lo, hi, h⟩ := this.1; ⟨M, free, lo, hi, h.good, h.right, h.vals⟩, this.2⟩

theorem share_more (h : Seen C desk c R [(w, m)]) (real : L.real w) (n0 : C.count.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (n1 : C.count.get (c.num (w.toNat + C.headAt)) ≠ BitVec.ofNat 64 C.most) :
    Fine C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) + C.one)) (.value w m :: R) ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) + C.one)).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  obtain ⟨o, M', rfl, h, is⟩ := h.cell (.head _) real
  have s := h.good.shown o (.head _)
  cases e : o.count with
  | none => exact absurd ((s.none_ fun n e => (h.right.right o (.head _) n e).1).2 e) n0
  | some n =>
    have k := h.right.right o (.head _) n e
    have most := s.most n e
    have : n ≠ C.most := fun h => n1 ((s.says C.most_pos (Nat.le_refl _)).2 (h ▸ e))
    have f := s.fit; rw [e] at f
    have f' : C.Fit o.tag (o.marks C).1 (o.marks C).2 (n + 1) := ⟨f.tag, f.links, f.size, by have := C.most_fits; omega⟩
    have := h.recount (R' := .value o.at_ m :: R) (k := some (n + 1)) is (fun _ h => h) ⟨rfl, rfl⟩ (by rintro _ ⟨⟩; omega) nofun
      (by rintro _ ⟨⟩; refine ⟨by omega, ?_⟩; show _ = _ + (o.at_ :: R.flatMap Holder.words).count _; rw [List.count_cons_self]; omega)
      fun b hb => List.count_cons_of_ne (l := R.flatMap Holder.words) hb.symm
    rw [show c.num (o.at_.toNat + C.headAt) + C.one = C.head o.tag (o.marks C).1 (o.marks C).2 ((some (n + 1)).getD 0) by
      rw [s.head, e]; exact Counts.head_more f f']
    exact ⟨let ⟨M, free, lo, hi, h⟩ := this.1; ⟨M, free, lo, hi, h.good, h.right, h.vals⟩, this.2⟩

end Seen

/-- What `share` promises. The only eight boxes that can change are the ones with the count. -/
structure Shared (C : Counts L) (desk : Word) (P : Pool bits) (w : Word) (R : List Holder) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out R
  left : P'.bytes.out.left desk = P.bytes.out.left desk
  only : P'.bytes.out = P.bytes.out ∨ L.real w ∧ ∃ v, P'.bytes.out = P.bytes.out.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) v

/-- **Math:** the pool after share(w) is the same with one holder more for w

**English:** if a value is needed in two places, nobody makes a copy. Its cell says that one more holds it, and after that, both have it.

**Goal:** in Lean, using a value twice costs nothing to write, and its source does that everywhere. This is what happens at each of those places, and it's the reason why a count of 1 can be trusted.

**Ways:**
- `w &&& BitVec.ofNat 64 C.mask = 0, n = 0`: the cell has no count, so there's nothing to do.
  Why: it stays for good, and nobody has to know how many hold it.
- `w &&& BitVec.ofNat 64 C.mask = 0, n = BitVec.ofNat 64 C.most`: the count is as high as it can get. Now the cell stays for good.
  Why: one more doesn't fit in the count, and a 0 there says that nobody counts.
- `w &&& BitVec.ofNat 64 C.mask = 0`: the count goes up by one.
  Why: there's one more who holds the cell.
- `else`: the word isn't an address, so there's nothing to do.
  Why: the value is all in the word.

**Proof:** a pool that's in order, and somebody in it who has the value. If somebody else knows which cells stay for good, then there also has to be so little memory that no cell can get more holders
than a count can say.
- `Seen.share_number`: if the word isn't an address, there's nothing to do.
  Why: the value is all in the word, and a word can be copied.
- `Seen.share_none`: if the cell has no count, there's nothing to do either.
  Why: a cell with a 0 there is never given back. So it doesn't matter how many hold it.
- `Seen.share_more`: otherwise the count goes up by one.
  Why: it was right before. Now there's one more who holds the cell, so it's right again. Nothing else in memory changes, so everybody still has what they had.
- `Good.not_full`, `Seen.share_most`: if the count is as high as it can get, the cell stops counting.
  Why: one more would be a wrong number. So it gets a 0 there, and the cell stays forever. That loses a bit of memory, but no value is ever wrong. If somebody knows which cells stay for good, this
  can't happen, because there isn't enough memory for that many holders.

That's what makes changing in place possible. If a count says 1, nobody else can see the cell, so the code may use it again for the new value. -/
def share (C : Counts L) (desk w : Word) (m : Erased Made) (R : Erased (List Holder)) (P : Pool bits) (h : Seen C desk P.bytes.out R.out [(w, m.out)] ∧ Space C R.out 0) :
    {P' : Pool bits // Shared C desk P w (.value w m.out :: R.out) P'} :=
  have ⟨h, few⟩ := h
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have can := h.can_head (C.real_test.1 real)
    let head := P.get w C.headAt can
    let n := C.count.get head
    if none_ : n = 0 then ⟨P, h.share_none (C.real_test.1 real) (by simpa [n, head] using none_), rfl, .inl rfl⟩
    else if full : n = BitVec.ofNat 64 C.most then ⟨P.set w C.headAt (head - C.count.put C.most) can, by
      have := h.share_most few (C.real_test.1 real) (by simpa [n, head] using full)
      simp only [head, Pool.get_eq]
      exact ⟨by rw [Pool.set_out]; exact this.1, by rw [Pool.set_out]; exact this.2, .inr ⟨C.real_test.1 real, _, Pool.set_out ..⟩⟩⟩
    else ⟨P.set w C.headAt (head + C.one) can, by
      have := h.share_more (C.real_test.1 real) (by simpa [n, head] using none_) (by simpa [n, head] using full)
      simp only [head, Pool.get_eq]
      exact ⟨by rw [Pool.set_out]; exact this.1, by rw [Pool.set_out]; exact this.2, .inr ⟨C.real_test.1 real, _, Pool.set_out ..⟩⟩⟩
  else ⟨P, h.share_number (fun e => real (C.real_test.2 e)), rfl, .inl rfl⟩

/-! ## Letting go

Cell after cell, with a list of what's still to do. The list needs no memory of its own, because it's in the cells that are on their way out. Nobody else has such a cell, so its first link can say which cell
on its way out comes next, and its count can say which of its links is the next one to let go of. For an array, its size says that: the last one goes first, and then the size is one less. -/

/-- A block that's on its way out, and how far along it is. For a cell, `next` is the link that comes next. For an array, it's the size that it still says. -/
structure Going where
  o    : Obj
  next : Nat

namespace Going
def room (L : Layout) (g : Going) : Word × Nat := (g.o.at_, g.o.room L)
-- In `Going.Shown`, `more` says that `next` is one of the links, or just past the last one still to go.
set_option linter.panic false in
/-- What's still to let go of. -/
def words (g : Going) : List Word := match g.o.form with
  | .cell => g.o.links.drop g.next
  | _ => (g.o.links.take g.next).drop 1
end Going

/-- **English:** what a cell on its way out has in it. `below` is the next one of those. -/
structure Going.InCell (C : Counts L) (c : Piece bits) (g : Going) (below : Word) : Prop where
  form  : g.o.form = .cell
  head  : c.num (g.o.at_.toNat + C.headAt) = C.head g.o.tag g.o.links.length (g.o.room L) g.next
  fit   : C.Fit g.o.tag g.o.links.length (g.o.room L) g.next
  first : c.num (g.o.at_.toNat + C.linkAt) = below
  rest  : ∀ i (h : i < g.o.links.length), g.next ≤ i → c.num (g.o.at_.toNat + (C.linkAt + 8 * i)) = g.o.links[i]
  spots : ∀ i, i < g.o.links.length → C.linkAt + 8 * i + 8 ≤ g.o.room L ∧ (C.headAt + 8 ≤ C.linkAt + 8 * i ∨ C.linkAt + 8 * i + 8 ≤ C.headAt)
  pos   : 1 ≤ g.next
  more  : g.next < g.o.links.length
  heads : C.headAt + 8 ≤ g.o.room L
  size  : g.o.room L % 8 = 0 ∧ 16 ≤ g.o.room L ∧ g.o.room L < cellTop
  there : g.o.at_ ≠ 0

-- `fits` says that the room is big enough.
set_option linter.panic false in
/-- **English:** what an array on its way out has in it. Its room is still there, so whoever gives it back knows how big it is. -/
structure Going.InRow (C : Counts L) (c : Piece bits) (g : Going) (below : Word) : Prop where
  form  : ∃ r, g.o.form = .array r
  head  : C.size.get (c.num (g.o.at_.toNat + C.headAt)) = 0
  count : c.num (g.o.at_.toNat + L.rows.sizeAt) = BitVec.ofNat 64 g.next
  room  : c.num (g.o.at_.toNat + C.roomAt) = BitVec.ofNat 64 ((g.o.room L - L.rows.linksAt) / 8)
  first : c.num (g.o.at_.toNat + L.rows.linksAt) = below
  rest  : ∀ i (h : i < g.o.links.length), 1 ≤ i → i < g.next → c.num (g.o.at_.toNat + (L.rows.linksAt + 8 * i)) = g.o.links[i]
  fits  : L.rows.linksAt + 8 * g.o.links.length ≤ g.o.room L
  pos   : 1 ≤ g.next
  more  : g.next ≤ g.o.links.length
  size  : IsSize (g.o.room L)
  there : g.o.at_ ≠ 0

/-- One or the other. -/
inductive Going.Shown (C : Counts L) (c : Piece bits) (g : Going) (below : Word) : Prop where
  | cell (h : g.InCell C c below)
  | row (h : g.InRow C c below)

/-- They're linked, one after the other, from `s` on. -/
def ToDo (C : Counts L) (c : Piece bits) : Word → List Going → Prop
  | s, [] => s = 0
  | s, g :: D => s = g.o.at_ ∧ ∃ below, g.Shown C c below ∧ ToDo C c below D

theorem Going.Shown.same {g : Going} {below : Word} (h : g.Shown C c below) (fits : g.o.at_.toNat + g.o.room L ≤ 2 ^ bits) (e : ∀ y, (place (g.room L)).Has y → d y = c y) : g.Shown C d below := by
  have near (i : Nat) (hi : i + 8 ≤ g.o.room L) : d.num (g.o.at_.toNat + i) = c.num (g.o.at_.toNat + i) :=
    Piece.num_same (by omega) fun y hy => e y (by simp only [Tile.Has, Going.room] at *; omega)
  cases h with
  | cell h =>
    refine .cell ⟨h.form, (near _ h.heads).trans h.head, h.fit, (near _ ?_).trans h.first, fun i hi n => (near _ (h.spots i hi).1).trans (h.rest i hi n), h.spots, h.pos, h.more, h.heads, h.size, h.there⟩
    have := h.more; exact (h.spots 0 (by omega)).1
  | row h =>
    have := h.fits; have := h.pos; have := h.more; have f := C.row_first.1
    exact .row ⟨h.form, (congrArg _ (near _ (by omega))).trans h.head, (near _ (by omega)).trans h.count, (near _ (by omega)).trans h.room, (near _ (by omega)).trans h.first,
      fun i hi a b => (near _ (by omega)).trans (h.rest i hi a b), h.fits, h.pos, h.more, h.size, h.there⟩

theorem ToDo.same {D : List Going} (e : ∀ g ∈ D, ∀ y, (place (g.room L)).Has y → d y = c y) (fits : ∀ g ∈ D, g.o.at_.toNat + g.o.room L ≤ 2 ^ bits) : ∀ {s : Word}, ToDo C c s D → ToDo C d s D := by
  induction D with
  | nil => exact id
  | cons g D ih => exact fun ⟨a, b, h, r⟩ => ⟨a, b, h.same (fits g (.head _)) (e g (.head _)), ih (fun f m => e f (.tail _ m)) (fun f m => fits f (.tail _ m)) r⟩

/-- **What's true each time around the loop.** `w` is what to let go of next, and `D` are the cells on their way out. Every link in them that wasn't let go of yet still has its holder. -/
def Loose (C : Counts L) (desk : Word) (c : Piece bits) (M : List Obj) (w s : Word) (D : List Going) (R : List Holder) : Prop :=
  (∃ free lo hi, Good C desk c M free (D.map (Going.room L) ++ R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes)) ∧ Right L M (w :: (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
    (∀ v n, .value v n ∈ R → Is L M v n) ∧ ToDo C c s D

/-- **Math:** 2 · (all links in M) + 2 · (all links that are still to do) + (all blocks on their way out) + 1 if w is an address

**English:** what gets smaller each time. -/
noncomputable def toLetGo (C : Counts L) (M : List Obj) (w : Word) (D : List Going) : Nat :=
  2 * (M.map fun o => o.links.length).sum + 2 * (D.flatMap Going.words).length + D.length + if w &&& BitVec.ofNat 64 C.mask = 0 then 1 else 0

/-- Nothing's in hand at first, and nothing's on its way out. -/
theorem Fine.loose {w : Word} {m : Made} (h : Fine C desk c (.value w m :: R)) : ∃ M, Loose C desk c M w 0 [] R := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  exact ⟨M, ⟨free, lo, hi, g⟩, r, fun x n k => v x n (.tail _ k), rfl⟩

theorem Going.Shown.there {g : Going} {below : Word} (h : g.Shown C c below) : g.o.at_ ≠ 0 := by cases h with | cell h => exact h.there | row h => exact h.there

/-- The memory after an empty block was put back. `n` is its place on the desk. -/
noncomputable def freed (c : Piece bits) (desk a : Word) (n : Nat) : Piece bits := (c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + n))).putNum (BitVec.ofNat bits (desk.toNat + n)) a

/-! Which boxes a step leaves alone. -/

theorem Good.first_apart {f : Word × Nat} (g : Good C desk c M free (f :: rooms) lo hi notes) :
    Tile.Apart (desk.toNat, deskSize) (place f) ∧ ∀ e ∈ rooms, Tile.Apart (place f) (place e) ∧ Tile.Apart (desk.toNat, deskSize) (place e) := by
  obtain ⟨⟨_, _, a, _⟩, _, _, r, _⟩ := Good.apart_iff.1 g.tiled.apart
  rw [List.map_cons, List.pairwise_cons] at r
  exact ⟨a _ (.head _), fun e h => ⟨r.1 _ (List.mem_map_of_mem h), a _ (.tail _ h)⟩⟩

theorem freed_same {a : Word} {n : Nat} (g : Good C desk c M free ((a, n) :: rooms) lo hi notes) (size : IsSize n) {e : Word × Nat} (he : e ∈ rooms) (y : Address bits) (hy : (place e).Has y) :
    freed c desk a (slotOf n) y = c y := by
  have ⟨_, k⟩ := g.first_apart; have ⟨x, z⟩ := k e he
  have := g.desk_in; have := g.room_in (.head _); have spot := size.spot
  simp only [Tile.Has, Tile.Apart] at *
  rw [freed, Piece.putNum_other (by omega) (by simp only [Tile.Has]; omega), Piece.putNum_other (by omega) (by simp only [Tile.Has]; omega)]

/-- Give back the first empty block in hand. The others stay as they are. -/
theorem Good.give {a : Word} {n : Nat} (g : Good C desk c M free ((a, n) :: rooms) lo hi notes) (size : IsSize n) :
    Good C desk (freed c desk a (slotOf n)) M ((a, n) :: free) rooms lo hi notes ∧ (freed c desk a (slotOf n)).left desk = c.left desk :=
  ⟨g.push size, (g.push size).left.trans g.left.symm⟩

theorem Good.fits (g : Good C desk c M free rooms lo hi notes) {D : List Going} (sub : ∀ e ∈ D, e.room L ∈ rooms) : ∀ g ∈ D, g.o.at_.toNat + g.o.room L ≤ 2 ^ bits := fun e m => by
  have := g.room_in (sub e m); simp only [Going.room] at this; omega

/-- Change eight boxes of the first empty block in hand. -/
theorem Good.write {a : Word} {n i : Nat} (g : Good C desk c M free ((a, n) :: rooms) lo hi notes) (v : Word) (hi' : i + 8 ≤ n) :
    Good C desk (c.putNum (BitVec.ofNat bits (a.toNat + i)) v) M free ((a, n) :: rooms) lo hi notes ∧
      (∀ e ∈ rooms, ∀ y, (place e).Has y → c.putNum (BitVec.ofNat bits (a.toNat + i)) v y = c y) ∧
      ∀ j, j + 8 ≤ n → j + 8 ≤ i ∨ i + 8 ≤ j → (c.putNum (BitVec.ofNat bits (a.toNat + i)) v).num (a.toNat + j) = c.num (a.toNat + j) := by
  have rin := g.room_in (.head _); simp only at rin
  refine ⟨g.scribble (.head _) (fun y hy => Piece.putNum_other (by omega) fun h => hy (by simp only [Tile.Has] at *; omega))
    (Piece.has_putNum (by omega) fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)), fun e he y hy => ?_, fun j hj off => Piece.num_putNum_other _ (by omega) (by omega) _ (by omega)⟩
  have := (g.first_apart.2 _ he).1
  exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart] at *; omega)

namespace Loose
variable {w s z : Word} {D : List Going}

theorem fits (h : Loose C desk c M w s D R) : ∀ g ∈ D, g.o.at_.toNat + g.o.room L ≤ 2 ^ bits := fun g m => by
  obtain ⟨⟨_, _, _, G⟩, _⟩ := h
  have := G.room_in (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) m)); simp only [Going.room] at this; omega

/-- It's all done. -/
theorem done (h : Loose C desk c M w 0 D R) (n : ¬ L.real w) : Fine C desk c R := by
  obtain ⟨⟨free, lo, hi, g⟩, r, v, t⟩ := h
  cases D with
  | nil => exact ⟨M, free, lo, hi, g, (Right.number n).1 r, v⟩
  | cons d D => obtain ⟨e, b, x, _⟩ := t; exact absurd e.symm x.there

/-- Nothing in hand, and nobody else noticed. -/
theorem skip (h : Loose C desk c M w s D R) (real : L.real w) (n0 : C.count.get (c.num (w.toNat + C.headAt)) = 0) (hz : ¬ L.real z) : Loose C desk c M z s D R := by
  obtain ⟨⟨free, lo, hi, g⟩, r, v, t⟩ := h
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  have m := p.mem_iff.2 (List.mem_cons_self (a := o))
  have none_ := ((g.shown o m).none_ fun n e => (r.right o m n e).1).1 n0
  exact ⟨⟨free, lo, hi, g⟩, (Right.number hz).2 (((r.perm p).skip none_).perm p.symm), v, t⟩

/-- What it says about a block of ours that's on its last holder: it's off the books, and here's what was in it. -/
theorem last (h : Loose C desk c M w s D R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    ∃ (o : Obj) (M' : List Obj) (free : List (Word × Nat)) (lo hi : Nat), o.at_ = w ∧ M.Perm (o :: M') ∧ Shown C c o ∧ o.count = some 1 ∧
      Good C desk c M' free ((w, o.room L) :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi (R.flatMap Holder.notes) ∧
      Right L M' (o.links ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧ (∀ v n, .value v n ∈ R → Is L M' v n) ∧ ToDo C c s D := by
  obtain ⟨⟨free, lo, hi, g⟩, r, v, t⟩ := h
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  have g := g.perm p (.refl _); have r := r.perm p
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  refine ⟨o, M', free, lo, hi, rfl, p, sh, one, g.gone fun S h => Agrees.gone r one (g.noted _ h), gone, fun x n k => ?_, t⟩
  refine ((v x n k).grow (.perm p)).keep r.once (.tail o) gone.closed r.real fun e => gone.holds ?_ e
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, k, .head _⟩))

end Loose

/-- `Loose` for some cells, with at most `k` more to do. -/
def Letting (C : Counts L) (desk : Word) (c : Piece bits) (w s : Word) (k : Nat) (R : List Holder) : Prop := ∃ M D, Loose C desk c M w s D R ∧ toLetGo C M w D ≤ k

/-- What a block's head says about how many links it has, and how many boxes. A row says 0 there. -/
theorem Shown.links_is (s : Shown C c o) : C.links.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 (o.marks C).1 := by rw [s.head]; exact Counts.get_links s.fit
theorem Shown.size_is (s : Shown C c o) : C.size.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 (o.marks C).2 := by rw [s.head]; exact Counts.get_size s.fit
theorem Shown.tag_is (s : Shown C c o) : C.tag.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 o.tag := by rw [s.head]; exact Counts.get_tag s.fit

private theorem small_links (C : Counts L) {n : Nat} (h : n < 2 ^ C.links.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.links.fits; omega))
private theorem small_boxes (C : Counts L) {n : Nat} (h : n < 2 ^ C.size.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.size.fits; omega))
private theorem small_tags (C : Counts L) {n : Nat} (h : n < 2 ^ C.tag.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.tag.fits; omega))
private theorem word_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Is this the head of a reference? A reference says that it has no links, so that's when to look. -/
def Counts.isRef (C : Counts L) (head : Word) : Prop := C.links.get head = 0 ∧ C.tag.get head = BitVec.ofNat 64 C.refTag

/-- **Is it a cell or a row?** The size in the head says so. And a cell can be a reference. -/
theorem Shown.is_cell (s : Shown C c o) (z : C.size.get (c.num (o.at_.toNat + C.headAt)) ≠ 0) (no : ¬ C.isRef (c.num (o.at_.toNat + C.headAt))) : o.form = .cell := by
  rw [s.size_is] at z
  rw [Counts.isRef, s.links_is, s.tag_is] at no
  have in_ := s.in_
  cases form : o.form with
  | cell => rfl
  | ref => simp only [Obj.In, form] at in_; exact absurd ⟨by rw [Obj.marks, form]; rfl, by rw [in_.2.1]⟩ no
  | _ => simp only [Obj.marks, form] at z; exact absurd rfl z
theorem Shown.is_ref (s : Shown C c o) (z : C.size.get (c.num (o.at_.toNat + C.headAt)) ≠ 0) (is : C.isRef (c.num (o.at_.toNat + C.headAt))) : ∃ i, o.form = .ref i := by
  rw [s.size_is] at z
  rw [Counts.isRef, s.links_is, s.tag_is] at is
  have in_ := s.in_
  cases form : o.form with
  | cell => simp only [Obj.In, form] at in_; exact absurd ((same_count (small_tags C s.fit.tag) (small_tags C C.ref_tag)).1 is.2) in_.2.2.2.2
  | ref i => exact ⟨i, rfl⟩
  | _ => simp only [Obj.marks, form] at z; exact absurd rfl z
theorem Shown.is_row (s : Shown C c o) (z : C.size.get (c.num (o.at_.toNat + C.headAt)) = 0) : o.form.isRow = true := by
  have room : o.form.isRow = false → (o.marks C).2 = o.room L := fun h => by cases form : o.form <;> rw [form] at h <;> first | (simp only [Obj.marks, Obj.room, form]; done) | (cases h; done)
  cases row : o.form.isRow with
  | true => rfl
  | false =>
    rw [s.size_is, room row] at z
    have := s.fit.size; rw [room row] at this
    have := (same_count (small_boxes C this) (m := 0) (by decide)).1 z
    have := s.size.spot; omega

/-- **Math:** 8 · cap + linksAt for an array, cap + bytesAt for a `ByteArray`, and cap + textAt for a string, where cap is what it says about its room. For a big number, 8 · bigRoom(size) + bigAt

**English:** how many boxes a row has. `size` and `cap` are the two words where most of them say their size and their room. -/
def rowBoxes (C : Counts L) (head size cap : Word) : Word :=
  if C.tag.get head = BitVec.ofNat 64 C.arrayTag then cap * 8 + BitVec.ofNat 64 L.rows.linksAt
  else if C.tag.get head = BitVec.ofNat 64 C.bytesTag then cap + BitVec.ofNat 64 L.rows.bytesAt
  else if C.tag.get head = BitVec.ofNat 64 C.bigTag then C.bigRoom.get size * 8 + BitVec.ofNat 64 C.bigAt
  else cap + BitVec.ofNat 64 L.rows.textAt

private theorem boxes_array {r a : Nat} (r8 : r % 8 = 0) (a8 : a % 8 = 0) (le : a ≤ r) (small : r < 2 ^ 64) : (BitVec.ofNat 64 ((r - a) / 8) * 8 + BitVec.ofNat 64 a).toNat = r := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (a := (r - a) / 8) (by omega), Nat.mod_eq_of_lt (a := a) (by omega)]; omega

theorem Shown.boxes (s : Shown C c o) (small : o.room L < 2 ^ 64) (row : o.form.isRow = true) : (rowBoxes C (c.num (o.at_.toNat + C.headAt)) (c.num (o.at_.toNat + L.rows.sizeAt)) (c.num (o.at_.toNat + C.roomAt))).toNat = o.room L := by
  have tag := s.tag_is; have fit := small_tags C s.fit.tag; have in_ := s.in_; have size := s.size.spot
  obtain ⟨t1, t2, t3, _, n1, n2, n3⟩ := C.row_tags
  obtain ⟨t4, n4, n5, n6⟩ := C.big_tags
  have big := C.big_first
  have t1 := small_tags C t1; have t2 := small_tags C t2; have t3 := small_tags C t3; have t4 := small_tags C t4
  obtain ⟨⟨_, _, _, l8⟩, _⟩ := C.row_first
  rw [rowBoxes, tag]
  cases form : o.form <;> simp only [Obj.In, Obj.room, form] at *
  case cell | ref => cases row
  case array r =>
    obtain ⟨a, b, e, s, t, l⟩ := in_
    rw [ite_eq_left (by rw [a]), t]; exact boxes_array size.1 l8 (by omega) small
  case bytes r bs =>
    obtain ⟨a, b, e, s, t, l⟩ := in_
    rw [ite_eq_right (by rw [a]; exact fun e => n1 ((same_count t2 t1).1 e).symm), ite_eq_left (by rw [a]), t]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  case text r bs k =>
    obtain ⟨a, b, e, s, t, l⟩ := in_
    rw [ite_eq_right (by rw [a]; exact fun e => n2 ((same_count t3 t1).1 e).symm), ite_eq_right (by rw [a]; exact fun e => n3 ((same_count t3 t2).1 e).symm), ite_eq_right (by rw [a]; exact fun e => n6 ((same_count t3 t4).1 e)), t]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  case big r ws below =>
    obtain ⟨a, b, e, m, m', s, t, l⟩ := in_
    rw [ite_eq_right (by rw [a]; exact fun e => n4 ((same_count t4 t1).1 e).symm), ite_eq_right (by rw [a]; exact fun e => n5 ((same_count t4 t2).1 e).symm), ite_eq_left (by rw [a]), s, Counts.word_bigRoom m m']
    exact boxes_array size.1 big.2.2.2.1 (by omega) small

/-- An array, by its head. -/
theorem Shown.is_array (s : Shown C c o) (row : o.form.isRow = true) (tag : C.tag.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 C.arrayTag) : ∃ r, o.form = .array r := by
  rw [s.tag_is] at tag
  obtain ⟨t1, t2, t3, _, n1, n2, n3⟩ := C.row_tags
  have tag := (same_count (small_tags C s.fit.tag) (small_tags C t1)).1 tag
  have in_ := s.in_
  cases form : o.form <;> simp only [Obj.In, form] at in_
  case cell | ref => rw [form] at row; cases row
  case array r => exact ⟨r, rfl⟩
  case bytes => exact absurd (tag.symm.trans in_.1) n1
  case text => exact absurd (tag.symm.trans in_.1) n2
  case big => exact absurd (tag.symm.trans in_.1) C.big_tags.2.1
theorem Shown.no_array (s : Shown C c o) (row : o.form.isRow = true) (tag : C.tag.get (c.num (o.at_.toNat + C.headAt)) ≠ BitVec.ofNat 64 C.arrayTag) : o.links = [] := by
  rw [s.tag_is] at tag
  have in_ := s.in_
  cases form : o.form <;> simp only [Obj.In, form] at in_
  case cell | ref => rw [form] at row; cases row
  case array r => exact absurd (by rw [in_.1]) tag
  case bytes => rw [Obj.links, in_.2.1]; rfl
  case text => rw [Obj.links, in_.2.1]; rfl
  case big => rw [Obj.links, in_.2.1]; rfl
theorem Shown.array (s : Shown C c o) {r : Nat} (form : o.form = .array r) : o.room L = r ∧ L.rows.linksAt + 8 * o.links.length ≤ r ∧
    c.num (o.at_.toNat + L.rows.sizeAt) = BitVec.ofNat 64 o.links.length ∧ c.num (o.at_.toNat + C.roomAt) = BitVec.ofNat 64 ((r - L.rows.linksAt) / 8) ∧
      ∀ i (h : i < o.links.length), c.num (o.at_.toNat + (L.rows.linksAt + 8 * i)) = o.links[i] := by
  have in_ := s.in_
  simp only [Obj.In, form] at in_
  exact ⟨by rw [Obj.room, form], in_.2.2⟩

namespace Letting
variable {w s z : Word} {k : Nat}

private theorem real_one (C : Counts L) (real : L.real w) : (if w &&& BitVec.ofNat 64 C.mask = 0 then 1 else 0) = 1 := ite_eq_left (C.real_test.2 real)
private theorem real_none (C : Counts L) (real : ¬ L.real w) : (if w &&& BitVec.ofNat 64 C.mask = 0 then 1 else 0) = 0 := ite_eq_right fun e => real (C.real_test.1 e)
private theorem real_le (C : Counts L) (w : Word) : (if w &&& BitVec.ofNat 64 C.mask = 0 then 1 else 0) ≤ 1 := by split <;> decide

theorem done (h : Letting C desk c w 0 k R) (n : ¬ L.real w) : Fine C desk c R := let ⟨_, _, h, _⟩ := h; h.done n

theorem skip (h : Letting C desk c w s k R) (real : L.real w) (n0 : C.count.get (c.num (w.toNat + C.headAt)) = 0) (hz : ¬ L.real z) : 0 < k ∧ Letting C desk c z s (k - 1) R := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  exact ⟨by omega, M, D, h.skip real n0 hz, by rw [toLetGo, real_none C hz]; omega⟩

/-- There are others who hold it: one less. -/
theorem less (h : Letting C desk c w s k R) (real : L.real w) (n0 : C.count.get (c.num (w.toNat + C.headAt)) ≠ 0) (n1 : C.count.get (c.num (w.toNat + C.headAt)) ≠ 1) (hz : ¬ L.real z) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.one)) z s (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.one)).left desk = c.left desk := by
  obtain ⟨M, D, ⟨⟨free, lo, hi, g⟩, r, v, t⟩, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  have g := g.perm p (.refl _); have r := r.perm p
  have sh := g.shown o (.head _)
  cases e : o.count with
  | none => exact absurd ((sh.none_ fun n e => (r.right o (.head _) n e).1).2 e) n0
  | some n =>
    have q := r.right o (.head _) n e
    rw [List.count_cons_self] at q
    have ne1 : n ≠ 1 := fun h => n1 ((sh.says (by decide) C.most_pos).2 (h ▸ e))
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have most := sh.most _ e
    have f := sh.fit; rw [e] at f
    have f' : C.Fit o.tag (o.marks C).1 (o.marks C).2 n := ⟨f.tag, f.links, f.size, by have := f.count; simp only [Option.getD_some] at this; omega⟩
    have g' := g.recount (k := some n) (by rintro _ ⟨⟩; omega) nofun
    have hd : c.num (o.at_.toNat + C.headAt) - C.one = C.head o.tag (o.marks C).1 (o.marks C).2 ((some n).getD 0) := by rw [sh.head, e]; exact Counts.head_less f' f
    rw [hd]
    have cell := g.cell_in (.head _)
    refine ⟨by omega, ⟨_, D, ⟨⟨free, lo, hi, g'⟩, (Right.number hz).2 (r.recounted (by rintro _ ⟨⟩; omega) fun b hb => (List.count_cons_of_ne hb.symm).symm), fun x m h => ((v x m h).grow (.perm p)).grow recount,
      t.same (fun e he y hy => ?_) (g.fits fun e he => List.mem_append_left _ (List.mem_map_of_mem he))⟩, ?_⟩, g'.left.trans g.left.symm⟩
    · obtain ⟨-, -, -, -, -, rm, -⟩ := Good.apart_iff.1 g.tiled.apart
      have := rm _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) he)) o (.head _)
      have := sh.heads
      exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart, Obj.tile] at *; omega)
    · have := (p.map fun o => o.links.length).sum_nat
      rw [toLetGo, real_none C hz]
      simp only [List.map_cons, List.sum_cons] at this ⊢
      rw [show ({ o with count := some n } : Obj).links = o.links from rfl]; omega

/-- Take a block off the books and give it back, when it has no links. -/
private theorem leaf_of (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (hz : ¬ L.real z) (none_ : ∀ o, o.at_ = w → Shown C c o → o.room L < 2 ^ 64 → o.links = []) :
    ∃ o, o.at_ = w ∧ Shown C c o ∧ o.room L < 2 ^ 64 ∧ 0 < k ∧ Letting C desk (freed c desk w (slotOf (o.room L))) z s (k - 1) R ∧ (freed c desk w (slotOf (o.room L))).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, -, g, r, v, t⟩ := h.last real n1
  have rin := g.room_in (.head _); have := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have small : o.room L < 2 ^ 64 := by simp only at rin; omega
  have none_ := none_ o rfl sh small
  obtain ⟨g', left⟩ := g.give sh.size
  refine ⟨o, rfl, sh, small, by omega, ⟨M', D, ⟨⟨_, lo, hi, g'⟩, (Right.number hz).2 (by simpa [none_] using r), v,
    t.same (fun e he => freed_same g sh.size (List.mem_append_left _ (List.mem_map_of_mem he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := (p.map fun o => o.links.length).sum_nat
  rw [toLetGo, real_none C hz]; simp only [List.map_cons, List.sum_cons] at this; omega

/-- What a cell or a reference says about its size. -/
private theorem size_says {o : Obj} (sh : Shown C c o) (z : C.size.get (c.num (o.at_.toNat + C.headAt)) ≠ 0) :
    (C.size.get (c.num (o.at_.toNat + C.headAt))).toNat = o.room L ∧ slotOf (o.room L) = o.room L := by
  have fit := small_boxes C sh.fit.size
  have in_ := sh.in_
  rw [sh.size_is] at z ⊢
  rw [word_small fit]
  cases form : o.form <;> simp only [Obj.marks, Obj.room, Obj.In, form] at *
  case cell => exact ⟨trivial, slotOf_small in_.2.2.2.1⟩
  case ref => exact ⟨trivial, slotOf_small in_.2.2.2⟩
  all_goals exact absurd rfl z

/-- What a cell says about itself. -/
private theorem cell_says {o : Obj} (sh : Shown C c o) (z : C.size.get (c.num (o.at_.toNat + C.headAt)) ≠ 0) (no : ¬ C.isRef (c.num (o.at_.toNat + C.headAt))) :
    o.form = .cell ∧ (C.size.get (c.num (o.at_.toNat + C.headAt))).toNat = o.room L ∧ slotOf (o.room L) = o.room L ∧ C.links.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 o.links.length ∧
      o.links.length < 2 ^ 64 ∧ C.Fit o.tag o.links.length (o.room L) (o.count.getD 0) ∧ c.num (o.at_.toNat + C.headAt) = C.head o.tag o.links.length (o.room L) (o.count.getD 0) := by
  have form := sh.is_cell z no
  have m := Obj.marks_cell C form
  have fit := sh.fit; rw [m] at fit
  have hd := sh.head; rw [m] at hd
  exact ⟨form, (size_says sh z).1, (size_says sh z).2, by rw [sh.links_is, m], small_links C fit.links, fit, hd⟩

/-- A cell without links, and nobody has it any more: give it back. -/
theorem leaf (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (l0 : C.links.get (c.num (w.toNat + C.headAt)) = 0) (no : C.tag.get (c.num (w.toNat + C.headAt)) ≠ BitVec.ofNat 64 C.refTag) (hz : ¬ L.real z) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) z s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨o, rfl, sh, -, a⟩ := h.leaf_of real n1 hz fun o e sh _ => by
    subst e
    have k := cell_says sh cell fun h => no h.2
    exact List.eq_nil_of_length_eq_zero ((same_count k.2.2.2.2.1 (m := 0) (by decide)).1 (k.2.2.2.1.symm.trans l0))
  have k := size_says sh cell
  rw [k.1, ← k.2]; exact a

/-- A row with nothing in it that has to be let go of. `cap` is what it says about its room. -/
theorem row_leaf (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (row : C.size.get (c.num (w.toNat + C.headAt)) = 0)
    (none_ : C.tag.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 C.arrayTag → c.num (w.toNat + L.rows.sizeAt) = 0) (hz : ¬ L.real z) :
    let n := (rowBoxes C (c.num (w.toNat + C.headAt)) (c.num (w.toNat + L.rows.sizeAt)) (c.num (w.toNat + C.roomAt))).toNat
    IsSize n ∧ 0 < k ∧ Letting C desk (freed c desk w (slotOf n)) z s (k - 1) R ∧ (freed c desk w (slotOf n)).left desk = c.left desk := by
  obtain ⟨o, rfl, sh, small, a⟩ := h.leaf_of real n1 hz fun o e sh small => by
    subst e
    have form := sh.is_row row
    by_cases t : C.tag.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 C.arrayTag
    · obtain ⟨r, form⟩ := sh.is_array form t
      have arr := sh.array form
      have z := none_ t
      rw [arr.2.2.1] at z
      exact List.eq_nil_of_length_eq_zero ((same_count (n := o.links.length) (m := 0) (by have := arr.1; omega) (by decide)).1 z)
    · exact sh.no_array form t
  intro n
  have e : n = o.room L := sh.boxes small (sh.is_row row)
  rw [e]; exact ⟨sh.size, a⟩

private theorem one_of (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (is : ∀ o, o.at_ = w → Shown C c o → bits ≤ 64 → o.at_.toNat + o.room L ≤ 2 ^ bits → o.links = [c.num (w.toNat + C.linkAt)]) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) (c.num (w.toNat + C.linkAt)) s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, -, g, r, v, t⟩ := h.last real n1
  have says := size_says sh cell
  have one_ := is o rfl sh g.narrow (by have := g.room_in (.head _); simp only at this; omega)
  generalize c.num (o.at_.toNat + C.linkAt) = x at one_ ⊢
  have l1 : o.links.length = 1 := by rw [one_]; rfl
  rw [says.1, ← says.2]
  obtain ⟨g', left⟩ := g.give sh.size
  refine ⟨by omega, ⟨M', D, ⟨⟨_, lo, hi, g'⟩, by simpa [one_] using r, v,
    t.same (fun e he => freed_same g sh.size (List.mem_append_left _ (List.mem_map_of_mem he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := (p.map fun o => o.links.length).sum_nat
  have := real_le C x
  rw [toLetGo]; simp only [List.map_cons, List.sum_cons] at *; omega

/-- A cell with one link: give the cell back, and go on with what it links to. -/
theorem one (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (l1 : C.links.get (c.num (w.toNat + C.headAt)) = 1) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) (c.num (w.toNat + C.linkAt)) s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk :=
  h.one_of real n1 cell fun o e sh narrow room => by
    subst e
    have says := cell_says sh cell fun h => absurd (l1.symm.trans h.1) (by decide)
    have l1 := (same_count says.2.2.2.2.1 (m := 1) (by decide)).1 (says.2.2.2.1.symm.trans l1)
    obtain ⟨x, one_⟩ := List.length_eq_one_iff.1 l1
    have hx := (sh.link says.1 narrow room (i := 0) (by omega)).1
    simp only [Nat.mul_zero, Nat.add_zero, one_, List.getElem_cons_zero] at hx
    rw [one_, hx]

/-- A reference: give it back, and go on with what's in it. -/
theorem ref (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (is : C.isRef (c.num (w.toNat + C.headAt))) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) (c.num (w.toNat + C.linkAt)) s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk :=
  h.one_of real n1 cell fun o e sh narrow room => by
    subst e
    obtain ⟨i, form⟩ := sh.is_ref cell is
    exact (sh.ref form narrow room).2.1

/-- A cell with more links: it goes on the list of what's still to do, and its first link goes first. -/
theorem many (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (l0 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 0) (l1 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 1) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.linkAt)) s) (c.num (w.toNat + C.linkAt)) w (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.linkAt)) s).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  obtain ⟨form, says, slot, links, ll, fit, hd⟩ := cell_says sh cell fun h => l0 h.1
  rw [c1] at fit hd
  rw [links] at l0 l1
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  have l1 : o.links.length ≠ 1 := fun h => l1 (by rw [h]; rfl)
  have rin := g.room_in (.head _); simp only at rin
  have ls (i : Nat) (hi : i < o.links.length) := sh.link form g.narrow (by omega) hi
  have h0 := ls 0 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  obtain ⟨hx, in0, ap0⟩ := h0
  have hin := sh.heads
  have split : o.links = o.links[0] :: o.links.drop 1 := by simpa using List.drop_eq_getElem_cons (l := o.links) (i := 0) (by omega)
  rw [hx]
  obtain ⟨g', others, near⟩ := g.write s in0
  refine ⟨by omega, ⟨M', ⟨o, 1⟩ :: D, ⟨⟨free, lo, hi, g'⟩, ?_, v, rfl, s, .cell ⟨form, (near _ (by omega) (by omega)).trans hd, fit, Piece.num_putNum _ (by omega) _, fun i hi n => ?_, fun i hi => (ls i hi).2, Nat.le_refl _, by simp only; omega, hin,
      ⟨sh.size.spot.1, sh.size.spot.2.1, by rw [Obj.room_cell form]; exact (sh.cell form).2.2.2.1⟩, ?_⟩,
    t.same (fun e he => others _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · have r := r; rw [split] at r; simpa [Going.words, form] using r
  · simp only at n
    exact (near _ (ls i hi).2.1 (.inr (by omega))).trans (ls i hi).1
  · intro e; simp only at e; rw [e] at rin; exact absurd rin.1 (by decide)
  · have := (p.map fun o => o.links.length).sum_nat
    have := real_le C o.links[0]
    rw [toLetGo]; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Going.words, form, List.length_drop, List.length_cons] at *; omega

/-- An array with something in it goes on the list too. Its size says how far along it is. -/
theorem row_many (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (row : C.size.get (c.num (w.toNat + C.headAt)) = 0)
    (tag : C.tag.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 C.arrayTag) (l0 : c.num (w.toNat + L.rows.sizeAt) ≠ 0) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (w.toNat + L.rows.linksAt)) s) (c.num (w.toNat + L.rows.linksAt)) w (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + L.rows.linksAt)) s).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  obtain ⟨n, form⟩ := sh.is_array (sh.is_row row) tag
  obtain ⟨size, fits, count, room, ls⟩ := sh.array form
  rw [count] at l0
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  have rin := g.room_in (.head _); simp only at rin
  have hx := ls 0 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at hx
  have f := C.row_first.1
  have split : o.links = o.links[0] :: o.links.drop 1 := by simpa using List.drop_eq_getElem_cons (l := o.links) (i := 0) (by omega)
  rw [hx]
  obtain ⟨g', others, near⟩ := g.write (i := L.rows.linksAt) s (by omega)
  refine ⟨by omega, ⟨M', ⟨o, o.links.length⟩ :: D, ⟨⟨free, lo, hi, g'⟩, ?_, v, rfl, s, .row ⟨⟨n, form⟩, (congrArg _ (near _ (by omega) (by omega))).trans row, (near _ (by omega) (by omega)).trans count,
      (near _ (by omega) (by omega)).trans (by rw [room, size]), Piece.num_putNum _ (by omega) _, fun i hi a b => ?_, by simp only; omega, by simp only; omega, Nat.le_refl _, sh.size, ?_⟩,
    t.same (fun e he => others _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · have r := r; rw [split] at r; simpa [Going.words, form] using r
  · simp only at hi
    exact (near _ (by omega) (.inr (by omega))).trans (ls i hi)
  · intro e; simp only at e; rw [e] at rin; exact absurd rin.1 (by decide)
  · have := (p.map fun o => o.links.length).sum_nat
    have := real_le C o.links[0]
    rw [toLetGo]; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Going.words, form, List.length_drop, List.length_cons, List.take_length] at *; omega

/-- Nothing in hand, but there's a block on its way out: what it says. -/
theorem first (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) :
    ∃ (g : Going) (D : List Going) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat) (below : Word), g.o.at_ = s ∧ g.Shown C c below ∧ ToDo C c below D ∧
      Good C desk c M free (g.room L :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi (R.flatMap Holder.notes) ∧ Right L M (g.words ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
      (∀ v n, .value v n ∈ R → Is L M v n) ∧ 2 * (M.map fun o => o.links.length).sum + 2 * (g.words.length + (D.flatMap Going.words).length) + D.length + 1 ≤ k := by
  obtain ⟨M, D, ⟨⟨free, lo, hi, g⟩, r, v, t⟩, le⟩ := h
  rw [toLetGo, real_none C no] at le
  cases D with
  | nil => exact absurd t ne
  | cons e D =>
    obtain ⟨rfl, b, sh, t⟩ := t
    refine ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, by simpa using (Right.number no).1 r, v, ?_⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at le; omega

/-- The same, once it's clear that it's a cell. -/
theorem first_cell (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (cell : C.size.get (c.num (s.toNat + C.headAt)) ≠ 0) :
    ∃ (g : Going) (D : List Going) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat) (below : Word), g.o.at_ = s ∧ g.InCell C c below ∧ ToDo C c below D ∧
      Good C desk c M free (g.room L :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi (R.flatMap Holder.notes) ∧ Right L M (g.words ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
      (∀ v n, .value v n ∈ R → Is L M v n) ∧ 2 * (M.map fun o => o.links.length).sum + 2 * (g.words.length + (D.flatMap Going.words).length) + D.length + 1 ≤ k := by
  obtain ⟨g, D, M, free, lo, hi, b, e, sh, rest⟩ := h.first no ne
  cases sh with
  | cell sh => exact ⟨g, D, M, free, lo, hi, b, e, sh, rest⟩
  | row sh => exact absurd (e ▸ sh.head) cell
theorem first_row (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (row : C.size.get (c.num (s.toNat + C.headAt)) = 0) :
    ∃ (g : Going) (D : List Going) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat) (below : Word), g.o.at_ = s ∧ g.InRow C c below ∧ ToDo C c below D ∧
      Good C desk c M free (g.room L :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi (R.flatMap Holder.notes) ∧ Right L M (g.words ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
      (∀ v n, .value v n ∈ R → Is L M v n) ∧ 2 * (M.map fun o => o.links.length).sum + 2 * (g.words.length + (D.flatMap Going.words).length) + D.length + 1 ≤ k := by
  obtain ⟨g, D, M, free, lo, hi, b, e, sh, rest⟩ := h.first no ne
  cases sh with
  | row sh => exact ⟨g, D, M, free, lo, hi, b, e, sh, rest⟩
  | cell sh =>
    rw [← e, sh.head, Counts.get_size sh.fit] at row
    have := (same_count (small_boxes C sh.fit.size) (m := 0) (by decide)).1 row
    have := sh.size; omega

private theorem split_words (g : Going) (form : g.o.form = .cell) (h : g.next < g.o.links.length) : g.words = g.o.links[g.next] :: g.o.links.drop (g.next + 1) := by
  simp only [Going.words, form]; exact List.drop_eq_getElem_cons h

/-- That was its last link: give the cell back. -/
theorem pop_last (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (cell : C.size.get (c.num (s.toNat + C.headAt)) ≠ 0)
    (all : C.count.get (c.num (s.toNat + C.headAt)) + 1 = C.links.get (c.num (s.toNat + C.headAt))) :
    0 < k ∧ Letting C desk (freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat) (c.num (s.toNat + (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat)))
        (c.num (s.toNat + C.linkAt)) (k - 1) R ∧ (freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_cell no ne cell
  have lt := sh.more
  rw [sh.head, Counts.get_count sh.fit, Counts.get_links sh.fit, show (1 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at all
  have sl := small_links C sh.fit.links
  have all := (same_count (by omega) sl).1 all
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_boxes C sh.fit.size), sh.rest _ lt (Nat.le_refl _), sh.first]
  rw [split_words _ sh.form lt] at r le
  rw [List.drop_eq_nil_of_le (by omega)] at r le
  simp only [List.length_cons, List.length_nil] at le
  have size : IsSize (e.o.room L) := small_size sh.size
  rw [← slotOf_small sh.size.2.2]
  obtain ⟨g', left⟩ := g.give size
  refine ⟨by omega, ⟨M, D, ⟨⟨_, lo, hi, g'⟩, r, v,
    t.same (fun f hf => freed_same g size (List.mem_append_left _ (List.mem_map_of_mem hf))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := real_le C e.o.links[e.next]
  rw [toLetGo]; omega

/-- There are more links: say in the cell which one is next. -/
theorem pop_next (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (cell : C.size.get (c.num (s.toNat + C.headAt)) ≠ 0)
    (more : C.count.get (c.num (s.toNat + C.headAt)) + 1 ≠ C.links.get (c.num (s.toNat + C.headAt))) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (s.toNat + C.headAt)) (c.num (s.toNat + C.headAt) + C.one))
        (c.num (s.toNat + (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat))) s (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (s.toNat + C.headAt)) (c.num (s.toNat + C.headAt) + C.one)).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_cell no ne cell
  have lt := sh.more
  rw [sh.head, Counts.get_count sh.fit, Counts.get_links sh.fit, show (1 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at more
  have sl := small_links C sh.fit.links
  have more : e.next + 1 ≠ e.o.links.length := fun h => more (by rw [h])
  have fit' : C.Fit e.o.tag e.o.links.length (e.o.room L) (e.next + 1) := ⟨sh.fit.tag, sh.fit.links, sh.fit.size, by
    have := sh.fit.links; have := Nat.pow_le_pow_right (n := 2) (by decide) C.links_fit; omega⟩
  rw [sh.head, Counts.get_count sh.fit, word_small (by omega), sh.rest _ lt (Nat.le_refl _), Counts.head_more sh.fit fit']
  rw [split_words _ sh.form lt] at r le
  simp only [List.length_cons, List.length_drop] at le
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have hin := sh.heads
  obtain ⟨g', others, near⟩ := Good.write (a := e.o.at_) (n := e.o.room L) (i := C.headAt) g (C.head e.o.tag e.o.links.length (e.o.room L) (e.next + 1)) hin
  refine ⟨by omega, ⟨M, ⟨e.o, e.next + 1⟩ :: D, ⟨⟨free, lo, hi, g'⟩, by simpa only [List.flatMap_cons, Going.words, sh.form, List.append_assoc, List.cons_append] using r, v, rfl, b,
      .cell ⟨sh.form, Piece.num_putNum _ (by omega) _, fit', ?_, fun i hi n => ?_, sh.spots, by simp only; omega, by simp only; omega, hin, sh.size, sh.there⟩,
    t.same (fun f hf => others _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) hf))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · have := sh.spots 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at this; exact (near _ this.1 (by omega)).trans sh.first
  · simp only at n hi; have := sh.spots i hi; exact (near _ this.1 (by omega)).trans (sh.rest i hi (by omega))
  · have := real_le C e.o.links[e.next]
    rw [toLetGo]; simp only [List.flatMap_cons, List.length_append, Going.words, sh.form, List.length_drop, List.length_cons] at *; omega

/-- **An array on its way out**: what it says, as numbers. -/
theorem row_says (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (row : C.size.get (c.num (s.toNat + C.headAt)) = 0) :
    let n := (c.num (s.toNat + L.rows.sizeAt)).toNat
    let r := (c.num (s.toNat + C.roomAt) * 8 + BitVec.ofNat 64 L.rows.linksAt).toNat
    1 ≤ n ∧ IsSize r ∧ L.rows.linksAt + 8 * n ≤ r ∧ r < 2 ^ 64 ∧ bits ≤ 64 ∧ s.toNat + r < 2 ^ bits ∧ (∀ y, Tile.Has (s.toNat, r) y → c.Has y) ∧
      ∀ i, i + 8 ≤ r → (freed c desk s (slotOf r)).Has (BitVec.ofNat bits (s.toNat + i)) := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_row no ne row
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have small := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have := sh.fits; have := sh.more; have := sh.pos; have f := C.row_first.1; have spot := sh.size.spot
  simp only
  rw [sh.count, word_small (n := e.next) (by omega), sh.room, boxes_array spot.1 f.2.2.2 (by omega) (by omega)]
  refine ⟨sh.pos, sh.size, by omega, by omega, g.narrow, by omega, fun y hy => g.room_has (.head _) hy, fun i hi => ?_⟩
  have g' := (g.give sh.size).1
  exact g'.free_has (f := (e.o.at_, e.o.room L)) (.head _) (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)

/-- Everything in the array is gone: give it back. -/
theorem row_last (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (row : C.size.get (c.num (s.toNat + C.headAt)) = 0) (all : c.num (s.toNat + L.rows.sizeAt) = 1) (hz : ¬ L.real z) :
    let r := (c.num (s.toNat + C.roomAt) * 8 + BitVec.ofNat 64 L.rows.linksAt).toNat
    0 < k ∧ Letting C desk (freed c desk s (slotOf r)) z (c.num (s.toNat + L.rows.linksAt)) (k - 1) R ∧ (freed c desk s (slotOf r)).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_row no ne row
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have small := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have := sh.fits; have := sh.more; have := sh.pos; have f := C.row_first.1; have spot := sh.size.spot
  rw [sh.count] at all
  have one := (same_count (n := e.next) (m := 1) (by omega) (by decide)).1 all
  obtain ⟨m, form⟩ := sh.form
  have none_ : e.words = [] := by
    simp only [Going.words, form, one]; rw [List.drop_eq_nil_of_le]; rw [List.length_take]; omega
  rw [none_] at r le
  simp only
  rw [sh.first, sh.room, boxes_array spot.1 f.2.2.2 (by omega) (by omega)]
  obtain ⟨g', left⟩ := g.give sh.size
  refine ⟨by omega, ⟨M, D, ⟨⟨_, lo, hi, g'⟩, (Right.number hz).2 r, v,
    t.same (fun f hf => freed_same g sh.size (List.mem_append_left _ (List.mem_map_of_mem hf))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  rw [toLetGo, real_none C hz]; simp only [List.length_nil] at le; omega

/-- The last thing that's still in the array goes next, and the array's size is one less. -/
theorem row_next (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (row : C.size.get (c.num (s.toNat + C.headAt)) = 0) (more : c.num (s.toNat + L.rows.sizeAt) ≠ 1) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (s.toNat + L.rows.sizeAt)) (c.num (s.toNat + L.rows.sizeAt) - 1))
        (c.num (s.toNat + (L.rows.linksAt + 8 * (c.num (s.toNat + L.rows.sizeAt) - 1).toNat))) s (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (s.toNat + L.rows.sizeAt)) (c.num (s.toNat + L.rows.sizeAt) - 1)).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_row no ne row
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have small := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have := sh.fits; have := sh.more; have := sh.pos; have f := C.row_first.1; have ap := C.row_apart
  rw [sh.count] at more
  have two : e.next ≠ 1 := fun h => more (by rw [h]; rfl)
  obtain ⟨n, hn⟩ : ∃ n, e.next = n + 1 := ⟨e.next - 1, by omega⟩
  have less : BitVec.ofNat 64 e.next - 1 = BitVec.ofNat 64 n := by
    rw [hn, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  rw [sh.count, less, word_small (n := n) (by omega), sh.rest n (by omega) (by omega) (by omega)]
  obtain ⟨m, form⟩ := sh.form
  have split : e.words.Perm (e.o.links[n] :: (e.o.links.take n).drop 1) := by
    simp only [Going.words, form, hn]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    exact List.perm_append_singleton _ _
  have len := split.length_eq
  rw [List.length_cons] at len
  obtain ⟨g', others, near⟩ := Good.write (a := e.o.at_) (n := e.o.room L) (i := L.rows.sizeAt) g (BitVec.ofNat 64 n) (by omega)
  refine ⟨by omega, ⟨M, ⟨e.o, n⟩ :: D, ⟨⟨free, lo, hi, g'⟩, ?_, v, rfl, b,
      .row ⟨⟨m, form⟩, (congrArg _ (near _ (by omega) (by omega))).trans sh.head, Piece.num_putNum _ (by omega) _, (near _ (by omega) (by omega)).trans sh.room, (near _ (by omega) (by omega)).trans sh.first,
        fun i hi a b => (near _ (by simp only at hi; omega) (by omega)).trans (sh.rest i hi a (by simp only at b; omega)), sh.fits, by simp only; omega, by simp only; omega, sh.size, sh.there⟩,
    t.same (fun f hf => others _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) hf))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · refine r.outside fun a _ => List.Perm.count_eq ?_ a
    simp only [List.flatMap_cons, List.append_assoc]
    have e : Going.words ⟨e.o, n⟩ = (e.o.links.take n).drop 1 := by simp only [Going.words, form]
    rw [e, ← List.cons_append]; exact split.append_right _
  · have := real_le C e.o.links[n]
    have e : Going.words ⟨e.o, n⟩ = (e.o.links.take n).drop 1 := by simp only [Going.words, form]
    rw [toLetGo]; simp only [List.flatMap_cons, List.length_append, List.length_cons, e] at *; omega

/-! What it may look at. -/

theorem can_head (h : Letting C desk c w s k R) (real : L.real w) : Can c w C.headAt := by
  obtain ⟨M, D, ⟨⟨free, lo, hi, g⟩, r, v, t⟩, le⟩ := h
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  exact g.can_head (p.mem_iff.2 (.head _))
theorem can_link (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (l0 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 0) : Can c w C.linkAt := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  have says := cell_says sh cell fun h => l0 h.1
  rw [says.2.2.2.1] at l0
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  have rin := g.room_in (.head _); simp only at rin
  have := (sh.link says.1 g.narrow (by omega) (i := 0) (by omega)).2.1
  exact ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩
/-- What's in a reference is where a cell has its first link. -/
theorem can_ref (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (is : C.isRef (c.num (w.toNat + C.headAt))) : Can c w C.linkAt := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  obtain ⟨i, form⟩ := sh.is_ref cell is
  have rin := g.room_in (.head _); simp only at rin
  have := (sh.ref form g.narrow (by omega)).2.2.2.1
  exact ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩
/-- What a row says about its size and its room, and where the first link of an array is. -/
theorem can_row (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (row : C.size.get (c.num (w.toNat + C.headAt)) = 0) :
    Can c w 0 ∧ Can c w L.rows.sizeAt ∧ Can c w C.roomAt ∧ (C.tag.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 C.arrayTag → c.num (w.toNat + L.rows.sizeAt) ≠ 0 → Can c w L.rows.linksAt) := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  have rin := g.room_in (.head _); have spot := sh.size.spot; simp only at rin
  have can (i : Nat) (h : i + 8 ≤ o.room L) : Can c o.at_ i := ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩
  have f := C.row_first; have f' := C.big_first
  have both : L.rows.sizeAt + 8 ≤ o.room L ∧ C.roomAt + 8 ≤ o.room L := by
    have in_ := sh.in_; have form := sh.is_row row
    cases e : o.form <;> simp only [Obj.In, Obj.room, e] at in_ ⊢
    case cell | ref => rw [e] at form; cases form
    all_goals omega
  refine ⟨can _ (by omega), can _ both.1, can _ both.2, fun tag l0 => ?_⟩
  obtain ⟨n, form⟩ := sh.is_array (sh.is_row row) tag
  obtain ⟨size, fits, count, room, ls⟩ := sh.array form
  rw [count] at l0
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  exact can _ (by omega)
/-- The first eight boxes of a cell that's given back, and its shelf on the desk. -/
theorem can_give (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (cell : C.size.get (c.num (w.toNat + C.headAt)) ≠ 0) :
    Can c w 0 ∧ Can c desk (C.size.get (c.num (w.toNat + C.headAt))).toNat := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t⟩ := h.last real n1
  have rin := g.room_in (.head _); have spot := sh.size.spot
  have says := size_says sh cell
  simp only at rin
  rw [says.1]
  exact ⟨⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩, g.can_desk (by rw [says.2] at spot; omega)⟩
/-- Any place on the desk. -/
theorem can_desk (h : Letting C desk c w s k R) {n : Nat} (hn : n + 8 ≤ deskSize) : Can c desk n := let ⟨_, _, ⟨⟨_, _, _, g⟩, _⟩, _⟩ := h; g.can_desk hn
theorem can_first (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (cell : C.size.get (c.num (s.toNat + C.headAt)) ≠ 0) :
    Can c s C.linkAt ∧ Can c s 0 ∧ Can c desk (C.size.get (c.num (s.toNat + C.headAt))).toNat ∧
      Can c s (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat) := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_cell no ne cell
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have can (i : Nat) (h : i + 8 ≤ e.o.room L) : Can c e.o.at_ i := ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has, Going.room] at *; omega)⟩
  have lt := sh.more; have sl := small_links C sh.fit.links; have sz := sh.size
  have spot := (small_size sz).spot; rw [slotOf_small sz.2.2] at spot
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_boxes C sh.fit.size)]
  exact ⟨can _ (sh.spots 0 (by omega)).1, can _ (by omega), g.can_desk (by omega), can _ (sh.spots _ lt).1⟩
theorem can_first_head (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) : Can c s C.headAt := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first no ne
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have : C.headAt + 8 ≤ e.o.room L := by
    cases sh with
    | cell sh => exact sh.heads
    | row sh => have := sh.fits; have := C.row_first.1; omega
  exact ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has, Going.room] at *; omega)⟩
theorem can_first_row (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (row : C.size.get (c.num (s.toNat + C.headAt)) = 0) :
    Can c s 0 ∧ Can c s L.rows.sizeAt ∧ Can c s C.roomAt ∧ Can c s L.rows.linksAt ∧ Can c s (L.rows.linksAt + 8 * (c.num (s.toNat + L.rows.sizeAt) - 1).toNat) := by
  have k := h.row_says no ne row
  simp only at k
  obtain ⟨a, b, d, e, f, g, i, -⟩ := k
  have can (j : Nat) (h : j + 8 ≤ (c.num (s.toNat + C.roomAt) * 8 + BitVec.ofNat 64 L.rows.linksAt).toNat) : Can c s j := ⟨f, by omega, fun y hy => i y (by simp only [Tile.Has] at *; omega)⟩
  have r := C.row_first.1; have one : (c.num (s.toNat + L.rows.sizeAt) - 1).toNat = (c.num (s.toNat + L.rows.sizeAt)).toNat - 1 := by
    rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 = _; omega
  exact ⟨can _ (by omega), can _ (by omega), can _ (by omega), can _ (by omega), can _ (by rw [one]; omega)⟩

/-- The link that comes next is still there once the cell is given back, because that changes only its first eight boxes and the desk. -/
theorem next_there (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (cell : C.size.get (c.num (s.toNat + C.headAt)) ≠ 0) :
    let i := C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat
    let d := freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat
    Can d s i ∧ d.num (s.toNat + i) = c.num (s.toNat + i) := by
  have cans := h.can_first no ne cell
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first_cell no ne cell
  have rin := g.room_in (.head _); have din := g.desk_in; have off := g.first_apart.1; simp only [Going.room] at rin
  have lt := sh.more; have sl := small_links C sh.fit.links; have sz := sh.size; have pos := sh.pos; have spot := (sh.spots _ lt).1
  have spot' := (small_size sz).spot; rw [slotOf_small sz.2.2] at spot'
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_boxes C sh.fit.size)] at cans ⊢
  simp only [Tile.Apart, Going.room] at off
  refine ⟨(cans.2.2.2.put (v := c.num (desk.toNat + e.o.room L)) cans.2.1).put (cans.2.2.1.put cans.2.1), ?_⟩
  rw [freed, Piece.num_putNum_other _ (by omega) (by omega) _ (by omega), Piece.num_putNum_other _ (by omega) (by omega) _ (by omega)]

/-- Nothing's an address in a word with all the mask's bits. -/
theorem no_address (C : Counts L) : ¬ L.real (BitVec.ofNat 64 C.mask) := fun e => by
  have e := C.real_test.2 e
  rw [BitVec.and_self] at e
  exact C.mask_some (by simpa using congrArg BitVec.toNat e)

end Letting

/-- Put an empty cell back whose size is a word. Its first eight boxes, and its shelf, have to be there. -/
def Pool.give (P : Pool bits) (desk a : Word) (n : Word) (h : Can P.bytes.out a 0) (h' : Can P.bytes.out desk n.toNat) : {P' : Pool bits // P'.bytes.out = freed P.bytes.out desk a n.toNat} :=
  have at_ : (n + desk).setWidth bits = BitVec.ofNat bits (desk.toNat + n.toNat) := by
    have := h'.room; have := Nat.pow_le_pow_right (n := 2) (by decide) h'.narrow
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm, Nat.mod_eq_of_lt (a := _ + _) (b := 2 ^ 64) (by omega)]
  let P₁ := P.set a 0 (P.getAt ((n + desk).setWidth bits) (desk.toNat + n.toNat) ⟨at_, by rw [at_, ← h'.at_]; exact h'.row⟩) h
  ⟨P₁.setAt ((n + desk).setWidth bits) (desk.toNat + n.toNat) a ⟨at_, by
    have k := h'.put (v := P.bytes.out.num (desk.toNat + n.toNat)) h
    simp only [P₁, Pool.getAt_eq, Pool.set_bytes, Erased.out_mk]
    rw [at_, ← h'.at_]; exact k.row⟩, by simp [P₁, freed]⟩

/-- The number at `s + o + 8n`, for a word `n`. -/
def Pool.next (P : @& Pool bits) (s n : Word) (o : Nat) (h : Can P.bytes.out s (o + 8 * n.toNat)) : Word :=
  P.getAt ((n * 8 + s).setWidth bits + BitVec.ofNat bits o) (s.toNat + (o + 8 * n.toNat)) (by
    have := h.room; have := Nat.pow_le_pow_right (n := 2) (by decide) h.narrow
    have at_ : (n * 8 + s).setWidth bits + BitVec.ofNat bits o = BitVec.ofNat bits (s.toNat + (o + 8 * n.toNat)) := by
      have e : (n * 8 + s).toNat = s.toNat + 8 * n.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (a := n.toNat * 8) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [box_at h.narrow (by omega), e]; congr 1; omega
    exact ⟨at_, by rw [at_, ← h.at_]; exact h.row⟩)
theorem Pool.next_eq (P : Pool bits) (s n : Word) (o : Nat) (h : Can P.bytes.out s (o + 8 * n.toNat)) : P.next s n o h = P.bytes.out.num (s.toNat + (o + 8 * n.toNat)) := P.getAt_eq ..

/-- What the loop promises: at least `l` boxes that nobody has ever used are still there. -/
structure Went (C : Counts L) (desk : Word) (l : Nat) (R : List Holder) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out R
  left : l ≤ P'.bytes.out.left desk

/-! ### Where on the desk

A small block's place is its size. For a big one, it depends on which power of 2 it is, so there's a loop that finds out. -/

/-- **Math:** slotFrom(2ᵏ, s) = s + 8 · (k − 12) for 12 ≤ k < 64

**English:** halve it until it's 4096, and count.

**Goal:** Lean's functions let go of large values too. This finds the place on the desk for them without a table, with a few instructions for each time that the size doubles.

**Ways:**
- `n < 8192`: it's the first place for large pieces.
  Why: that one is for everything from 4096 up to there.
- `else`: halve the size and go one place further on.
  Why: each place is for sizes twice as large as the one before. `s` holds the place so far.

**Proof:** the claim that the function has already. It says how much stack the code may use, and for functions that make values how much room.
- `slotFrom.code`: count the bytes.
  Why: the machine code is a list in Lean. A small function goes through it one by one and says if it's that long. Lean runs it.
- `slotFrom.compiled`: take the other numbers from the claim.
  Why: the claim already says that the code is right with so much stack. `f.cost` has the same number. So it's the same claim once more, with the number from `f.cost` in it.

There's no estimate in it. If the code gets longer or needs more, `compile_def` makes other numbers, and the build compares those with the ones that we wrote down in `costs.txt`. -/
def slotFrom (n s : UInt64) : UInt64 := if _ : n < 8192 then s else slotFrom (n >>> 1) (s.wrappingAdd 8)
termination_by n.toNat
decreasing_by
  have : ¬ n.toNat < 8192 := ‹¬ n < 8192›
  rw [UInt64.toNat_shiftRight]; show n.toNat >>> 1 < _
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem slotFrom_is {k : Nat} : ∀ (j : Nat) (n s : UInt64), n.toNat = 2 ^ (12 + j) → 12 + j < 64 → s.toNat + 8 * j < 2 ^ 64 → (slotFrom n s).toNat = s.toNat + 8 * j
  | 0, n, s, hn, _, _ => by rw [slotFrom, dite_eq_left (show n < 8192 from by show n.toNat < 8192; rw [hn]; decide)]; rfl
  | j + 1, n, s, hn, small, room => by
    have pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have e : 2 ^ (12 + (j + 1)) = 8192 * 2 ^ j := by rw [show 12 + (j + 1) = 13 + j by omega, Nat.pow_add]
    have e' : 2 ^ (12 + j) = 4096 * 2 ^ j := by rw [Nat.pow_add]
    have big : ¬ n < 8192 := by show ¬ n.toNat < 8192; omega
    have half : (n >>> 1).toNat = 2 ^ (12 + j) := by
      rw [UInt64.toNat_shiftRight]; show n.toNat >>> 1 = _
      rw [Nat.shiftRight_eq_div_pow]; omega
    have more : (s.wrappingAdd 8).toNat = s.toNat + 8 := by rw [UInt64.wrappingAdd_eq, UInt64.toNat_add]; show (s.toNat + 8) % 2 ^ 64 = _; omega
    rw [slotFrom, dite_eq_right big, slotFrom_is (k := k) j _ _ half (by omega) (by omega), more]; omega

/-- **Math:** slotOf(n), for a word n

**English:** a value of `n` boxes has a place on the desk where free pieces of that size wait. This says which place. Small sizes have one each, and larger ones share.

**Goal:** Lean makes and lets go of values all the time. To use a free piece again, its size has to turn into a place on the desk, each time and quickly.

**Ways:**
- `n < 3672`: a small size is its own place.
  Why: below 3672 the desk has a place for each size.
- `else`: for larger ones, count how often the size can be halved.
  Why: a place further on is for twice the size.

**Proof:** the machine code, and the list of small steps that the compiler made of the function. Nobody has to believe that the compiler got either of them right. If it didn't, one of the steps below
doesn't work out, and then there's no code.
- `Compile.Pieces.shape`, `Compile.Pieces.is_shape`: the machine code is what the small steps turn into.
  Why: turning the steps into bytes is a function in Lean. So Lean runs it, and compares what comes out with the machine code, byte by byte. It takes a shorter way to the same bytes, and there's a
  proof that they're the same. Where the function calls another one, there's still a gap, and Lean compares where the gaps are too.
- `Compile.Pieces.Linked`, `Compile.Pieces.shape_filled`: each call goes to the right function.
  Why: every function that it needs is there once, further on in the same code. Lean works out where each of them begins, and checks that each gap has the call that goes there.
- `Compile.Pieces.ok`: everything fits.
  Why: there are enough registers, and each jump gets where it has to go. Those are questions with a yes or a no, and Lean works them out.
- `Compile.Takes`: go through the ways that the function can take, one by one.
  Why: at each question, the answer is yes or no. So the proof splits there and does both sides. In the end there's one part for each way through the function, and together they cover everything that
  can come in.
- `Compile.arg_is`, `Compile.word_is`: on each way, the steps work out what the Lean function says.
  Why: Lean opens up the function and the steps, and sees that they say the same. For most of them, both sides are the same once they're worked out. Where there's more to it, like a sum of `Nat`s that
  has to fit in a register, a small theorem closes the gap.
- `Compile.Account`: on each way, there's an account of who may use which memory.
  Why: each load, each store and each call is a line in it. There's a line only where the function has the right to do that.
- `Compile.Pieces.Way.done`: so the code does the right thing on each way.
  Why: one theorem says that for all functions at once. The second proof below goes through it. If the function calls itself at the end, there's another one, and that's the proof under Loops.
- `Compile.Works.returns`: and that's the promise.
  Why: what we have so far is about the path that the machine takes. A last theorem turns it into the promise that every claim makes: call the code, and it comes back with the answer, and the run is
  safe.

The claim holds for everything that can come in. A function that asks for memory or makes new values gets a claim with one more way to end, for when there's no room. -/
@[noinline] def slotWord (n : UInt64) : UInt64 := if n < 3672 then n else slotFrom n 3672

theorem slotWord_is {n : UInt64} (h : IsSize n.toNat) : (slotWord n).toNat = slotOf n.toNat := by
  rcases h with ⟨a, b, c⟩ | ⟨k, a, b, e⟩
  · rw [slotWord, ite_eq_left (show n < 3672 from c), slotOf_small c]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
    have big : ¬ n < 3672 := by have := (IsSize.big a).2; show ¬ n.toNat < 3672; omega
    rw [slotWord, ite_eq_right big, e, slotOf_big a, slotFrom_is (k := 0) j n 3672 e b (by show 3672 + 8 * j < _; omega)]
    show 3672 + _ = 3672 + _; omega

theorem slotWord_at {n : Word} (h : IsSize n.toNat) : (slotWord ⟨n⟩).toBitVec.toNat = slotOf n.toNat := slotWord_is (n := ⟨n⟩) h

/-- The place on the desk for a row, from what its head, its size and its room say. -/
def rowSlot {_bits : Nat} {L : Layout} (C : Counts L) (head size cap : Word) : Word := (slotWord ⟨rowBoxes C head size cap⟩).toBitVec

/-- **The loop.** `w` is the word to let go of, and `s` leads to the cells that are on their way out.

If `w` isn't an address, there's nothing to do for it, and the list says what comes next. If others hold the cell too, it's one less in the count. Otherwise nobody needs the cell. If it has no links or one, it's given
back right away. So is a reference, and what was in it goes next. If it has more, it goes on the list. An array with something in it goes on the list too, and a `ByteArray` or a string has nothing to let go of. -/
def letGoFrom (C : Counts L) (desk w s : Word) (k l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Letting C desk P.bytes.out w s k.out R.out ∧ l.out ≤ P.bytes.out.left desk) : {P' : Pool bits // Went C desk l.out R.out P'} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have real' := C.real_test.1 real
    let head := P.get w C.headAt (h.1.can_head real')
    have hh : head = P.bytes.out.num (w.toNat + C.headAt) := P.get_eq ..
    let n := C.count.get head
    if n1 : n = 1 then
      have n1' : C.count.get (P.bytes.out.num (w.toNat + C.headAt)) = 1 := hh ▸ n1
      if row : C.size.get head = 0 then
        have cans := h.1.can_row real' n1' (hh ▸ row)
        let size := P.get w L.rows.sizeAt cans.2.1
        have hs : size = P.bytes.out.num (w.toNat + L.rows.sizeAt) := P.get_eq ..
        if more : C.tag.get head = BitVec.ofNat 64 C.arrayTag ∧ size ≠ 0 then
          have can := cans.2.2.2 (hh ▸ more.1) (hs ▸ more.2)
          have t := h.1.row_many real' n1' (hh ▸ row) (hh ▸ more.1) (hs ▸ more.2)
          let x := P.get w L.rows.linksAt can
          letGoFrom C desk x w (.mk (k.out - 1)) l R (P.set w L.rows.linksAt s can) (by
            simp only [x, Pool.get_eq]; rw [Pool.set_out, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
        else
          have t := h.1.row_leaf real' n1' (hh ▸ row) (fun tag => Classical.byContradiction fun e => more ⟨hh ▸ tag, hs ▸ e⟩) (Letting.no_address C)
          let cap := P.get w C.roomAt cans.2.2.1
          have hc : cap = P.bytes.out.num (w.toNat + C.roomAt) := P.get_eq ..
          let at_ := rowSlot (_bits := bits) C head size cap
          have ha : at_.toNat = slotOf (rowBoxes C (P.bytes.out.num (w.toNat + C.headAt)) (P.bytes.out.num (w.toNat + L.rows.sizeAt)) (P.bytes.out.num (w.toNat + C.roomAt))).toNat := by rw [← hh, ← hs, ← hc]; exact slotWord_at (by rw [hh, hs, hc]; exact t.1)
          let P' := P.give desk w at_ cans.1 (by rw [ha]; exact h.1.can_desk t.1.spot.2.2.2.1)
          letGoFrom C desk (BitVec.ofNat 64 C.mask) s (.mk (k.out - 1)) l R P'.1 (by
            rw [P'.2, ha, Erased.out_mk]; exact ⟨t.2.2.1, by rw [t.2.2.2]; exact h.2⟩)
      else
      have cell : C.size.get (P.bytes.out.num (w.toNat + C.headAt)) ≠ 0 := hh ▸ row
      let links := C.links.get head
      if l0 : links = 0 then
        have can := h.1.can_give real' n1' cell
        if tag : C.tag.get head = BitVec.ofNat 64 C.refTag then
          have is : C.isRef (P.bytes.out.num (w.toNat + C.headAt)) := hh ▸ ⟨l0, tag⟩
          have t := h.1.ref real' n1' cell is
          let x := P.get w C.linkAt (h.1.can_ref real' n1' cell is)
          let P' := P.give desk w (C.size.get head) can.1 (hh ▸ can.2)
          letGoFrom C desk x s (.mk (k.out - 1)) l R P'.1 (by
            simp only [x, Pool.get_eq]; rw [P'.2, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
        else
        have t := h.1.leaf real' n1' cell (hh ▸ l0) (hh ▸ tag) (Letting.no_address C)
        let P' := P.give desk w (C.size.get head) can.1 (hh ▸ can.2)
        letGoFrom C desk (BitVec.ofNat 64 C.mask) s (.mk (k.out - 1)) l R P'.1 (by
          rw [P'.2, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else if l1 : links = 1 then
        have can := h.1.can_give real' n1' cell
        have t := h.1.one real' n1' cell (hh ▸ l1)
        let x := P.get w C.linkAt (h.1.can_link real' n1' cell (hh ▸ l0))
        let P' := P.give desk w (C.size.get head) can.1 (hh ▸ can.2)
        letGoFrom C desk x s (.mk (k.out - 1)) l R P'.1 (by
          simp only [x, Pool.get_eq]; rw [P'.2, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else
        have can := h.1.can_link real' n1' cell (hh ▸ l0)
        have t := h.1.many real' n1' cell (hh ▸ l0) (hh ▸ l1)
        let x := P.get w C.linkAt can
        letGoFrom C desk x w (.mk (k.out - 1)) l R (P.set w C.linkAt s can) (by
          simp only [x, Pool.get_eq]; rw [Pool.set_out, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
    else if n0 : n = 0 then
      have t := h.1.skip real' (hh ▸ n0) (Letting.no_address C)
      letGoFrom C desk (BitVec.ofNat 64 C.mask) s (.mk (k.out - 1)) l R P (by rw [Erased.out_mk]; exact ⟨t.2, h.2⟩)
    else
      have t := h.1.less real' (hh ▸ n0) (hh ▸ n1) (Letting.no_address C)
      letGoFrom C desk (BitVec.ofNat 64 C.mask) s (.mk (k.out - 1)) l R (P.set w C.headAt (head - C.one) (h.1.can_head real')) (by
        rw [Pool.set_out, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
  else
    have no := fun e => real (C.real_test.2 e)
    if ne : s = 0 then ⟨P, (ne ▸ h.1).done no, h.2⟩ else
      let head := P.get s C.headAt (h.1.can_first_head no ne)
      have hh : head = P.bytes.out.num (s.toNat + C.headAt) := P.get_eq ..
      if row : C.size.get head = 0 then
        have cans := h.1.can_first_row no ne (hh ▸ row)
        let size := P.get s L.rows.sizeAt cans.2.1
        have hs : size = P.bytes.out.num (s.toNat + L.rows.sizeAt) := P.get_eq ..
        if all : size = 1 then
          have t := h.1.row_last no ne (hh ▸ row) (hs ▸ all) (Letting.no_address C)
          have says := h.1.row_says no ne (hh ▸ row)
          let below := P.get s L.rows.linksAt cans.2.2.2.1
          let cap := P.get s C.roomAt cans.2.2.1
          have hc : cap = P.bytes.out.num (s.toNat + C.roomAt) := P.get_eq ..
          let at_ := (slotWord ⟨cap * 8 + BitVec.ofNat 64 L.rows.linksAt⟩).toBitVec
          have ha : at_.toNat = slotOf (P.bytes.out.num (s.toNat + C.roomAt) * 8 + BitVec.ofNat 64 L.rows.linksAt).toNat := by rw [← hc]; exact slotWord_at (by rw [hc]; exact says.2.1)
          let P' := P.give desk s at_ cans.1 (by rw [ha]; exact h.1.can_desk says.2.1.spot.2.2.2.1)
          letGoFrom C desk (BitVec.ofNat 64 C.mask) below (.mk (k.out - 1)) l R P'.1 (by
            simp only [below, Pool.get_eq]; rw [P'.2, ha, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
        else
          have t := h.1.row_next no ne (hh ▸ row) (hs ▸ all)
          let i := size - 1
          let x := P.next s i L.rows.linksAt (by simp only [i, hs]; exact cans.2.2.2.2)
          letGoFrom C desk x s (.mk (k.out - 1)) l R (P.set s L.rows.sizeAt i cans.2.1) (by
            simp only [x, i, Pool.next_eq]; rw [Pool.set_out, hs, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else
      have cell : C.size.get (P.bytes.out.num (s.toNat + C.headAt)) ≠ 0 := hh ▸ row
      have can := h.1.can_first no ne cell
      let n := C.count.get head
      if all : n + 1 = C.links.get head then
        have t := h.1.pop_last no ne cell (hh ▸ all)
        let below := P.get s C.linkAt can.1
        let P' := P.give desk s (C.size.get head) can.2.1 (hh ▸ can.2.2.1)
        have next := h.1.next_there no ne cell
        let x := P'.1.next s n C.linkAt (by rw [P'.2]; simp only [n, hh]; exact next.1)
        letGoFrom C desk x below (.mk (k.out - 1)) l R P'.1 (by
          simp only [x, below, n, Pool.get_eq, Pool.next_eq]; rw [P'.2, hh, Erased.out_mk, next.2]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else
        have t := h.1.pop_next no ne cell (hh ▸ all)
        let x := P.next s n C.linkAt (by simp only [n, hh]; exact can.2.2.2)
        letGoFrom C desk x s (.mk (k.out - 1)) l R (P.set s C.headAt (head + C.one) (h.1.can_first_head no ne)) (by
          simp only [x, n, Pool.next_eq]; rw [Pool.set_out, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
termination_by k.out
decreasing_by all_goals (rw [Erased.out_mk]; first | (have := t.1; omega) | (have := t.2.1; omega))

/-- **Math:** the pool after letGo(w) is what's left of it without the holder of w

**English:** when you let go of a value, all of it that nobody else has goes back to the pool. Nobody else notices, however deep the value is, and it takes no extra memory.

**Goal:** Lean frees memory exactly like that, by counting who holds each value. Compiled Lean can only run for hours if every cell comes back, and only once.

**Proof:** a pool that's in order. That means that each cell says how many hold it and the number is right, and that each box of the pool belongs to exactly one thing: a cell, a free cell, or the part
that was never used.
- `Loose`: the code is a loop. Say what's true each time around.
  Why: there's one word to let go of next, and a list of cells on their way out. All the counts are right, if you count the word and the links that are still to do. And everybody else still has what
  they had.
- `Fine.loose`: at the start, that's true.
  Why: the word is the value that you let go of, and the list is empty.
- `Letting.no_address`: if the word isn't an address, there's nothing to do for it.
  Why: it's a small number or a name, and it's all in the word. So the list says what's next.
- `Letting.less`: if others hold the cell too, its count goes down by one.
  Why: the count was right with you in it. You're gone, so now it's right again. The others still have the cell, and nothing in it changed.
- `Loose.last`: if you were the last one, nobody needs the cell.
  Why: its count was 1, and counts are right. So there's no link to it and nobody has it. It comes off the books, and now its own links are what's left to let go of.
- `ToDo`: the list of what's still to do is in those cells.
  Why: nobody else has such a cell, so its first link can say which cell comes next, and its count can say how far along it is. That's why there's no extra memory.
- `toLetGo`: it comes to an end.
  Why: count the links in all cells, the links still to do and the cells on their way out. Each time around, that sum gets smaller.
- `Letting.done`: at the end, the pool is in order again.
  Why: nothing's in hand and the list is empty. So what's true each time around now says just that: all counts are right, no box is lost, and none was given back twice.

All of that is about a Lean function. `compile_def` made its machine code and this claim about it. Each function that you compile calls that code by itself, at the place where it doesn't need a value
any more. -/
def letGo (C : Counts L) (desk w : Word) (m : Erased Made) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ l.out ≤ P.bytes.out.left desk) : {P' : Pool bits // Went C desk l.out R.out P'} :=
  letGoFrom C desk w 0 (.mk (toLetGo C h.1.loose.choose w [])) l R P (by rw [Erased.out_mk]; exact ⟨⟨_, _, h.1.loose.choose_spec, Nat.le_refl _⟩, h.2⟩)

end LeanLean
