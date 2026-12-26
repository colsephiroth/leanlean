import LeanLean.Pool

/-! # Layer 5: one holder more, and one less

Sharing a value is one more in the count of its first cell. Letting go is one less. If that was the last holder, the cell is given back, and with it goes one holder of everything that it links to. That can
be a whole tree, and this file has the loop that goes through all of it without any memory of its own: a cell that's on its way out has room for the list of what's still to do. -/

namespace LeanLean

-- This is a part of the compiler. A default that nobody asked for can only end in an error here, because Lean checks every proof that comes out.
set_option linter.panic false

variable {bits : Nat} {L : Layout} {C : Counts L} {desk : Word} {c d : Piece bits} {R : List Holder} {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {o : Obj}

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

/-- **Math:** link i is at linkAt + 8i, inside the cell and off its head

**English:** where a cell's links are, for whoever doesn't know its type. -/
theorem Shown.link (s : Shown C c o) (narrow : bits ≤ 64) (room : o.at_.toNat + L.room o.kinds ≤ 2 ^ bits) {i : Nat} (hi : i < o.links.length) :
    c.num (o.at_.toNat + (C.linkAt + 8 * i)) = o.links[i] ∧ C.linkAt + 8 * i + 8 ≤ L.room o.kinds ∧ (C.headAt + 8 ≤ C.linkAt + 8 * i ∨ C.linkAt + 8 * i + 8 ≤ C.headAt) := by
  obtain ⟨k, at_, n⟩ := link_index o.parts i hi
  have kind : o.kinds[k]? = some .linked := by rw [Obj.kinds, List.getElem?_map, at_]; rfl
  have e := C.link_at o.kinds k s.small kind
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
  exact Compile.number_is (by omega) fun x v hv => s.parts x v (h x v hv)

/-- The boxes of a cell are there. -/
theorem Good.can_cell (g : Good C desk c M free rooms lo hi) (m : o ∈ M) {i : Nat} (h : i + 8 ≤ L.room o.kinds) : Can c o.at_ i := by
  have := g.cell_in m
  exact ⟨g.narrow, by omega, fun y hy => g.cell_has m (by simp only [Tile.Has, Obj.tile] at *; omega)⟩
theorem Good.can_head (g : Good C desk c M free rooms lo hi) (m : o ∈ M) : Can c o.at_ C.headAt :=
  g.can_cell m (by have := C.head_inside o.kinds; have := L.size_le_room o.kinds; omega)

/-- **Is this word an address?** The bits of the mask say so. -/
theorem Counts.real_test (C : Counts L) {w : Word} : w &&& BitVec.ofNat 64 C.mask = 0 ↔ L.real w := (C.real_iff w).symm

/-- What somebody holds, taken apart: if it's an address, then there's a cell. -/
theorem Fine.cell {w : Word} {m : Made} (h : Fine C desk c (.value w m :: R)) (real : L.real w) :
    ∃ (o : Obj) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat), o.at_ = w ∧ Good C desk c (o :: M) free (R.flatMap Holder.rooms) lo hi ∧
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
  good  : Good C desk c M free (R.flatMap Holder.rooms) lo hi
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

/-- How many boxes a pool gives to the first cell of this value. -/
def Made.room (L : Layout) : Made → Nat
  | .cell _ ps => L.room (ps.map Part.kind)
  | .number s _ => L.room [.inside s]
  | _ => 0

variable {S S' : List (Word × Made)} {w : Word} {m : Made}

namespace SeenAt

/-- The cell of something in `S`, in front of the others. -/
theorem cell (h : SeenAt C desk c R S M free lo hi) (s : (w, m) ∈ S) (real : L.real w) : ∃ (o : Obj) (M' : List Obj), o.at_ = w ∧ SeenAt C desk c R S (o :: M') free lo hi ∧ Is L (o :: M') w m := by
  obtain ⟨o, M', e, p⟩ := h.right.find ((h.seen _ s).2 real)
  exact ⟨o, M', e, ⟨h.good.perm p (.refl _), h.right.perm p, fun x n k => (h.vals x n k).grow (.perm p), fun q k => ⟨(h.seen q k).1.grow (.perm p), fun r => (p.map _).mem_iff.1 ((h.seen q k).2 r)⟩⟩, (h.seen _ s).1.grow (.perm p)⟩

/-- Change the count, and with it who holds the cell. Nothing else changes. -/
theorem recount {R' : List Holder} {k : Option Nat} (h : SeenAt C desk c R S (o :: M) free lo hi) (is : Is L (o :: M) o.at_ m) (sub : ∀ h ∈ R', h ∈ Holder.value o.at_ m :: R)
    (rooms : R'.flatMap Holder.rooms = R.flatMap Holder.rooms) (most : ∀ n, k = some n → n ≤ C.most)
    (own : ∀ n, k = some n → 0 < n ∧ n = uses (o :: M) o.at_ + (R'.flatMap Holder.words).count o.at_) (rest : ∀ b, b ≠ o.at_ → (R'.flatMap Holder.words).count b = (R.flatMap Holder.words).count b) :
    Seen C desk (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag o.links.length (L.room o.kinds) (k.getD 0))) R' S ∧
      (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag o.links.length (L.room o.kinds) (k.getD 0))).left desk = c.left desk := by
  have g' := h.good.recount most
  refine ⟨⟨_, free, lo, hi, by rw [rooms]; exact g', h.right.recounted own rest, fun v n k => ?_, fun p k => ⟨(h.seen p k).1.grow LeanLean.recount, (h.seen p k).2⟩⟩, g'.left.trans h.good.left.symm⟩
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
theorem Good.slots (g : Good C desk c M free rooms lo hi) (r : Right L M (R.flatMap Holder.words)) (mem : o ∈ M) (is : Is L M o.at_ m) :
    L.room o.kinds = m.room L ∧ (o.links = (m.slots L).map fun s => c.num (o.at_.toNat + s.1)) ∧ (∀ i (h : i < (m.slots L).length), (m.slots L)[i].1 = C.linkAt + 8 * i) ∧
      (∀ s ∈ m.slots L, s.1 + 8 ≤ L.room o.kinds ∧ (s.1 + 8 ≤ C.headAt ∨ C.headAt + 8 ≤ s.1) ∧ Is L M (c.num (o.at_.toNat + s.1)) s.2) := by
  have sh := g.shown o mem
  have bound := g.cell_in mem
  obtain ⟨w, hw⟩ : ∃ w, w = o.at_ := ⟨_, rfl⟩
  rw [← hw] at is; have hw := hw.symm
  cases is with
  | number i is _ word => exact absurd (hw ▸ r.real o mem) (word ▸ C.alone_unreal _ i _ is ‹_›)
  | nat small word => exact absurd (hw ▸ r.real o mem) (word ▸ C.nat_unreal _ small)
  | bare i small word => exact absurd (hw ▸ r.real o mem) (word ▸ L.bare_unreal i small)
  | boxed o' mem' is at_' tag parts =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    exact ⟨by rw [Obj.kinds, parts]; rfl, by rw [Obj.links, parts]; rfl, nofun, nofun⟩
  | @cell _ i ps o' mem' some_ at_' tag words parts links =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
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
      exact Compile.number_is (by omega) fun x v hv => sh.parts x v (h x v hv)
    refine ⟨by rw [kinds]; rfl, ?_, fun k h => ?_, fun s h => ?_⟩
    · rw [Obj.links, parts]
      exact slot_words L _ (fun n => c.num (o.at_.toNat + n)) ps words 0 fun j m h => by rw [Nat.zero_add]; exact (there j m h).1
    · have := slot_order C (ps.map Part.kind) (kinds ▸ sh.small) ps 0 rfl k h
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
    | boxed => cases hs
    | number => cases hs
    | nat => cases hs
    | bare => cases hs
  obtain ⟨o, hm, rfl⟩ := mem'
  have k := g.slots r hm is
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

theorem share_most (h : Seen C desk c R [(w, m)]) (real : L.real w) (full : C.count.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 C.most) :
    Fine C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put C.most)) (.value w m :: R) ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put C.most)).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, h⟩ := h
  obtain ⟨o, M', rfl, h, is⟩ := h.cell (.head _) real
  have s := h.good.shown o (.head _)
  have z := (s.says C.most_pos (Nat.le_refl _)).1 full
  have f := s.fit; rw [z] at f
  have := h.recount (R' := .value o.at_ m :: R) (k := none) is (fun _ h => h) rfl nofun nofun fun b hb => List.count_cons_of_ne (l := R.flatMap Holder.words) hb.symm
  rw [show c.num (o.at_.toNat + C.headAt) - C.count.put C.most = C.head o.tag o.links.length (L.room o.kinds) ((none : Option Nat).getD 0) by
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
    have f' : C.Fit o.tag o.links.length (L.room o.kinds) (n + 1) := ⟨f.tag, f.links, f.size, by have := C.most_fits; omega⟩
    have := h.recount (R' := .value o.at_ m :: R) (k := some (n + 1)) is (fun _ h => h) rfl (by rintro _ ⟨⟩; omega)
      (by rintro _ ⟨⟩; refine ⟨by omega, ?_⟩; show _ = _ + (o.at_ :: R.flatMap Holder.words).count _; rw [List.count_cons_self]; omega)
      fun b hb => List.count_cons_of_ne (l := R.flatMap Holder.words) hb.symm
    rw [show c.num (o.at_.toNat + C.headAt) + C.one = C.head o.tag o.links.length (L.room o.kinds) ((some (n + 1)).getD 0) by
      rw [s.head, e]; exact Counts.head_more f f']
    exact ⟨let ⟨M, free, lo, hi, h⟩ := this.1; ⟨M, free, lo, hi, h.good, h.right, h.vals⟩, this.2⟩

end Seen

/-- What `share` promises. The only eight boxes that can change are the ones with the count. -/
structure Shared (C : Counts L) (desk : Word) (P : Pool bits) (w : Word) (R : List Holder) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out R
  left : P'.bytes.out.left desk = P.bytes.out.left desk
  only : P'.bytes.out = P.bytes.out ∨ L.real w ∧ ∃ v, P'.bytes.out = P.bytes.out.putNum (BitVec.ofNat bits (w.toNat + C.headAt)) v

/-- **Share a value** that you hold, or that you can look at: one holder more. A cell with too many holders to count stays for good. -/
def share (C : Counts L) (desk w : Word) (m : Erased Made) (R : Erased (List Holder)) (P : Pool bits) (h : Seen C desk P.bytes.out R.out [(w, m.out)]) :
    {P' : Pool bits // Shared C desk P w (.value w m.out :: R.out) P'} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have can := h.can_head (C.real_test.1 real)
    let head := P.get w C.headAt can
    let n := C.count.get head
    if none_ : n = 0 then ⟨P, h.share_none (C.real_test.1 real) (by simpa [n, head] using none_), rfl, .inl rfl⟩
    else if full : n = BitVec.ofNat 64 C.most then ⟨P.set w C.headAt (head - C.count.put C.most) can, by
      have := h.share_most (C.real_test.1 real) (by simpa [n, head] using full)
      simp only [head, Pool.get_eq]
      exact ⟨by rw [Pool.set_out]; exact this.1, by rw [Pool.set_out]; exact this.2, .inr ⟨C.real_test.1 real, _, Pool.set_out ..⟩⟩⟩
    else ⟨P.set w C.headAt (head + C.one) can, by
      have := h.share_more (C.real_test.1 real) (by simpa [n, head] using none_) (by simpa [n, head] using full)
      simp only [head, Pool.get_eq]
      exact ⟨by rw [Pool.set_out]; exact this.1, by rw [Pool.set_out]; exact this.2, .inr ⟨C.real_test.1 real, _, Pool.set_out ..⟩⟩⟩
  else ⟨P, h.share_number (fun e => real (C.real_test.2 e)), rfl, .inl rfl⟩

/-! ## Letting go

Cell after cell, with a list of what's still to do. The list needs no memory of its own, because it's in the cells that are on their way out. Nobody else has such a cell, so its first link can say which cell
on its way out comes next, and its count can say which of its links is the next one to let go of. -/

/-- A cell that's on its way out, and which of its links comes next. -/
structure Going where
  o    : Obj
  next : Nat

namespace Going
def room (L : Layout) (g : Going) : Word × Nat := (g.o.at_, L.room g.o.kinds)
def words (g : Going) : List Word := g.o.links.drop g.next
end Going

/-- **English:** what a cell on its way out has in it. `below` is the next one of those. -/
structure Going.Shown (C : Counts L) (c : Piece bits) (g : Going) (below : Word) : Prop where
  head  : c.num (g.o.at_.toNat + C.headAt) = C.head g.o.tag g.o.links.length (L.room g.o.kinds) g.next
  fit   : C.Fit g.o.tag g.o.links.length (L.room g.o.kinds) g.next
  first : c.num (g.o.at_.toNat + C.linkAt) = below
  rest  : ∀ i (h : i < g.o.links.length), g.next ≤ i → c.num (g.o.at_.toNat + (C.linkAt + 8 * i)) = g.o.links[i]
  spots : ∀ i, i < g.o.links.length → C.linkAt + 8 * i + 8 ≤ L.room g.o.kinds ∧ (C.headAt + 8 ≤ C.linkAt + 8 * i ∨ C.linkAt + 8 * i + 8 ≤ C.headAt)
  pos   : 1 ≤ g.next
  more  : g.next < g.o.links.length
  heads : C.headAt + 8 ≤ L.room g.o.kinds
  size  : 16 ≤ L.room g.o.kinds ∧ L.room g.o.kinds < deskSize
  there : g.o.at_ ≠ 0

/-- They're linked, one after the other, from `s` on. -/
def ToDo (C : Counts L) (c : Piece bits) : Word → List Going → Prop
  | s, [] => s = 0
  | s, g :: D => s = g.o.at_ ∧ ∃ below, g.Shown C c below ∧ ToDo C c below D

theorem Going.Shown.same {g : Going} {below : Word} (h : g.Shown C c below) (fits : g.o.at_.toNat + L.room g.o.kinds ≤ 2 ^ bits) (e : ∀ y, (place (g.room L)).Has y → d y = c y) : g.Shown C d below := by
  have near (i : Nat) (hi : i + 8 ≤ L.room g.o.kinds) : d.num (g.o.at_.toNat + i) = c.num (g.o.at_.toNat + i) :=
    Piece.num_same (by omega) fun y hy => e y (by simp only [Tile.Has, Going.room] at *; omega)
  refine ⟨(near _ h.heads).trans h.head, h.fit, (near _ ?_).trans h.first, fun i hi n => (near _ (h.spots i hi).1).trans (h.rest i hi n), h.spots, h.pos, h.more, h.heads, h.size, h.there⟩
  have := h.more; exact (h.spots 0 (by omega)).1

theorem ToDo.same {D : List Going} (e : ∀ g ∈ D, ∀ y, (place (g.room L)).Has y → d y = c y) (fits : ∀ g ∈ D, g.o.at_.toNat + L.room g.o.kinds ≤ 2 ^ bits) : ∀ {s : Word}, ToDo C c s D → ToDo C d s D := by
  induction D with
  | nil => exact id
  | cons g D ih => exact fun ⟨a, b, h, r⟩ => ⟨a, b, h.same (fits g (.head _)) (e g (.head _)), ih (fun f m => e f (.tail _ m)) (fun f m => fits f (.tail _ m)) r⟩

/-- **What's true each time around the loop.** `w` is what to let go of next, and `D` are the cells on their way out. Every link in them that wasn't let go of yet still has its holder. -/
def Loose (C : Counts L) (desk : Word) (c : Piece bits) (M : List Obj) (w s : Word) (D : List Going) (R : List Holder) : Prop :=
  (∃ free lo hi, Good C desk c M free (D.map (Going.room L) ++ R.flatMap Holder.rooms) lo hi) ∧ Right L M (w :: (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
    (∀ v n, .value v n ∈ R → Is L M v n) ∧ ToDo C c s D

/-- **Math:** 2 · (all links in M) + 2 · (all links that are still to do) + 1 if w is an address

**English:** what gets smaller each time. -/
noncomputable def toLetGo (C : Counts L) (M : List Obj) (w : Word) (D : List Going) : Nat :=
  2 * (M.map fun o => o.links.length).sum + 2 * (D.flatMap Going.words).length + if w &&& BitVec.ofNat 64 C.mask = 0 then 1 else 0

/-- Nothing's in hand at first, and nothing's on its way out. -/
theorem Fine.loose {w : Word} {m : Made} (h : Fine C desk c (.value w m :: R)) : ∃ M, Loose C desk c M w 0 [] R := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  exact ⟨M, ⟨free, lo, hi, g⟩, r, fun x n k => v x n (.tail _ k), rfl⟩

namespace Loose
variable {w s z : Word} {D : List Going}

theorem fits (h : Loose C desk c M w s D R) : ∀ g ∈ D, g.o.at_.toNat + L.room g.o.kinds ≤ 2 ^ bits := fun g m => by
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

/-! Which boxes a step leaves alone. -/

theorem _root_.LeanLean.Good.first_apart {f : Word × Nat} (g : Good C desk c M free (f :: rooms) lo hi) :
    Tile.Apart (desk.toNat, deskSize) (place f) ∧ ∀ e ∈ rooms, Tile.Apart (place f) (place e) ∧ Tile.Apart (desk.toNat, deskSize) (place e) := by
  obtain ⟨⟨_, _, a, _⟩, _, _, r, _⟩ := Good.apart_iff.1 g.tiled.apart
  rw [List.map_cons, List.pairwise_cons] at r
  exact ⟨a _ (.head _), fun e h => ⟨r.1 _ (List.mem_map_of_mem h), a _ (.tail _ h)⟩⟩

/-- The memory after an empty cell was put back. -/
noncomputable def _root_.LeanLean.freed (c : Piece bits) (desk a : Word) (n : Nat) : Piece bits := (c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + n))).putNum (BitVec.ofNat bits (desk.toNat + n)) a

theorem freed_same {a : Word} {n : Nat} (g : Good C desk c M free ((a, n) :: rooms) lo hi) (n16 : 16 ≤ n) (nd : n < deskSize) {e : Word × Nat} (he : e ∈ rooms) (y : Address bits) (hy : (place e).Has y) :
    freed c desk a n y = c y := by
  have ds : deskSize = 4096 := rfl
  have ⟨_, k⟩ := g.first_apart; have ⟨x, z⟩ := k e he
  have := g.desk_in; have := g.room_in (.head _); have n8 := this.2.2.1
  have l : n + 8 ≤ deskSize := by simp only at *; omega
  simp only [Tile.Has, Tile.Apart] at *
  rw [freed, Piece.putNum_other (by omega) (by simp only [Tile.Has]; omega), Piece.putNum_other (by omega) (by simp only [Tile.Has]; omega)]

/-- Give back the first empty cell in hand. The others stay as they are. -/
theorem _root_.LeanLean.Good.give {a : Word} {n : Nat} (g : Good C desk c M free ((a, n) :: rooms) lo hi) (n16 : 16 ≤ n) (nd : n < deskSize) :
    Good C desk (freed c desk a n) M ((a, n) :: free) rooms lo hi ∧ (freed c desk a n).left desk = c.left desk :=
  ⟨g.push n16 nd, (g.push n16 nd).left.trans g.left.symm⟩

theorem _root_.LeanLean.Good.fits (g : Good C desk c M free rooms lo hi) {D : List Going} (sub : ∀ e ∈ D, e.room L ∈ rooms) : ∀ g ∈ D, g.o.at_.toNat + L.room g.o.kinds ≤ 2 ^ bits := fun e m => by
  have := g.room_in (sub e m); simp only [Going.room] at this; omega

/-- What it says about a cell of ours that's on its last holder: it's off the books, and here's what was in it. -/
theorem last (h : Loose C desk c M w s D R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    ∃ (o : Obj) (M' : List Obj) (free : List (Word × Nat)) (lo hi : Nat), o.at_ = w ∧ M.Perm (o :: M') ∧ Shown C c o ∧ o.count = some 1 ∧
      Good C desk c M' free ((w, L.room o.kinds) :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi ∧
      Right L M' (o.links ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧ (∀ v n, .value v n ∈ R → Is L M' v n) ∧ ToDo C c s D ∧
      ∀ i (hi : i < o.links.length), c.num (w.toNat + (C.linkAt + 8 * i)) = o.links[i] ∧ C.linkAt + 8 * i + 8 ≤ L.room o.kinds ∧
        (C.headAt + 8 ≤ C.linkAt + 8 * i ∨ C.linkAt + 8 * i + 8 ≤ C.headAt) := by
  obtain ⟨⟨free, lo, hi, g⟩, r, v, t⟩ := h
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  have g := g.perm p (.refl _); have r := r.perm p
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  refine ⟨o, M', free, lo, hi, rfl, p, sh, one, g.gone, gone, fun x n k => ?_, t, fun i h => sh.link g.narrow (by have := g.cell_in (.head _); omega) h⟩
  refine ((v x n k).grow (.perm p)).keep r.once (.tail o) gone.closed r.real fun e => gone.holds ?_ e
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, k, .head _⟩))

end Loose

/-- `Loose` for some cells, with at most `k` more to do. -/
def Letting (C : Counts L) (desk : Word) (c : Piece bits) (w s : Word) (k : Nat) (R : List Holder) : Prop := ∃ M D, Loose C desk c M w s D R ∧ toLetGo C M w D ≤ k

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
    have f' : C.Fit o.tag o.links.length (L.room o.kinds) n := ⟨f.tag, f.links, f.size, by have := f.count; simp only [Option.getD_some] at this; omega⟩
    have g' := g.recount (k := some n) (by rintro _ ⟨⟩; omega)
    have hd : c.num (o.at_.toNat + C.headAt) - C.one = C.head o.tag o.links.length (L.room o.kinds) ((some n).getD 0) := by rw [sh.head, e]; exact Counts.head_less f' f
    rw [hd]
    have cell := g.cell_in (.head _)
    refine ⟨by omega, ⟨_, D, ⟨⟨free, lo, hi, g'⟩, (Right.number hz).2 (r.recounted (by rintro _ ⟨⟩; omega) fun b hb => (List.count_cons_of_ne hb.symm).symm), fun x m h => ((v x m h).grow (.perm p)).grow recount,
      t.same (fun e he y hy => ?_) (g.fits fun e he => List.mem_append_left _ (List.mem_map_of_mem he))⟩, ?_⟩, g'.left.trans g.left.symm⟩
    · obtain ⟨-, -, -, -, -, rm, -⟩ := Good.apart_iff.1 g.tiled.apart
      have := rm _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) he)) o (.head _)
      have := C.head_inside o.kinds; have := L.size_le_room o.kinds
      exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart, Obj.tile] at *; omega)
    · have := (p.map fun o => o.links.length).sum_nat
      rw [toLetGo, real_none C hz]
      simp only [List.map_cons, List.sum_cons] at this ⊢
      rw [show ({ o with count := some n } : Obj).links = o.links from rfl]; omega

/-- What a cell's head says about how many links it has, and how many boxes. -/
theorem _root_.LeanLean.Shown.links_is (s : Shown C c o) : C.links.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 o.links.length := by rw [s.head]; exact Counts.get_links s.fit
theorem _root_.LeanLean.Shown.size_is (s : Shown C c o) : C.size.get (c.num (o.at_.toNat + C.headAt)) = BitVec.ofNat 64 (L.room o.kinds) := by rw [s.head]; exact Counts.get_size s.fit
private theorem small_links (C : Counts L) {n : Nat} (h : n < 2 ^ C.links.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.links.fits; omega))
private theorem small_size (C : Counts L) {n : Nat} (h : n < 2 ^ C.size.width) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := C.size.fits; omega))
private theorem word_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A cell without links, and nobody has it any more: give it back. -/
theorem leaf (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (l0 : C.links.get (c.num (w.toNat + C.headAt)) = 0) (hz : ¬ L.real z) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) z s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, -, g, r, v, t, -⟩ := h.last real n1
  have size := small_size C sh.fit.size
  rw [sh.links_is] at l0
  have l0 := (same_count (small_links C sh.fit.links) (m := 0) (by decide)).1 l0
  have none_ := List.eq_nil_of_length_eq_zero l0
  rw [sh.size_is, word_small size]
  have big : 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
  obtain ⟨g', left⟩ := g.give big sh.top
  refine ⟨by omega, ⟨M', D, ⟨⟨_, lo, hi, g'⟩, (Right.number hz).2 (by simpa [none_] using r), v,
    t.same (fun e he => Loose.freed_same g big sh.top (List.mem_append_left _ (List.mem_map_of_mem he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := (p.map fun o => o.links.length).sum_nat
  rw [toLetGo, real_none C hz]; simp only [List.map_cons, List.sum_cons] at this; omega

/-- A cell with one link: give the cell back, and go on with what it links to. -/
theorem one (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (l1 : C.links.get (c.num (w.toNat + C.headAt)) = 1) :
    0 < k ∧ Letting C desk (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat) (c.num (w.toNat + C.linkAt)) s (k - 1) R ∧
      (freed c desk w (C.size.get (c.num (w.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, -, g, r, v, t, ls⟩ := h.last real n1
  have size := small_size C sh.fit.size
  rw [sh.links_is] at l1
  have l1 := (same_count (small_links C sh.fit.links) (m := 1) (by decide)).1 l1
  obtain ⟨x, one_⟩ := List.length_eq_one_iff.1 l1
  have hx := (ls 0 (by omega)).1
  simp only [Nat.mul_zero, Nat.add_zero, one_, List.getElem_cons_zero] at hx
  rw [sh.size_is, word_small size, hx]
  have big : 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
  obtain ⟨g', left⟩ := g.give big sh.top
  refine ⟨by omega, ⟨M', D, ⟨⟨_, lo, hi, g'⟩, by simpa [one_] using r, v,
    t.same (fun e he => Loose.freed_same g big sh.top (List.mem_append_left _ (List.mem_map_of_mem he))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := (p.map fun o => o.links.length).sum_nat
  have := real_le C x
  rw [toLetGo]; simp only [List.map_cons, List.sum_cons] at *; omega

/-- A cell with more links: it goes on the list of what's still to do, and its first link goes first. -/
theorem many (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (l0 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 0)
    (l1 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 1) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (w.toNat + C.linkAt)) s) (c.num (w.toNat + C.linkAt)) w (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (w.toNat + C.linkAt)) s).left desk = c.left desk := by
  obtain ⟨M, D, h, le⟩ := h
  rw [toLetGo, real_one C real] at le
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t, ls⟩ := h.last real n1
  have fit := sh.fit; rw [c1] at fit
  rw [sh.links_is] at l0 l1
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  have l1 : o.links.length ≠ 1 := fun h => l1 (by rw [h]; rfl)
  have h0 := ls 0 (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  obtain ⟨hx, in0, ap0⟩ := h0
  have big : 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
  have rin := g.room_in (.head _); simp only at rin
  have hin := C.head_inside o.kinds; have hle := L.size_le_room o.kinds
  have split : o.links = o.links[0] :: o.links.drop 1 := by simpa using List.drop_eq_getElem_cons (l := o.links) (i := 0) (by omega)
  rw [hx]
  have g' := g.scribble (d := c.putNum (BitVec.ofNat bits (o.at_.toNat + C.linkAt)) s) (.head _)
    (fun y hy => Piece.putNum_other (by omega) fun h => hy (by simp only [Tile.Has] at *; omega))
    (Piece.has_putNum (by omega) fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega))
  have other (i : Nat) (hi : i + 8 ≤ L.room o.kinds) (off : i + 8 ≤ C.linkAt ∨ C.linkAt + 8 ≤ i) :
      (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.linkAt)) s).num (o.at_.toNat + i) = c.num (o.at_.toNat + i) := Piece.num_putNum_other _ (by omega) (by omega) _ (by omega)
  refine ⟨by omega, ⟨M', ⟨o, 1⟩ :: D, ⟨⟨free, lo, hi, g'⟩, ?_, v, rfl, s, ⟨?_, fit, Piece.num_putNum _ (by omega) _, fun i hi n => ?_, fun i hi => (ls i hi).2, Nat.le_refl _, by simp only; omega, by simp only; omega, ⟨big, sh.top⟩, ?_⟩,
    t.same (fun e he y hy => ?_) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · have r := r; rw [split] at r; simpa [Going.words] using r
  · refine (other _ (by omega) (by omega)).trans ?_
    have := sh.head; rwa [c1] at this
  · simp only at n
    exact (other _ (ls i hi).2.1 (.inr (by omega))).trans (ls i hi).1
  · intro e; simp only at e; rw [e] at rin; exact absurd rin.1 (by decide)
  · have := (g.first_apart.2 _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) he))).1
    exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart] at *; omega)
  · have := (p.map fun o => o.links.length).sum_nat
    have := real_le C o.links[0]
    rw [toLetGo]; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Going.words, List.length_drop] at *; omega

/-- Nothing in hand, but there's a cell on its way out: what it says. -/
theorem first (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) :
    ∃ (g : Going) (D : List Going) (M : List Obj) (free : List (Word × Nat)) (lo hi : Nat) (below : Word), g.o.at_ = s ∧ g.Shown C c below ∧ ToDo C c below D ∧
      Good C desk c M free (g.room L :: (D.map (Going.room L) ++ R.flatMap Holder.rooms)) lo hi ∧ Right L M (g.words ++ (D.flatMap Going.words ++ R.flatMap Holder.words)) ∧
      (∀ v n, .value v n ∈ R → Is L M v n) ∧ 2 * (M.map fun o => o.links.length).sum + 2 * (g.words.length + (D.flatMap Going.words).length) ≤ k := by
  obtain ⟨M, D, ⟨⟨free, lo, hi, g⟩, r, v, t⟩, le⟩ := h
  rw [toLetGo, real_none C no] at le
  cases D with
  | nil => exact absurd t ne
  | cons e D =>
    obtain ⟨rfl, b, sh, t⟩ := t
    refine ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, by simpa using (Right.number no).1 r, v, by simpa using le⟩

private theorem split_words (g : Going) (h : g.next < g.o.links.length) : g.words = g.o.links[g.next] :: g.o.links.drop (g.next + 1) := List.drop_eq_getElem_cons h

/-- That was its last link: give the cell back. -/
theorem pop_last (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (all : C.count.get (c.num (s.toNat + C.headAt)) + 1 = C.links.get (c.num (s.toNat + C.headAt))) :
    0 < k ∧ Letting C desk (freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat) (c.num (s.toNat + (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat)))
        (c.num (s.toNat + C.linkAt)) (k - 1) R ∧ (freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first no ne
  have lt := sh.more
  rw [sh.head, Counts.get_count sh.fit, Counts.get_links sh.fit, show (1 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at all
  have sl := small_links C sh.fit.links
  have all := (same_count (by omega) sl).1 all
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_size C sh.fit.size), sh.rest _ lt (Nat.le_refl _), sh.first]
  rw [split_words _ lt] at r le
  rw [List.drop_eq_nil_of_le (by omega)] at r le
  simp only [List.length_cons, List.length_nil] at le
  obtain ⟨g', left⟩ := g.give sh.size.1 sh.size.2
  refine ⟨by omega, ⟨M, D, ⟨⟨_, lo, hi, g'⟩, r, v,
    t.same (fun f hf => Loose.freed_same g sh.size.1 sh.size.2 (List.mem_append_left _ (List.mem_map_of_mem hf))) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, left⟩
  have := real_le C e.o.links[e.next]
  rw [toLetGo]; omega

/-- There are more links: say in the cell which one is next. -/
theorem pop_next (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) (more : C.count.get (c.num (s.toNat + C.headAt)) + 1 ≠ C.links.get (c.num (s.toNat + C.headAt))) :
    0 < k ∧ Letting C desk (c.putNum (BitVec.ofNat bits (s.toNat + C.headAt)) (c.num (s.toNat + C.headAt) + C.one))
        (c.num (s.toNat + (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat))) s (k - 1) R ∧
      (c.putNum (BitVec.ofNat bits (s.toNat + C.headAt)) (c.num (s.toNat + C.headAt) + C.one)).left desk = c.left desk := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first no ne
  have lt := sh.more
  rw [sh.head, Counts.get_count sh.fit, Counts.get_links sh.fit, show (1 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at more
  have sl := small_links C sh.fit.links
  have more : e.next + 1 ≠ e.o.links.length := fun h => more (by rw [h])
  have fit' : C.Fit e.o.tag e.o.links.length (L.room e.o.kinds) (e.next + 1) := ⟨sh.fit.tag, sh.fit.links, sh.fit.size, by
    have := sh.fit.links; have := Nat.pow_le_pow_right (n := 2) (by decide) C.links_fit; omega⟩
  rw [sh.head, Counts.get_count sh.fit, word_small (by omega), sh.rest _ lt (Nat.le_refl _), Counts.head_more sh.fit fit']
  rw [split_words _ lt] at r le
  simp only [List.length_cons, List.length_drop] at le
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have hin := sh.heads
  have g' := g.scribble (d := c.putNum (BitVec.ofNat bits (e.o.at_.toNat + C.headAt)) (C.head e.o.tag e.o.links.length (L.room e.o.kinds) (e.next + 1))) (.head _)
    (fun y hy => Piece.putNum_other (by omega) fun h => hy (by simp only [Tile.Has, Going.room] at *; omega))
    (Piece.has_putNum (by omega) fun y hy => g.room_has (.head _) (by simp only [Tile.Has, Going.room] at *; omega))
  have other (i : Nat) (hi : i < e.o.links.length) : (c.putNum (BitVec.ofNat bits (e.o.at_.toNat + C.headAt)) (C.head e.o.tag e.o.links.length (L.room e.o.kinds) (e.next + 1))).num (e.o.at_.toNat + (C.linkAt + 8 * i)) =
      c.num (e.o.at_.toNat + (C.linkAt + 8 * i)) := by have := sh.spots i hi; exact Piece.num_putNum_other _ (by omega) (by omega) _ (by omega)
  refine ⟨by omega, ⟨M, ⟨e.o, e.next + 1⟩ :: D, ⟨⟨free, lo, hi, g'⟩, by simpa only [List.flatMap_cons, Going.words, List.append_assoc, List.cons_append] using r, v, rfl, b, ⟨Piece.num_putNum _ (by omega) _, fit', ?_, fun i hi n => ?_, sh.spots, by simp only; omega, by simp only; omega, hin, sh.size, sh.there⟩,
    t.same (fun f hf y hy => ?_) (g.fits fun e he => .tail _ (List.mem_append_left _ (List.mem_map_of_mem he)))⟩, ?_⟩, g'.left.trans g.left.symm⟩
  · have := other 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at this; exact this.trans sh.first
  · simp only at n; exact (other i hi).trans (sh.rest i hi (by omega))
  · have := (g.first_apart.2 _ (List.mem_append_left _ (List.mem_map_of_mem (f := Going.room L) hf))).1
    exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart, Going.room] at *; omega)
  · have := real_le C e.o.links[e.next]
    rw [toLetGo]; simp only [List.flatMap_cons, List.length_append, Going.words, List.length_drop] at *; omega

/-! What it may look at. -/

theorem can_head (h : Letting C desk c w s k R) (real : L.real w) : Can c w C.headAt := by
  obtain ⟨M, D, ⟨⟨free, lo, hi, g⟩, r, v, t⟩, le⟩ := h
  obtain ⟨o, M', rfl, p⟩ := r.find (r.holds (.head _) real)
  exact g.can_head (p.mem_iff.2 (.head _))
theorem can_link (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (l0 : C.links.get (c.num (w.toNat + C.headAt)) ≠ 0) : Can c w C.linkAt := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t, ls⟩ := h.last real n1
  rw [sh.links_is] at l0
  have l0 : o.links.length ≠ 0 := fun h => l0 (by rw [h]; rfl)
  have rin := g.room_in (.head _); have := (ls 0 (by omega)).2.1; simp only at rin
  exact ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩
/-- The first eight boxes of a cell that's given back, and its shelf on the desk. -/
theorem can_give (h : Letting C desk c w s k R) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    Can c w 0 ∧ Can c desk (C.size.get (c.num (w.toNat + C.headAt))).toNat := by
  obtain ⟨M, D, h, le⟩ := h
  obtain ⟨o, M', free, lo, hi, rfl, p, sh, c1, g, r, v, t, ls⟩ := h.last real n1
  have rin := g.room_in (.head _); have big : 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
  have ds : deskSize = 4096 := rfl
  have top := sh.top
  simp only at rin
  rw [sh.size_is, word_small (small_size C sh.fit.size)]
  exact ⟨⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has] at *; omega)⟩, g.can_desk (by omega)⟩
theorem can_first (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) :
    Can c s C.headAt ∧ Can c s C.linkAt ∧ Can c s 0 ∧ Can c desk (C.size.get (c.num (s.toNat + C.headAt))).toNat ∧
      Can c s (C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat) := by
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first no ne
  have rin := g.room_in (.head _); simp only [Going.room] at rin
  have ds : deskSize = 4096 := rfl
  have can (i : Nat) (h : i + 8 ≤ L.room e.o.kinds) : Can c e.o.at_ i := ⟨g.narrow, by omega, fun y hy => g.room_has (.head _) (by simp only [Tile.Has, Going.room] at *; omega)⟩
  have lt := sh.more; have sl := small_links C sh.fit.links; have sz := sh.size
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_size C sh.fit.size)]
  exact ⟨can _ sh.heads, can _ (sh.spots 0 (by omega)).1, can _ (by omega), g.can_desk (by omega), can _ (sh.spots _ lt).1⟩

/-- The link that comes next is still there once the cell is given back, because that changes only its first eight boxes and the desk. -/
theorem next_there (h : Letting C desk c w s k R) (no : ¬ L.real w) (ne : s ≠ 0) :
    let i := C.linkAt + 8 * (C.count.get (c.num (s.toNat + C.headAt))).toNat
    let d := freed c desk s (C.size.get (c.num (s.toNat + C.headAt))).toNat
    Can d s i ∧ d.num (s.toNat + i) = c.num (s.toNat + i) := by
  have cans := h.can_first no ne
  obtain ⟨e, D, M, free, lo, hi, b, rfl, sh, t, g, r, v, le⟩ := h.first no ne
  have rin := g.room_in (.head _); have din := g.desk_in; have off := g.first_apart.1; simp only [Going.room] at rin
  have ds : deskSize = 4096 := rfl
  have lt := sh.more; have sl := small_links C sh.fit.links; have sz := sh.size; have pos := sh.pos; have spot := (sh.spots _ lt).1
  rw [sh.head, Counts.get_count sh.fit, Counts.get_size sh.fit, word_small (n := e.next) (by omega), word_small (small_size C sh.fit.size)] at cans ⊢
  simp only [Tile.Apart, Going.room] at off
  refine ⟨(cans.2.2.2.2.put (v := c.num (desk.toNat + L.room e.o.kinds)) cans.2.2.1).put (cans.2.2.2.1.put cans.2.2.1), ?_⟩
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

/-- **The loop.** `w` is the word to let go of, and `s` leads to the cells that are on their way out.

If `w` isn't an address, there's nothing to do for it, and the list says what comes next. If others hold the cell too, it's one less in the count. Otherwise nobody needs the cell. If it has no links or one, it's given
back right away. If it has more, it goes on the list. -/
def letGoFrom (C : Counts L) (desk w s : Word) (k l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Letting C desk P.bytes.out w s k.out R.out ∧ l.out ≤ P.bytes.out.left desk) : {P' : Pool bits // Went C desk l.out R.out P'} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have real' := C.real_test.1 real
    let head := P.get w C.headAt (h.1.can_head real')
    have hh : head = P.bytes.out.num (w.toNat + C.headAt) := P.get_eq ..
    let n := C.count.get head
    if n1 : n = 1 then
      have n1' : C.count.get (P.bytes.out.num (w.toNat + C.headAt)) = 1 := hh ▸ n1
      let links := C.links.get head
      if l0 : links = 0 then
        have can := h.1.can_give real' n1'
        have t := h.1.leaf real' n1' (hh ▸ l0) (Letting.no_address C)
        let P' := P.give desk w (C.size.get head) can.1 (hh ▸ can.2)
        letGoFrom C desk (BitVec.ofNat 64 C.mask) s (.mk (k.out - 1)) l R P'.1 (by
          rw [P'.2, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else if l1 : links = 1 then
        have can := h.1.can_give real' n1'
        have t := h.1.one real' n1' (hh ▸ l1)
        let x := P.get w C.linkAt (h.1.can_link real' n1' (hh ▸ l0))
        let P' := P.give desk w (C.size.get head) can.1 (hh ▸ can.2)
        letGoFrom C desk x s (.mk (k.out - 1)) l R P'.1 (by
          simp only [x, Pool.get_eq]; rw [P'.2, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else
        have can := h.1.can_link real' n1' (hh ▸ l0)
        have t := h.1.many real' n1' (hh ▸ l0) (hh ▸ l1)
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
      have can := h.1.can_first no ne
      let head := P.get s C.headAt can.1
      have hh : head = P.bytes.out.num (s.toNat + C.headAt) := P.get_eq ..
      let n := C.count.get head
      if all : n + 1 = C.links.get head then
        have t := h.1.pop_last no ne (hh ▸ all)
        let below := P.get s C.linkAt can.2.1
        let P' := P.give desk s (C.size.get head) can.2.2.1 (hh ▸ can.2.2.2.1)
        have next := h.1.next_there no ne
        let x := P'.1.next s n C.linkAt (by rw [P'.2]; simp only [n, hh]; exact next.1)
        letGoFrom C desk x below (.mk (k.out - 1)) l R P'.1 (by
          simp only [x, below, n, Pool.get_eq, Pool.next_eq]; rw [P'.2, hh, Erased.out_mk, next.2]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
      else
        have t := h.1.pop_next no ne (hh ▸ all)
        let x := P.next s n C.linkAt (by simp only [n, hh]; exact can.2.2.2.2)
        letGoFrom C desk x s (.mk (k.out - 1)) l R (P.set s C.headAt (head + C.one) can.1) (by
          simp only [x, n, Pool.next_eq]; rw [Pool.set_out, hh, Erased.out_mk]; exact ⟨t.2.1, by rw [t.2.2]; exact h.2⟩)
termination_by k.out
decreasing_by all_goals (rw [Erased.out_mk]; have := t.1; omega)

/-- **Let go of a value.** If somebody else holds it too, that's one less in a count. Otherwise all of it that nobody else holds goes back to the pool. It takes no more memory than there is, however deep the value is. -/
def letGo (C : Counts L) (desk w : Word) (m : Erased Made) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ l.out ≤ P.bytes.out.left desk) : {P' : Pool bits // Went C desk l.out R.out P'} :=
  letGoFrom C desk w 0 (.mk (toLetGo C h.1.loose.choose w [])) l R P (by rw [Erased.out_mk]; exact ⟨⟨_, _, h.1.loose.choose_spec, Nat.le_refl _⟩, h.2⟩)

end LeanLean
