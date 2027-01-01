import LeanLean.Runtime.Alloc.RowOps

/-! # Layer 5: references

A reference is a cell with one link, and that link can change. That's `IO.Ref`, and `IO.mkRef`, `get` and `set` are the three functions in here.

Everybody who has a reference has the same one. So nobody can say what's in it by looking at what they hold: they have to know what was written last. `Holder.store S` is whoever knows that, for all the references of a pool at
once. A pool belongs to one thread, because there's only one permission for its memory. So the references in `S` are the ones that no other thread can get to, and nothing in here is about any other. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece 64} {R : List Holder} {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj} {w v a x : Word} {m m' : Made} {S : List Made} {i : Nat}

attribute [local instance] lowestFirst

/-! ## What changes in the books -/

/-- How many boxes a reference has. -/
def refRoom (L : Layout) : Nat := L.room [.linked]

theorem within_swap (f : o.form = .ref i) : Within (o :: M) ({ o with parts := [.linked v] } :: M) := fun p k => by
  rcases List.mem_cons.1 k with rfl | k
  · exact ⟨_, .head _, rfl, rfl, fun h => (by rw [f] at h; cases h), rfl⟩
  · exact ⟨p, .tail _ k, rfl, rfl, fun _ => rfl, rfl⟩

/-- **Put something else in.** You hand in your share of the new thing, and get the share of the old one. -/
theorem Right.swap {R : List Word} (h : Right L (o :: M) (v :: R)) (f : o.form = .ref i) (is : o.parts = [.linked w]) : Right L ({ o with parts := [.linked v] } :: M) (w :: R) := by
  have e (a : Word) : uses ({ o with parts := [.linked v] } :: M) a + (w :: R).count a = uses (o :: M) a + (v :: R).count a := by
    rw [uses_cons, uses_cons, show o.links = [w] by rw [Obj.links, is]; rfl, show ({ o with parts := [.linked v] } : Obj).links = [v] from rfl]
    simp only [List.count_cons, List.count_nil]; omega
  refine ⟨h.once, fun p k => ?_, fun p k n q => ?_, fun a r g => ?_, fun p k => ?_⟩
  · rcases List.mem_cons.1 k with rfl | k
    · exact h.real o (.head _)
    · exact h.real p (.tail _ k)
  · rw [e]
    rcases List.mem_cons.1 k with rfl | k
    · exact h.right o (.head _) n q
    · exact h.right p (.tail _ k) n q
  · exact h.there a r (by rwa [← e])
  · obtain ⟨q, k, e⟩ : ∃ q ∈ o :: M, q.at_ = p.at_ := by
      rcases List.mem_cons.1 k with rfl | k
      · exact ⟨o, .head _, rfl⟩
      · exact ⟨p, .tail _ k, rfl⟩
    obtain ⟨m, i⟩ := h.value q k
    exact ⟨m, e ▸ i.grow (within_swap f)⟩

theorem Agrees.swap {R : List Word} (r : Right L (o :: M) R) (h : Agrees L (o :: M) S) (f : o.form = .ref i) (is : Is L (o :: M) v m) :
    Agrees L ({ o with parts := [.linked v] } :: M) (S.set i m) := by
  obtain ⟨_, _, _, there, _⟩ := h.says o (.head _) i f
  have small : i < S.length := (List.getElem?_eq_some_iff.1 there).1
  refine ⟨fun p k j g => ?_, fun p k q l j g g' => ?_⟩
  · rcases List.mem_cons.1 k with rfl | k
    · obtain rfl : i = j := by have := f.symm.trans g; injection this
      exact ⟨v, m, rfl, by rw [List.getElem?_set_self small], is.grow (within_swap f)⟩
    · obtain ⟨w, n, a, b, d⟩ := h.says p (.tail _ k) j g
      have ne : i ≠ j := by rintro rfl; exact r.notin (h.once o (.head _) p (.tail _ k) i f g ▸ List.mem_map_of_mem k)
      exact ⟨w, n, a, by rw [List.getElem?_set_ne ne]; exact b, d.grow (within_swap f)⟩
  · have old (p : Obj) (k : p ∈ { o with parts := [.linked v] } :: M) (g : p.form = .ref j) : ∃ q ∈ o :: M, q.at_ = p.at_ ∧ q.form = .ref j := by
      rcases List.mem_cons.1 k with rfl | k
      · exact ⟨o, .head _, rfl, g⟩
      · exact ⟨p, .tail _ k, rfl, g⟩
    obtain ⟨p', a, b, d⟩ := old p k g; obtain ⟨q', a', b', d'⟩ := old q l g'
    exact b.symm.trans ((h.once p' a q' a' j d d').trans b')

/-- **A new one.** Its number is the next one that nobody has. -/
theorem Agrees.new (h : Agrees L M S) (f : o.form = .ref S.length) (parts : o.parts = [.linked v]) (is : Is L M v m) : Agrees L (o :: M) (S ++ [m]) := by
  have small {p : Obj} (k : p ∈ M) {j : Nat} (g : p.form = .ref j) : j < S.length := let ⟨_, _, _, b, _⟩ := h.says p k j g; (List.getElem?_eq_some_iff.1 b).1
  refine ⟨fun p k j g => ?_, fun p k q l j g g' => ?_⟩
  · rcases List.mem_cons.1 k with rfl | k
    · obtain rfl : S.length = j := by have := f.symm.trans g; injection this
      exact ⟨v, m, parts, by simp, is.grow (.tail _)⟩
    · obtain ⟨w, n, a, b, d⟩ := h.says p k j g
      exact ⟨w, n, a, by rw [List.getElem?_append_left (small k g)]; exact b, d.grow (.tail _)⟩
  · rcases List.mem_cons.1 k with e | k' <;> rcases List.mem_cons.1 l with e' | l'
    · rw [e, e']
    · have := small l' g'; have := f.symm.trans (e ▸ g); injection this; omega
    · have := small k' g; have := f.symm.trans (e' ▸ g'); injection this; omega
    · exact h.once p k' q l' j g g'

/-- Where the one link of a reference is. -/
theorem Counts.ref_place (C : Counts L) : L.partAt [.linked] 0 = C.linkAt ∧ C.linkAt + 8 ≤ refRoom L ∧ (C.headAt + 8 ≤ C.linkAt ∨ C.linkAt + 8 ≤ C.headAt) ∧ C.headAt + 8 ≤ refRoom L ∧ refRoom L % 8 = 0 ∧ 16 ≤ refRoom L := by
  have e := C.link_at [.linked] 0 (by intro s h; cases h with | tail _ h => cases h) rfl
  rw [show linksBefore [.linked] 0 = 0 by simp [linksBefore], Nat.mul_zero, Nat.add_zero] at e
  have ins := L.part_inside [.linked] 0 _ rfl
  have ap := C.head_apart [.linked] 0 _ rfl
  have le := L.size_le_room [.linked]
  have hd := C.head_inside [.linked]
  rw [e] at ins ap
  simp only [Kind.size] at ins ap
  refine ⟨e, ?_, by omega, ?_, ?_⟩ <;> simp only [refRoom] <;> first | omega | (simp only [Layout.room]; omega)

/-- **What a reference has in its boxes.** -/
theorem Shown.of_ref {k : Option Nat} (fits : a.toNat + refRoom L < 2 ^ 64) (has : ∀ y, Tile.Has (a.toNat, refRoom L) y → c.Has y)
    (head : c.num (a.toNat + C.headAt) = C.head C.refTag 0 (refRoom L) (k.getD 0)) (link : c.num (a.toNat + C.linkAt) = v)
    (fit : C.Fit C.refTag 0 (refRoom L) (k.getD 0)) (most : ∀ n, k = some n → n ≤ C.most) (small : refRoom L < cellTop) : Shown C c ⟨a, C.refTag, k, [.linked v], .ref i⟩ := by
  obtain ⟨place, in_, apart, hin, ok⟩ := C.ref_place
  refine ⟨head, ⟨?_, rfl, ⟨v, rfl⟩, small⟩, fit, most, .inl ⟨ok.1, ok.2, small⟩, hin⟩
  refine L.bytes_of _ _ ?_ fun j p hp n hn => ?_
  · obtain ⟨t8, _, _, te⟩ := C.tag_box
    have := Piece.num_byte (c := c) (n := a.toNat + C.headAt) (by omega) (fun y hy => has y (by simp only [Tile.Has] at *; omega)) t8
    rw [head, Counts.head_tag fit] at this
    show c (a.setWidth 64 + _) = _
    rw [box_at (Nat.le_refl _) (by omega), te, ← Nat.add_assoc]; exact this
  · cases j with
    | succ j => cases hp
    | zero =>
      cases hp
      have := Piece.num_byte (c := c) (n := a.toNat + C.linkAt) (by omega) (fun y hy => has y (by simp only [Tile.Has] at *; omega)) hn
      rw [link] at this
      show c (a.setWidth 64 + BitVec.ofNat 64 (L.partAt [.linked] 0 + n)) = _
      have hn : n < 8 := hn
      rw [place, box_at (Nat.le_refl _) (by omega), ← Nat.add_assoc, this, ← Filling.byte_of hn]; rfl

/-! ## Finding one -/

/-- What you know if you have a reference, and know what's in all of them. -/
theorem Fine.ref_at (h : Fine C desk c R) (mem : .value w (.ref i) ∈ R) (store : .store S ∈ R) : ∃ m, S[i]? = some m ∧ Can c w C.linkAt ∧ Seen C desk c R [(c.num (w.toNat + C.linkAt), m)] := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w _ mem
  cases is with
  | ref o k at_ form =>
    subst at_
    have agree : Agrees L M S := g.noted (.store S) (List.mem_flatMap.2 ⟨_, store, .head _⟩)
    have sh := g.shown o k; have cell := g.cell_in k
    obtain ⟨-, links, parts, in_, -⟩ := sh.ref form g.narrow (by omega)
    obtain ⟨u, m, x, y, z⟩ := agree.says o k i form
    obtain rfl : c.num (o.at_.toNat + C.linkAt) = u := by have := parts.symm.trans x; injection this with this; injection this
    refine ⟨m, y, g.can_cell k in_, M, free, lo, hi, g, r, vals, fun p q => ?_⟩
    obtain rfl := List.mem_singleton.1 q
    exact ⟨z, r.closed o k _ (by rw [links]; exact .head _)⟩

theorem Can.of_ref (h : Fine C desk c (.value w (.ref i) :: .store S :: R)) : Can c w C.linkAt := let ⟨_, _, k, _⟩ := h.ref_at (.head _) (.tail _ (.head _)); k

theorem Fine.ref_seen (h : Fine C desk c (.value w (.ref i) :: .store S :: R)) (is : S[i]? = some m) : Seen C desk c (.value w (.ref i) :: .store S :: R) [(c.num (w.toNat + C.linkAt), m)] := by
  obtain ⟨n, e, _, s⟩ := h.ref_at (.head _) (.tail _ (.head _))
  cases is.symm.trans e; exact s

/-- **`r.get`**, for a pool: one more holder for what's in the reference. -/
def getRef (C : Counts L) (desk w : Word) (i : Erased Nat) (S : Erased (List Made)) (m : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.ref i.out) :: .store S.out :: R.out) ∧ S.out[i.out]? = some m.out ∧ Few C R.out 1) : {r : Word × Pool // Got C desk P m.out (.value w (.ref i.out) :: .store S.out :: R.out) r} :=
  let x := P.get w C.linkAt (.of_ref h.1)
  let P' := share C desk x m (.mk (.value w (.ref i.out) :: .store S.out :: R.out)) P (by simp only [Erased.out_mk, x, Pool.get_eq]; exact ⟨h.1.ref_seen h.2.1, h.2.2.store.value.space⟩)
  ⟨(x, P'.1), by have s := P'.2; simp only [Erased.out_mk] at s; exact ⟨s.fine, s.left⟩⟩

/-! ## Putting something else in -/

/-- What's in one reference changes, and nothing else does. -/
theorem Good.swap {notes' : List Note} (g : Good C desk c (o :: M) free rooms lo hi notes) (f : o.form = .ref i) (v : Word) (words : ∀ s, Note.word s ∈ notes' → Note.word s ∈ notes) (goods : ∀ K n, .forGood K n ∈ notes' → .forGood K n ∈ notes) (one : Note.Once notes')
    (ok : ∀ S, .store S ∈ notes' → Agrees L ({ o with parts := [.linked v] } :: M) S) (known : Note.Refs notes') :
    Good C desk (c.putNum (BitVec.ofNat 64 (o.at_.toNat + C.linkAt)) v) ({ o with parts := [.linked v] } :: M) free rooms lo hi notes' := by
  have cell := g.cell_in (.head _)
  have sh := g.shown o (.head _)
  obtain ⟨tag, links, parts, in_, -, small, room⟩ := sh.ref f g.narrow (by omega)
  have kinds : o.kinds = [.linked] := by rw [Obj.kinds, parts]; rfl
  rw [kinds] at small room
  obtain ⟨place, in', apart, hin, ok'⟩ := C.ref_place
  have there : o.room L = refRoom L := room
  have marks : o.marks C = (0, refRoom L) := by rw [Obj.marks, f]; simp only [kinds]; rfl
  have few := Note.Fewer.forget (fun n => n.store?.isNone) notes
  have fits : o.at_.toNat + C.linkAt + 8 ≤ 2 ^ 64 := by omega
  have own (y : Address 64) (hy : Tile.Has (o.at_.toNat, refRoom L) y) : c.Has y := g.cell_has (.head _) (by simp only [Obj.tile, there]; exact hy)
  have has := Piece.has_putNum (c := c) (w := v) fits fun y hy => own y (by simp only [Tile.Has] at *; omega)
  have g' := ((g.fewer few).gone fun S h => by cases (List.mem_filter.1 ((List.mem_cons.1 h).resolve_left nofun)).2).scribble (d := c.putNum (BitVec.ofNat 64 (o.at_.toNat + C.linkAt)) v) (.head _)
    (fun y hy => Piece.putNum_other fits fun h => hy (by simp only [Tile.Has, there] at *; omega)) has
  have head := sh.head; have fit := sh.fit
  rw [marks, tag] at head fit
  have shown : Shown C (c.putNum (BitVec.ofNat 64 (o.at_.toNat + C.linkAt)) v) { o with parts := [.linked v] } := by
    have k := Shown.of_ref (C := C) (c := c.putNum (BitVec.ofNat 64 (o.at_.toNat + C.linkAt)) v) (a := o.at_) (v := v) (i := i) (k := o.count) (by omega) (fun y hy => (has y).2 (own y hy))
      ((Piece.num_putNum_other _ fits (by omega) _ (by omega)).trans head) (Piece.num_putNum _ fits _) fit sh.most small
    rwa [← tag, ← f] at k
  have room' : ({ o with parts := [.linked v] } : Obj).room L = o.room L := by rw [there, Obj.room]; simp only [f]; rfl
  exact Good.made_any (o := { o with parts := [.linked v] }) (by rw [room']; exact g') (fun s h => .tail _ (List.mem_filter.2 ⟨words s h, rfl⟩)) one shown ok
    (fun K n h => ⟨.tail _ (List.mem_filter.2 ⟨goods K n h, rfl⟩), fun e => (g.noted _ (goods K n h)).2 o (.head _) e⟩) fun _ => known

theorem store_once {S' : List Made} (h : Note.Once ((Holder.store S :: R).flatMap Holder.notes)) : Note.Once ((Holder.store S' :: R).flatMap Holder.notes) := h
theorem store_only (h : Note.Once ((Holder.store S :: R).flatMap Holder.notes)) {S' : List Made} : .store S' ∉ R.flatMap Holder.notes := fun k => by
  have := h.2
  rw [List.flatMap_cons, List.filterMap_append, List.length_append, show ((Holder.store S).notes.filterMap Note.store?).length = 1 from rfl] at this
  exact absurd (List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filterMap (f := Note.store?).2 ⟨_, k, rfl⟩))) (by omega)

/-- **`r.set`, all but the cleaning up.** Now `v` is in the reference, and you have what was in it before.

**Math:** if w stands for reference i and v for m′ in a pool with the store S, then after writing v there it's a pool with the store S[i := m′], and you hold S[i]

**English:** one instruction writes a new link into a reference. Afterwards the store says what's in there now, every count is still right, and whoever wrote it holds what was in there before.

**Goal:** Lean keeps what changes in references: its caches, the messages so far, the names that it knows. Writing to one of them is this step.

**If:**
- `h`: the pool is in order. You hold the reference `w` and the value `v`, and the store is `S`.
- `is`: until now, reference number `i` has `m` in it.

**Proof:** a pool that's in order. Somebody holds a reference and a value, and the store says what's in each reference.
- `ref (again)`: find the cell of the reference.
  Why: the word for a reference leads to a cell that has its number. The store says what that number has in it, and the link in the cell stands for just that.
  - `r (again)`, `p, M', e, q`, `r (again, 3)`, `g`, `is'`: put the cell first in the list of all cells.
    Why: the order in that list means nothing, so all that was true about the pool is still true.
  - `sh`, `cell`: the cell of the reference says what it should, and it's a whole cell.
    Why: the pool is in order.
  - `agree`, `u, n, x, y, z`, `one`: the link in it stands for what the store says about number `i`.
    Why: the store is right about all references, so it's right about this one.
  - `new`: the new store is right too.
    Why: this number has the new thing now. No other cell has this number, and the other references are as they were.
  - `g'`: only the eight boxes of the link change.
    Why: no two cells share a box, and the head of this one lies in other boxes. So all other cells say what they said before, and this one still has its number and its count.
  - `part 1`: every count is still right.
    Why: before, the old value had a link here, and somebody held the new one. Now it's the other way round. For each cell, the links and the holders together are as many as before, so no count has to
    change.
  - `part 2`: and nothing came out of the part of the pool that nobody has used yet.
    Why: the link isn't in that part.
- `Agrees`: no other value has changed.
  Why: a value may lead to this reference. But then it only says which reference it is, and never what's in there. So a list with this reference in it is still the same list.

So writing takes one instruction, and then the old value gets cleaned up. All of this is about a pool, and a pool belongs to one thread. If another thread could write here too, nobody could say for
sure what's in there. -/
theorem Fine.ref_swap (h : Fine C desk c (.value w (.ref i) :: .value v m' :: .store S :: R)) (is : S[i]? = some m) :
    Fine C desk (c.putNum (BitVec.ofNat 64 (w.toNat + C.linkAt)) v) (.value (c.num (w.toNat + C.linkAt)) m :: .value w (.ref i) :: .store (S.set i m') :: R) ∧
      (c.putNum (BitVec.ofNat 64 (w.toNat + C.linkAt)) v).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have ref := vals w _ (.head _)
  cases ref with
  | ref o k at_ form =>
    subst at_
    have r : Right L M (o.at_ :: v :: R.flatMap Holder.words) := r
    have r := r.outside fun a _ => (List.Perm.swap v o.at_ _).count_eq a
    obtain ⟨p, M', e, q⟩ := r.find (List.mem_map_of_mem k)
    obtain rfl := same_obj r.once (q.mem_iff.2 (.head _)) k e
    have r := r.perm q; have g := g.perm q (.refl _)
    have is' {w m} (h : Is L M w m) : Is L (p :: M') w m := h.grow (.perm q)
    have sh := g.shown p (.head _); have cell := g.cell_in (.head _)
    obtain ⟨-, links, parts, in_, -⟩ := sh.ref form g.narrow (by omega)
    have agree : Agrees L (p :: M') S := g.noted (.store S) (.head _)
    have new := agree.swap r form (is' (vals v m' (.tail _ (.head _))))
    obtain ⟨u, n, x, y, z⟩ := agree.says p (.head _) i form
    obtain rfl : c.num (p.at_.toNat + C.linkAt) = u := by have := parts.symm.trans x; injection this with this; injection this
    cases is.symm.trans y
    have one := g.one
    have g' := g.swap (notes' := (Holder.store (S.set i m') :: R).flatMap Holder.notes) form v
      (fun s h => (List.mem_cons.1 h).elim nofun fun h => List.mem_cons_of_mem _ h) (fun K n h => (List.mem_cons.1 h).elim nofun fun h => List.mem_cons_of_mem _ h) (store_once one)
      (fun T h => (List.mem_cons.1 h).elim (fun e => by injection e with e; exact e ▸ new) fun h => absurd h (store_only one)) ⟨_, .head _, rfl⟩
    refine ⟨⟨_, free, lo, hi, g', r.swap form parts, fun a b h => ?_⟩, g'.left.trans g.left.symm⟩
    rcases List.mem_cons.1 h with e | h
    · cases e; exact z.grow (within_swap form)
    rcases List.mem_cons.1 h with e | h
    · cases e; exact .ref _ (.head _) rfl form
    · exact (is' (vals a b (.tail _ (.tail _ (.tail _ ((List.mem_cons.1 h).resolve_left nofun)))))).grow (within_swap form)

/-- What `swapRef` promises: you get what was in the reference before. -/
structure Swapped (C : Counts L) (desk : Word) (P : Pool) (m : Made) (R : List Holder) (r : Word × Pool) : Prop where
  fine : Fine C desk r.2.bytes.out (.value r.1 m :: R)
  left : r.2.bytes.out.left desk = P.bytes.out.left desk

/-- **`r.swap x`**, for a pool. It's one step to look, and one to write. -/
def swapRef (C : Counts L) (w v : Word) (desk : Erased Word) (i : Erased Nat) (S : Erased (List Made)) (m m' : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk.out P.bytes.out (.value w (.ref i.out) :: .value v m'.out :: .store S.out :: R.out) ∧ S.out[i.out]? = some m.out) :
    {r : Word × Pool // Swapped C desk.out P m.out (.value w (.ref i.out) :: .store (S.out.set i.out m'.out) :: R.out) r} :=
  have can : Can P.bytes.out w C.linkAt := let ⟨_, _, k, _⟩ := h.1.ref_at (.head _) (.tail _ (.tail _ (.head _))); k
  ⟨(P.get w C.linkAt can, P.set w C.linkAt v can), by
    have k := h.1.ref_swap h.2
    exact ⟨by rw [Pool.get_eq, Pool.set_out]; exact k.1, by rw [Pool.set_out]; exact k.2⟩⟩

/-! ## A new one -/

/-- A reference fits in a cell, and its size and one holder fit in the head. -/
def Counts.fitsRef (C : Counts L) : Bool := refRoom L < cellTop && refRoom L < 2 ^ C.size.width && 1 < 2 ^ C.count.width

/-- The head of a new reference: one holder. -/
def Counts.refHead (C : Counts L) : Word := C.head C.refTag 0 (refRoom L) 1

/-- What `newRef` promises. With 0 there was no room, and then nobody has the thing any more that was to go in.

**Math:** r₁ = a ≠ 0, a stands for ref(|S|) and S has m at its end now, or r₁ = 0 and b < n -/
structure Began (C : Counts L) (desk : Word) (S : List Made) (m : Made) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 (.ref S.length) :: .store (S ++ [m]) :: R) ∧ b ≤ r.2.bytes.out.left desk + n
  none  : r.1 = 0 → Fine C desk r.2.bytes.out (.store S :: R) ∧ b < n

/-- The two words of a new reference, one after the other. -/
theorem Fine.ref_new (h : Fine C desk c (.room a (refRoom L) :: .value v m :: .store S :: R)) (ne : a ≠ 0) (ok : C.fitsRef = true) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.linkAt)) v
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.refHead
    Can c a C.linkAt ∧ Can c₁ a C.headAt ∧ Fine C desk c₂ (.value a (.ref S.length) :: .store (S ++ [m]) :: R) ∧ c₂.left desk = c.left desk := by
  simp only [Counts.fitsRef, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨place, in_, apart, hin, size⟩ := C.ref_place
  have f : Filling C desk c a (refRoom L) [] (c.left desk) (.value v m :: .store S :: R) := ⟨h, ne, nofun, rfl⟩
  have f₁ := f.eight v in_ nofun
  have f₂ := f₁.eight C.refHead hin fun t ht => by obtain rfl := List.mem_singleton.1 ht; simp only; omega
  obtain ⟨-, fits, has⟩ := f₂.room
  have can := h.can_room ne in_
  have can' := f₁.fine.can_room ne hin
  refine ⟨can, can', ?_, f₂.left⟩
  have fit : C.Fit C.refTag 0 (refRoom L) ((some 1).getD 0) := ⟨C.ref_tag, Nat.pow_pos (by decide), ok.1.2, ok.2⟩
  have sh := Shown.of_ref (C := C) (i := S.length) (k := some 1) (by omega) has (Piece.num_putNum _ can'.room _) ((Piece.num_putNum_other _ can'.room (by omega) _ (by omega)).trans (Piece.num_putNum _ can.room v)) fit
    (by rintro _ ⟨⟩; exact C.most_pos) ok.1.1
  refine Fine.close_any (o := ⟨a, C.refTag, some 1, [.linked v], .ref S.length⟩) (H := [.value v m]) f₂.fine ne rfl rfl rfl sh (fun _ _ => .ref _ (.head _) rfl rfl) rfl rfl ?_ ?_ ?_ (fun o => o) (fun M is a T h => ?_) fun _ => ⟨_, .head _, rfl⟩
  · exact fun w n h => .tail _ ((List.mem_cons.1 h).resolve_left nofun)
  · exact fun s h => .tail _ ((List.mem_cons.1 h).resolve_left nofun)
  · exact fun K n h => .tail _ ((List.mem_cons.1 h).resolve_left nofun)
  · obtain ⟨_, _, _, _, g, _⟩ := f₂.fine
    rcases List.mem_cons.1 h with e | h
    · injection e with e; subst e
      exact (a S (.head _)).new rfl rfl (is v m (.head _))
    · exact absurd h (store_only (S := S) (R := R) g.one)

/-- **`IO.mkRef x`**, for a pool. -/
def newRef (C : Counts L) (desk v : Word) (S : Erased (List Made)) (m : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value v m.out :: .store S.out :: R.out) ∧ C.fitsRef = true ∧ b.out + refRoom L ≤ P.bytes.out.left desk + n.out) : {r : Word × Pool // Began C desk S.out m.out R.out b.out n.out r} :=
  have size : refRoom L % 8 = 0 ∧ 16 ≤ refRoom L ∧ refRoom L < cellTop := by
    have k := C.ref_place.2.2.2.2; have ok := h.2.1
    simp only [Counts.fitsRef, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨k.1, k.2, ok.1.1⟩
  let new := take C desk (refRoom L) (.mk (.value v m.out :: .store S.out :: R.out)) P ⟨h.1.ghost', size⟩
  have t : Taken C desk (refRoom L) P (.value v m.out :: .store S.out :: R.out) new.1.1 new.1.2 := new.2.same (Erased.out_mk _)
  if z : new.1.1 = 0 then
    let P' := letGo C desk v m (.mk 0) (.mk (.store S.out :: R.out)) new.1.2 (by simp only [Erased.out_mk]; exact ⟨Fine.nothing.1 (z ▸ t.fine), Nat.zero_le _⟩)
    ⟨(0, P'.1), fun k => absurd rfl k, fun _ => ⟨by have := P'.2.fine; simpa only [Erased.out_mk] using this, by have := t.full z; have := h.2.2; omega⟩⟩
  else
    have k := t.fine.ref_new z h.2.1
    let P₁ := new.1.2.set new.1.1 C.linkAt v k.1
    have e₁ : P₁.bytes.out = _ := Pool.set_out ..
    let P₂ := P₁.set new.1.1 C.headAt C.refHead (by rw [e₁]; exact k.2.1)
    have e₂ : P₂.bytes.out = _ := Pool.set_out ..
    ⟨(new.1.1, P₂), fun _ => ⟨by simp only; rw [e₂, e₁]; exact k.2.2.1, by simp only; rw [e₂, e₁, k.2.2.2]; have := t.left z; have := h.2.2; omega⟩, fun e => absurd e z⟩

end LeanLean
