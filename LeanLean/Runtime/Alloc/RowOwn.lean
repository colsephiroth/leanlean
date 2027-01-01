import LeanLean.Runtime.Alloc.RowCopy

/-! # Layer 5: having an array to yourself

If nobody else holds an array and there's room in it, it can be changed right where it is. Otherwise there has to be a copy first. Either way, what comes out is an array that's taken apart: its block is empty as far as
the books are concerned, and there's a holder for each thing in it. Then it can be changed, and put together again. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {m : Made} {n r : Nat} {ws : List Word} {ms : List Made}

attribute [local instance] lowestFirst

/-- The heads of new rows: one holder. -/
def Counts.arrayHead (C : Counts L) : Word := C.head C.arrayTag 0 0 1
@[inherit_doc Counts.arrayHead] def Counts.bytesHead (C : Counts L) : Word := C.head C.bytesTag C.bytesMark 0 1
@[inherit_doc Counts.arrayHead] def Counts.textHead (C : Counts L) : Word := C.head C.textTag 0 0 1

/-- An array that's taken apart. -/
structure OpenArray (C : Counts L) (desk : Word) (c : Piece) (a : Word) (n : Nat) (ws : List Word) (ms : List Made) (R : List Holder) : Prop where
  there : a ≠ 0
  head  : c.num (a.toNat + C.headAt) = C.arrayHead
  in_   : ArrayIn C c a n ws
  len   : ws.length = ms.length
  fine  : Fine C desk c (.room a n :: (holders ws ms ++ R))

theorem Counts.row_fit (C : Counts L) {t l : Nat} (ht : t < 2 ^ C.tag.width) (hl : l < 2 ^ C.links.width) : C.Fit t l 0 1 :=
  ⟨ht, hl, Nat.pow_pos (by decide), Nat.lt_of_le_of_lt C.most_pos C.most_fits⟩

theorem holders_mem (len : ws.length = ms.length) {i : Nat} (h : i < ws.length) : .value ws[i] (ms[i]'(len ▸ h)) ∈ holders ws ms := by
  refine List.mem_iff_getElem?.2 ⟨i, ?_⟩
  rw [holders, List.getElem?_zipWith, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h)]

/-- **Put it together again.** -/
theorem OpenArray.close (h : OpenArray C desk c a n ws ms R) : Fine C desk c (.value a (.array ms) :: R) := by
  have f := h.in_.fits; have f' := C.row_first.1
  let o : Obj := ⟨a, C.arrayTag, some 1, ws.map .linked, .array n⟩
  have links : o.links = ws := by
    show (ws.map Part.linked).filterMap Part.link? = ws
    rw [List.filterMap_map]; exact List.filterMap_some
  have hw := holders_words h.len
  refine Fine.close (o := o) (H := holders ws ms) h.fine h.there (hw.1.trans links.symm) hw.2 (holders_notes ..) rfl ⟨h.head, ?_, C.row_fit C.row_tags.1 (Nat.pow_pos (by decide)), ?_, h.in_.ok, ?_⟩ rfl fun M vals => ?_
  · show _ ∧ _
    rw [links]; exact ⟨rfl, rfl, h.in_.fits, h.in_.size, h.in_.room, h.in_.items⟩
  · rintro _ ⟨⟩; exact C.most_pos
  · show C.headAt + 8 ≤ n; omega
  · refine .array o n (.head _) rfl rfl (fun j => ws[j]?.getD 0) ?_ fun j m hj => ?_
    · show ws.map Part.linked = _
      apply List.ext_getElem?; intro j
      rw [linkedTo_at, List.getElem?_map, List.getElem?_map]
      by_cases hj : j < ws.length
      · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h.len ▸ hj)]; rfl
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj), List.getElem?_eq_none (h.len ▸ Nat.le_of_not_lt hj)]; rfl
    · rw [List.getElem?_map] at hj
      by_cases k : j < ms.length
      · rw [List.getElem?_eq_getElem k] at hj; cases hj
        have k' : j < ws.length := h.len ▸ k
        simp only [List.getElem?_eq_getElem k', Option.getD_some]
        exact (vals _ _ (holders_mem h.len k')).grow (.tail _)
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt k)] at hj; cases hj

/-- **Nobody else has it.** Then it can be taken apart. -/
theorem Fine.open_array (h : Fine C desk c (.value w (.array ms) :: R)) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (in_ : ArrayIn C c w n ws) (len : ws.length = ms.length) :
    ∃ k, OpenArray C desk c w k ws ms R ∧ (k - L.rows.linksAt) / 8 = (n - L.rows.linksAt) / 8 := by
  obtain ⟨real, _⟩ := h.array_at (.head _)
  obtain ⟨o, M, free, lo, hi, rfl, g, r, is, vals⟩ := h.cell real
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  obtain ⟨k, form, room, a, len', links⟩ := g.array r (.head _) is
  have ne : o.at_ ≠ 0 := fun e => by have := (g.cell_in (.head _)).1; rw [e] at this; exact absurd this (by decide)
  have keep {v : Word} {n : Made} (i : Is L (o :: M) v n) (there : v ∈ o.links ++ R.flatMap Holder.words) : Is L M v n := i.keep r.once (.tail o) gone.closed r.real fun e => gone.holds there e
  have same : ws = o.links := List.ext_getElem (len.trans len'.symm) fun i a' b => by rw [← in_.items i a', a.items i b]
  have hw := holders_words (len'.trans rfl)
  have tag : o.tag = C.arrayTag := by have := sh.in_; simp only [Obj.In, form] at this; exact this.1
  refine ⟨k, ⟨ne, ?_, same ▸ a, len, M, free, lo, hi, ?_, ?_, fun v n q => ?_⟩, ?_⟩
  · have := sh.head; rw [Obj.marks, form, tag, one] at this; exact this
  · rw [rooms_cons ne, List.flatMap_append, same, hw.2, List.nil_append, ← room, List.flatMap_cons, List.flatMap_append, holders_notes]; exact g.gone fun S h => Agrees.gone r one (g.noted _ h)
  · show Right L M (List.flatMap Holder.words (_ ++ R)); rw [List.flatMap_append, same, hw.1]; exact gone
  · rcases List.mem_cons.1 q with q | q
    · cases q
    rcases List.mem_append.1 q with q | q
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 q
      rw [holders, List.getElem?_zipWith] at hi
      by_cases l : i < ms.length
      · have l' : i < ws.length := len ▸ l
        rw [List.getElem?_eq_getElem l', List.getElem?_eq_getElem l] at hi
        cases hi
        subst same
        exact keep (links i l) (List.mem_append_left _ (List.getElem_mem l'))
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt l)] at hi
        cases e : ws[i]? with
        | none => rw [e] at hi; cases hi
        | some => rw [e] at hi; cases hi
    · exact keep (vals v n q) (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, q, .head _⟩))
  · have x := in_.room; rw [a.room] at x
    have x := congrArg BitVec.toNat x
    have := a.below; have := in_.below
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at x; exact x

/-! ## A new block for a row -/

/-- **Math:** biggerOf(a, b) = max(a, b) -/
@[noinline] def biggerOf (a b : UInt64) : UInt64 := if a ≤ b then b else a
theorem biggerOf_is (a b : UInt64) : (biggerOf a b).toNat = max a.toNat b.toNat := by
  unfold biggerOf; split <;> rename_i h
  · have : a.toNat ≤ b.toNat := h; omega
  · have : ¬ a.toNat ≤ b.toNat := h; omega

/-- **A new block for a row** that needs `n` boxes. 0 means that there's no room. The second number is how many boxes it has. -/
def newRow (C : Counts L) (desk n : Word) (R : Erased (List Holder)) (P : Pool) (h : Fine C desk P.bytes.out R.out) :
    {r : Word × Word × Pool // Taken C desk (rowRoom n.toNat) P R.out r.1 r.2.2 ∧ (r.1 ≠ 0 → r.2.1.toNat = rowRoom n.toNat ∧ IsSize (rowRoom n.toNat))} :=
  let s := roomWord ⟨n⟩
  if few : s < ⟨n⟩ then ⟨(0, 0, P), ⟨Fine.nothing.2 h, fun h => absurd rfl h, fun _ => Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.sub_le ..) (BitVec.isLt _)) (roomWord_huge (n := ⟨n⟩) few)⟩, fun h => absurd rfl h⟩
  else
    have enough : n.toNat ≤ s.toNat := Nat.le_of_not_lt few
    have half : n.toNat ≤ 2 ^ 63 := Nat.le_of_not_lt fun big => few (((roomFrom_is (n := ⟨n⟩) 58 5 32 rfl (by decide) rfl fun j a b => by omega).2 big))
    have is : s.toNat = rowRoom n.toNat := roomWord_is (n := ⟨n⟩) half
    have ok := (rowRoom_size half).1
    let r := takeAt C desk s.toNat (slotWord s).toNat R P ⟨h, is ▸ ok, slotWord_is (is ▸ ok)⟩
    ⟨(r.1.1, s.toBitVec, r.1.2), by rw [← is]; exact r.2, fun _ => ⟨is, ok⟩⟩

theorem Taken.same {P P' : Pool} (h : Taken C desk n P R a P') (e : R = R') : Taken C desk n P R' a P' := e ▸ h

theorem room_same {x : Word} {i j : Nat} (e : i = j) (h : x.toNat = rowRoom i ∧ IsSize (rowRoom i)) : x.toNat = rowRoom j ∧ IsSize x.toNat := by subst e; exact ⟨h.1, h.1 ▸ h.2⟩

theorem Copying.count {c₀ : Piece} {i j : Nat} (h : Copying C desk c₀ c a w r i i R) (e : i = j) : Copying C desk c₀ c a w r j j R := e ▸ h

/-! ## An array to yourself -/

/-- What `ownArray` promises. `r.1` is the array, and nobody else has it. `r.2.1` is what's left to let go of: the old one, if this is a copy.

**English:** there's room for at least `k` things in it. 0 means that there was no room for a copy, and then you still have what you had. -/
structure Owned (C : Counts L) (desk w : Word) (ms : List Made) (k : Nat) (P : Pool) (R : List Holder) (r : Word × Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ n ws mo, OpenArray C desk r.2.2.bytes.out r.1 n ws ms (.value r.2.1 mo :: R) ∧ L.rows.linksAt + 8 * k ≤ n ∧
    P.bytes.out.left desk ≤ r.2.2.bytes.out.left desk + rowRoom (L.rows.linksAt + 8 * max k ms.length)
  none  : r.1 = 0 → Fine C desk r.2.2.bytes.out (.value r.2.1 (.array ms) :: R) ∧ P.bytes.out.left desk < rowRoom (L.rows.linksAt + 8 * max k ms.length)

theorem Fine.can_array (h : Fine C desk c (.value w (.array ms) :: R)) : L.real w ∧ Can c w C.headAt ∧ Can c w L.rows.sizeAt ∧ Can c w C.roomAt ∧ (c.num (w.toNat + L.rows.sizeAt)).toNat = ms.length ∧
    ∃ n ws, ArrayIn C c w n ws ∧ ws.length = ms.length ∧ (c.num (w.toNat + C.roomAt)).toNat = (n - L.rows.linksAt) / 8 ∧ (∀ y, Tile.Has (w.toNat, n) y → c.Has y) := by
  obtain ⟨real, n, ws, a, len, has, -⟩ := h.array_at (.head _)
  have f := C.row_first.1; have fits := a.fits; have below := a.below
  have can (i : Nat) (hi : i + 8 ≤ n) : Can c w i := ⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩
  refine ⟨real, can _ (by omega), can _ (by omega), can _ (by omega), ?_, n, ws, a, len, ?_, has⟩
  · rw [a.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), len]
  · rw [a.room, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **After the copy.** The block `a` has everything in it, and each thing has one holder more. Now it gets a head of its own. -/
theorem copied {c₀ c₁ : Piece} (new : Fine C desk c₀ (.room a r :: .value w (.array ms) :: R)) (ne : a ≠ 0) (ok : IsSize r) (in₀ : ArrayIn C c₀ w n ws) (len : ws.length = ms.length)
    (fits : L.rows.linksAt + 8 * ws.length ≤ r) (cp : Copying C desk c₀ c₁ a w r (L.rows.linksAt / 8 + ws.length) (L.rows.linksAt / 8 + ws.length) (.value w (.array ms) :: R))
    (sh : SharingRow C desk c₁ c w n ws ms ws.length (.room a r :: .value w (.array ms) :: R)) :
    let c₂ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) (C.arrayHead)
    let c₃ := c₂.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (BitVec.ofNat 64 ws.length)
    let c₄ := c₃.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (BitVec.ofNat 64 ((r - L.rows.linksAt) / 8))
    Can c a C.headAt ∧ Can c₂ a L.rows.sizeAt ∧ Can c₃ a C.roomAt ∧ OpenArray C desk c₄ a r ws ms (.value w (.array ms) :: R) ∧ c₄.left desk = c₀.left desk := by
  have f := C.row_first.1; have ap := C.row_apart
  have big := (new.room_has ne).1
  have fine : Fine C desk c (.room a r :: (holders ws ms ++ .value w (.array ms) :: R)) := by
    refine sh.fine.perm ?_
    rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_of_eq len.symm)]
    exact List.perm_middle
  intro c₂ c₃ c₄
  have w₁ := fine.write ne (C.arrayHead) (i := C.headAt) (by omega)
  have w₂ := w₁.1.write ne (BitVec.ofNat 64 ws.length) (i := L.rows.sizeAt) (by omega)
  have w₃ := w₂.1.write ne (BitVec.ofNat 64 ((r - L.rows.linksAt) / 8)) (i := C.roomAt) (by omega)
  refine ⟨fine.can_room ne (by omega), w₁.1.can_room ne (by omega), w₂.1.can_room ne (by omega), ⟨ne, ?_, ⟨?_, ?_, fun i hi => ?_, fits, ok, big⟩, len, w₃.1⟩, ?_⟩
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans (Piece.num_putNum _ (by omega) _)
  · exact (num_far _ (by omega) (by omega) (by omega)).trans (Piece.num_putNum _ (by omega) _)
  · exact Piece.num_putNum _ (by omega) _
  · refine ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans ((num_far _ (by omega) (by omega) (by omega)).trans ?_)
    have e : L.rows.linksAt + 8 * i = 8 * (L.rows.linksAt / 8 + i) := by omega
    rw [e]
    refine (Piece.num_same (by omega) fun y hy => sh.rooms a r (.head _) ne y (by simp only [Tile.Has] at *; omega)).trans ((cp.done _ (by omega)).trans ?_)
    rw [← e]; exact in₀.items i hi
  · exact w₃.2.trans (w₂.2.trans (w₁.2.trans (sh.left.trans cp.left)))

-- `hn` in there proves that nothing gets lost when it works out how much memory it needs.
set_option linter.panic false in
/-- **An array to yourself**, with room for at least `k` things. If nobody else has it and there's enough room, it's the same one. Otherwise it's a copy, and you still have the old one too. -/
def ownArray (C : Counts L) (desk w k : Word) (ms : Erased (List Made)) (R : Erased (List Holder)) (P : Pool) (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: R.out) ∧ L.rows.linksAt + 8 * k.toNat < 2 ^ 64 ∧ Few C R.out 1) :
    {r : Word × Word × Pool // Owned C desk w ms.out k.toNat P R.out r} :=
  have can := h.1.can_array
  let head := P.get w C.headAt can.2.1
  let size := P.get w L.rows.sizeAt can.2.2.1
  let cap := P.get w C.roomAt can.2.2.2.1
  have hs : size.toNat = ms.out.length := by simp only [size, Pool.get_eq]; exact can.2.2.2.2.1
  if one : C.count.get head = 1 ∧ k.toNat ≤ cap.toNat then ⟨(w, L.bare 0, P), by
    obtain ⟨-, -, -, -, -, n, ws, a, len, room, -⟩ := h.1.can_array
    simp only [head, cap, Pool.get_eq] at one
    refine ⟨fun _ => ?_, fun z => absurd z h.1.not_zero⟩
    have f : Fine C desk P.bytes.out (.value w (.array ms.out) :: .value (L.bare 0) (.cell 0 []) :: R.out) := (h.1.addBare 0 (by decide)).perm (List.Perm.swap ..)
    obtain ⟨k', o, e⟩ := f.open_array one.1 a len
    have le : k.toNat ≤ (P.bytes.out.num (w.toNat + C.roomAt)).toNat := one.2
    refine ⟨k', ws, _, o, ?_, Nat.le_add_right ..⟩
    have := o.in_.fits; omega⟩
  else
    let need := biggerOf ⟨size⟩ ⟨k⟩ * 8 + ⟨BitVec.ofNat 64 L.rows.linksAt⟩
    have hn : need.toNat = L.rows.linksAt + 8 * max k.toNat ms.out.length := by
      obtain ⟨-, -, -, -, -, n, ws, a, len, room, -⟩ := h.1.can_array
      have := a.fits; have := a.below
      have l := biggerOf_is ⟨size⟩ ⟨k⟩
      simp only [need, UInt64.toNat_add, UInt64.toNat_mul, l]
      show (max size.toNat k.toNat * 8 % 2 ^ 64 + L.rows.linksAt % 2 ^ 64) % 2 ^ 64 = _
      rw [hs]; have := h.2.1; omega
    let new := newRow C desk need.toBitVec (.mk (.value w (.array ms.out) :: R.out)) P h.1.ghost'
    have nn : need.toBitVec.toNat = L.rows.linksAt + 8 * max k.toNat ms.out.length := hn
    have t : Taken C desk (rowRoom (L.rows.linksAt + 8 * max k.toNat ms.out.length)) P (.value w (.array ms.out) :: R.out) new.1.1 new.1.2.2 := by rw [← nn]; exact new.2.1.same (Erased.out_mk _)
    if z : new.1.1 = 0 then ⟨(0, w, new.1.2.2), fun h => absurd rfl h, fun _ => ⟨Fine.nothing.1 (z ▸ t.fine), t.full z⟩⟩
    else
      let a := new.1.1
      let r := new.1.2.1
      have ok : r.toNat = rowRoom (L.rows.linksAt + 8 * max k.toNat ms.out.length) ∧ IsSize r.toNat := room_same nn (new.2.2 z)
      have fine : Fine C desk new.1.2.2.bytes.out (.room a r.toNat :: .value w (.array ms.out) :: R.out) := by rw [ok.1]; exact t.fine
      have big : L.rows.linksAt + 8 * max k.toNat ms.out.length ≤ r.toNat := by rw [ok.1]; exact le_rowRoom _
      have old := fine.array_at (.tail _ (.head _))
      let n : Erased Nat := .mk old.2.choose
      let ws : Erased (List Word) := .mk old.2.choose_spec.choose
      have o : ArrayIn C new.1.2.2.bytes.out w n.out ws.out ∧ ws.out.length = ms.out.length ∧ (∀ y, Tile.Has (w.toNat, n.out) y → new.1.2.2.bytes.out.Has y) ∧ Tile.Apart (a.toNat, r.toNat) (w.toNat, n.out) := by
        have s := old.2.choose_spec.choose_spec
        simp only [n, ws, Erased.out_mk]; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.2 a r.toNat (.head _) z⟩
      have f := C.row_first.1
      let words : Word := BitVec.ofNat 64 (L.rows.linksAt / 8) + size
      have hw : words.toNat = L.rows.linksAt / 8 + ws.out.length := by
        have := o.1.fits; have := o.1.below
        simp only [words]; rw [BitVec.toNat_add, hs, BitVec.toNat_ofNat, o.2.1]; omega
      let P₁ := copyWords C desk a w 0 words (.mk r.toNat) (.mk new.1.2.2.bytes.out) (.mk (.value w (.array ms.out) :: R.out)) new.1.2.2 (by
        simp only [Erased.out_mk]
        have := o.1.fits; have := o.1.below; have ap := o.2.2.2
        exact ⟨fine, z, by rw [hw]; omega, ⟨by rw [hw]; omega, fun y hy => o.2.2.1 y (by simp only [Tile.Has] at *; omega)⟩, by simp only [Tile.Apart] at ap; omega, fun _ _ => rfl, nofun, rfl, Nat.zero_le _⟩)
      have c₁ : Copying C desk new.1.2.2.bytes.out P₁.1.bytes.out a w r.toNat words.toNat words.toNat (.value w (.array ms.out) :: R.out) := by have := P₁.2; simpa only [Erased.out_mk] using this
      let P₂ := shareRow C desk w 0 size n ws ms (.mk P₁.1.bytes.out) (.mk (.room a r.toNat :: .value w (.array ms.out) :: R.out)) P₁.1 (by
        simp only [Erased.out_mk]
        have ap := o.2.2.2; have f' := o.1.fits; have b' := o.1.below; have ap' := C.row_apart
        have far (i : Nat) (hi : i + 8 ≤ n.out) : P₁.1.bytes.out.num (w.toNat + i) = new.1.2.2.bytes.out.num (w.toNat + i) :=
          Piece.num_same (by omega) fun y hy => c₁.same y (by simp only [Tile.Has, Tile.Apart] at *; omega)
        exact ⟨⟨c₁.fine, .tail _ (.head _), ⟨(far _ (by omega)).trans o.1.size, (far _ (by omega)).trans o.1.room, fun i hi => (far _ (by omega)).trans (o.1.items i hi), f', o.1.ok, b'⟩, o.2.1, fun _ _ _ _ _ _ => rfl, rfl, Nat.zero_le _⟩, hs.trans o.2.1.symm, (h.2.2.value.block z (l := ws.out.length) (by omega)).less (by omega)⟩)
      have k := copied fine z ok.2 o.1 o.2.1 (by omega) (c₁.count hw) (by have := P₂.2; simpa only [Erased.out_mk] using this)
      have hz : size = BitVec.ofNat 64 ws.out.length := by
        have := o.1.fits; have := o.1.below
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hs, o.2.1]
      have hr : (r - BitVec.ofNat 64 L.rows.linksAt) >>> 3 = BitVec.ofNat 64 ((r.toNat - L.rows.linksAt) / 8) := by
        have := r.isLt
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
      let P₃ := P₂.1.set a C.headAt (C.arrayHead) k.1
      have e₃ : P₃.bytes.out = _ := Pool.set_out ..
      let P₄ := P₃.set a L.rows.sizeAt size (by rw [e₃]; exact k.2.1)
      have e₄ : P₄.bytes.out = _ := Pool.set_out ..
      let P₅ := P₄.set a C.roomAt ((r - BitVec.ofNat 64 L.rows.linksAt) >>> 3) (by rw [e₄, e₃, hz]; exact k.2.2.1)
      have e₅ : P₅.bytes.out = _ := Pool.set_out ..
      ⟨(a, w, P₅), fun _ => ⟨r.toNat, ws.out, .array ms.out, by
        dsimp only
        rw [e₅, e₄, e₃, hz, hr]
        refine ⟨k.2.2.2.1, by omega, ?_⟩
        rw [k.2.2.2.2]; exact t.left z⟩, fun e => absurd e z⟩

end LeanLean
