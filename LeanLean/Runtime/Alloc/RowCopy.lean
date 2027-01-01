import LeanLean.Runtime.Core.RowRoom
import LeanLean.Runtime.Alloc.Steps

/-! # Layer 5: copying what's in a row

Two loops. One copies eight boxes at a time from one block to another. The other one goes through an array and gives each thing in it one holder more. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {m : Made} {n r : Nat}

attribute [local instance] lowestFirst

/-! ## Writing in an empty block -/

/-- **You may write what you like in an empty block in your hand.** -/
theorem Fine.write (h : Fine C desk c (.room a n :: R)) (ne : a ≠ 0) (v : Word) {i : Nat} (le : i + 8 ≤ n) :
    Fine C desk (c.putNum (BitVec.ofNat 64 (a.toNat + i)) v) (.room a n :: R) ∧ (c.putNum (BitVec.ofNat 64 (a.toNat + i)) v).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  rw [rooms_cons ne] at g
  have k := g.write v le
  exact ⟨⟨M, free, lo, _, by rw [rooms_cons ne]; exact k.1, r, vals⟩, k.1.left.trans g.left.symm⟩

/-- The boxes of an empty block. -/
theorem Fine.room_has (h : Fine C desk c (.room a n :: R)) (ne : a ≠ 0) : a.toNat + n < 2 ^ 64 ∧ ∀ y, Tile.Has (a.toNat, n) y → c.Has y := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  rw [rooms_cons ne] at g
  exact ⟨(g.room_in (.head _)).2.2.2, fun y hy => g.room_has (.head _) hy⟩

/-- Eight boxes that aren't among the ones that changed. -/
theorem num_far (v : Word) {i j : Nat} (hi : a.toNat + i + 8 ≤ 2 ^ 64) (hj : w.toNat + j + 8 ≤ 2 ^ 64) (off : w.toNat + j + 8 ≤ a.toNat + i ∨ a.toNat + i + 8 ≤ w.toNat + j) :
    (c.putNum (BitVec.ofNat 64 (a.toNat + i)) v).num (w.toNat + j) = c.num (w.toNat + j) := Piece.num_putNum_other _ (by omega) (by omega) _ (by omega)

/-! ## Eight boxes at a time -/

/-- **What's true each time around the loop.** `c₀` is the memory at the start. The first `i` words are copied, and outside of the block nothing changed. -/
structure Copying (C : Counts L) (desk : Word) (c₀ c : Piece) (a w : Word) (r n i : Nat) (R : List Holder) : Prop where
  fine : Fine C desk c (.room a r :: R)
  there : a ≠ 0
  fits : 8 * n ≤ r
  source : w.toNat + 8 * n ≤ 2 ^ 64 ∧ ∀ y, Tile.Has (w.toNat, 8 * n) y → c₀.Has y
  apart : w.toNat + 8 * n ≤ a.toNat ∨ a.toNat + r ≤ w.toNat
  same : ∀ y, ¬ Tile.Has (a.toNat, r) y → c y = c₀ y
  done : ∀ j, j < i → c.num (a.toNat + 8 * j) = c₀.num (w.toNat + 8 * j)
  left : c.left desk = c₀.left desk
  upto : i ≤ n

namespace Copying
variable {c₀ : Piece} {i : Nat}

theorem from_ (h : Copying C desk c₀ c a w r n i R) (more : i < n) : Can c w (0 + 8 * i) ∧ c.num (w.toNat + (0 + 8 * i)) = c₀.num (w.toNat + 8 * i) := by
  have := h.source.1; have ap := h.apart; have fits := h.fits
  refine ⟨⟨Nat.le_refl _, by omega, fun y hy => ?_⟩, ?_⟩
  · rw [Piece.Has, h.same y (by simp only [Tile.Has] at *; omega)]
    exact h.source.2 y (by simp only [Tile.Has] at *; omega)
  · rw [Nat.zero_add]; exact Piece.num_same (by omega) fun y hy => h.same y (by simp only [Tile.Has] at *; omega)

theorem next (h : Copying C desk c₀ c a w r n i R) (more : i < n) :
    Can c a (0 + 8 * i) ∧ Copying C desk c₀ (c.putNum (BitVec.ofNat 64 (a.toNat + (0 + 8 * i))) (c₀.num (w.toNat + 8 * i))) a w r n (i + 1) R := by
  have fits := h.fits
  have k := h.fine.write h.there (c₀.num (w.toNat + 8 * i)) (i := 0 + 8 * i) (by omega)
  have big := h.fine.room_has h.there
  refine ⟨h.fine.can_room h.there (by omega), k.1, h.there, fits, h.source, h.apart, fun y hy => ?_, fun j hj => ?_, k.2.trans h.left, more⟩
  · rw [Piece.putNum_other (by omega) (by simp only [Tile.Has] at *; omega)]; exact h.same y hy
  · by_cases e : j = i
    · subst e; rw [Nat.zero_add]; exact Piece.num_putNum _ (by omega) _
    · rw [num_far _ (by omega) (by omega) (by omega)]; exact h.done j (by omega)
end Copying

/-- The word for box `8n` after `w` can be changed. -/
def Pool.setNext (P : Pool) (s n : Word) (o : Nat) (v : Word) (h : Can P.bytes.out s (o + 8 * n.toNat)) : Pool :=
  P.setAt ((n * 8 + s).setWidth 64 + BitVec.ofNat 64 o) (s.toNat + (o + 8 * n.toNat)) v (by
    have := h.room
    have at_ : (n * 8 + s).setWidth 64 + BitVec.ofNat 64 o = BitVec.ofNat 64 (s.toNat + (o + 8 * n.toNat)) := by
      have e : (n * 8 + s).toNat = s.toNat + 8 * n.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (a := n.toNat * 8) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [box_at h.narrow (by omega), e]; congr 1; omega
    exact ⟨at_, by rw [at_, ← h.at_]; exact h.row⟩)
theorem Pool.setNext_out (P : Pool) (s n : Word) (o : Nat) (v : Word) (h) : (P.setNext s n o v h).bytes.out = P.bytes.out.putNum (BitVec.ofNat 64 (s.toNat + (o + 8 * n.toNat))) v := by
  rw [Pool.setNext, Pool.setAt_bytes, Erased.out_mk]

theorem word_next {i : Word} {n : Nat} (h : i.toNat < n) (small : n < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add]; show (i.toNat + 1) % 2 ^ 64 = _; omega

/-- **Copy `n` words** from `w` to `a`, from number `i` on. -/
def copyWords (C : Counts L) (desk a w i n : Word) (r : Erased Nat) (c₀ : Erased Piece) (R : Erased (List Holder)) (P : Pool)
    (h : Copying C desk c₀.out P.bytes.out a w r.out n.toNat i.toNat R.out) : {P' : Pool // Copying C desk c₀.out P'.bytes.out a w r.out n.toNat n.toNat R.out} :=
  if e : i = n then ⟨P, by subst e; exact h⟩ else
    have more : i.toNat < n.toNat := Nat.lt_of_le_of_ne h.upto fun k => e (BitVec.eq_of_toNat_eq k)
    let x := P.next w i 0 (h.from_ more).1
    copyWords C desk a w (i + 1) n r c₀ R (P.setNext a i 0 x (h.next more).1) (by
      simp only [x, Pool.next_eq]
      rw [Pool.setNext_out, (h.from_ more).2, word_next more (by have := h.source.1; omega)]; exact (h.next more).2)
termination_by n.toNat - i.toNat
decreasing_by rw [word_next more (by have := h.source.1; omega)]; omega

/-! ## What's in an array -/

theorem linked_links (words : Nat → Word) (ms : List Made) : (linkedTo words (ms.map .linked)).filterMap Part.link? = ms.mapIdx fun i _ => words i := by
  induction ms generalizing words with
  | nil => rfl
  | cons m ms ih => rw [List.map_cons, linkedTo_cons, List.filterMap_cons, List.mapIdx_cons]; simp only [Part.link?]; rw [ih]

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **Math:** at w it says that there are k things, that there's room for ⌊(r − linksAt) / 8⌋, and that link i is wsᵢ

**English:** what an array looks like in memory. `r` is how many boxes it has, and `ws` are its links. -/
structure ArrayIn (C : Counts L) (c : Piece) (w : Word) (r : Nat) (ws : List Word) : Prop where
  size  : c.num (w.toNat + L.rows.sizeAt) = BitVec.ofNat 64 ws.length
  room  : c.num (w.toNat + C.roomAt) = BitVec.ofNat 64 ((r - L.rows.linksAt) / 8)
  items : ∀ i (h : i < ws.length), c.num (w.toNat + (L.rows.linksAt + 8 * i)) = ws[i]
  fits  : L.rows.linksAt + 8 * ws.length ≤ r
  ok    : IsSize r
  below : w.toNat + r < 2 ^ 64

theorem Good.array {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj} {ms : List Made} {Q : List Word} (g : Good C desk c M free rooms lo hi notes) (r : Right L M Q) (mem : o ∈ M) (is : Is L M o.at_ (.array ms)) :
    ∃ n, o.form = .array n ∧ o.room L = n ∧ ArrayIn C c o.at_ n o.links ∧ ∃ len : o.links.length = ms.length, ∀ i (h : i < ms.length), Is L M (o.links[i]'(len ▸ h)) ms[i] := by
  obtain ⟨w, hw⟩ : ∃ w, w = o.at_ := ⟨_, rfl⟩
  rw [← hw] at is; have hw := hw.symm
  cases is with
  | array o' n mem' at_' form words parts links =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    have sh := (g.shown o mem).array form
    have ok := (g.shown o mem).size; rw [sh.1] at ok
    have bound := (g.cell_in mem).2.2.2; rw [sh.1] at bound
    have e : o.links = ms.mapIdx fun i _ => words i := by rw [Obj.links, parts, linked_links]
    refine ⟨n, form, sh.1, ⟨sh.2.2.1, sh.2.2.2.1, sh.2.2.2.2, sh.2.1, ok, bound⟩, by rw [e, List.length_mapIdx], fun i h => ?_⟩
    have : o.links[i]'(by rw [e, List.length_mapIdx]; exact h) = words i := by simp only [e, List.getElem_mapIdx]
    rw [this]; exact links i ms[i] (by rw [List.getElem?_map, List.getElem?_eq_getElem h]; rfl)

/-- An array that you hold: it's in the books. -/
theorem Fine.array_at {ms : List Made} (h : Fine C desk c R) (mem : .value w (.array ms) ∈ R) : L.real w ∧ ∃ n ws, ArrayIn C c w n ws ∧ ws.length = ms.length ∧ (∀ y, Tile.Has (w.toNat, n) y → c.Has y) ∧
    (∀ i (h : i < ms.length) (h' : i < ws.length), Seen C desk c R [(ws[i], ms[i])]) ∧ ∀ a k, .room a k ∈ R → a ≠ 0 → Tile.Apart (a.toNat, k) (w.toNat, n) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w _ mem
  obtain ⟨o, hm, rfl⟩ : ∃ o ∈ M, o.at_ = w := by cases is with | array o n mem at_ => exact ⟨o, mem, at_⟩
  obtain ⟨n, form, room, a, len, links⟩ := g.array r hm is
  refine ⟨r.real o hm, n, o.links, a, len, fun y hy => g.cell_has hm (by simp only [Tile.Has, Obj.tile, room] at *; exact hy), fun i h h' => ⟨M, free, lo, hi, g, r, vals, fun p q => ?_⟩, fun a k mem ne => ?_⟩
  · obtain rfl := List.mem_singleton.1 q
    exact ⟨links i h, r.closed o hm _ (List.getElem_mem h')⟩
  · have := (Good.apart_iff.1 g.tiled.apart).2.2.2.2.2.1 (a, k) (List.mem_flatMap.2 ⟨_, mem, by rw [Holder.rooms, ite_eq_right ne]; exact .head _⟩) o hm
    rw [Obj.tile, room] at this; exact this

/-! ## Sharing changes only heads -/

theorem Good.head_far {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o p : Obj} (g : Good C desk c M free rooms lo hi notes) (hp : p ∈ M) (hm : o ∈ M) (v : Word) {i : Nat} (hi' : i + 8 ≤ o.room L)
    (off : C.headAt + 8 ≤ i ∨ i + 8 ≤ C.headAt) : (c.putNum (BitVec.ofNat 64 (p.at_.toNat + C.headAt)) v).num (o.at_.toNat + i) = c.num (o.at_.toNat + i) := by
  have cp := g.cell_in hp; have co := g.cell_in hm
  have hin := (g.shown p hp).heads
  refine num_far v (by omega) (by omega) ?_
  by_cases same : p = o
  · subst same; omega
  · obtain ⟨-, -, -, -, cells, -⟩ := Good.apart_iff.1 g.tiled.apart
    have cells := List.pairwise_iff_getElem.1 (List.pairwise_map.1 cells)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have : i ≠ j := by rintro rfl; exact same rfl
    rcases Nat.lt_or_gt_of_ne this with h | h
    · have := cells i j hi hj h; simp only [Tile.Apart, Obj.tile] at this; omega
    · have := cells j i hj hi h; simp only [Tile.Apart, Obj.tile] at this; omega

/-- Sharing something changes nothing in an empty block that somebody has in hand, and nothing about what's in an array. -/
theorem Shared.keeps {P P' : Pool} {x : Word} (seen : Seen C desk P.bytes.out R [(x, m)]) (s : Shared C desk P x R' P') :
    (∀ a n, .room a n ∈ R → a ≠ 0 → ∀ y, Tile.Has (a.toNat, n) y → P'.bytes.out y = P.bytes.out y) ∧
      ∀ w ms, .value w (.array ms) ∈ R → ∀ n ws, ArrayIn C P.bytes.out w n ws → ws.length = ms.length → ArrayIn C P'.bytes.out w n ws := by
  rcases s.only with e | ⟨real, v, e⟩
  · rw [e]; exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ a _ => a⟩
  obtain ⟨M, free, lo, hi, h⟩ := seen
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((h.seen _ (.head _)).2 real)
  have cp := h.good.cell_in hp; have hin := (h.good.shown p hp).heads
  rw [e]
  refine ⟨fun a n mem ne y hy => ?_, fun w ms mem n ws a len => ?_⟩
  · have rm := (Good.apart_iff.1 h.good.tiled.apart).2.2.2.2.2.1 (a, n) (List.mem_flatMap.2 ⟨_, mem, by rw [Holder.rooms, ite_eq_right ne]; exact .head _⟩) p hp
    exact Piece.putNum_other (by omega) (by simp only [Tile.Has, Tile.Apart, Obj.tile] at *; omega)
  · have is := h.vals w _ mem
    obtain ⟨o, hm, rfl⟩ : ∃ o ∈ M, o.at_ = w := by cases is with | array o n mem at_ => exact ⟨o, mem, at_⟩
    obtain ⟨n', form, room, a', len', -⟩ := h.good.array h.right hm is
    have f := C.row_first.1; have ap := C.row_apart; have fits := a'.fits
    have l := a.fits
    have far (i : Nat) (hi : i + 8 ≤ n') (off) := h.good.head_far hp hm v (i := i) (by rw [room]; exact hi) off
    exact ⟨(far _ (by omega) (by omega)).trans a.size, (far _ (by omega) (by omega)).trans a.room, fun i hi => (far _ (by omega) (by omega)).trans (a.items i hi), a.fits, a.ok, a.below⟩

/-! ## One holder more for each thing in an array -/

theorem holders_words {ws : List Word} {ms : List Made} (len : ws.length = ms.length) : (holders ws ms).flatMap Holder.words = ws ∧ (holders ws ms).flatMap Holder.rooms = [] := by
  induction ws generalizing ms with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    cases ms with
    | nil => cases len
    | cons m ms =>
      have := ih (Nat.succ.inj len)
      simp only [holders, List.zipWith_cons_cons, List.flatMap_cons, Holder.words, Holder.rooms, List.singleton_append, List.nil_append] at *
      exact ⟨by rw [this.1], this.2⟩

theorem holders_take {ws : List Word} {ms : List Made} {i : Nat} (h : i < ws.length) (h' : i < ms.length) (len : ws.length = ms.length) :
    (holders (ws.take (i + 1)) (ms.take (i + 1))).Perm (.value ws[i] ms[i] :: holders (ws.take i) (ms.take i)) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', holders, holders, List.zipWith_append (by simp [len])]
  simp only [Option.toList_some, List.zipWith_cons_cons, List.zipWith_nil_left]
  exact List.perm_append_singleton _ _

-- `upto` says that there are at least `i` links, and `len` that there are as many values.
set_option linter.panic false in
/-- **What's true each time around the loop.** The first `i` things in the array have one holder more by now. -/
structure SharingRow (C : Counts L) (desk : Word) (c₀ c : Piece) (w : Word) (n : Nat) (ws : List Word) (ms : List Made) (i : Nat) (R : List Holder) : Prop where
  fine : Fine C desk c (holders (ws.take i) (ms.take i) ++ R)
  mem  : .value w (.array ms) ∈ R
  in_  : ArrayIn C c w n ws
  len  : ws.length = ms.length
  rooms : ∀ a k, .room a k ∈ R → a ≠ 0 → ∀ y, Tile.Has (a.toNat, k) y → c y = c₀ y
  left : c.left desk = c₀.left desk
  upto : i ≤ ws.length

namespace SharingRow
variable {c₀ : Piece} {i : Nat} {ws : List Word} {ms : List Made}

theorem now (h : SharingRow C desk c₀ c w n ws ms i R) (more : i < ws.length) : Can c w (L.rows.linksAt + 8 * i) ∧ c.num (w.toNat + (L.rows.linksAt + 8 * i)) = ws[i] ∧
    Seen C desk c (holders (ws.take i) (ms.take i) ++ R) [(ws[i], ms[i]'(h.len ▸ more))] := by
  obtain ⟨-, n', ws', a, len, has, seen, -⟩ := h.fine.array_at (List.mem_append_right _ h.mem)
  have fits := a.fits; have below := a.below; have l := h.len
  have at_ := a.items i (by omega)
  have e : ws'[i]'(by omega) = ws[i] := by rw [← at_, h.in_.items i more]
  refine ⟨⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩, h.in_.items i more, ?_⟩
  rw [← e]; exact seen i _ _

theorem next {Q P : Pool} (h : SharingRow C desk c₀ Q.bytes.out w n ws ms i R) (more : i < ws.length)
    (s : Shared C desk Q ws[i] (.value ws[i] (ms[i]'(h.len ▸ more)) :: (holders (ws.take i) (ms.take i) ++ R)) P) : SharingRow C desk c₀ P.bytes.out w n ws ms (i + 1) R := by
  have k := s.keeps (h.now more).2.2
  refine ⟨s.fine.perm ?_, h.mem, k.2 w ms (List.mem_append_right _ h.mem) n ws h.in_ h.len, h.len, fun a r m ne y hy => (k.1 a r (List.mem_append_right _ m) ne y hy).trans (h.rooms a r m ne y hy), s.left.trans h.left, more⟩
  exact ((holders_take more (h.len ▸ more) h.len).append_right R).symm

end SharingRow

/-- What thing number `i` is made of. -/
def itemMade (ms : List Made) (i : Nat) : Made := ms[i]?.getD .other
theorem itemMade_eq {ms : List Made} {i : Nat} (h : i < ms.length) : itemMade ms i = ms[i] := by rw [itemMade, List.getElem?_eq_getElem h]; rfl

-- `len` in `SharingRow` says that there are as many words as values, and `more` that `i` is one of them.
set_option linter.panic false in
/-- **One holder more** for each thing in the array `w`, from number `i` on. There are `k` of them. -/
def shareRow (C : Counts L) (desk w i k : Word) (n : Erased Nat) (ws : Erased (List Word)) (ms : Erased (List Made)) (c₀ : Erased Piece) (R : Erased (List Holder)) (P : Pool)
    (h : SharingRow C desk c₀.out P.bytes.out w n.out ws.out ms.out i.toNat R.out ∧ k.toNat = ws.out.length ∧ Space C R.out ws.out.length) :
    {P' : Pool // SharingRow C desk c₀.out P'.bytes.out w n.out ws.out ms.out ws.out.length R.out} :=
  if e : i = k then ⟨P, by rw [← h.2.1, ← e]; exact h.1⟩ else
    have more : i.toNat < ws.out.length := Nat.lt_of_le_of_ne h.1.upto fun j => e (BitVec.eq_of_toNat_eq (j.trans h.2.1.symm))
    have small : ws.out.length < 2 ^ 64 := h.2.1 ▸ k.isLt
    let x := P.next w i L.rows.linksAt (h.1.now more).1
    have hx : x = ws.out[i.toNat] := (P.next_eq ..).trans (h.1.now more).2.1
    let P' := share C desk x (.mk (itemMade ms.out i.toNat)) (.mk (holders (ws.out.take i.toNat) (ms.out.take i.toNat) ++ R.out)) P (by
      rw [Erased.out_mk, Erased.out_mk, itemMade_eq (h.1.len ▸ more), hx]
      exact ⟨(h.1.now more).2.2, Space.holders (n := i.toNat) (h.2.2.less (by omega)) (by rw [List.length_take]; omega)⟩)
    shareRow C desk w (i + 1) k n ws ms c₀ R P'.1 (by
      have s := P'.2
      simp only [Erased.out_mk, itemMade_eq (h.1.len ▸ more), hx] at s
      exact ⟨by rw [word_next more small]; exact h.1.next more s, h.2⟩)
termination_by k.toNat - i.toNat
decreasing_by rw [word_next more small, h.2.1]; omega

end LeanLean
