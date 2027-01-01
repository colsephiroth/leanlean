import LeanLean.Runtime.Alloc.RowOwn

/-! # Layer 5: writing a string

A string is a block with bytes in it, and it says how many bytes that is and how many letters. A new one is written from the front: `Writing` says how far it's come. Then its head goes in, and it's a value like any other.

If nobody else holds a string and there's room in it, more can go in right where it is. That's what `s ++ t` does. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {m : Made} {n r l k left : Nat} {bs cs : List UInt8}

attribute [local instance] lowestFirst

/-! ## Bytes in a word -/

/-- **Math:** b₀ + 256 · b₁ + 256² · b₂ + … -/
def bytesWord : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesWord bs

theorem bytesWord_at {i : Nat} (h : i < bs.length) : bytesWord bs / 2 ^ (8 * i) % 256 = bs[i].toNat := by
  induction bs generalizing i with
  | nil => cases h
  | cons b bs ih =>
    have := b.toNat_lt
    cases i with
    | zero => simp only [bytesWord, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
    | succ i =>
      have e : 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [e, ← Nat.div_div_eq_div_mul, bytesWord, show (b.toNat + 256 * bytesWord bs) / 256 = bytesWord bs by omega, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ h)

/-- Byte `i` of the word with these bytes. -/
theorem word_byte {i : Nat} (h : i < bs.length) (h8 : i < 8) : (BitVec.ofNat 64 (bytesWord bs)).extractLsb' (8 * i) 8 = bs[i].toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show bs[i].toBitVec.toNat = bs[i].toNat from rfl, ← bytesWord_at h]
  have e : 2 ^ 64 = 2 ^ (8 * i) * (256 * 2 ^ (56 - 8 * i)) := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, show 2 ^ 8 = 256 from rfl, Nat.mod_mul_right_mod]

/-- How many bytes come at the end of a string. -/
def Layout.endSize (L : Layout) : Word := BitVec.ofNat 64 L.rows.ends.length
/-- The bytes that come at the end of a string, as a word. -/
def Layout.endWord (L : Layout) : Word := BitVec.ofNat 64 (bytesWord L.rows.ends)

/-! ## One box of an empty block -/

theorem Piece.has_putByte {c : Piece} {i : Nat} {v : Byte} (h : c.Has (BitVec.ofNat 64 i)) (y : Address 64) : (c.putByte (BitVec.ofNat 64 i) v).Has y ↔ c.Has y := by
  simp only [Piece.Has, Piece.putByte]
  split
  · subst_vars; exact ⟨fun _ => h, fun _ => nofun⟩
  · rfl

theorem Fine.write_byte (h : Fine C desk c (.room a n :: R)) (ne : a ≠ 0) (v : Byte) {i : Nat} (le : i < n) :
    Fine C desk (c.putByte (BitVec.ofNat 64 (a.toNat + i)) v) (.room a n :: R) ∧ (c.putByte (BitVec.ofNat 64 (a.toNat + i)) v).left desk = c.left desk := by
  have big := h.room_has ne
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  rw [rooms_cons ne] at g
  have at_ : (BitVec.ofNat 64 (a.toNat + i)).toNat = a.toNat + i := Address.ofNat_small (by omega)
  have k : Good C desk (c.putByte (BitVec.ofNat 64 (a.toNat + i)) v) M free ((a, n) :: R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) := g.scribble (.head _)
    (fun y hy => Piece.putByte_other (by omega) fun e => hy (by simp only [Tile.Has] at *; omega))
    (Piece.has_putByte (big.2 _ (by simp only [Tile.Has]; omega)))
  exact ⟨⟨M, free, lo, _, by rw [rooms_cons ne]; exact k, r, vals⟩, k.left.trans g.left.symm⟩

/-- Eight boxes that the one that changed isn't among. -/
theorem num_far_byte (v : Byte) {i j : Nat} (hi : a.toNat + i < 2 ^ 64) (hj : a.toNat + j + 8 ≤ 2 ^ 64) (off : j + 8 ≤ i ∨ i < j) :
    (c.putByte (BitVec.ofNat 64 (a.toNat + i)) v).num (a.toNat + j) = c.num (a.toNat + j) :=
  Piece.num_same (by omega) fun y hy => Piece.putByte_other hi fun e => by simp only [Tile.Has] at hy; omega
/-- One box that isn't among the eight that changed. -/
theorem byte_far (v : Word) {i j : Nat} (hi : a.toNat + i + 8 ≤ 2 ^ 64) (hj : a.toNat + j < 2 ^ 64) (off : j < i ∨ i + 8 ≤ j) :
    (c.putNum (BitVec.ofNat 64 (a.toNat + i)) v) (BitVec.ofNat 64 (a.toNat + j)) = c (BitVec.ofNat 64 (a.toNat + j)) :=
  Piece.putNum_other (by omega) fun h => by simp only [Tile.Has] at h; rw [Address.ofNat_small hj] at h; omega

/-! ## What a string looks like -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **Math:** at w it says how long bs is, with what comes at the end, that there's room for r − textAt, and that it has l letters. Byte i is bsᵢ

**English:** what a string looks like in memory. `r` is how many boxes it has. -/
structure TextIn (C : Counts L) (c : Piece) (w : Word) (r : Nat) (bs : List UInt8) (l : Nat) : Prop where
  size  : c.num (w.toNat + L.rows.sizeAt) = BitVec.ofNat 64 (bs ++ L.rows.ends).length
  room  : c.num (w.toNat + C.roomAt) = BitVec.ofNat 64 (r - L.rows.textAt)
  letters : c.num (w.toNat + L.rows.lettersAt) = BitVec.ofNat 64 l
  small : l < 2 ^ 64
  items : ∀ i (h : i < (bs ++ L.rows.ends).length), c (BitVec.ofNat 64 (w.toNat + (L.rows.textAt + i))) = some (bs ++ L.rows.ends)[i].toBitVec
  fits  : L.rows.textAt + (bs ++ L.rows.ends).length ≤ r
  ok    : IsSize r
  below : w.toNat + r < 2 ^ 64

theorem Good.text {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj} {Q : List Word} (g : Good C desk c M free rooms lo hi notes) (r : Right L M Q) (mem : o ∈ M) (is : Is L M o.at_ (.text bs l)) :
    ∃ n, o.form = .text n bs l ∧ o.room L = n ∧ TextIn C c o.at_ n bs l ∧ o.links = [] := by
  obtain ⟨w, hw⟩ : ∃ w, w = o.at_ := ⟨_, rfl⟩
  rw [← hw] at is; have hw := hw.symm
  cases is with
  | text o' n mem' at_' form =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    have sh := g.shown o mem
    have in_ := sh.in_; simp only [Obj.In, form] at in_
    have room : o.room L = n := by rw [Obj.room, form]
    have ok := sh.size; rw [room] at ok
    have bound := (g.cell_in mem).2.2.2; rw [room] at bound
    exact ⟨n, form, room, ⟨in_.2.2.2.1, in_.2.2.2.2.1, in_.2.2.2.2.2.1, in_.2.2.2.2.2.2.1, in_.2.2.2.2.2.2.2, in_.2.2.1, ok, bound⟩, by rw [Obj.links, in_.2.1]; rfl⟩

/-- A string that you hold: it's in the books. -/
theorem Fine.text_at (h : Fine C desk c R) (mem : .value w (.text bs l) ∈ R) : L.real w ∧ ∃ n, TextIn C c w n bs l ∧ (∀ y, Tile.Has (w.toNat, n) y → c.Has y) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w _ mem
  obtain ⟨o, hm, rfl⟩ : ∃ o ∈ M, o.at_ = w := by cases is with | text o n mem at_ => exact ⟨o, mem, at_⟩
  obtain ⟨n, form, room, a, -⟩ := g.text r hm is
  exact ⟨r.real o hm, n, a, fun y hy => g.cell_has hm (by simp only [Tile.Has, Obj.tile, room] at *; exact hy)⟩

/-- Its places can be looked at. -/
theorem Fine.can_text (h : Fine C desk c R) (mem : .value w (.text bs l) ∈ R) : Can c w C.headAt ∧ Can c w L.rows.sizeAt ∧ Can c w C.roomAt ∧ Can c w L.rows.lettersAt := by
  obtain ⟨-, n, a, has⟩ := h.text_at mem
  have f := C.row_first.2.2; have fits := a.fits; have below := a.below
  have can (i : Nat) (hi : i + 8 ≤ n) : Can c w i := ⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩
  exact ⟨can _ (by omega), can _ (by omega), can _ (by omega), can _ (by omega)⟩

/-- What it says about itself. -/
theorem Fine.text_says (h : Fine C desk c R) (mem : .value w (.text bs l) ∈ R) :
    (c.num (w.toNat + L.rows.sizeAt)).toNat = bs.length + L.rows.ends.length ∧ (c.num (w.toNat + L.rows.lettersAt)).toNat = l ∧ L.rows.textAt + (bs.length + L.rows.ends.length) ≤ 2 ^ 63 := by
  obtain ⟨-, n, a, has⟩ := h.text_at mem
  have fits := a.fits; have below := a.below; have := a.small; have ok := a.ok.top
  rw [List.length_append] at fits
  rw [a.size, a.letters, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, List.length_append, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, rfl, by omega⟩

/-! ## A string that's being written -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **What's true while a string is being written** in the block `a`: `bs` is in it, and nobody has seen it yet. -/
structure Writing (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r : Nat) (bs : List UInt8) (R : List Holder) : Prop where
  fine  : Fine C desk c (.room a r :: R)
  there : a ≠ 0
  ok    : IsSize r
  room  : c.num (a.toNat + C.roomAt) = BitVec.ofNat 64 (r - L.rows.textAt)
  fits  : L.rows.textAt + bs.length ≤ r
  wrote : ∀ i (h : i < bs.length), c (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + i))) = some bs[i].toBitVec
  left_ : c.left desk = left

namespace Writing

/-- Nothing in it yet, but it says how much room there is. -/
theorem start (fine : Fine C desk c (.room a r :: R)) (there : a ≠ 0) (ok : IsSize r) (fits : L.rows.textAt ≤ r) :
    Can c a C.roomAt ∧ Writing C desk (c.left desk) (c.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (BitVec.ofNat 64 (r - L.rows.textAt))) a r [] R := by
  have f := C.row_first.2.2; have below := (fine.room_has there).1
  have w := fine.write there (BitVec.ofNat 64 (r - L.rows.textAt)) (i := C.roomAt) (by omega)
  exact ⟨fine.can_room there (by omega), w.1, there, ok, Piece.num_putNum _ (by omega) _, by simpa using fits, nofun, w.2⟩

theorem same {bs' : List UInt8} (h : Writing C desk left c a r bs R) (e : bs = bs') : Writing C desk left c a r bs' R := e ▸ h

/-- One byte more. -/
theorem byte (h : Writing C desk left c a r bs R) (b : UInt8) (more : L.rows.textAt + bs.length < r) :
    (a.toNat + (L.rows.textAt + bs.length) < 2 ^ 64 ∧ c.Has (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + bs.length)))) ∧
      Writing C desk left (c.putByte (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + bs.length))) b.toBitVec) a r (bs ++ [b]) R := by
  have big := h.fine.room_has h.there; have f := C.row_first.2.2
  have k := h.fine.write_byte h.there b.toBitVec more
  refine ⟨⟨by omega, big.2 _ (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)⟩, k.1, h.there, h.ok, (num_far_byte _ (by omega) (by omega) (by omega)).trans h.room, by simp; omega, fun i hi => ?_, k.2.trans h.left_⟩
  by_cases e : i = bs.length
  · subst e; rw [List.getElem_concat_length rfl, Piece.putByte, ite_eq_left rfl]
  · have hi : i < bs.length := by simp at hi; omega
    rw [List.getElem_append_left hi, ← h.wrote i hi]
    exact Piece.putByte_other (by omega) (by rw [Address.ofNat_small (by omega)]; omega)

/-- Up to eight bytes at once. -/
theorem word (h : Writing C desk left c a r bs R) (cs : List UInt8) (c8 : cs.length ≤ 8) (more : L.rows.textAt + bs.length + 8 ≤ r) :
    Can c a (L.rows.textAt + bs.length) ∧ Writing C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + bs.length))) (BitVec.ofNat 64 (bytesWord cs))) a r (bs ++ cs) R := by
  have big := h.fine.room_has h.there; have f := C.row_first.2.2
  have k := h.fine.write h.there (BitVec.ofNat 64 (bytesWord cs)) (i := L.rows.textAt + bs.length) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), k.1, h.there, h.ok, (num_far _ (by omega) (by omega) (by omega)).trans h.room, by simp; omega, fun i hi => ?_, k.2.trans h.left_⟩
  by_cases e : i < bs.length
  · rw [List.getElem_append_left e, ← h.wrote i e]
    exact byte_far _ (by omega) (by omega) (by omega)
  · have lt : i - bs.length < cs.length := by simp at hi; omega
    have ha : (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + bs.length))).toNat = a.toNat + (L.rows.textAt + bs.length) := Address.ofNat_small (by omega)
    have e : BitVec.ofNat 64 (a.toNat + (L.rows.textAt + i)) = BitVec.ofNat 64 (a.toNat + (L.rows.textAt + bs.length)) + BitVec.ofNat 64 (i - bs.length) := by rw [← BitVec.ofNat_add]; congr 1; omega
    rw [List.getElem_append_right (by omega), Piece.putNum, e, Address.from_start _ (by omega), ite_eq_left (by omega), word_byte lt (by omega)]

/-- **It's all there.** What the string is called now goes into its head, and then it's a value. -/
theorem close (h : Writing C desk left c a r (bs ++ L.rows.ends) R) (small : l < 2 ^ 64) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.textHead
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (BitVec.ofNat 64 (bs ++ L.rows.ends).length)
    let c₃ := c₂.putNum (BitVec.ofNat 64 (a.toNat + L.rows.lettersAt)) (BitVec.ofNat 64 l)
    Can c a C.headAt ∧ Can c₁ a L.rows.sizeAt ∧ Can c₂ a L.rows.lettersAt ∧ Fine C desk c₃ (.value a (.text bs l) :: R) ∧ c₃.left desk = left := by
  intro c₁ c₂ c₃
  have big := (h.fine.room_has h.there).1; have f := C.row_first.2.2; have ap := C.row_apart; have ap' := C.row_letters; have fits := h.fits
  have w₁ := h.fine.write h.there C.textHead (i := C.headAt) (by omega)
  have w₂ := w₁.1.write h.there (BitVec.ofNat 64 (bs ++ L.rows.ends).length) (i := L.rows.sizeAt) (by omega)
  have w₃ := w₂.1.write h.there (BitVec.ofNat 64 l) (i := L.rows.lettersAt) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), w₁.1.can_room h.there (by omega), w₂.1.can_room h.there (by omega), ?_, w₃.2.trans (w₂.2.trans (w₁.2.trans h.left_))⟩
  have head : c₃.num (a.toNat + C.headAt) = _ := ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans (Piece.num_putNum _ (by omega) _)
  have size : c₃.num (a.toNat + L.rows.sizeAt) = _ := (num_far _ (by omega) (by omega) (by omega)).trans (Piece.num_putNum _ (by omega) _)
  have room : c₃.num (a.toNat + C.roomAt) = _ := ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans ((num_far _ (by omega) (by omega) (by omega)).trans h.room)
  have letters : c₃.num (a.toNat + L.rows.lettersAt) = _ := Piece.num_putNum _ (by omega) _
  have wrote (i : Nat) (hi : i < (bs ++ L.rows.ends).length) : c₃ (BitVec.ofNat 64 (a.toNat + (L.rows.textAt + i))) = _ :=
    ((byte_far _ (by omega) (by omega) (by omega)).trans (byte_far _ (by omega) (by omega) (by omega))).trans ((byte_far _ (by omega) (by omega) (by omega)).trans (h.wrote i hi))
  let o : Obj := ⟨a, C.textTag, some 1, [], .text r bs l⟩
  refine Fine.close (o := o) (H := []) w₃.1 h.there rfl rfl rfl rfl ⟨head, ⟨rfl, rfl, fits, size, room, letters, small, wrote⟩, C.row_fit C.row_tags.2.2.1 (Nat.pow_pos (by decide)), ?_, h.ok, ?_⟩ rfl fun M _ => .text o r (.head _) rfl rfl
  · rintro _ ⟨⟩; exact C.most_pos
  · show C.headAt + 8 ≤ r; omega

end Writing

/-- **Nobody else has it.** Then more can go in. -/
theorem Fine.open_text (h : Fine C desk c (.value w (.text bs l) :: R)) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    ∃ r, TextIn C c w r bs l ∧ Writing C desk (c.left desk) c w r bs R := by
  obtain ⟨real, _⟩ := h.text_at (.head _)
  obtain ⟨o, M, free, lo, hi, rfl, g, r, is, vals⟩ := h.cell real
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  obtain ⟨n, form, room, a, links⟩ := g.text r (.head _) is
  have ne : o.at_ ≠ 0 := fun e => by have := (g.cell_in (.head _)).1; rw [e] at this; exact absurd this (by decide)
  rw [links, List.nil_append] at gone
  have fits := a.fits; rw [List.length_append] at fits
  refine ⟨n, a, ⟨M, free, lo, hi, ?_, gone, fun v m q => ?_⟩, ne, a.ok, a.room, by omega, fun i hi => ?_, rfl⟩
  · rw [rooms_cons ne, ← room]; exact g.gone fun S h => Agrees.gone r one (g.noted _ h)
  · rcases List.mem_cons.1 q with q | q
    · cases q
    exact (vals v m q).keep r.once (.tail o) gone.closed r.real fun e => gone.holds (List.mem_flatMap.2 ⟨_, q, .head _⟩) e
  · rw [a.items i (by rw [List.length_append]; omega), List.getElem_append_left hi]

/-! ## The functions -/

/-- Look at one byte of a string that you hold. -/
theorem Fine.byte_at (h : Fine C desk c R) (mem : .value w (.text cs k) ∈ R) {i : Nat} (hi : i < (cs ++ L.rows.ends).length) :
    w.toNat + i < 2 ^ 64 ∧ (w.toNat + i) + L.rows.textAt < 2 ^ 64 ∧ c (BitVec.ofNat 64 ((w.toNat + i) + L.rows.textAt)) = some (cs ++ L.rows.ends)[i].toBitVec := by
  obtain ⟨-, n, a, -⟩ := h.text_at mem
  have fits := a.fits; have below := a.below
  exact ⟨by omega, by omega, by rw [← a.items i hi]; congr 2; omega⟩

theorem take_more {i : Nat} (h : i < bs.length) : bs.take i ++ [bs[i]] = bs.take (i + 1) := by rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

-- `h` says that i ≤ n, and that there are at least n bytes.
set_option linter.panic false in
/-- **Copy `n` bytes** of the string `w` to the end of what's being written, from number `i` on. `e` is where in the block they go. -/
def copyBytes (C : Counts L) (desk a e w i n : Word) (r l left : Erased Nat) (bs cs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : Writing C desk left.out P.bytes.out a r.out (bs.out ++ (cs.out ++ L.rows.ends).take i.toNat) R.out ∧ .value w (.text cs.out l.out) ∈ R.out ∧ i.toNat ≤ n.toNat ∧ n.toNat ≤ (cs.out ++ L.rows.ends).length ∧
      e.toNat = a.toNat + bs.out.length ∧ L.rows.textAt + bs.out.length + n.toNat ≤ r.out) :
    {P' : Pool // Writing C desk left.out P'.bytes.out a r.out (bs.out ++ (cs.out ++ L.rows.ends).take n.toNat) R.out} :=
  if z : i = n then ⟨P, by subst z; exact h.1⟩ else
    have more : i.toNat < n.toNat := Nat.lt_of_le_of_ne h.2.2.1 fun k => z (BitVec.eq_of_toNat_eq k)
    have there : i.toNat < (cs.out ++ L.rows.ends).length := by have := h.2.2.2.1; omega
    have from_ := h.1.fine.byte_at (.tail _ h.2.1) there
    have big := (h.1.fine.room_has h.1.there).1
    have len : (bs.out ++ (cs.out ++ L.rows.ends).take i.toNat).length = bs.out.length + i.toNat := by rw [List.length_append, List.length_take]; omega
    have hw : (w + i).toNat = w.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt from_.1
    have he : (e + i).toNat = a.toNat + (bs.out.length + i.toNat) := by rw [BitVec.toNat_add, h.2.2.2.2.1]; have := h.2.2.2.2.2; omega
    let b := P.getByte (w + i) L.rows.textAt (.mk (cs.out ++ L.rows.ends)[i.toNat]) (by rw [hw, Erased.out_mk]; exact from_.2)
    have hb : b = (cs.out ++ L.rows.ends)[i.toNat] := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    have k := h.1.byte b (by rw [len]; have := h.2.2.2.2.2; omega)
    have at_ : (e + i).toNat + L.rows.textAt = a.toNat + (L.rows.textAt + (bs.out ++ (cs.out ++ L.rows.ends).take i.toNat).length) := by rw [he, len]; omega
    copyBytes C desk a e w (i + 1) n r l left bs cs R (P.setByte (e + i) L.rows.textAt b ⟨Nat.le_refl _, by rw [at_]; exact k.1⟩) (by
      rw [Pool.setByte_out, at_, word_next more (by omega)]
      refine ⟨?_, h.2.1, more, h.2.2.2⟩
      have k := k.2; rw [List.append_assoc, hb, take_more there, ← hb] at k; exact k)
termination_by n.toNat - i.toNat
decreasing_by rw [word_next more (by omega)]; omega

/-- **The head of a new string**, once everything else is in it. `s` is how many bytes there are, with what comes at the end, and `n` is how many letters. -/
def closeText (C : Counts L) (desk a s n : Word) (r l left : Erased Nat) (bs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : Writing C desk left.out P.bytes.out a r.out (bs.out ++ L.rows.ends) R.out ∧ s = BitVec.ofNat 64 (bs.out ++ L.rows.ends).length ∧ n = BitVec.ofNat 64 l.out ∧ l.out < 2 ^ 64) :
    {P' : Pool // Took C desk left.out (.value a (.text bs.out l.out) :: R.out) P'} :=
  have k := h.1.close h.2.2.2
  let P₁ := P.set a C.headAt C.textHead k.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let P₂ := P₁.set a L.rows.sizeAt s (by rw [e₁]; exact k.2.1)
  have e₂ : P₂.bytes.out = _ := Pool.set_out ..
  let P₃ := P₂.set a L.rows.lettersAt n (by rw [e₂, e₁, h.2.1]; exact k.2.2.1)
  have e₃ : P₃.bytes.out = _ := Pool.set_out ..
  ⟨P₃, by rw [e₃, e₂, e₁, h.2.1, h.2.2.1]; exact k.2.2.2.1, by rw [e₃, e₂, e₁, h.2.1, h.2.2.1]; exact k.2.2.2.2⟩

/-- Let go of two values. -/
def letGoBoth (C : Counts L) (desk w v : Word) (m m' : Erased Made) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w m.out :: .value v m'.out :: R.out) ∧ l.out ≤ P.bytes.out.left desk) : {P' : Pool // Went C desk l.out R.out P'} :=
  let P₁ := letGo C desk w m l (.mk (.value v m'.out :: R.out)) P (by simpa only [Erased.out_mk] using h)
  letGo C desk v m' l R P₁.1 (by have t := P₁.2; simp only [Erased.out_mk] at t; exact ⟨t.fine, t.left⟩)

/-- What `ownText` promises. `r.1` is a block with the bytes of the string in it, there's room for `k` bytes, and nobody else has it. `r.2.1` is what's left to let go of: the old string, if this is a copy.

**English:** 0 means that there was no room for a copy, and then you still have what you had. -/
structure OwnedText (C : Counts L) (desk : Word) (bs : List UInt8) (l k : Nat) (P : Pool) (R : List Holder) (r : Word × Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ n mo left, Writing C desk left r.2.2.bytes.out r.1 n bs (.value r.2.1 mo :: R) ∧ L.rows.textAt + k ≤ n ∧ P.bytes.out.left desk ≤ left + rowRoom (L.rows.textAt + k)
  none  : r.1 = 0 → Fine C desk r.2.2.bytes.out (.value r.2.1 (.text bs l) :: R) ∧ P.bytes.out.left desk < rowRoom (L.rows.textAt + k)

namespace OwnedText
variable {P : Pool} {r : Word × Word × Pool}
/-- How many boxes the block has. -/
noncomputable def boxes (o : OwnedText C desk bs l k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose
/-- What's left to let go of. -/
noncomputable def old (o : OwnedText C desk bs l k P R r) (z : r.1 ≠ 0) : Made := (o.found z).choose_spec.choose
/-- How much room there is. -/
noncomputable def still (o : OwnedText C desk bs l k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose_spec.choose_spec.choose
theorem ok (o : OwnedText C desk bs l k P R r) (z : r.1 ≠ 0) : Writing C desk (o.still z) r.2.2.bytes.out r.1 (o.boxes z) bs (.value r.2.1 (o.old z) :: R) ∧ L.rows.textAt + k ≤ o.boxes z ∧
    P.bytes.out.left desk ≤ o.still z + rowRoom (L.rows.textAt + k) := (o.found z).choose_spec.choose_spec.choose_spec
theorem same {R' : List Holder} {k' : Nat} (o : OwnedText C desk bs l k P R r) (e : k = k') (e' : R = R') : OwnedText C desk bs l k' P R' r := e ▸ e' ▸ o
end OwnedText

/-- **A string to yourself**, with room for `k` bytes. `s` is how many it has now. If nobody else has it and there's enough room, it's the same block. Otherwise it's a copy. -/
def ownText (C : Counts L) (desk w s k : Word) (bs : Erased (List UInt8)) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.text bs.out l.out) :: R.out) ∧ s.toNat = bs.out.length ∧ bs.out.length ≤ k.toNat ∧ L.rows.textAt + k.toNat < 2 ^ 64) :
    {r : Word × Word × Pool // OwnedText C desk bs.out l.out k.toNat P R.out r} :=
  have can := h.1.can_text (.head _)
  let head := P.get w C.headAt can.1
  let cap := P.get w C.roomAt can.2.2.1
  if one : C.count.get head = 1 ∧ k.toNat ≤ cap.toNat then ⟨(w, L.bare 0, P), by
    simp only [head, cap, Pool.get_eq] at one
    refine ⟨fun _ => ?_, fun z => absurd z h.1.not_zero⟩
    have f : Fine C desk P.bytes.out (.value w (.text bs.out l.out) :: .value (L.bare 0) (.cell 0 []) :: R.out) := (h.1.addBare 0 (by decide)).perm (List.Perm.swap ..)
    obtain ⟨n, t, o⟩ := f.open_text one.1
    have le : k.toNat ≤ (P.bytes.out.num (w.toNat + C.roomAt)).toNat := one.2
    have := t.below; have := o.fits
    rw [t.room, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at le
    exact ⟨n, _, _, o, by omega, Nat.le_add_right ..⟩⟩
  else
    let need := k + BitVec.ofNat 64 L.rows.textAt
    have hn : need.toNat = L.rows.textAt + k.toNat := by
      have := h.2.2.2; simp only [need, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    let new := newRow C desk need (.mk (.value w (.text bs.out l.out) :: R.out)) P h.1.ghost'
    have t : Taken C desk (rowRoom (L.rows.textAt + k.toNat)) P (.value w (.text bs.out l.out) :: R.out) new.1.1 new.1.2.2 := by rw [← hn]; exact new.2.1.same (Erased.out_mk _)
    if z : new.1.1 = 0 then ⟨(0, w, new.1.2.2), fun h => absurd rfl h, fun _ => ⟨Fine.nothing.1 (z ▸ t.fine), t.full z⟩⟩
    else
      let a := new.1.1
      let r := new.1.2.1
      have ok : r.toNat = rowRoom (L.rows.textAt + k.toNat) ∧ IsSize r.toNat := room_same hn (new.2.2 z)
      have big : L.rows.textAt + k.toNat ≤ r.toNat := by rw [ok.1]; exact le_rowRoom _
      have fine : Fine C desk new.1.2.2.bytes.out (.room a r.toNat :: .value w (.text bs.out l.out) :: R.out) := by rw [ok.1]; exact t.fine
      have st := Writing.start fine z ok.2 (by omega)
      have hr : r - BitVec.ofNat 64 L.rows.textAt = BitVec.ofNat 64 (r.toNat - L.rows.textAt) := by
        have := r.isLt
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      let P₁ := new.1.2.2.set a C.roomAt (r - BitVec.ofNat 64 L.rows.textAt) st.1
      have e₁ : P₁.bytes.out = _ := Pool.set_out ..
      let P₂ := copyBytes C desk a a w 0 s (.mk r.toNat) l (.mk (new.1.2.2.bytes.out.left desk)) (.mk []) bs (.mk (.value w (.text bs.out l.out) :: R.out)) P₁ (by
        simp only [Erased.out_mk]
        have := h.2.1; have := h.2.2.1
        refine ⟨?_, .head _, Nat.zero_le _, by rw [List.length_append]; omega, rfl, by simp only [List.length_nil]; omega⟩
        rw [e₁, hr]; exact st.2)
      ⟨(a, w, P₂.1), fun _ => ⟨r.toNat, _, _, by
        have k := P₂.2
        simp only [Erased.out_mk, List.nil_append, h.2.1, List.take_left] at k
        exact ⟨k, big, by have := t.left z; exact this⟩⟩, fun e => absurd e z⟩

/-- All the bytes are there, so what's left is the new head: `s` bytes and `letters` letters, and the ones of `v`. -/
def sealText (C : Counts L) (desk a s letters v : Word) (bs cs : Erased (List UInt8)) (r l k left : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : Writing C desk left.out P.bytes.out a r.out ((bs.out ++ cs.out) ++ L.rows.ends) R.out ∧ .value v (.text cs.out k.out) ∈ R.out ∧
      s.toNat = bs.out.length ∧ letters = BitVec.ofNat 64 l.out ∧ l.out ≤ bs.out.length ∧ k.out ≤ cs.out.length) :
    {P' : Pool // Took C desk left.out (.value a (.text (bs.out ++ cs.out) (l.out + k.out)) :: R.out) P'} :=
  have there : .value v (.text cs.out k.out) ∈ (.room a r.out :: R.out : List Holder) := .tail _ h.2.1
  have cv := h.1.fine.can_text there
  have sv := h.1.fine.text_says there
  have below := (h.1.fine.room_has h.1.there).1
  have fits := h.1.fits
  let t := P.get v L.rows.sizeAt cv.2.1
  let more := P.get v L.rows.lettersAt cv.2.2.2
  have ht : t.toNat = cs.out.length + L.rows.ends.length := by simp only [t, Pool.get_eq, sv.1]
  have hm : more.toNat = k.out := by simp only [more, Pool.get_eq, sv.2.1]
  let P₁ := closeText C desk a (s + t) (letters + more) r (.mk (l.out + k.out)) left (.mk (bs.out ++ cs.out)) R P (by
    simp only [Erased.out_mk]
    simp only [List.length_append] at fits
    refine ⟨h.1, ?_, ?_, by omega⟩
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ht, h.2.2.1, BitVec.toNat_ofNat, List.length_append, List.length_append]; congr 1; omega
    · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hm, h.2.2.2.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  ⟨P₁.1, by have t := P₁.2; simpa only [Erased.out_mk] using t⟩

/-- What `s ++ t` does once there's a block with `s` in it and enough room: `t` goes to the end, along with what comes at the end of every string, and then a new head. `s` is how many bytes there are so far, and `letters` how many
letters. -/
def pourText (C : Counts L) (desk a s letters old v : Word) (bs cs : Erased (List UInt8)) (r l k left : Erased Nat) (mo : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : Writing C desk left.out P.bytes.out a r.out bs.out (.value old mo.out :: .value v (.text cs.out k.out) :: R.out) ∧ L.rows.textAt + (bs.out.length + (cs.out.length + L.rows.ends.length)) ≤ r.out ∧
      s.toNat = bs.out.length ∧ letters = BitVec.ofNat 64 l.out ∧ l.out ≤ bs.out.length ∧ k.out ≤ cs.out.length) :
    {P' : Pool // Went C desk left.out (.value a (.text (bs.out ++ cs.out) (l.out + k.out)) :: R.out) P'} :=
  have there : .value v (.text cs.out k.out) ∈ (.room a r.out :: .value old mo.out :: .value v (.text cs.out k.out) :: R.out : List Holder) := .tail _ (.tail _ (.head _))
  have cv := h.1.fine.can_text there
  have sv := h.1.fine.text_says there
  have below := (h.1.fine.room_has h.1.there).1
  let t := P.get v L.rows.sizeAt cv.2.1
  have ht : t.toNat = cs.out.length + L.rows.ends.length := by simp only [t, Pool.get_eq, sv.1]
  let P₁ := copyBytes C desk a (a + s) v 0 t r k left bs cs (.mk (.value old mo.out :: .value v (.text cs.out k.out) :: R.out)) P (by
    simp only [Erased.out_mk]
    refine ⟨?_, .tail _ (.head _), Nat.zero_le _, by rw [List.length_append]; omega, by rw [BitVec.toNat_add, h.2.2.1]; exact Nat.mod_eq_of_lt (by omega), by omega⟩
    rw [show (0 : Word).toNat = 0 from rfl, List.take_zero, List.append_nil]; exact h.1)
  have p : Writing C desk left.out P₁.1.bytes.out a r.out ((bs.out ++ cs.out) ++ L.rows.ends) (.value old mo.out :: .value v (.text cs.out k.out) :: R.out) := by
    have p := P₁.2.same (bs' := (bs.out ++ cs.out) ++ L.rows.ends) (by rw [List.append_assoc, List.take_of_length_le (by rw [ht, List.length_append]; exact Nat.le_refl _)])
    simpa only [Erased.out_mk] using p
  let P₂ := sealText C desk a s letters v bs cs r l k left (.mk (.value old mo.out :: .value v (.text cs.out k.out) :: R.out)) P₁.1 (by simp only [Erased.out_mk]; exact ⟨p, .tail _ (.head _), h.2.2⟩)
  let P₃ := letGoBoth C desk old v mo (.mk (.text cs.out k.out)) left (.mk (.value a (.text (bs.out ++ cs.out) (l.out + k.out)) :: R.out)) P₂.1 (by
    have p := P₂.2
    simp only [Erased.out_mk] at p ⊢
    exact ⟨p.fine.perm ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)), Nat.le_of_eq p.left.symm⟩)
  ⟨P₃.1, by have t := P₃.2; simpa only [Erased.out_mk] using t⟩

/-- **`s ++ t`**, for a pool. -/
def appendText (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (l : Erased Nat) (w : Word) (cs : Erased (List UInt8)) (k : Erased Nat) (v : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.text bs.out l.out) :: .value v (.text cs.out k.out) :: R.out) ∧ y.out = .text (bs.out ++ cs.out) (l.out + k.out) ∧ (l.out ≤ bs.out.length ∧ k.out ≤ cs.out.length) ∧
      b.out + rowRoom (L.rows.textAt + (bs.out.length + (cs.out.length + L.rows.ends.length))) ≤ P.bytes.out.left desk + n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_text (.head _); have cv := h.1.can_text (.tail _ (.head _))
  have sw := h.1.text_says (.head _); have sv := h.1.text_says (.tail _ (.head _))
  have f := C.row_first.2.2
  let s := P.get w L.rows.sizeAt cw.2.1 - L.endSize
  let letters := P.get w L.rows.lettersAt cw.2.2.2
  let all := s + P.get v L.rows.sizeAt cv.2.1
  have hs : s.toNat = bs.out.length := by simp only [s, Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, sw.1]; omega
  have ha : all.toNat = bs.out.length + (cs.out.length + L.rows.ends.length) := by simp only [all, BitVec.toNat_add, hs, Pool.get_eq, sv.1]; omega
  have hl : letters = BitVec.ofNat 64 l.out := by
    apply BitVec.eq_of_toNat_eq; simp only [letters, Pool.get_eq, BitVec.toNat_ofNat, sw.2.1]; omega
  let own := ownText C desk w s all bs l (.mk (.value v (.text cs.out k.out) :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, hs, by omega, by omega⟩)
  have o : OwnedText C desk bs.out l.out (bs.out.length + (cs.out.length + L.rows.ends.length)) P (.value v (.text cs.out k.out) :: R.out) own.1 := own.2.same ha (Erased.out_mk _)
  if z : own.1.1 = 0 then
    have t := o.none z
    let P₁ := letGoBoth C desk own.1.2.1 v (.mk (.text bs.out l.out)) (.mk (.text cs.out k.out)) (.mk 0) R own.1.2.2 (by simp only [Erased.out_mk]; exact ⟨t.1, Nat.zero_le _⟩)
    ⟨(0, P₁.1), .fail P₁.2.fine (by have := t.2; have := h.2.2.2; omega)⟩
  else
    have q := o.ok z
    let P₁ := pourText C desk own.1.1 s letters own.1.2.1 v bs cs (.mk (o.boxes z)) l k (.mk (o.still z)) (.mk (o.old z)) R own.1.2.2 (by
      simp only [Erased.out_mk]; exact ⟨q.1, q.2.1, hs, hl, h.2.2.1⟩)
    ⟨(own.1.1, P₁.1), by
      have p := P₁.2; simp only [Erased.out_mk, ← h.2.1] at p
      exact ⟨fun _ => ⟨p.fine, by have := p.left; have := q.2.2; have := h.2.2.2; simp only; omega⟩, fun e => absurd e z⟩⟩

end LeanLean
