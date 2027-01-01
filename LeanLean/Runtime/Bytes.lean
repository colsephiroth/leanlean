import LeanLean.Runtime.Text

/-! # Layer 5: making and changing a `ByteArray`

A `ByteArray` is a block that says how many bytes are in it, how many there's room for, and then has the bytes. That's the same as a string without the number of its letters, so the functions here have the same shape as
the ones for strings. Each one gets the bytes to itself first, in the block where they are or in a new one. Then it writes, and at the end it says how many there are.

A string has its bytes in a row too. So a part of a string can be copied to a `ByteArray` with the same function as a part of another `ByteArray`. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a p : Word} {m : Made} {n r l k left : Nat} {bs cs : List UInt8}

attribute [local instance] lowestFirst

/-! ## What it looks like -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **Math:** at w it says how long bs is, and that there's room for r − bytesAt. Byte i is bsᵢ

**English:** what a `ByteArray` looks like in memory. `r` is how many boxes it has. -/
structure BytesIn (C : Counts L) (c : Piece) (w : Word) (r : Nat) (bs : List UInt8) : Prop where
  size  : c.num (w.toNat + L.rows.sizeAt) = BitVec.ofNat 64 bs.length
  room  : c.num (w.toNat + C.roomAt) = BitVec.ofNat 64 (r - L.rows.bytesAt)
  items : ∀ i (h : i < bs.length), c (BitVec.ofNat 64 (w.toNat + (L.rows.bytesAt + i))) = some bs[i].toBitVec
  fits  : L.rows.bytesAt + bs.length ≤ r
  ok    : IsSize r
  below : w.toNat + r < 2 ^ 64

theorem Good.bytes {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj} {Q : List Word} (g : Good C desk c M free rooms lo hi notes) (r : Right L M Q) (mem : o ∈ M) (is : Is L M o.at_ (.bytes bs)) :
    ∃ n, o.form = .bytes n bs ∧ o.room L = n ∧ o.tag = C.bytesTag ∧ BytesIn C c o.at_ n bs ∧ o.links = [] := by
  obtain ⟨w, hw⟩ : ∃ w, w = o.at_ := ⟨_, rfl⟩
  rw [← hw] at is; have hw := hw.symm
  cases is with
  | bytes o' n mem' at_' form =>
    obtain rfl := same_obj r.once mem mem' (hw.trans at_'.symm)
    have sh := g.shown o mem
    have in_ := sh.in_; simp only [Obj.In, form] at in_
    have room : o.room L = n := by rw [Obj.room, form]
    have ok := sh.size; rw [room] at ok
    have bound := (g.cell_in mem).2.2.2; rw [room] at bound
    exact ⟨n, form, room, in_.1, ⟨in_.2.2.2.1, in_.2.2.2.2.1, in_.2.2.2.2.2, in_.2.2.1, ok, bound⟩, by rw [Obj.links, in_.2.1]; rfl⟩

/-- A `ByteArray` that you hold: it's in the books. -/
theorem Fine.bytes_at (h : Fine C desk c R) (mem : .value w (.bytes bs) ∈ R) : L.real w ∧ ∃ n, BytesIn C c w n bs ∧ (∀ y, Tile.Has (w.toNat, n) y → c.Has y) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w _ mem
  obtain ⟨o, hm, rfl⟩ : ∃ o ∈ M, o.at_ = w := by cases is with | bytes o n mem at_ => exact ⟨o, mem, at_⟩
  obtain ⟨n, form, room, -, a, -⟩ := g.bytes r hm is
  exact ⟨r.real o hm, n, a, fun y hy => g.cell_has hm (by simp only [Tile.Has, Obj.tile, room] at *; exact hy)⟩

/-- Its places can be looked at. -/
theorem Fine.can_bytes (h : Fine C desk c R) (mem : .value w (.bytes bs) ∈ R) : Can c w C.headAt ∧ Can c w L.rows.sizeAt ∧ Can c w C.roomAt := by
  obtain ⟨-, n, a, has⟩ := h.bytes_at mem
  have f := C.row_first.2.1; have fits := a.fits; have below := a.below
  have can (i : Nat) (hi : i + 8 ≤ n) : Can c w i := ⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩
  exact ⟨can _ (by omega), can _ (by omega), can _ (by omega)⟩

/-- What it says about itself. -/
theorem Fine.bytes_says (h : Fine C desk c R) (mem : .value w (.bytes bs) ∈ R) : (c.num (w.toNat + L.rows.sizeAt)).toNat = bs.length ∧ L.rows.bytesAt + bs.length ≤ 2 ^ 63 ∧ w.toNat + (L.rows.bytesAt + bs.length) < 2 ^ 64 := by
  obtain ⟨-, n, a, has⟩ := h.bytes_at mem
  have fits := a.fits; have below := a.below; have ok := a.ok.top
  rw [a.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega, by omega⟩

/-! ## A row of bytes to copy from -/

/-- **Math:** m = bytes(bs) and o = bytesAt, or m = text(bs, l) for some l and o = textAt

**English:** this value has the bytes `bs` in it, one after the other, from box `o` on. -/
inductive Spells (L : Layout) : Made → Nat → List UInt8 → Prop where
  | bytes (bs : List UInt8) : Spells L (.bytes bs) L.rows.bytesAt bs
  | text (bs : List UInt8) (l : Nat) : Spells L (.text bs l) L.rows.textAt bs

/-- **Math:** there are a value (v, m) in R and a k such that m has bytes bs from box o on, p = v + o + k, and csᵢ = bsₖ₊ᵢ for every i < |cs|

**English:** somebody holds a value with the bytes `cs` in it, and they begin at the address `p`. As long as that's so, the bytes stay there, whatever gets written somewhere else. -/
def Lies (L : Layout) (R : List Holder) (p : Word) (cs : List UInt8) : Prop :=
  ∃ v m o bs k, .value v m ∈ R ∧ Spells L m o bs ∧ p.toNat = v.toNat + (o + k) ∧ cs <+: bs.dropAtMost k

theorem Lies.more {h : Holder} (s : Lies L R p cs) : Lies L (h :: R) p cs := by
  obtain ⟨v, m, o, bs, k, mem, rest⟩ := s; exact ⟨v, m, o, bs, k, .tail _ mem, rest⟩

theorem Fine.lies_at (h : Fine C desk c R) (s : Lies L R p cs) {i : Nat} (hi : i < cs.length) : p.toNat + i < 2 ^ 64 ∧ c (BitVec.ofNat 64 (p.toNat + i)) = some cs[i].toBitVec := by
  obtain ⟨v, m, o, bs, k, mem, sp, at_, pre⟩ := s
  have pre : cs <+: bs.drop k := pre
  have len := pre.length_le; rw [List.length_drop] at len
  have same : cs[i] = bs[k + i]'(by omega) := by rw [pre.getElem hi, List.getElem_drop]
  rw [same, at_]
  cases sp with
  | bytes =>
    obtain ⟨-, n, a, -⟩ := h.bytes_at mem
    have fits := a.fits; have below := a.below
    exact ⟨by omega, by rw [← a.items (k + i) (by omega)]; congr 2; omega⟩
  | text _ l =>
    obtain ⟨-, n, a, -⟩ := h.text_at mem
    have fits := a.fits; have below := a.below; rw [List.length_append] at fits
    have e : bs[k + i]'(by omega) = (bs ++ L.rows.ends)[k + i]'(by rw [List.length_append]; omega) := (List.getElem_append_left _).symm
    exact ⟨by omega, by rw [e, ← a.items (k + i) (by rw [List.length_append]; omega)]; congr 2; omega⟩

/-! ## Bytes that are being written -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **What's true while bytes are being written** in the block `a`: `bs` is in it, and nobody has seen it yet. Its head and its room are there, and only the size is missing. -/
structure OpenBytes (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r : Nat) (bs : List UInt8) (R : List Holder) : Prop where
  fine  : Fine C desk c (.room a r :: R)
  there : a ≠ 0
  ok    : IsSize r
  head  : c.num (a.toNat + C.headAt) = C.bytesHead
  room  : c.num (a.toNat + C.roomAt) = BitVec.ofNat 64 (r - L.rows.bytesAt)
  fits  : L.rows.bytesAt + bs.length ≤ r
  wrote : ∀ i (h : i < bs.length), c (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + i))) = some bs[i].toBitVec
  left_ : c.left desk = left

namespace OpenBytes

theorem same {bs' : List UInt8} (h : OpenBytes C desk left c a r bs R) (e : bs = bs') : OpenBytes C desk left c a r bs' R := e ▸ h
theorem rest (h : OpenBytes C desk left c a r bs R) (p : R.Perm R') : OpenBytes C desk left c a r bs R' := { h with fine := h.fine.perm (.cons _ p) }

/-- A new block, with nothing in it yet. -/
theorem start (fine : Fine C desk c (.room a r :: R)) (there : a ≠ 0) (ok : IsSize r) (fits : L.rows.bytesAt ≤ r) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.bytesHead
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (BitVec.ofNat 64 (r - L.rows.bytesAt))
    Can c a C.headAt ∧ Can c₁ a C.roomAt ∧ OpenBytes C desk (c.left desk) c₂ a r [] R := by
  intro c₁ c₂
  have f := C.row_first.2.1; have ap := C.row_apart; have below := (fine.room_has there).1
  have w₁ := fine.write there C.bytesHead (i := C.headAt) (by omega)
  have w₂ := w₁.1.write there (BitVec.ofNat 64 (r - L.rows.bytesAt)) (i := C.roomAt) (by omega)
  exact ⟨fine.can_room there (by omega), w₁.1.can_room there (by omega), w₂.1, there, ok, (num_far _ (by omega) (by omega) (by omega)).trans (Piece.num_putNum _ (by omega) _), Piece.num_putNum _ (by omega) _,
    by simpa using fits, nofun, w₂.2.trans w₁.2⟩

/-- Where byte `i` is, if there's room for it. -/
theorem can (h : OpenBytes C desk left c a r bs R) {i : Nat} (hi : L.rows.bytesAt + i < r) :
    a.toNat + (L.rows.bytesAt + i) < 2 ^ 64 ∧ c.Has (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + i))) := by
  have big := h.fine.room_has h.there
  exact ⟨by omega, big.2 _ (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)⟩

/-- One byte changes, and the rest stays. -/
theorem put (h : OpenBytes C desk left c a r bs R) (b : UInt8) {i : Nat} (hi : L.rows.bytesAt + i < r) {bs' : List UInt8} (fits : L.rows.bytesAt + bs'.length ≤ r)
    (now : ∀ j (hj : j < bs'.length), j = i ∧ bs'[j] = b ∨ j ≠ i ∧ ∃ hj' : j < bs.length, bs'[j] = bs[j]) :
    OpenBytes C desk left (c.putByte (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + i))) b.toBitVec) a r bs' R := by
  have big := h.fine.room_has h.there; have f := C.row_first.2.1
  have k := h.fine.write_byte h.there b.toBitVec hi
  refine ⟨k.1, h.there, h.ok, (num_far_byte _ (by omega) (by omega) (by omega)).trans h.head, (num_far_byte _ (by omega) (by omega) (by omega)).trans h.room, fits, fun j hj => ?_, k.2.trans h.left_⟩
  rcases now j hj with ⟨rfl, is⟩ | ⟨e, hj', is⟩
  · rw [is, Piece.putByte, ite_eq_left rfl]
  · rw [is, ← h.wrote j hj']
    exact Piece.putByte_other (by omega) (by rw [Address.ofNat_small (by omega)]; omega)

/-- One more at the end. -/
theorem push (h : OpenBytes C desk left c a r bs R) (b : UInt8) (more : L.rows.bytesAt + bs.length < r) :
    OpenBytes C desk left (c.putByte (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + bs.length))) b.toBitVec) a r (bs ++ [b]) R :=
  h.put b more (by simp; omega) fun j hj => by
    by_cases e : j = bs.length
    · exact .inl ⟨e, by subst e; rw [List.getElem_concat_length rfl]⟩
    · have hj : j < bs.length := by simp at hj; omega
      exact .inr ⟨e, hj, List.getElem_append_left hj⟩

/-- Another one at place `i`. -/
theorem set (h : OpenBytes C desk left c a r bs R) (b : UInt8) {i : Nat} (hi : i < bs.length) :
    OpenBytes C desk left (c.putByte (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + i))) b.toBitVec) a r (bs.set i b) R := by
  have fits := h.fits
  refine h.put b (by omega) (by rw [List.length_set]; exact fits) fun j hj => ?_
  rw [List.length_set] at hj
  by_cases e : j = i
  · exact .inl ⟨e, by subst e; rw [List.getElem_set_self]⟩
  · exact .inr ⟨e, hj, List.getElem_set_ne (fun k => e k.symm) _⟩

/-- **It's all there.** Now it says how many there are, and then it's a value. -/
theorem close (h : OpenBytes C desk left c a r bs R) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (BitVec.ofNat 64 bs.length)
    Can c a L.rows.sizeAt ∧ Fine C desk c₁ (.value a (.bytes bs) :: R) ∧ c₁.left desk = left := by
  intro c₁
  have big := (h.fine.room_has h.there).1; have f := C.row_first.2.1; have ap := C.row_apart; have fits := h.fits
  have w₁ := h.fine.write h.there (BitVec.ofNat 64 bs.length) (i := L.rows.sizeAt) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), ?_, w₁.2.trans h.left_⟩
  have head : c₁.num (a.toNat + C.headAt) = _ := (num_far _ (by omega) (by omega) (by omega)).trans h.head
  have room : c₁.num (a.toNat + C.roomAt) = _ := (num_far _ (by omega) (by omega) (by omega)).trans h.room
  have wrote (i : Nat) (hi : i < bs.length) : c₁ (BitVec.ofNat 64 (a.toNat + (L.rows.bytesAt + i))) = _ := (byte_far _ (by omega) (by omega) (by omega)).trans (h.wrote i hi)
  let o : Obj := ⟨a, C.bytesTag, some 1, [], .bytes r bs⟩
  refine Fine.close (o := o) (H := []) w₁.1 h.there rfl rfl rfl rfl ⟨head, ⟨rfl, rfl, fits, Piece.num_putNum _ (by omega) _, room, wrote⟩, C.row_fit C.row_tags.2.1 C.row_tags.2.2.2.1, ?_, h.ok, ?_⟩ rfl fun M _ => .bytes o r (.head _) rfl rfl
  · rintro _ ⟨⟩; exact C.most_pos
  · show C.headAt + 8 ≤ r; omega

end OpenBytes

/-- **Nobody else has it.** Then it can change right where it is. -/
theorem Fine.open_bytes (h : Fine C desk c (.value w (.bytes bs) :: R)) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) :
    ∃ r, BytesIn C c w r bs ∧ OpenBytes C desk (c.left desk) c w r bs R := by
  obtain ⟨real, _⟩ := h.bytes_at (.head _)
  obtain ⟨o, M, free, lo, hi, rfl, g, r, is, vals⟩ := h.cell real
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  obtain ⟨n, form, room, tag, a, links⟩ := g.bytes r (.head _) is
  have ne : o.at_ ≠ 0 := fun e => by have := (g.cell_in (.head _)).1; rw [e] at this; exact absurd this (by decide)
  rw [links, List.nil_append] at gone
  refine ⟨n, a, ⟨M, free, lo, hi, ?_, gone, fun v m q => ?_⟩, ne, a.ok, ?_, a.room, a.fits, a.items, rfl⟩
  · rw [rooms_cons ne, ← room]; exact g.gone fun S h => Agrees.gone r one (g.noted _ h)
  · rcases List.mem_cons.1 q with q | q
    · cases q
    exact (vals v m q).keep r.once (.tail o) gone.closed r.real fun e => gone.holds (List.mem_flatMap.2 ⟨_, q, .head _⟩) e
  · have := sh.head; rw [Obj.marks, form, tag, one] at this; exact this

/-! ## The functions -/

-- `h` says that i ≤ n, and that there are at least n bytes.
set_option linter.panic false in
/-- **Copy `n` bytes** that begin at `p` to the end of what's being written, from number `i` on. `e` is where the first one goes. -/
def moveBytes (C : Counts L) (desk : Erased Word) (e p i n : Word) (a : Erased Word) (r left : Erased Nat) (bs cs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : OpenBytes C desk.out left.out P.bytes.out a.out r.out (bs.out ++ cs.out.take i.toNat) R.out ∧ Lies L R.out p cs.out ∧ i.toNat ≤ n.toNat ∧ n.toNat = cs.out.length ∧
      e.toNat = a.out.toNat + (L.rows.bytesAt + bs.out.length) ∧ L.rows.bytesAt + bs.out.length + n.toNat ≤ r.out) :
    {P' : Pool // OpenBytes C desk.out left.out P'.bytes.out a.out r.out (bs.out ++ cs.out) R.out} :=
  if z : i = n then ⟨P, by have k := h.1; rw [z, h.2.2.2.1, List.take_length] at k; exact k⟩ else
    have more : i.toNat < n.toNat := Nat.lt_of_le_of_ne h.2.2.1 fun k => z (BitVec.eq_of_toNat_eq k)
    have there : i.toNat < cs.out.length := by have := h.2.2.2.1; omega
    have from_ := h.1.fine.lies_at h.2.1.more there
    have len : (bs.out ++ cs.out.take i.toNat).length = bs.out.length + i.toNat := by rw [List.length_append, List.length_take]; omega
    have room : L.rows.bytesAt + (bs.out ++ cs.out.take i.toNat).length < r.out := by rw [len]; have := h.2.2.2.2.2; omega
    have can := h.1.can room
    have hp : (p + i).toNat = p.toNat + i.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt from_.1
    have he : (e + i).toNat + 0 = a.out.toNat + (L.rows.bytesAt + (bs.out ++ cs.out.take i.toNat).length) := by
      have := can.1; rw [len] at this ⊢; rw [BitVec.toNat_add, h.2.2.2.2.1]; omega
    let b := P.getByte (p + i) 0 (.mk cs.out[i.toNat]) (by rw [hp, Erased.out_mk]; exact from_)
    have hb : b = cs.out[i.toNat] := (Pool.getByte_eq ..).trans (Erased.out_mk _)
    moveBytes C desk e p (i + 1) n a r left bs cs R (P.setByte (e + i) 0 b ⟨Nat.le_refl _, by rw [he]; exact can⟩) (by
      rw [Pool.setByte_out, he, word_next more (by omega)]
      refine ⟨?_, h.2.1, more, h.2.2.2⟩
      have k := h.1.push b room; rw [List.append_assoc, hb, take_more there, ← hb] at k; exact k)
termination_by n.toNat - i.toNat
decreasing_by rw [word_next more (by omega)]; omega

/-- What you get when you ask for a new block with the bytes `bs` in it and room for `k`. 0 means that there was none. -/
structure NewBytes (C : Counts L) (desk : Word) (bs : List UInt8) (k : Nat) (P : Pool) (R : List Holder) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ n left, OpenBytes C desk left r.2.bytes.out r.1 n bs R ∧ L.rows.bytesAt + k ≤ n ∧ P.bytes.out.left desk ≤ left + rowRoom (L.rows.bytesAt + k)
  none  : r.1 = 0 → Fine C desk r.2.bytes.out R ∧ P.bytes.out.left desk < rowRoom (L.rows.bytesAt + k)

/-- **A new block** with room for `k` bytes, and nothing in it. -/
def roomBytes (C : Counts L) (desk k : Word) (R : Erased (List Holder)) (P : Pool) (h : Fine C desk P.bytes.out R.out ∧ L.rows.bytesAt + k.toNat < 2 ^ 64) :
    {r : Word × Pool // NewBytes C desk [] k.toNat P R.out r} :=
  let need := k + BitVec.ofNat 64 L.rows.bytesAt
  have hn : need.toNat = L.rows.bytesAt + k.toNat := by have := h.2; simp only [need, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let new := newRow C desk need R P h.1
  have t : Taken C desk (rowRoom (L.rows.bytesAt + k.toNat)) P R.out new.1.1 new.1.2.2 := by rw [← hn]; exact new.2.1
  if z : new.1.1 = 0 then ⟨(0, new.1.2.2), fun h => absurd rfl h, fun _ => ⟨Fine.nothing.1 (z ▸ t.fine), t.full z⟩⟩
  else
    let a := new.1.1
    let r := new.1.2.1
    have ok : r.toNat = rowRoom (L.rows.bytesAt + k.toNat) ∧ IsSize r.toNat := room_same hn (new.2.2 z)
    have big : L.rows.bytesAt + k.toNat ≤ r.toNat := by rw [ok.1]; exact le_rowRoom _
    have fine : Fine C desk new.1.2.2.bytes.out (.room a r.toNat :: R.out) := by rw [ok.1]; exact t.fine
    have st := OpenBytes.start fine z ok.2 (by omega)
    have hr : r - BitVec.ofNat 64 L.rows.bytesAt = BitVec.ofNat 64 (r.toNat - L.rows.bytesAt) := by
      have := r.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    let P₁ := new.1.2.2.set a C.headAt C.bytesHead st.1
    have e₁ : P₁.bytes.out = _ := Pool.set_out ..
    let P₂ := P₁.set a C.roomAt (r - BitVec.ofNat 64 L.rows.bytesAt) (by rw [e₁]; exact st.2.1)
    have e₂ : P₂.bytes.out = _ := Pool.set_out ..
    ⟨(a, P₂), fun _ => ⟨r.toNat, _, by rw [e₂, e₁, hr]; exact st.2.2, big, t.left z⟩, fun e => absurd e z⟩

theorem NewBytes.same {P : Pool} {r : Word × Pool} {k' : Nat} (h : NewBytes C desk bs k P R r) (e : k = k') (e' : R = R') : NewBytes C desk bs k' P R' r := e ▸ e' ▸ h

/-- **A copy** of the `n` bytes that begin at `p`, in a new block with room for `k`. -/
def copyPart (C : Counts L) (desk p n k : Word) (cs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ Lies L R.out p cs.out ∧ n.toNat = cs.out.length ∧ n.toNat ≤ k.toNat ∧ L.rows.bytesAt + k.toNat < 2 ^ 64) :
    {r : Word × Pool // NewBytes C desk cs.out k.toNat P R.out r} :=
  let new := roomBytes C desk k R P ⟨h.1, h.2.2.2.2⟩
  if z : new.1.1 = 0 then ⟨(0, new.1.2), fun h => absurd rfl h, fun _ => new.2.none z⟩
  else
    have o := new.2.found z
    let n' : Erased Nat := .mk o.choose
    let left : Erased Nat := .mk o.choose_spec.choose
    have q : OpenBytes C desk left.out new.1.2.bytes.out new.1.1 n'.out [] R.out ∧ L.rows.bytesAt + k.toNat ≤ n'.out ∧ P.bytes.out.left desk ≤ left.out + rowRoom (L.rows.bytesAt + k.toNat) := by
      simp only [n', left, Erased.out_mk]; exact o.choose_spec.choose_spec
    let P₁ := moveBytes C (.mk desk) (new.1.1 + BitVec.ofNat 64 L.rows.bytesAt) p 0 n (.mk new.1.1) n' left (.mk []) cs R new.1.2 (by
      simp only [Erased.out_mk]
      have big := (q.1.fine.room_has q.1.there).1; have f := q.2.1; have small := C.row_small.2.1
      refine ⟨q.1, h.2.1, Nat.zero_le _, h.2.2.1, ?_, by simp only [List.length_nil]; have := h.2.2.2.1; omega⟩
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_nil]; omega)
    ⟨(new.1.1, P₁.1), fun _ => ⟨n'.out, left.out, by have k := P₁.2; simp only [Erased.out_mk, List.nil_append] at k; exact ⟨k, q.2⟩⟩, fun e => absurd e z⟩

/-- What `ownBytes` promises. `r.1` is a block with the bytes in it, there's room for `k` of them, and nobody else has it. `r.2.1` is what's left to let go of: the old one, if this is a copy.

**English:** 0 means that there was no room for a copy, and then you still have what you had. -/
structure OwnedBytes (C : Counts L) (desk : Word) (bs : List UInt8) (k : Nat) (P : Pool) (R : List Holder) (r : Word × Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ n mo left, OpenBytes C desk left r.2.2.bytes.out r.1 n bs (.value r.2.1 mo :: R) ∧ L.rows.bytesAt + k ≤ n ∧ P.bytes.out.left desk ≤ left + rowRoom (L.rows.bytesAt + k)
  none  : r.1 = 0 → Fine C desk r.2.2.bytes.out (.value r.2.1 (.bytes bs) :: R) ∧ P.bytes.out.left desk < rowRoom (L.rows.bytesAt + k)

namespace OwnedBytes
variable {P : Pool} {r : Word × Word × Pool}
/-- How many boxes the block has. -/
noncomputable def boxes (o : OwnedBytes C desk bs k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose
/-- What's left to let go of. -/
noncomputable def old (o : OwnedBytes C desk bs k P R r) (z : r.1 ≠ 0) : Made := (o.found z).choose_spec.choose
/-- How much room there is. -/
noncomputable def still (o : OwnedBytes C desk bs k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose_spec.choose_spec.choose
theorem ok (o : OwnedBytes C desk bs k P R r) (z : r.1 ≠ 0) : OpenBytes C desk (o.still z) r.2.2.bytes.out r.1 (o.boxes z) bs (.value r.2.1 (o.old z) :: R) ∧ L.rows.bytesAt + k ≤ o.boxes z ∧
    P.bytes.out.left desk ≤ o.still z + rowRoom (L.rows.bytesAt + k) := (o.found z).choose_spec.choose_spec.choose_spec
theorem same {k' : Nat} (o : OwnedBytes C desk bs k P R r) (e : k = k') (e' : R = R') : OwnedBytes C desk bs k' P R' r := e ▸ e' ▸ o
end OwnedBytes

/-- The address of byte `i` of a `ByteArray`. -/
theorem Fine.lies_bytes {i : Word} (h : Fine C desk c R) (mem : .value w (.bytes bs) ∈ R) (le : i.toNat ≤ bs.length) (pre : cs <+: bs.drop i.toNat) : Lies L R (w + BitVec.ofNat 64 L.rows.bytesAt + i) cs := by
  have s := h.bytes_says mem
  refine ⟨w, _, _, bs, i.toNat, mem, .bytes bs, ?_, pre⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
/-- The address of the first one. -/
theorem Fine.lies_first (h : Fine C desk c R) (mem : .value w (.bytes bs) ∈ R) : Lies L R (w + BitVec.ofNat 64 L.rows.bytesAt) bs := by
  have l := h.lies_bytes (i := 0) mem (Nat.zero_le _) (List.prefix_refl _)
  rwa [show w + BitVec.ofNat 64 L.rows.bytesAt + (0 : Word) = w + BitVec.ofNat 64 L.rows.bytesAt from BitVec.add_zero _] at l

/-- **Bytes to yourself**, with room for `k`. `s` is how many there are now. If nobody else has them and there's enough room, it's the same block. Otherwise it's a copy. -/
def ownBytes (C : Counts L) (desk w s k : Word) (bs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: R.out) ∧ s.toNat = bs.out.length ∧ bs.out.length ≤ k.toNat ∧ L.rows.bytesAt + k.toNat < 2 ^ 64) :
    {r : Word × Word × Pool // OwnedBytes C desk bs.out k.toNat P R.out r} :=
  have can := h.1.can_bytes (.head _)
  let head := P.get w C.headAt can.1
  let cap := P.get w C.roomAt can.2.2
  if one : C.count.get head = 1 ∧ k.toNat ≤ cap.toNat then ⟨(w, L.bare 0, P), by
    simp only [head, cap, Pool.get_eq] at one
    refine ⟨fun _ => ?_, fun z => absurd z h.1.not_zero⟩
    have f : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: .value (L.bare 0) (.cell 0 []) :: R.out) := (h.1.addBare 0 (by decide)).perm (List.Perm.swap ..)
    obtain ⟨n, t, o⟩ := f.open_bytes one.1
    have le : k.toNat ≤ (P.bytes.out.num (w.toNat + C.roomAt)).toNat := one.2
    have := t.below; have := o.fits
    rw [t.room, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at le
    exact ⟨n, _, _, o, by omega, Nat.le_add_right ..⟩⟩
  else
    let new := copyPart C desk (w + BitVec.ofNat 64 L.rows.bytesAt) s k bs (.mk (.value w (.bytes bs.out) :: R.out)) P (by
      rw [Erased.out_mk]
      exact ⟨h.1, h.1.lies_first (.head _), h.2.1, by rw [h.2.1]; exact h.2.2.1, h.2.2.2⟩)
    ⟨(new.1.1, w, new.1.2), by
      have t := new.2.same rfl (Erased.out_mk _)
      exact ⟨fun z => let ⟨n, left, o⟩ := t.found z; ⟨n, _, left, o⟩, t.none⟩⟩

/-- **Say how many there are, and let go of the old one.** -/
def closeBytes (C : Counts L) (desk a s old : Word) (bs : Erased (List UInt8)) (mo : Erased Made) (r left : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : OpenBytes C desk left.out P.bytes.out a r.out bs.out (.value old mo.out :: R.out) ∧ s = BitVec.ofNat 64 bs.out.length) :
    {P' : Pool // Went C desk left.out (.value a (.bytes bs.out) :: R.out) P'} :=
  have k := h.1.close
  let P₁ := P.set a L.rows.sizeAt s k.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let P₂ := letGo C desk old mo left (.mk (.value a (.bytes bs.out) :: R.out)) P₁ (by
    rw [Erased.out_mk, e₁, h.2]; exact ⟨k.2.1.perm (List.Perm.swap ..), Nat.le_of_eq k.2.2.symm⟩)
  ⟨P₂.1, by have t := P₂.2; simpa only [Erased.out_mk] using t⟩

/-- **There's no room.** Let go of the value, and say so. -/
def noBytes (C : Counts L) (desk w : Word) (m y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ b.out < n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  let P' := letGo C desk w m (.mk 0) R P (by rw [Erased.out_mk]; exact ⟨h.1, Nat.zero_le _⟩)
  ⟨(0, P'.1), .fail P'.2.fine h.2⟩

/-- **No bytes at all**, in a new block. -/
def emptyBytes (C : Counts L) (desk : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ y.out = .bytes [] ∧ b.out + rowRoom L.rows.bytesAt ≤ P.bytes.out.left desk + n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  let new := roomBytes C desk 0 R P ⟨h.1, by have := C.row_small.2.1; show _ + 0 < _; omega⟩
  have t : NewBytes C desk [] 0 P R.out new.1 := new.2.same rfl rfl
  if z : new.1.1 = 0 then ⟨(0, new.1.2), .fail (t.none z).1 (by have := (t.none z).2; have need : rowRoom (L.rows.bytesAt + 0) = rowRoom L.rows.bytesAt := rfl; have := h.2.2; omega)⟩
  else
    have need : rowRoom (L.rows.bytesAt + 0) = rowRoom L.rows.bytesAt := rfl
    have k := (t.found z).choose_spec.choose_spec
    have q := k.1.close
    let P₁ := new.1.2.set new.1.1 L.rows.sizeAt 0 q.1
    have e₁ : P₁.bytes.out = _ := Pool.set_out ..
    ⟨(new.1.1, P₁), .done (by rw [e₁]; exact q.2.1) h.2.1 (by
      have l : P₁.bytes.out.left desk = _ := (congrArg (Piece.left · desk) e₁).trans q.2.2
      have := k.2.2; have := h.2.2; omega)⟩

/-- **`b.push x`**, for a pool. -/
def pushBytes (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (w : Word) (x : UInt8) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: R.out) ∧ y.out = .bytes (bs.out ++ [x]) ∧ b.out + rowRoom (L.rows.bytesAt + (bs.out.length + 1)) ≤ P.bytes.out.left desk + n.out) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_bytes (.head _)
  have sw := h.1.bytes_says (.head _)
  let s := P.get w L.rows.sizeAt cw.2.1
  have hs : s.toNat = bs.out.length := by simp only [s, Pool.get_eq, sw.1]
  have hk : (s + 1).toNat = bs.out.length + 1 := (word_next (n := bs.out.length + 1) (by omega) (by omega)).trans (congrArg (· + 1) hs)
  let own := ownBytes C desk w s (s + 1) bs R P ⟨h.1, hs, by omega, by omega⟩
  have o : OwnedBytes C desk bs.out (bs.out.length + 1) P R.out own.1 := own.2.same hk rfl
  if z : own.1.1 = 0 then noBytes C desk own.1.2.1 (.mk (.bytes bs.out)) y R b n own.1.2.2 (by rw [Erased.out_mk]; exact ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2; omega⟩)
  else
    have q := o.ok z
    have room : L.rows.bytesAt + bs.out.length < o.boxes z := by have := q.2.1; omega
    have can := q.1.can room
    have ha : (own.1.1 + s).toNat + L.rows.bytesAt = own.1.1.toNat + (L.rows.bytesAt + bs.out.length) := by rw [BitVec.toNat_add, hs]; have := can.1; omega
    let P₁ := own.1.2.2.setByte (own.1.1 + s) L.rows.bytesAt x ⟨Nat.le_refl _, by rw [ha]; exact can⟩
    have e₁ : P₁.bytes.out = _ := Pool.setByte_out ..
    let P₂ := closeBytes C desk own.1.1 (s + 1) own.1.2.1 (.mk (bs.out ++ [x])) (.mk (o.old z)) (.mk (o.boxes z)) (.mk (o.still z)) R P₁ (by
      simp only [Erased.out_mk]; rw [e₁, ha]
      exact ⟨q.1.push x room, BitVec.eq_of_toNat_eq (by rw [hk, BitVec.toNat_ofNat, List.length_append, List.length_singleton, Nat.mod_eq_of_lt (by omega)])⟩)
    ⟨(own.1.1, P₂.1), by
      have p := P₂.2; simp only [Erased.out_mk, ← h.2.1] at p
      exact ⟨fun _ => ⟨p.fine, by have := p.left; have := q.2.2; have := h.2.2; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- **`b.set i x`**, for a pool. -/
def setBytes (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (w : Word) (j : Erased Nat) (i : Word) (x : UInt8) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: R.out) ∧ y.out = .bytes (bs.out.set j.out x) ∧ b.out + rowRoom (L.rows.bytesAt + bs.out.length) ≤ P.bytes.out.left desk + n.out ∧
      i = BitVec.ofNat 64 j.out ∧ j.out < bs.out.length) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_bytes (.head _)
  have sw := h.1.bytes_says (.head _)
  let s := P.get w L.rows.sizeAt cw.2.1
  have hs : s.toNat = bs.out.length := by simp only [s, Pool.get_eq, sw.1]
  have hi : i.toNat = j.out := by rw [h.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.2.2.2.2; omega)]
  let own := ownBytes C desk w s s bs R P ⟨h.1, hs, by omega, by omega⟩
  have o : OwnedBytes C desk bs.out bs.out.length P R.out own.1 := own.2.same hs rfl
  if z : own.1.1 = 0 then noBytes C desk own.1.2.1 (.mk (.bytes bs.out)) y R b n own.1.2.2 (by rw [Erased.out_mk]; exact ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2.1; omega⟩)
  else
    have q := o.ok z
    have can := q.1.can (i := j.out) (by have := q.2.1; have := h.2.2.2.2; omega)
    have ha : (own.1.1 + i).toNat + L.rows.bytesAt = own.1.1.toNat + (L.rows.bytesAt + j.out) := by rw [BitVec.toNat_add, hi]; have := can.1; omega
    let P₁ := own.1.2.2.setByte (own.1.1 + i) L.rows.bytesAt x ⟨Nat.le_refl _, by rw [ha]; exact can⟩
    have e₁ : P₁.bytes.out = _ := Pool.setByte_out ..
    let P₂ := closeBytes C desk own.1.1 s own.1.2.1 (.mk (bs.out.set j.out x)) (.mk (o.old z)) (.mk (o.boxes z)) (.mk (o.still z)) R P₁ (by
      simp only [Erased.out_mk]; rw [e₁, ha]
      exact ⟨q.1.set x h.2.2.2.2, BitVec.eq_of_toNat_eq (by rw [hs, BitVec.toNat_ofNat, List.length_set, Nat.mod_eq_of_lt (by omega)])⟩)
    ⟨(own.1.1, P₂.1), by
      have p := P₂.2; simp only [Erased.out_mk, ← h.2.1] at p
      exact ⟨fun _ => ⟨p.fine, by have := p.left; have := q.2.2; have := h.2.2.1; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- What `a ++ b` does once there's a block with `a` in it and enough room: the bytes of `b` go to the end, and then it lets go of both. `s` is how many there are so far, and `t` is how many come. -/
def pourBytes (C : Counts L) (desk a s old v t : Word) (bs cs : Erased (List UInt8)) (r left : Erased Nat) (mo : Erased Made) (R : Erased (List Holder)) (P : Pool)
    (h : OpenBytes C desk left.out P.bytes.out a r.out bs.out (.value old mo.out :: .value v (.bytes cs.out) :: R.out) ∧ L.rows.bytesAt + (bs.out.length + cs.out.length) ≤ r.out ∧ s.toNat = bs.out.length ∧ t.toNat = cs.out.length) :
    {P' : Pool // Went C desk left.out (.value a (.bytes (bs.out ++ cs.out)) :: R.out) P'} :=
  have below := (h.1.fine.room_has h.1.there).1
  have small := C.row_small.2.1
  let P₁ := moveBytes C (.mk desk) (a + s + BitVec.ofNat 64 L.rows.bytesAt) (v + BitVec.ofNat 64 L.rows.bytesAt) 0 t (.mk a) r left bs cs (.mk (.value old mo.out :: .value v (.bytes cs.out) :: R.out)) P (by
    simp only [Erased.out_mk]
    obtain ⟨v', m, o, all, k, mem, rest⟩ := h.1.fine.lies_first (w := v) (bs := cs.out) (.tail _ (.tail _ (.head _)))
    have mem : .value v' m ∈ (.value old mo.out :: .value v (.bytes cs.out) :: R.out : List Holder) := (List.mem_cons.1 mem).resolve_left nofun
    refine ⟨?_, ⟨v', m, o, all, k, mem, rest⟩, Nat.zero_le _, h.2.2.2, ?_, by omega⟩
    · rw [show (0 : Word).toNat = 0 from rfl, List.take_zero, List.append_nil]; exact h.1
    · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h.2.2.1]; omega)
  let P₂ := closeBytes C desk a (s + t) old (.mk (bs.out ++ cs.out)) mo r left (.mk (.value v (.bytes cs.out) :: R.out)) P₁.1 (by
    have p := P₁.2; simp only [Erased.out_mk] at p ⊢
    exact ⟨p, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, h.2.2.1, h.2.2.2, BitVec.toNat_ofNat, List.length_append])⟩)
  let P₃ := letGo C desk v (.mk (.bytes cs.out)) left (.mk (.value a (.bytes (bs.out ++ cs.out)) :: R.out)) P₂.1 (by
    have p := P₂.2; simp only [Erased.out_mk] at p ⊢
    exact ⟨p.fine.perm (List.Perm.swap ..), p.left⟩)
  ⟨P₃.1, by have t := P₃.2; simpa only [Erased.out_mk] using t⟩

/-- **`a ++ b`**, for a pool. -/
def appendBytes (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (w : Word) (cs : Erased (List UInt8)) (v : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: .value v (.bytes cs.out) :: R.out) ∧ y.out = .bytes (bs.out ++ cs.out) ∧
      b.out + rowRoom (L.rows.bytesAt + (bs.out.length + cs.out.length)) ≤ P.bytes.out.left desk + n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_bytes (.head _); have cv := h.1.can_bytes (.tail _ (.head _))
  have sw := h.1.bytes_says (.head _); have sv := h.1.bytes_says (.tail _ (.head _))
  have f := C.row_first.2.1
  let s := P.get w L.rows.sizeAt cw.2.1
  let t := P.get v L.rows.sizeAt cv.2.1
  have hs : s.toNat = bs.out.length := by simp only [s, Pool.get_eq, sw.1]
  have ht : t.toNat = cs.out.length := by simp only [t, Pool.get_eq, sv.1]
  have hk : (s + t).toNat = bs.out.length + cs.out.length := by rw [BitVec.toNat_add, hs, ht]; omega
  let own := ownBytes C desk w s (s + t) bs (.mk (.value v (.bytes cs.out) :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, hs, by omega, by omega⟩)
  have o : OwnedBytes C desk bs.out (bs.out.length + cs.out.length) P (.value v (.bytes cs.out) :: R.out) own.1 := own.2.same hk (Erased.out_mk _)
  if z : own.1.1 = 0 then
    let P₁ := letGoBoth C desk own.1.2.1 v (.mk (.bytes bs.out)) (.mk (.bytes cs.out)) (.mk 0) R own.1.2.2 (by simp only [Erased.out_mk]; exact ⟨(o.none z).1, Nat.zero_le _⟩)
    ⟨(0, P₁.1), .fail P₁.2.fine (by have := (o.none z).2; have := h.2.2; omega)⟩
  else
    have q := o.ok z
    let P₁ := pourBytes C desk own.1.1 s own.1.2.1 v t bs cs (.mk (o.boxes z)) (.mk (o.still z)) (.mk (o.old z)) R own.1.2.2 (by simp only [Erased.out_mk]; exact ⟨q.1, q.2.1, hs, ht⟩)
    ⟨(own.1.1, P₁.1), by
      have p := P₁.2; simp only [Erased.out_mk, ← h.2.1] at p
      exact ⟨fun _ => ⟨p.fine, by have := p.left; have := q.2.2; have := h.2.2; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- **The `n` bytes that begin at `p`**, as a `ByteArray` of their own. They're a part of the value `w`, and it lets go of that. -/
def cutBytes (C : Counts L) (desk w p n : Word) (m : Erased Made) (cs : Erased (List UInt8)) (y : Erased Made) (R : Erased (List Holder)) (b k : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ Lies L (.value w m.out :: R.out) p cs.out ∧ y.out = .bytes cs.out ∧ n.toNat = cs.out.length ∧ L.rows.bytesAt + cs.out.length < 2 ^ 64 ∧
      b.out + rowRoom (L.rows.bytesAt + cs.out.length) ≤ P.bytes.out.left desk + k.out) : {r : Word × Pool // Gives C desk y.out R.out b.out k.out r} :=
  let new := copyPart C desk p n n cs (.mk (.value w m.out :: R.out)) P (by rw [Erased.out_mk]; exact ⟨h.1, h.2.1, h.2.2.2.1, Nat.le_refl _, by rw [h.2.2.2.1]; exact h.2.2.2.2.1⟩)
  have o : NewBytes C desk cs.out cs.out.length P (.value w m.out :: R.out) new.1 := new.2.same h.2.2.2.1 (Erased.out_mk _)
  if z : new.1.1 = 0 then noBytes C desk w m y R b k new.1.2 ⟨(o.none z).1, by have := (o.none z).2; have := h.2.2.2.2.2; omega⟩
  else
    have q := (o.found z).choose_spec.choose_spec
    let P₁ := closeBytes C desk new.1.1 n w cs m (.mk (o.found z).choose) (.mk (o.found z).choose_spec.choose) R new.1.2 (by
      simp only [Erased.out_mk]; exact ⟨q.1, BitVec.eq_of_toNat_eq (by rw [h.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])⟩)
    ⟨(new.1.1, P₁.1), by
      have p := P₁.2; simp only [Erased.out_mk, ← h.2.2.1] at p
      exact ⟨fun _ => ⟨p.fine, by have := p.left; have := q.2.2; have := h.2.2.2.2.2; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- **Math:** smallerOf(a, b) = min(a, b) -/
@[noinline] def smallerOf (a b : UInt64) : UInt64 := if a ≤ b then a else b
theorem smallerOf_is (a b : UInt64) : (smallerOf a b).toNat = min a.toNat b.toNat := by
  unfold smallerOf; split <;> rename_i h
  · have : a.toNat ≤ b.toNat := h; omega
  · have : ¬ a.toNat ≤ b.toNat := h; omega

/-- A part that goes too far is the same as the one up to the end. -/
theorem part_near (bs : List UInt8) (i j : Nat) : (bs.take j).drop i = (bs.drop (min i (min j bs.length))).take (min j bs.length - min i (min j bs.length)) := by
  rw [← List.drop_take]
  generalize e : min j bs.length = k
  have same : bs.take j = bs.take k := by rw [List.take_eq_take_iff]; omega
  have len : (bs.take k).length = k := by rw [List.length_take]; omega
  rw [same]
  by_cases h : i ≤ k
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **`b.extract i j`**, for a pool. Both places may be too far, and then it stops where the bytes end. -/
def partBytes (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (w : Word) (i' j' : Erased Nat) (i j : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.bytes bs.out) :: R.out) ∧ y.out = .bytes ((bs.out.takeAtMost j'.out).dropAtMost i'.out) ∧ b.out + rowRoom (L.rows.bytesAt + (min j'.out bs.out.length - i'.out)) ≤ P.bytes.out.left desk + n.out ∧
      (i = BitVec.ofNat 64 i'.out ∧ i'.out < 2 ^ 64) ∧ j = BitVec.ofNat 64 j'.out ∧ j'.out < 2 ^ 64) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_bytes (.head _)
  have sw := h.1.bytes_says (.head _)
  let e := smallerOf ⟨j⟩ ⟨P.get w L.rows.sizeAt cw.2.1⟩
  let f := smallerOf ⟨i⟩ e
  have he : e.toBitVec.toNat = min j'.out bs.out.length := (smallerOf_is _ _).trans (by
    show min j.toNat (P.get w L.rows.sizeAt cw.2.1).toNat = _
    rw [Pool.get_eq, sw.1, h.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2.2.2.2.2])
  have hf : f.toBitVec.toNat = min i'.out (min j'.out bs.out.length) := (smallerOf_is _ _).trans (by
    show min i.toNat e.toBitVec.toNat = _
    rw [he, h.2.2.2.1.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2.2.2.1.2])
  have len : ((bs.out.takeAtMost j'.out).dropAtMost i'.out).length = min j'.out bs.out.length - i'.out := List.length_drop.trans (congrArg (· - i'.out) List.length_take)
  cutBytes C desk w (w + BitVec.ofNat 64 L.rows.bytesAt + f.toBitVec) (e.toBitVec - f.toBitVec) (.mk (.bytes bs.out)) (.mk ((bs.out.takeAtMost j'.out).dropAtMost i'.out)) y R b n P (by
    simp only [Erased.out_mk]
    refine ⟨h.1, h.1.lies_bytes (.head _) (by omega) (by rw [hf]; show (bs.out.take j'.out).drop i'.out <+: _; rw [part_near]; exact List.take_prefix ..), h.2.1, ?_, by omega, by rw [len]; exact h.2.2.1⟩
    rw [len, BitVec.toNat_sub, hf, he]; omega)

/-- **`s.toUTF8`**, for a pool: the bytes of a string, without what comes at its end. -/
def textToBytes (C : Counts L) (desk : Word) (bs : Erased (List UInt8)) (l : Erased Nat) (w : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.text bs.out l.out) :: R.out) ∧ y.out = .bytes bs.out ∧ b.out + rowRoom (L.rows.bytesAt + bs.out.length) ≤ P.bytes.out.left desk + n.out) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have cw := h.1.can_text (.head _)
  have sw := h.1.text_says (.head _)
  let s := P.get w L.rows.sizeAt cw.2.1 - L.endSize
  have hs : s.toNat = bs.out.length := by simp only [s, Layout.endSize, Pool.get_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, sw.1]; omega
  cutBytes C desk w (w + BitVec.ofNat 64 L.rows.textAt) s (.mk (.text bs.out l.out)) bs y R b n P (by
    simp only [Erased.out_mk]
    have small := C.row_small.2.1
    obtain ⟨-, r, a, -⟩ := h.1.text_at (.head _)
    have fits := a.fits; have below := a.below; rw [List.length_append] at fits
    refine ⟨h.1, ⟨w, _, _, bs.out, 0, .head _, .text _ _, ?_, List.prefix_refl _⟩, h.2.1, hs, by have := a.ok.top; omega, h.2.2⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

end LeanLean
