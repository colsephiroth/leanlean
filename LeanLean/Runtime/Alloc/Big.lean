import LeanLean.Runtime.Alloc.RowOwn
import LeanLean.Runtime.Core.BigMath

/-! # Layer 5: big numbers in a pool

A `Nat` that's too big for a word has a block of its own, with as many words in it as it needs. This file says what such a block looks like, how to read a word of a number, and how to write a new one: `Building` says how far
it's come. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {n m r i k left : Nat} {ws : List Word}

attribute [local instance] lowestFirst

/-- **Math:** move(w) = w · 2ˢ, with s = shift -/
def Bits.move (b : Bits) (w : Word) : Word := match b.shift with | 0 => w | s + 1 => w <<< (s + 1)
theorem Bits.move_is (b : Bits) (x : Nat) : b.move (BitVec.ofNat 64 x) = b.put x := by
  have : b.move (BitVec.ofNat 64 x) = BitVec.ofNat 64 x <<< b.shift := by rw [move]; split <;> simp_all
  rw [this]
  apply BitVec.eq_of_toNat_eq; simp only [Bits.put, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; rw [Nat.mod_mul_mod]

/-- The head of a new big number: one holder. -/
def Counts.bigHead (C : Counts L) : Word := C.head C.bigTag 0 0 1

/-- **Math:** 2⁶⁴⁻ˢ, for word(n) = 2ˢ · n + p

**English:** the first `Nat` that's too big to go into a word. With Lean's layout that's 2⁶³. -/
def InWord.limit (i : InWord) : Nat := 2 ^ (Nat.saturatingSub 64 i.shift)
theorem InWord.limit_mul (i : InWord) : 2 ^ i.shift * i.limit = 2 ^ 64 := by
  have := i.short
  rw [limit, Nat.saturatingSub_eq, ← Nat.pow_add]; congr 1; omega
theorem InWord.small_iff (i : InWord) : i.of n < 2 ^ 64 ↔ n < i.limit := by
  have p := i.fits
  rw [of, ← i.limit_mul]
  constructor
  · intro h; exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ i.shift) (by omega)
  · intro h; have := Nat.mul_le_mul_left (2 ^ i.shift) (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega

/-- **Math:** ⌊w / 2⁶⁴⁻ˢ⌋, with s = shift

**English:** the bits of a word that a small number can't have. -/
def InWord.over (i : InWord) (w : Word) : Word := match i.shift with | 0 => 0 | s + 1 => w >>> (Nat.saturatingSub 63 s)
theorem InWord.over_iff (i : InWord) (w : Word) : i.over w = 0 ↔ w.toNat < i.limit := by
  have short := i.short
  rw [over, limit, Nat.saturatingSub_eq]
  split <;> rename_i h
  · rw [h]; exact ⟨fun _ => w.isLt, fun _ => rfl⟩
  · rename_i s
    rw [Nat.saturatingSub_eq, h, show 64 - (s + 1) = 63 - s by omega, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show _ / _ = 0 ↔ _
    have pos : 0 < 2 ^ (63 - s) := Nat.pow_pos (by decide)
    exact ⟨fun e => Nat.lt_of_div_eq_zero pos e, Nat.div_eq_of_lt⟩

/-- **Math:** raise(w) = w · 2ˢ, with s = shift -/
def InWord.raise (i : InWord) (w : Word) : Word := match i.shift with | 0 => w | s + 1 => w <<< (s + 1)

/-- A small number, by its word. -/
def natOf (L : Layout) (x : Word) : Word := L.nat.raise x + BitVec.ofNat 64 L.nat.plus

theorem natOf_is {x : Word} (small : x.toNat < L.nat.limit) : natOf L x = BitVec.ofNat 64 (L.nat.of x.toNat) := by
  have lt := L.nat.small_iff.2 small
  have : L.nat.raise x = x <<< L.nat.shift := by rw [InWord.raise]; split <;> simp_all
  rw [natOf, this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, InWord.of, Nat.mul_comm]; omega

theorem Fine.addSmall {x : Word} (h : Fine C desk c R) (small : x.toNat < L.nat.limit) : Fine C desk c (.value (natOf L x) (.nat x.toNat) :: R) := by
  rw [natOf_is small]; exact h.addNat (L.nat.small_iff.2 small)

/-! ## What it looks like -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **Math:** at w it says how many words ws are and that there's room for ⌊(r − bigAt) / 8⌋, and it has the address w + bigAt. Word i is wsᵢ, and the last one isn't 0

**English:** what a big number looks like in memory. `r` is how many boxes it has. -/
structure BigIn (C : Counts L) (c : Piece) (w : Word) (r : Nat) (ws : List Word) : Prop where
  info  : c.num (w.toNat + L.rows.sizeAt) = C.bigInfo ((r - C.bigAt) / 8) ws.length
  items : ∀ i (h : i < ws.length), c.num (w.toNat + (C.bigAt + 8 * i)) = ws[i]
  room  : (r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ ws.length < 2 ^ C.bigSize.width
  fits  : C.bigAt + 8 * ws.length ≤ r
  top   : ws.getLast? ≠ some 0
  below : w.toNat + r < 2 ^ 64

/-- A big number that you hold: it's in the books. -/
theorem Fine.big_at (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (real : L.real w) :
    ∃ r ws, BigIn C c w r ws ∧ n = wordsNat ws ∧ L.nat.limit ≤ n ∧ ∀ y, Tile.Has (w.toNat, r) y → c.Has y := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w _ mem
  cases is with
  | nat small word => exact absurd (word ▸ real) (C.nat_unreal n small)
  | big o r' ws hm at_ form is none_ top =>
    subst at_
    have sh := g.shown o hm
    have in_ := sh.in_; simp only [Obj.In, form] at in_
    have room : o.room L = r' := by rw [Obj.room, form]
    have bound := (g.cell_in hm).2.2.2; rw [room] at bound
    refine ⟨r', ws, ⟨in_.2.2.2.2.2.1, in_.2.2.2.2.2.2.2, ⟨in_.2.2.2.1, in_.2.2.2.2.1⟩, in_.2.2.1, top, bound⟩, is, ?_, fun y hy => g.cell_has hm (by simp only [Tile.Has, Obj.tile, room] at *; exact hy)⟩
    exact Nat.le_of_not_lt fun k => absurd (L.nat.small_iff.2 k) (Nat.not_lt.2 none_)

theorem Fine.real_iff (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) : ¬ L.real w ↔ n < L.nat.limit := (h.nat_word mem).1.symm.trans L.nat.small_iff

theorem InWord.limit_pos (i : InWord) : 0 < i.limit := Nat.pow_pos (by decide)
theorem InWord.limit_le (i : InWord) : i.limit ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by rw [Nat.saturatingSub_eq]; omega)
/-! ## Reading -/

/-- What it says about how many words there are, and where they are. -/
theorem Fine.big_says (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) (real : L.real w) :
    Can c w L.rows.sizeAt ∧ (C.bigSize.get (c.num (w.toNat + L.rows.sizeAt))).toNat = wordsFor n ∧ wordsFor n < 2 ^ 61 ∧
      ∀ i, i < wordsFor n → Can c w (C.bigAt + 8 * i) ∧ (c.num (w.toNat + (C.bigAt + 8 * i))).toNat = wordOf n i := by
  obtain ⟨r, ws, b, is, big, has⟩ := h.big_at mem real
  have f := C.big_first; have fits := b.fits; have below := b.below
  have some_ : ws ≠ [] := by rintro rfl; have := L.nat.limit_pos; simp only [wordsNat] at is; omega
  have len : wordsFor n = ws.length := by rw [is]; exact wordsFor_words b.top some_
  have can (i : Nat) (hi : i + 8 ≤ r) : Can c w i := ⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩
  refine ⟨can _ (by omega), ?_, by omega, fun i hi => ⟨can _ (by omega), ?_⟩⟩
  · rw [b.info, Counts.get_bigSize b.room.1 b.room.2, BitVec.toNat_ofNat, len]; exact Nat.mod_eq_of_lt (by omega)
  · rw [b.items i (by omega), ← wordsNat_at (by omega), is]; rfl

/-- **How many words** a number has. A small one has one. -/
def countWords (C : Counts L) (desk : Erased Word) (w : Word) (n : Erased Nat) (R : Erased (List Holder)) (P : @& Pool) (h : Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out) :
    {k : Word // k.toNat = wordsFor n.out ∧ wordsFor n.out < 2 ^ 61} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have s := h.1.big_says h.2 (C.real_test.1 real)
    ⟨C.bigSize.get (P.get w L.rows.sizeAt s.1), by rw [Pool.get_eq]; exact ⟨s.2.1, s.2.2.1⟩⟩
  else ⟨1, by
    have small := (h.1.nat_word h.2).1.2 fun e => real (C.real_test.2 e)
    have := L.nat.le n.out
    rw [wordsFor_small (by omega)]; decide⟩

/-- **Read word number `i`** of a number. After the last one it's 0. -/
def readWord (C : Counts L) (desk : Erased Word) (w i : Word) (n : Erased Nat) (R : Erased (List Holder)) (P : @& Pool) (h : (Fine C desk.out P.bytes.out R.out ∧ .value w (.nat n.out) ∈ R.out) ∧ i.toNat < 2 ^ 61) :
    {x : Word // x.toNat = wordOf n.out i.toNat} :=
  if real : w &&& BitVec.ofNat 64 C.mask = 0 then
    have s := h.1.1.big_says h.1.2 (C.real_test.1 real)
    let k := C.bigSize.get (P.get w L.rows.sizeAt s.1)
    have hk : k.toNat = wordsFor n.out := by simp only [k, Pool.get_eq]; exact s.2.1
    if more : i.toNat < k.toNat then ⟨P.next w i C.bigAt (s.2.2.2 _ (hk ▸ more)).1, by rw [Pool.next_eq]; exact (s.2.2.2 _ (hk ▸ more)).2⟩
    else ⟨0, (wordOf_far (by omega)).symm⟩
  else
    have small := (h.1.1.nat_word h.1.2).1.2 fun e => real (C.real_test.2 e)
    have lt : n.out < 2 ^ 64 := Nat.lt_of_le_of_lt (L.nat.le n.out) small
    if first : i = 0 then ⟨w >>> L.nat.shift, by
      rw [(h.1.1.nat_word h.1.2).2 small, L.nat.back small, first, BitVec.toNat_ofNat, wordOf]
      show _ = n.out / 1 % _; rw [Nat.div_one]⟩
    else ⟨0, (wordOf_far (by rw [wordsFor_small lt]; exact Nat.pos_of_ne_zero fun e => first (BitVec.eq_of_toNat_eq e))).symm⟩

/-! ## A number that's being written -/

-- `fits` says that `r` is big enough.
set_option linter.panic false in
/-- **What's true while a number is being written** in the block `a`: `ws` are the words that it has so far, and nobody has seen it yet. -/
structure Building (C : Counts L) (desk : Word) (left : Nat) (c : Piece) (a : Word) (r : Nat) (ws : List Word) (R : List Holder) : Prop where
  fine  : Fine C desk c (.room a r :: R)
  there : a ≠ 0
  ok    : IsSize r
  room  : (r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ (r - C.bigAt) / 8 < 2 ^ C.bigSize.width
  fits  : C.bigAt + 8 * ws.length ≤ r
  wrote : ∀ i (h : i < ws.length), c.num (a.toNat + (C.bigAt + 8 * i)) = ws[i]
  left_ : c.left desk = left

namespace Building

theorem below (h : Building C desk left c a r ws R) : a.toNat + r < 2 ^ 64 := (h.fine.room_has h.there).1

theorem same {ws' : List Word} (h : Building C desk left c a r ws R) (e : ws = ws') : Building C desk left c a r ws' R := e ▸ h

theorem start (fine : Fine C desk c (.room a r :: R)) (there : a ≠ 0) (ok : IsSize r) (room : (r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ (r - C.bigAt) / 8 < 2 ^ C.bigSize.width) (fits : C.bigAt ≤ r) :
    Building C desk (c.left desk) c a r [] R := ⟨fine, there, ok, room, by simpa using fits, nofun, rfl⟩

/-- One word more. -/
theorem push (h : Building C desk left c a r ws R) (v : Word) (more : C.bigAt + 8 * (ws.length + 1) ≤ r) :
    Can c a (C.bigAt + 8 * ws.length) ∧ Building C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * ws.length))) v) a r (ws ++ [v]) R := by
  have big := h.below
  have k := h.fine.write h.there v (i := C.bigAt + 8 * ws.length) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), k.1, h.there, h.ok, h.room, by simpa using more, fun i hi => ?_, k.2.trans h.left_⟩
  by_cases e : i = ws.length
  · subst e; rw [List.getElem_concat_length rfl]; exact Piece.num_putNum _ (by omega) _
  · have hi : i < ws.length := by simp at hi; omega
    rw [List.getElem_append_left hi, ← h.wrote i hi]
    exact num_far _ (by omega) (by omega) (by omega)

/-- Another word in one of the places. -/
theorem set (h : Building C desk left c a r ws R) (v : Word) (hi : i < ws.length) :
    Can c a (C.bigAt + 8 * i) ∧ Building C desk left (c.putNum (BitVec.ofNat 64 (a.toNat + (C.bigAt + 8 * i))) v) a r (ws.set i v) R := by
  have big := h.below; have fits := h.fits
  have k := h.fine.write h.there v (i := C.bigAt + 8 * i) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), k.1, h.there, h.ok, h.room, by simpa using fits, fun j hj => ?_, k.2.trans h.left_⟩
  rw [List.length_set] at hj
  by_cases e : i = j
  · subst e; rw [List.getElem_set_self]; exact Piece.num_putNum _ (by omega) _
  · rw [List.getElem_set_ne e, ← h.wrote j hj]; exact num_far _ (by omega) (by omega) (by omega)

/-- Leave out the last word. -/
theorem drop (h : Building C desk left c a r ws R) : Building C desk left c a r ws.dropLast R :=
  ⟨h.fine, h.there, h.ok, h.room, by have := h.fits; rw [List.length_dropLast]; omega, fun i hi => by rw [List.getElem_dropLast]; exact h.wrote i (by rw [List.length_dropLast] at hi; omega), h.left_⟩

/-- **It's all there.** The head says what it is, and then it's a value. `is` says which one. -/
theorem closeAs (h : Building C desk left c a r ws R) (below : Bool) {m : Made} (is : ∀ M, Is L (⟨a, C.bigTag, some 1, [], .big r ws below⟩ :: M) a m) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.bigHead
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (C.bigWord ((r - C.bigAt) / 8) ws.length below)
    let c₃ := c₂.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (a + BitVec.ofNat 64 C.bigAt)
    Can c a C.headAt ∧ Can c₁ a L.rows.sizeAt ∧ Can c₂ a C.roomAt ∧ Fine C desk c₃ (.value a m :: R) ∧ c₃.left desk = left := by
  intro c₁ c₂ c₃
  have big := h.below; have f := C.big_first; have ap := C.row_apart; have fits := h.fits; have room := h.room
  have w₁ := h.fine.write h.there C.bigHead (i := C.headAt) (by omega)
  have w₂ := w₁.1.write h.there (C.bigWord ((r - C.bigAt) / 8) ws.length below) (i := L.rows.sizeAt) (by omega)
  have w₃ := w₂.1.write h.there (a + BitVec.ofNat 64 C.bigAt) (i := C.roomAt) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), w₁.1.can_room h.there (by omega), w₂.1.can_room h.there (by omega), ?_, w₃.2.trans (w₂.2.trans (w₁.2.trans h.left_))⟩
  have head : c₃.num (a.toNat + C.headAt) = _ := ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans (Piece.num_putNum _ (by omega) _)
  have info : c₃.num (a.toNat + L.rows.sizeAt) = _ := (num_far _ (by omega) (by omega) (by omega)).trans (Piece.num_putNum _ (by omega) _)
  have link : c₃.num (a.toNat + C.roomAt) = _ := Piece.num_putNum _ (by omega) _
  have wrote (i : Nat) (hi : i < ws.length) : c₃.num (a.toNat + (C.bigAt + 8 * i)) = _ :=
    ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans ((num_far _ (by omega) (by omega) (by omega)).trans (h.wrote i hi))
  let o : Obj := ⟨a, C.bigTag, some 1, [], .big r ws below⟩
  refine Fine.close (o := o) (H := []) w₃.1 h.there rfl rfl rfl rfl
    ⟨head, ⟨rfl, rfl, fits, room.1, by omega, info, link, wrote⟩, C.row_fit C.big_tags.1 (Nat.pow_pos (by decide)), ?_, h.ok, ?_⟩ rfl fun M _ => is M
  · rintro _ ⟨⟩; exact C.most_pos
  · show C.headAt + 8 ≤ r; omega

/-- A `Nat` is one of those. -/
theorem close (h : Building C desk left c a r ws R) (is : n = wordsNat ws) (none_ : L.nat.limit ≤ n) (top : ws.getLast? ≠ some 0) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.bigHead
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (C.bigInfo ((r - C.bigAt) / 8) ws.length)
    let c₃ := c₂.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (a + BitVec.ofNat 64 C.bigAt)
    Can c a C.headAt ∧ Can c₁ a L.rows.sizeAt ∧ Can c₂ a C.roomAt ∧ Fine C desk c₃ (.value a (.nat n) :: R) ∧ c₃.left desk = left :=
  h.closeAs false fun _ => .big _ r ws (.head _) rfl rfl is (Nat.le_of_not_lt fun k => absurd (L.nat.small_iff.1 k) (Nat.not_lt.2 none_)) top

end Building

/-- What's there when a number is done. `r` is the word for it, and the block is in it or it's given back. -/
structure Built (C : Counts L) (desk : Word) (left n : Nat) (R : List Holder) (r : Word × Pool) : Prop where
  fine : Fine C desk r.2.bytes.out (.value r.1 (.nat n) :: R)
  left : left ≤ r.2.bytes.out.left desk

/-- **The head of a new big number**, once its words are in the block `a`. There are `k` of them, and the block has `r` boxes. -/
def closeBig (C : Counts L) (desk : Erased Word) (a r k : Word) (left : Erased Nat) (n : Erased Nat) (ws : Erased (List Word)) (R : Erased (List Holder)) (P : Pool)
    (h : Building C desk.out left.out P.bytes.out a r.toNat ws.out R.out ∧ n.out = wordsNat ws.out ∧ L.nat.limit ≤ n.out ∧ ws.out.getLast? ≠ some 0 ∧ k.toNat = ws.out.length) :
    {P' : Pool // Built C desk.out left.out n.out R.out (a, P')} :=
  have t := h.1.close h.2.1 h.2.2.1 h.2.2.2.1
  let info := C.bigRoom.move ((r - BitVec.ofNat 64 C.bigAt) >>> 3) ||| C.bigSize.move k
  have hi : info = C.bigInfo ((r.toNat - C.bigAt) / 8) ws.out.length := by
    have := r.isLt; have fits := h.1.fits; have := C.big_first
    have e : (r - BitVec.ofNat 64 C.bigAt) >>> 3 = BitVec.ofNat 64 ((r.toNat - C.bigAt) / 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    have ek : k = BitVec.ofNat 64 ws.out.length := BitVec.eq_of_toNat_eq (by rw [h.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    simp only [info]; rw [e, ek, Bits.move_is, Bits.move_is]; rfl
  let P₁ := P.set a C.headAt C.bigHead t.1
  have e₁ : P₁.bytes.out = _ := Pool.set_out ..
  let P₂ := P₁.set a L.rows.sizeAt info (by rw [e₁]; exact t.2.1)
  have e₂ : P₂.bytes.out = _ := Pool.set_out ..
  let P₃ := P₂.set a C.roomAt (a + BitVec.ofNat 64 C.bigAt) (by rw [e₂, e₁, hi]; exact t.2.2.1)
  have e₃ : P₃.bytes.out = _ := Pool.set_out ..
  ⟨P₃, by rw [e₃, e₂, e₁, hi]; exact t.2.2.2.1, by rw [e₃, e₂, e₁, hi]; exact Nat.le_of_eq t.2.2.2.2.symm⟩

theorem getLast_of {k : Nat} (h : ws.length = k + 1) : ws.getLast? = some (ws[k]'(by omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [h]
theorem wordsNat_drop {k : Nat} (h : ws.length = k + 1) : wordsNat ws = wordsNat ws.dropLast + 2 ^ (64 * k) * (ws[k]'(by omega)).toNat := by
  have some_ : ws ≠ [] := by rintro rfl; cases h
  have e := List.dropLast_concat_getLast some_
  have last : ws.getLast some_ = ws[k]'(by omega) := by rw [List.getLast_eq_getElem]; simp [h]
  conv => lhs; rw [← e]
  rw [wordsNat_push, List.length_dropLast, last, show ws.length - 1 = k by omega]

theorem wordsNat_one (h : ws.length = 1) (h' : 0 < ws.length) : wordsNat ws = ws[0].toNat := by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h
  simp [wordsNat]

/-- How many words of a number count: zeros at the end don't. -/
def trimBig (C : Counts L) (desk : Erased Word) (a k : Word) (r left n : Erased Nat) (ws : Erased (List Word)) (R : Erased (List Holder)) (P : @& Pool)
    (h : Building C desk.out left.out P.bytes.out a r.out ws.out R.out ∧ n.out = wordsNat ws.out ∧ k.toNat = ws.out.length) :
    {k' : Word // ∃ ws', Building C desk.out left.out P.bytes.out a r.out ws' R.out ∧ n.out = wordsNat ws' ∧ k'.toNat = ws'.length ∧ ws'.getLast? ≠ some 0} :=
  if z : k = 0 then ⟨0, [], ⟨h.1.fine, h.1.there, h.1.ok, h.1.room, by have := h.1.fits; simp; omega, nofun, h.1.left_⟩,
    by rw [h.2.1, List.eq_nil_of_length_eq_zero (h.2.2.symm.trans (by rw [z]; rfl))], rfl, nofun⟩
  else
    have pos : 0 < k.toNat := Nat.pos_of_ne_zero fun e => z (BitVec.eq_of_toNat_eq e)
    have fits := h.1.fits; have below := h.1.below
    have hj : (k - 1).toNat = k.toNat - 1 := by rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 = _; omega
    have lt : (k - 1).toNat < ws.out.length := by omega
    have len : ws.out.length = (k - 1).toNat + 1 := by omega
    have can : Can P.bytes.out a (C.bigAt + 8 * (k - 1).toNat) := h.1.fine.can_room h.1.there (by omega)
    have hx : P.next a (k - 1) C.bigAt can = ws.out[(k - 1).toNat] := (Pool.next_eq ..).trans (h.1.wrote _ lt)
    if zero : P.next a (k - 1) C.bigAt can = 0 then trimBig C desk a (k - 1) r left n (.mk ws.out.dropLast) R P (by
      rw [Erased.out_mk]
      exact ⟨h.1.drop, by rw [h.2.1, wordsNat_drop len, ← hx, zero]; exact Nat.add_zero _, by rw [List.length_dropLast]; omega⟩)
    else ⟨k, ws.out, h.1, h.2.1, h.2.2, by rw [getLast_of len, ← hx]; exact fun e => zero (Option.some.inj e)⟩
termination_by k.toNat
decreasing_by
  show (k - 1).toNat < _
  rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 < _; omega

/-- The number `x` fits in a word after all, so the block goes back. -/
def smallBig (C : Counts L) (desk a r x : Word) (left n : Erased Nat) (R : Erased (List Holder)) (P : Pool)
    (h : (∃ ws, Building C desk left.out P.bytes.out a r.toNat ws R.out) ∧ n.out = x.toNat ∧ n.out < L.nat.limit) : {y : Word × Pool // Built C desk left.out n.out R.out y} :=
  let P' := backAt C desk a (.mk r.toNat) (slotWord ⟨r⟩).toNat R P (by rw [Erased.out_mk]; have ⟨_, t⟩ := h.1; exact ⟨t.fine, t.ok, slotWord_is (n := ⟨r⟩) t.ok⟩)
  ⟨(natOf L x, P'.1), by rw [h.2.1]; exact P'.2.fine.addSmall (h.2.1 ▸ h.2.2), by have ⟨_, t⟩ := h.1; have := P'.2.left; rw [t.left_] at this; exact this⟩

/-- The number has `k` words that count. If it fits in a word, the block goes back, and otherwise it gets its head. -/
def settleBig (C : Counts L) (desk a r k : Word) (left : Erased Nat) (n : Erased Nat) (ws : Erased (List Word)) (R : Erased (List Holder)) (P : Pool)
    (h : Building C desk left.out P.bytes.out a r.toNat ws.out R.out ∧ n.out = wordsNat ws.out ∧ k.toNat = ws.out.length ∧ ws.out.getLast? ≠ some 0) : {x : Word × Pool // Built C desk left.out n.out R.out x} :=
  if z : k = 0 then
    have none_ : n.out = 0 := by rw [h.2.1, List.eq_nil_of_length_eq_zero (h.2.2.1.symm.trans (by rw [z]; rfl))]; rfl
    smallBig C desk a r 0 left n R P ⟨⟨_, h.1⟩, none_, by rw [none_]; exact L.nat.limit_pos⟩
  else if one : k = 1 then
    have len : ws.out.length = 1 := by rw [← h.2.2.1, one]; rfl
    have can : Can P.bytes.out a (C.bigAt + 8 * (0 : Word).toNat) := h.1.fine.can_room h.1.there (by have := h.1.fits; show _ + 8 * 0 + 8 ≤ _; omega)
    have hx : n.out = (P.next a 0 C.bigAt can).toNat := by
      rw [h.2.1, Pool.next_eq]
      show _ = (P.bytes.out.num (a.toNat + (C.bigAt + 8 * 0))).toNat
      rw [h.1.wrote 0 (by omega)]; exact wordsNat_one len _
    if small : L.nat.over (P.next a 0 C.bigAt can) = 0 then smallBig C desk a r (P.next a 0 C.bigAt can) left n R P ⟨⟨_, h.1⟩, hx, hx ▸ (L.nat.over_iff _).1 small⟩
    else
      let P' := closeBig C (.mk desk) a r k left n ws R P (by rw [Erased.out_mk]; exact ⟨h.1, h.2.1, Nat.le_of_not_lt fun k => small ((L.nat.over_iff _).2 (hx ▸ k)), h.2.2.2, h.2.2.1⟩)
      ⟨(a, P'.1), by have t := P'.2; simp only [Erased.out_mk] at t; exact t⟩
  else
    have big : L.nat.limit ≤ n.out := by
      have a0 : k.toNat ≠ 0 := fun e => z (BitVec.eq_of_toNat_eq e)
      have a1 : k.toNat ≠ 1 := fun e => one (BitVec.eq_of_toNat_eq e)
      have len : ws.out.length = (ws.out.length - 1) + 1 := by omega
      have top := h.2.2.2
      rw [getLast_of len] at top
      have x0 : 0 < (ws.out[ws.out.length - 1]).toNat := Nat.pos_of_ne_zero fun e => top (congrArg some (BitVec.eq_of_toNat_eq e))
      rw [h.2.1, wordsNat_drop len]
      have p : 2 ^ (64 * 1) ≤ 2 ^ (64 * (ws.out.length - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have q := Nat.le_mul_of_pos_right (2 ^ (64 * (ws.out.length - 1))) x0
      have l := L.nat.limit_le
      omega
    let P' := closeBig C (.mk desk) a r k left n ws R P (by rw [Erased.out_mk]; exact ⟨h.1, h.2.1, big, h.2.2.2, h.2.2.1⟩)
    ⟨(a, P'.1), by have t := P'.2; simp only [Erased.out_mk] at t; exact t⟩

/-- **Finish a number** that has `k` words so far. Zeros at the end don't count. If what's left fits in a word, the block goes back, and otherwise it gets its head. -/
def finishBig (C : Counts L) (desk a r k : Word) (left : Erased Nat) (n : Erased Nat) (ws : Erased (List Word)) (R : Erased (List Holder)) (P : Pool)
    (h : Building C desk left.out P.bytes.out a r.toNat ws.out R.out ∧ n.out = wordsNat ws.out ∧ k.toNat = ws.out.length) : {x : Word × Pool // Built C desk left.out n.out R.out x} :=
  let t := trimBig C (.mk desk) a k (.mk r.toNat) left n ws R P (by simp only [Erased.out_mk]; exact h)
  settleBig C desk a r t.1 left n (.mk t.2.choose) R P (by have k := t.2.choose_spec; simp only [Erased.out_mk] at k ⊢; exact k)

/-! ## A block for a new one -/

theorem rowRoom_twice (n : Nat) (h : 32 ≤ n) : rowRoom n ≤ 2 * n := by
  obtain ⟨k, k5, e, least⟩ := rowRoom_power n
  by_cases k6 : k = 5
  · subst k6; rw [e]; omega
  · have := least (k - 1) (by omega) (by omega)
    rw [e, show k = k - 1 + 1 by omega, Nat.pow_succ]; omega

/-- A block with room for `k` words says so in its bits. -/
theorem big_room (C : Counts L) (pos : 0 < k) (few : k ≤ C.bigMost) :
    let r := rowRoom (C.bigAt + 8 * k)
    ((r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ (r - C.bigAt) / 8 < 2 ^ C.bigSize.width) ∧ C.bigAt + 8 * k ≤ r := by
  have f := C.big_first; have ap := C.row_apart; have fits := C.big_fits
  have := rowRoom_twice (C.bigAt + 8 * k) (by omega); have := le_rowRoom (C.bigAt + 8 * k)
  simp only; omega

/-- What `newBig` promises: a block with room for `k` words, or 0 if there's none. The second number is how many boxes it has. -/
structure NewBig (C : Counts L) (desk : Word) (k : Nat) (P : Pool) (R : List Holder) (r : Word × Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ left, Building C desk left r.2.2.bytes.out r.1 r.2.1.toNat [] R ∧ C.bigAt + 8 * k ≤ r.2.1.toNat ∧ P.bytes.out.left desk ≤ left + numberNeed 0 C.bigAt C.bigMost 0 k
  none  : r.1 = 0 → Fine C desk r.2.2.bytes.out R ∧ P.bytes.out.left desk < numberNeed 0 C.bigAt C.bigMost 0 k

namespace NewBig
variable {P : Pool} {r : Word × Word × Pool}
/-- How much room there is. -/
noncomputable def still (o : NewBig C desk k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose
theorem ok (o : NewBig C desk k P R r) (z : r.1 ≠ 0) : Building C desk (o.still z) r.2.2.bytes.out r.1 r.2.1.toNat [] R ∧ C.bigAt + 8 * k ≤ r.2.1.toNat ∧
    P.bytes.out.left desk ≤ o.still z + numberNeed 0 C.bigAt C.bigMost 0 k := (o.found z).choose_spec
theorem same {R' : List Holder} {k' : Nat} (o : NewBig C desk k P R r) (e : k = k') (e' : R = R') : NewBig C desk k' P R' r := e ▸ e' ▸ o
end NewBig

/-- **A block for a new number** with room for `k` words. -/
def newBig (C : Counts L) (desk k : Word) (R : Erased (List Holder)) (P : Pool) (h : Fine C desk P.bytes.out R.out ∧ 0 < k.toNat) : {r : Word × Word × Pool // NewBig C desk k.toNat P R.out r} :=
  if few : k.toNat ≤ C.bigMost then
    let need := k * 8 + BitVec.ofNat 64 C.bigAt
    have hn : need.toNat = C.bigAt + 8 * k.toNat := by
      have := C.big_first; have := C.big_fits
      simp only [need]; rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]; omega
    have is : numberNeed 0 C.bigAt C.bigMost 0 k.toNat = rowRoom (C.bigAt + 8 * k.toNat) := by rw [numberNeed, ite_eq_right (Nat.lt_irrefl _), ite_eq_left few]
    let new := newRow C desk need R P h.1
    have t : Taken C desk (rowRoom (C.bigAt + 8 * k.toNat)) P R.out new.1.1 new.1.2.2 := by rw [← hn]; exact new.2.1
    ⟨new.1, fun z => by
      have ok := room_same hn (new.2.2 z)
      have room := big_room C h.2 few
      refine ⟨_, .start (by rw [ok.1]; exact t.fine) z ok.2 (by rw [ok.1]; exact room.1) (by rw [ok.1]; have := room.2; omega), by rw [ok.1]; exact room.2, by rw [is]; exact t.left z⟩,
      fun z => ⟨Fine.nothing.1 (z ▸ t.fine), by rw [is]; exact t.full z⟩⟩
  else ⟨(0, 0, P), fun z => absurd rfl z, fun _ => ⟨h.1, by rw [numberNeed, ite_eq_right (Nat.lt_irrefl _), ite_eq_right few]; exact Piece.left_lt ..⟩⟩

end LeanLean
