import Leanlean.Permission

/-! # Layer 4: memory you own -/

namespace Leanlean

/-- A block of bytes that you own.

**Math:** a list of `size` numbers from 0 to 255

**English:** there's a pointer and a permission inside, but you only see the block. `items` is what's in the block, for proofs
only. -/
structure Buf where
  size : Nat
  private ptr : Ptr (Vector UInt8 size)
  items : Erased (Vector UInt8 size)
  private fits : size ≤ 2 ^ 64
  private own : Owns ptr items

instance : NoCopy Buf where

/-- **Math:** addr b

**English:** where the block is. That's only a number. Knowing it doesn't let you use what's there. -/
def Buf.address (b : @& Buf) : Word := b.ptr.addr

/-- **Math:** words(b) = (|b|, addr b) and memory(b) = addr b ↦ b

**English:** when a program runs, a block is two numbers, and its bytes come along.

A block of all 2⁶⁴ boxes would show up as length 0. Nobody can hand one over, because the code that gets it has to be somewhere
too, so `Call` rules it out. Somebody could lend one, and then the length that the function sees is 0. -/
noncomputable instance : Passed Buf where
  words b := [BitVec.ofNat 64 b.size, b.address]
  memory b := b.ptr.holds b.items.out

namespace Buf

/-- **Math:** memory(b)(a) = bᵢ if a = addr b + i with i < |b|, and nothing otherwise

**English:** which boxes a block has, and what's in them. -/
theorem memory_at (b : Buf) (a : Word) : Passed.memory b a =
    if h : (a - b.address).toNat < b.size then some b.items.out[(a - b.address).toNat].toBitVec else none := rfl

/-- The address of item `i`. -/
private def item {n : Nat} (p : Ptr (Vector UInt8 n)) (i : Nat) : Ptr UInt8 := ⟨p.addr + BitVec.ofNat 64 i⟩

private theorem item_holds {n : Nat} (p : Ptr (Vector UInt8 n)) (i : Nat) (v : UInt8) (hi : i < 2 ^ 64) (a : Word) :
    (item p i).holds v a = if (a - p.addr).toNat = i then some v.toBitVec else none := by
  have e : a - (p.addr + BitVec.ofNat 64 i) = a - p.addr - BitVec.ofNat 64 i := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have : (a - (p.addr + BitVec.ofNat 64 i)).toNat < 1 ↔ (a - p.addr).toNat = i := by
    rw [e]; generalize a - p.addr = d
    have := d.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  by_cases h : (a - p.addr).toNat = i
  · rw [ite_eq_left h]; exact dite_eq_left (this.2 h)
  · rw [ite_eq_right h]; exact dite_eq_right fun h' => h (this.1 h')

private theorem block_holds {n : Nat} (p : Ptr (Vector UInt8 n)) (xs : Vector UInt8 n) (a : Word) :
    p.holds xs a = if h : (a - p.addr).toNat < n then some xs[(a - p.addr).toNat].toBitVec else none := rfl

/-- Item `i` is a part of the block. -/
private theorem item_partOf {n : Nat} (p : Ptr (Vector UInt8 n)) (xs : Vector UInt8 n) (fits : n ≤ 2 ^ 64) (i : Nat)
    (h : i < n) : ((item p i).holds xs[i]).PartOf (p.holds xs) := by
  intro a v
  rw [item_holds _ _ _ (by omega), block_holds]
  generalize (a - p.addr).toNat = k
  split
  · subst k; simp [h]
  · simp

/-- The new item, joined with the rest of the block, is the new block. -/
private theorem item_join {n : Nat} (p : Ptr (Vector UInt8 n)) (xs : Vector UInt8 n) (fits : n ≤ 2 ^ 64) (i : Nat)
    (h : i < n) (v : UInt8) :
    ((item p i).holds v).join ((p.holds xs).without ((item p i).holds xs[i])) = p.holds (xs.set i v) := by
  funext a
  simp only [Piece.join, Piece.without, item_holds _ _ _ (show i < 2 ^ 64 by omega), block_holds]
  generalize (a - p.addr).toNat = k
  by_cases e : k = i
  · subst k; simp [h]
  · simp [e, Ne.symm e]

private theorem item_apart {n : Nat} (p : Ptr (Vector UInt8 n)) (xs : Vector UInt8 n) (i : Nat) (h : i < n) (v : UInt8) :
    ((item p i).holds v).Apart ((p.holds xs).without ((item p i).holds xs[i])) := by
  intro a
  rcases Piece.apart_without (p.holds xs) ((item p i).holds xs[i]) a with h | h
  · exact .inl (((item p i).same_boxes _ _ a).1 h)
  · exact .inr h

/-- **Math:** get(b, i) = bᵢ

**English:** look at item `i`. The block is only lent to `get`, so whoever asks still has it. Lean's own `b[i]` means this. -/
def get (b : @& Buf) (i : Nat) (h : i < b.size) : UInt8 :=
  (item b.ptr i).readIn (.mk b.items.out[i]) b.own (by simpa using item_partOf b.ptr b.items.out b.fits i h)

instance : GetElem Buf Nat UInt8 (fun b i => i < b.size) where
  getElem b i h := b.get i h

/-- And Lean's own `b[i]?`, for when you don't know that `i` is in the block. -/
instance : GetElem? Buf Nat UInt8 (fun b i => i < b.size) where
  getElem? b i := if h : i < b.size then some b[i] else none

/-- For proofs, `b[i]` is what's in the block. -/
theorem getElem_eq (b : Buf) (i : Nat) (h : i < b.size) : b[i] = b.items.out[i] := by
  show (Erased.mk _).out = _; simp

/-- **Math:** set(b, i, v) = b[i ↦ v]

**English:** change item `i` where it sits. It cuts the permission for that one byte out of the block, writes the byte, and
joins the two again. -/
def set (b : Buf) (i : Nat) (v : UInt8) (h : i < b.size := by get_elem_tactic) : Buf :=
  let (one, rest) := b.own.cut (.mk ((item b.ptr i).holds b.items.out[i]))
    (by simpa using item_partOf b.ptr b.items.out b.fits i h)
  let one := (item b.ptr i).write (x := .mk b.items.out[i]) (one.as _ (by simp)) v
  { b with
    items := .mk (b.items.out.set i v)
    own := (one.join rest (by simpa using item_apart b.ptr b.items.out i h v)).as _
      (by simpa using item_join b.ptr b.items.out b.fits i h v) }

@[simp] theorem size_set (b : Buf) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v).size = b.size := rfl

/-- For proofs, `set` is plain math. -/
theorem items_set (b : Buf) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v).items.out = b.items.out.set i v := by simp [set]

@[simp] theorem getElem_items_set (b : Buf) (i j : Nat) (v : UInt8) (h : i < b.size) (hj : j < b.size) :
    (b.set i v).items.out[j]'hj = if i = j then v else b.items.out[j] := by
  simp only [items_set]; exact Vector.getElem_set ..

/-- Write and then read: you get what you wrote, and everything else is as it was. -/
@[simp] theorem getElem_set (b : Buf) (i j : Nat) (v : UInt8) (h : i < b.size) (hj : j < b.size) :
    (b.set i v)[j]'hj = if i = j then v else b[j] :=
  (getElem_eq ..).trans ((getElem_items_set b i j v h hj).trans (by rw [getElem_eq]))

/-- The block stays where it is. -/
theorem set_in_place (b : Buf) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v).address = b.address := rfl

/-- The right to use the block, without the block around it. -/
def permission (b : Buf) : Permission (.mk (Passed.memory b)) := b.own

/-- **Math:** if dom(c) = {a, …, a + n - 1}, then this is the block of n bytes at a, with what c says in it.

**English:** put a block around a permission. It has to be for a row of boxes. -/
def ofRow (a : Word) (n : Nat) (fits : n ≤ 2 ^ 64) {c : Erased Piece} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) : Buf where
  size := n
  ptr := ⟨a⟩
  items := .mk (Vector.ofFn fun i => ⟨(c.out (a + BitVec.ofNat 64 i)).getD 0⟩)
  fits := fits
  own := own.as _ (by
    funext x
    simp only [Erased.out_mk, block_holds]
    split <;> rename_i h
    · simp only [Vector.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [show a + (x - a) = x by rw [BitVec.add_comm, BitVec.sub_add_cancel]]
      have := (is x).2 h
      cases e : c.out x with
      | none => exact absurd e this
      | some v => rfl
    · exact Classical.not_not.1 fun h' => h ((is x).1 h'))

@[simp] theorem size_ofRow (a : Word) (n : Nat) (fits : n ≤ 2 ^ 64) {c : Erased Piece} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) :
    (ofRow a n fits own is).size = n := rfl
@[simp] theorem address_ofRow (a : Word) (n : Nat) (fits : n ≤ 2 ^ 64) {c : Erased Piece} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) :
    (ofRow a n fits own is).address = a := rfl

theorem size_le (b : Buf) : b.size ≤ 2 ^ 64 := b.fits

/-- The boxes of a block. -/
theorem has_iff (b : Buf) (a : Word) : (Passed.memory b).Has a ↔ row b.address b.size a := by
  rw [Piece.Has, memory_at]
  by_cases h : (a - b.address).toNat < b.size
  · rw [dite_eq_left h]; exact ⟨fun _ => h, fun _ => nofun⟩
  · rw [dite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

end Buf
end Leanlean
