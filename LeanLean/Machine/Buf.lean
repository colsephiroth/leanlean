import LeanLean.Machine.Permission

/-! # Layer 4: memory you own -/

namespace LeanLean

variable {bits : Nat}

/-- A block of bytes that you own.

**Math:** a list of `size` numbers from 0 to 255

**English:** there's a pointer and a permission inside, but you only see the block. `items` is what's in the block, for proofs
only. -/
structure Buf (bits : Nat := 64) where
  size : Nat
  private ptr : Ptr (Vector UInt8 size) bits
  items : Erased (Vector UInt8 size)
  /-- There's at least one box that isn't in it. So its length always fits in a register, and is never mistaken for 0. -/
  private fits : size < 2 ^ bits
  /-- Its address fits in a register. -/
  private narrow : bits ≤ 64
  private own : Owns ptr items

attribute [app_delab Buf.size, app_delab Buf.items] withoutSize

instance : NoCopy (Buf bits) where

/-- **Math:** addr b

**English:** where the block is. That's only a number. Knowing it doesn't let you use what's there. -/
def Buf.address (b : @& Buf bits) : Address bits := b.ptr.addr

/-- **Math:** words(b) = (|b|, addr b) and memory(b) = addr b ↦ b

**English:** when a program runs, a block is two numbers, and its bytes come along.

A block of all the 2⁶⁴ boxes of a PC would show up as length 0. That's why there's no such block: `fits` rules it out. -/
@[default_instance 10] noncomputable instance : Passed (Buf bits) bits where
  words b := [BitVec.ofNat 64 b.size, b.address.setWidth 64]
  memory b := b.ptr.holds b.items.out
  one {x y m} _ _ h _ mx my _ _ := by
    obtain ⟨n, ⟨p⟩, xs, fits, narrow, own⟩ := x
    obtain ⟨n', ⟨p'⟩, ys, fits', _, own'⟩ := y
    obtain ⟨size, h⟩ := List.cons.inj h
    have size : n % 2 ^ 64 = n' % 2 ^ 64 := by simpa only [BitVec.toNat_ofNat] using congrArg BitVec.toNat size
    have place : p.toNat % 2 ^ 64 = p'.toNat % 2 ^ 64 := by
      have := congrArg BitVec.toNat (List.cons.inj h).1; rwa [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
    have := Nat.pow_le_pow_right (n := 2) (by decide) narrow
    have := p.isLt; have := p'.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at size place
    obtain rfl := size
    obtain rfl := BitVec.eq_of_toNat_eq place
    obtain rfl := Erased.out_inj (Ptr.holds_once (Nat.le_of_lt fits) mx my)
    rfl

namespace Buf

/-- **Math:** memory(b)(a) = bᵢ if a = addr b + i with i < |b|, and nothing otherwise

**English:** which boxes a block has, and what's in them. -/
theorem memory_at (b : Buf bits) (a : Address bits) : Passed.memory b a =
    if h : (a - b.address).toNat < b.size then some b.items.out[(a - b.address).toNat].toBitVec else none := rfl

/-- The address of item `i`. -/
private def item {n : Nat} (p : Ptr (Vector UInt8 n) bits) (i : Nat) : Ptr UInt8 bits := ⟨p.addr + BitVec.ofNat bits i⟩

private theorem item_holds {n : Nat} (p : Ptr (Vector UInt8 n) bits) (i : Nat) (v : UInt8) (hi : i < 2 ^ bits) (a : Address bits) :
    (item p i).holds v a = if (a - p.addr).toNat = i then some v.toBitVec else none := by
  have e : a - (p.addr + BitVec.ofNat bits i) = a - p.addr - BitVec.ofNat bits i := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
  have : (a - (p.addr + BitVec.ofNat bits i)).toNat < 1 ↔ (a - p.addr).toNat = i := by
    rw [e]; generalize a - p.addr = d
    have := d.isLt
    have := Address.sub_either d (BitVec.ofNat bits i)
    rw [Address.ofNat_small hi] at this
    omega
  by_cases h : (a - p.addr).toNat = i
  · rw [ite_eq_left h]; exact dite_eq_left (this.2 h)
  · rw [ite_eq_right h]; exact dite_eq_right fun h' => h (this.1 h')

private theorem block_holds {n : Nat} (p : Ptr (Vector UInt8 n) bits) (xs : Vector UInt8 n) (a : Address bits) :
    p.holds xs a = if h : (a - p.addr).toNat < n then some xs[(a - p.addr).toNat].toBitVec else none := rfl

/-- Item `i` is a part of the block. -/
private theorem item_partOf {n : Nat} (p : Ptr (Vector UInt8 n) bits) (xs : Vector UInt8 n) (fits : n ≤ 2 ^ bits) (i : Nat)
    (h : i < n) : ((item p i).holds xs[i]).PartOf (p.holds xs) := by
  intro a v
  rw [item_holds _ _ _ (by omega), block_holds]
  generalize (a - p.addr).toNat = k
  split
  · subst k; simp [h]
  · simp

/-- The new item, joined with the rest of the block, is the new block. -/
private theorem item_join {n : Nat} (p : Ptr (Vector UInt8 n) bits) (xs : Vector UInt8 n) (fits : n ≤ 2 ^ bits) (i : Nat)
    (h : i < n) (v : UInt8) :
    ((item p i).holds v).join ((p.holds xs).without ((item p i).holds xs[i])) = p.holds (xs.set i v) := by
  funext a
  simp only [Piece.join, Piece.without, item_holds _ _ _ (show i < 2 ^ bits by omega), block_holds]
  generalize (a - p.addr).toNat = k
  by_cases e : k = i
  · subst k; simp [h]
  · simp [e, Ne.symm e]

private theorem item_apart {n : Nat} (p : Ptr (Vector UInt8 n) bits) (xs : Vector UInt8 n) (i : Nat) (h : i < n) (v : UInt8) :
    ((item p i).holds v).Apart ((p.holds xs).without ((item p i).holds xs[i])) := by
  intro a
  rcases Piece.apart_without (p.holds xs) ((item p i).holds xs[i]) a with h | h
  · exact .inl (((item p i).same_boxes _ _ a).1 h)
  · exact .inr h

/-- **Math:** get(b, i) = bᵢ

**English:** look at item `i`. The block is only lent to `get`, so whoever asks still has it. Lean's own `b[i]` means this. -/
def get (b : @& Buf bits) (i : Nat) (h : i < b.size) : UInt8 :=
  (item b.ptr i).readIn (.mk b.items.out[i]) b.own (by simpa using item_partOf b.ptr b.items.out (Nat.le_of_lt b.fits) i h)

instance : GetElem (Buf bits) Nat UInt8 (fun b i => i < b.size) where
  getElem b i h := b.get i h

/-- And Lean's own `b[i]?`, for when you don't know that `i` is in the block. -/
instance : GetElem? (Buf bits) Nat UInt8 (fun b i => i < b.size) where
  getElem? b i := if h : i < b.size then some b[i] else none

/-- For proofs, `b[i]` is what's in the block. -/
theorem getElem_eq (b : Buf bits) (i : Nat) (h : i < b.size) : b[i] = b.items.out[i] := by
  show (Erased.mk _).out = _; simp

/-- **Math:** set(b, i, v) = b[i ↦ v]

**English:** change item `i` where it sits. It cuts the permission for that one byte out of the block, writes the byte, and
joins the two again. -/
def set (b : Buf bits) (i : Nat) (v : UInt8) (h : i < b.size := by get_elem_tactic) : Buf bits :=
  let (one, rest) := b.own.cut (.mk ((item b.ptr i).holds b.items.out[i]))
    (by simpa using item_partOf b.ptr b.items.out (Nat.le_of_lt b.fits) i h)
  let one := (item b.ptr i).write (x := .mk b.items.out[i]) (one.as _ (by simp)) v
  { b with
    items := .mk (b.items.out.set i v)
    own := (one.join rest (by simpa using item_apart b.ptr b.items.out i h v)).as _
      (by simpa using item_join b.ptr b.items.out (Nat.le_of_lt b.fits) i h v) }

@[simp] theorem size_set (b : Buf bits) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v).size = b.size := rfl

/-- For proofs, `set` is plain math. -/
theorem items_set (b : Buf bits) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v).items.out = b.items.out.set i v := by simp [set]

@[simp] theorem getElem_items_set (b : Buf bits) (i j : Nat) (v : UInt8) (h : i < b.size) (hj : j < b.size) :
    (b.set i v).items.out[j]'hj = if i = j then v else b.items.out[j] := by
  simp only [items_set]; exact Vector.getElem_set ..

/-- Write and then read: you get what you wrote, and everything else is as it was. -/
@[simp] theorem getElem_set (b : Buf bits) (i j : Nat) (v : UInt8) (h : i < b.size) (hj : j < b.size) :
    (b.set i v)[j]'hj = if i = j then v else b[j] :=
  (getElem_eq ..).trans ((getElem_items_set b i j v h hj).trans (by rw [getElem_eq]))

/-- The block stays where it is. -/
theorem set_in_place (b : Buf bits) (i : Nat) (v : UInt8) (h : i < b.size) : (b.set i v).address = b.address := rfl

/-- The right to use the block, without the block around it. -/
def permission (b : Buf bits) : Permission (bits := bits) (.mk (Passed.memory b)) := b.own

/-- **Math:** if dom(c) = {a, …, a + n - 1}, then this is the block of n bytes at a, with what c says in it.

**English:** put a block around a permission. It has to be for a row of boxes. -/
def ofRow (narrow : bits ≤ 64) (a : Address bits) (n : Nat) (fits : n < 2 ^ bits) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) : Buf bits where
  size := n
  ptr := ⟨a⟩
  items := .mk (Vector.ofFn fun i => ⟨(c.out (a + BitVec.ofNat bits i)).getD 0⟩)
  fits := fits
  narrow := narrow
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

@[simp] theorem size_ofRow (narrow : bits ≤ 64) (a : Address bits) (n : Nat) (fits : n < 2 ^ bits) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) :
    (ofRow narrow a n fits own is).size = n := rfl
@[simp] theorem address_ofRow (narrow : bits ≤ 64) (a : Address bits) (n : Nat) (fits : n < 2 ^ bits) {c : Erased (Piece bits)} (own : Permission c) (is : ∀ x, c.out.Has x ↔ row a n x) :
    (ofRow narrow a n fits own is).address = a := rfl

/-- An address fits in a register. -/
theorem short (b : Buf bits) : bits ≤ 64 := b.narrow
theorem size_lt (b : Buf bits) : b.size < 2 ^ bits := b.fits
/-- And so does a length. -/
theorem size_fits (b : Buf bits) : b.size < 2 ^ 64 := Nat.lt_of_lt_of_le b.fits (Nat.pow_le_pow_right (by decide) b.narrow)

/-- The boxes of a block. -/
theorem has_iff (b : Buf bits) (a : Address bits) : (Passed.memory b).Has a ↔ row b.address b.size a := by
  rw [Piece.Has, memory_at]
  by_cases h : (a - b.address).toNat < b.size
  · rw [dite_eq_left h]; exact ⟨fun _ => h, fun _ => nofun⟩
  · rw [dite_eq_right h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

end Buf
/-- **Math:** noted(w) = w

**English:** the same number. The compiler works it out right here and keeps it in a register. Without this, it works a number out again each time that something asks for it, and
that's fine for something like `i + 1`. It's not worth it for something longer that's needed more than once. -/
def noted (w : Word) : Word := w

/-- **Math:** twoBytes(a, b) = a + 2⁸ · b

**English:** two bytes that are next to each other in memory, as one number, with the lowest one first. The compiler puts them together in a register and keeps it there. -/
def twoBytes (a b : UInt8) : UInt16 := UInt16.ofNat (a.toNat + 2 ^ 8 * b.toNat)

/-- **Math:** fourBytes(a, b, c, d) = a + 2⁸ · b + 2¹⁶ · c + 2²⁴ · d

**English:** the same for four bytes. -/
def fourBytes (a b c d : UInt8) : UInt32 := UInt32.ofNat (a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat)

/-- **A number of two bytes is what its bytes say,** and byte k of x says ⌊x / 2⁸ᵏ⌋ mod 256. -/
theorem two_bytes (x : UInt16) {a b : UInt8} (ha : .ofNat (x.toNat / 2 ^ (8 * 0)) = a) (hb : .ofNat (x.toNat / 2 ^ (8 * 1)) = b) : x = twoBytes a b := by
  subst ha hb
  have := x.toNat_lt
  apply UInt16.toNat_inj.1
  simp only [twoBytes, UInt16.toNat_ofNat', UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceMul, Nat.div_one]
  omega
theorem four_bytes (x : UInt32) {a b c d : UInt8} (ha : .ofNat (x.toNat / 2 ^ (8 * 0)) = a) (hb : .ofNat (x.toNat / 2 ^ (8 * 1)) = b)
    (hc : .ofNat (x.toNat / 2 ^ (8 * 2)) = c) (hd : .ofNat (x.toNat / 2 ^ (8 * 3)) = d) : x = fourBytes a b c d := by
  subst ha hb hc hd
  have := x.toNat_lt
  apply UInt32.toNat_inj.1
  simp only [fourBytes, UInt32.toNat_ofNat', UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceMul, Nat.div_one]
  omega

end LeanLean
