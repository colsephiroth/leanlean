import LeanLean.Machine.LeanLayout

/-! # Layer 5: how a layout counts who holds a cell

Several others can hold the same cell, so every cell says how many that are. A `Layout` says nothing about that, because a function that only looks at values doesn't need it. Whoever makes
cells and cleans up behind them does. `Counts` says where all of that is, and `leanCounts` is how Lean does it. -/

namespace LeanLean

/-- Some bits of a word.

**Math:** the interval {shift, …, shift + width − 1} of {0, …, 63}

**English:** `width` bits, and the lowest of them is number `shift`. -/
structure Bits where
  shift : Nat
  width : Nat
  fits  : shift + width ≤ 64 := by decide
  short : shift < 64 := by decide

namespace Bits

/-- **Math:** get(w) = ⌊w / 2ˢ⌋ mod 2ᵏ, with s = shift and k = width

**English:** the number that these bits of the word say. -/
def get (b : Bits) (w : Word) : Word := (match b.shift with | 0 => w | s + 1 => w >>> (s + 1)) &&& BitVec.ofNat 64 (2 ^ b.width - 1)

/-- **Math:** put(n) = n · 2ˢ

**English:** a word with this number in these bits, and zeros everywhere else. -/
def put (b : Bits) (n : Nat) : Word := BitVec.ofNat 64 (n * 2 ^ b.shift)

/-- **Math:** the two intervals share no number -/
def Apart (a b : Bits) : Prop := a.shift + a.width ≤ b.shift ∨ b.shift + b.width ≤ a.shift

theorem Apart.symm {a b : Bits} (h : a.Apart b) : b.Apart a := Or.symm h

theorem get_toNat (b : Bits) (w : Word) : (b.get w).toNat = w.toNat / 2 ^ b.shift % 2 ^ b.width := by
  have := b.fits
  have pos : 0 < 2 ^ b.width := Nat.pow_pos (by decide)
  have le : 2 ^ b.width ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [get, show (match b.shift with | 0 => w | s + 1 => w >>> (s + 1)) = w >>> b.shift by split <;> simp_all, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem put_small (b : Bits) {n : Nat} (h : n < 2 ^ b.width) : n * 2 ^ b.shift < 2 ^ 64 := by
  have := b.fits
  calc n * 2 ^ b.shift < 2 ^ b.width * 2 ^ b.shift := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))
    _ = 2 ^ (b.width + b.shift) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)

theorem put_toNat (b : Bits) {n : Nat} (h : n < 2 ^ b.width) : (b.put n).toNat = n * 2 ^ b.shift := by
  rw [put, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b.put_small h)]

/-- Bit `i` of what `put` makes. -/
theorem put_bit (b : Bits) {n : Nat} (h : n < 2 ^ b.width) (i : Nat) : (b.put n).toNat.testBit i = (decide (b.shift ≤ i) && n.testBit (i - b.shift)) := by
  rw [b.put_toNat h, Nat.testBit_mul_two_pow]

theorem put_bit_out (b : Bits) {n : Nat} (h : n < 2 ^ b.width) {i : Nat} (out : i < b.shift ∨ b.shift + b.width ≤ i) : (b.put n).toNat.testBit i = false := by
  rw [b.put_bit h]
  rcases out with o | o
  · simp; omega
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

theorem get_bit (b : Bits) (w : Word) (i : Nat) : (b.get w).toNat.testBit i = (decide (i < b.width) && w.toNat.testBit (b.shift + i)) := by
  rw [b.get_toNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

end Bits

-- `link_at` in `Counts` only asks about a part that's there.
set_option linter.panic false in
/-- How many links come before part `i`. -/
def linksBefore (ks : List Kind) (i : Nat) : Nat := (ks.take i).count .linked

/-- **How a layout counts.** A cell has one word that somebody who cleans up looks at, its head. That says which constructor it is, how many links the cell has, how many boxes it takes and how many
hold it, each in some bits of its own.

**Math:** a number headAt, four sets of bits of a word that share none, a number most < 2^|count|, a number mask, and a number linkAt, such that
- the head's eight boxes lie in every cell, share no box with any part, and the box for the constructor's number is one of them
- mask has a bit in it that a word has
- |links| ≤ |count|, so whoever cleans up can use a count that nobody needs any more to say which link comes next
- the j-th link of every cell starts at linkAt + 8j, if no number in the cell has more than 8 boxes
- real(w) if and only if w and mask have no bit in common, and every multiple of 8 is real
- no word that stands for a number or for a constructor without parts is real
- an `Int` in a word has at most 32 bits
- three more numbers for constructors, for an array, a `ByteArray` and a string, and one place more, roomAt. In such a row, the places for the head, the size, the room and the letters share no box, and they come before
  everything that's in it
- one more number for a constructor, bigTag, for a big `Nat` or `Int`, three sets of bits that share none, the last one with a single bit, a place bigAt behind all the others, and a number bigMost, such that the first two
  sets of bits can say 2 · bigMost and more

**English:** the links come one after the other, so whoever cleans up finds them without knowing what type the value had. `mask` is how a machine sees whether a word is an address. A cell with
more than `most` holders can't be counted any more. It stays for good, and then its count says 0.

An array, a `ByteArray` and a string have a head too. It says a size of 0, because their own number says how big they are: at `roomAt` is how many things there's room for.

A `Nat` that's too big for a word is a row of words with a head like that. Where the others have their size, it says how many words there are and how many there's room for, each in some bits of its own. At `roomAt` is the
address of the first word. The words are right behind that, at `bigAt`, but whoever only follows the address doesn't have to know that.

An `Int` that's too big for a word has the same kind of block, with how far it is from 0 in its words. If it's below 0, the bit `bigSign` is 1, and how many words there are is counted down from the top of its bits. So an `Int` that's
large and not below 0 looks just like the `Nat`. -/
structure Counts (L : Layout) where
  headAt : Nat
  tag    : Bits
  links  : Bits
  size   : Bits
  count  : Bits
  most   : Nat
  mask   : Nat
  linkAt : Nat
  tagBox : Nat
  roomAt : Nat
  arrayTag : Nat
  bytesTag : Nat
  textTag  : Nat
  bigTag   : Nat
  refTag   : Nat
  bytesMark : Nat
  bigRoom : Bits
  bigSize : Bits
  bigSign : Bits
  bigAt   : Nat
  bigMost : Nat
  most_pos  : 1 ≤ most
  most_fits : most < 2 ^ count.width
  links_fit : links.width ≤ count.width
  mask_some : mask % 2 ^ 64 ≠ 0
  apart : tag.Apart links ∧ tag.Apart size ∧ tag.Apart count ∧ links.Apart size ∧ links.Apart count ∧ size.Apart count
  tag_box : tagBox < 8 ∧ tag.shift = 8 * tagBox ∧ tag.width = 8 ∧ L.tagAt = headAt + tagBox
  head_inside : ∀ ks, headAt + 8 ≤ L.size ks
  head_apart : ∀ ks i k, ks[i]? = some k → headAt + 8 ≤ L.partAt ks i ∨ L.partAt ks i + k.size ≤ headAt
  link_at : ∀ ks i, (∀ s, Kind.inside s ∈ ks → s ≤ 8) → ks[i]? = some .linked → L.partAt ks i = linkAt + 8 * linksBefore ks i
  real_iff : ∀ w, L.real w ↔ w &&& BitVec.ofNat 64 mask = 0
  real_even : ∀ w : Word, w.toNat % 8 = 0 → L.real w
  alone_unreal : ∀ s i n, L.alone s = some i → i.of n < 2 ^ 64 → ¬ L.real (BitVec.ofNat 64 (i.of n))
  nat_unreal : ∀ n, L.nat.of n < 2 ^ 64 → ¬ L.real (BitVec.ofNat 64 (L.nat.of n))
  int_short : L.intBits ≤ 32
  row_tags : arrayTag < 2 ^ tag.width ∧ bytesTag < 2 ^ tag.width ∧ textTag < 2 ^ tag.width ∧ bytesMark < 2 ^ links.width ∧ arrayTag ≠ bytesTag ∧ arrayTag ≠ textTag ∧ bytesTag ≠ textTag
  row_apart : (headAt + 8 ≤ L.rows.sizeAt ∨ L.rows.sizeAt + 8 ≤ headAt) ∧ (headAt + 8 ≤ roomAt ∨ roomAt + 8 ≤ headAt) ∧ (L.rows.sizeAt + 8 ≤ roomAt ∨ roomAt + 8 ≤ L.rows.sizeAt)
  row_first : (headAt + 8 ≤ L.rows.linksAt ∧ L.rows.sizeAt + 8 ≤ L.rows.linksAt ∧ roomAt + 8 ≤ L.rows.linksAt ∧ L.rows.linksAt % 8 = 0) ∧
    (headAt + 8 ≤ L.rows.bytesAt ∧ L.rows.sizeAt + 8 ≤ L.rows.bytesAt ∧ roomAt + 8 ≤ L.rows.bytesAt) ∧
    headAt + 8 ≤ L.rows.textAt ∧ L.rows.sizeAt + 8 ≤ L.rows.textAt ∧ roomAt + 8 ≤ L.rows.textAt ∧ L.rows.lettersAt + 8 ≤ L.rows.textAt
  row_letters : (headAt + 8 ≤ L.rows.lettersAt ∨ L.rows.lettersAt + 8 ≤ headAt) ∧ (L.rows.sizeAt + 8 ≤ L.rows.lettersAt ∨ L.rows.lettersAt + 8 ≤ L.rows.sizeAt) ∧
    (roomAt + 8 ≤ L.rows.lettersAt ∨ L.rows.lettersAt + 8 ≤ roomAt)
  row_small : L.rows.linksAt < 2 ^ 31 ∧ L.rows.bytesAt < 2 ^ 31 ∧ L.rows.textAt < 2 ^ 31
  big_tags  : bigTag < 2 ^ tag.width ∧ arrayTag ≠ bigTag ∧ bytesTag ≠ bigTag ∧ textTag ≠ bigTag
  ref_tag   : refTag < 2 ^ tag.width
  big_first : headAt + 8 ≤ bigAt ∧ L.rows.sizeAt + 8 ≤ bigAt ∧ roomAt + 8 ≤ bigAt ∧ bigAt % 8 = 0 ∧ bigAt < 2 ^ 31
  big_apart : bigRoom.Apart bigSize
  big_sign  : bigSign.width = 1 ∧ bigRoom.Apart bigSign ∧ bigSize.Apart bigSign
  big_fits  : bigAt / 8 + 2 * bigMost < 2 ^ bigRoom.width ∧ bigAt / 8 + 2 * bigMost < 2 ^ bigSize.width ∧ bigMost < 2 ^ 32

/-- **Math:** intOf(i) = word(n) for an n < 2ᵇ, so it's below 2⁶⁴ -/
theorem Layout.int_num (L : Layout) (i : Int) : L.intOf i < 2 ^ 64 := by
  refine Nat.lt_of_lt_of_le ?_ L.int_fits.2
  have := Nat.mul_lt_mul_of_pos_left (BitVec.ofInt L.intBits i).isLt (Nat.pow_pos (n := L.nat.shift) (show 0 < 2 by decide))
  simp only [intOf, InWord.of]; omega

namespace Counts
variable {L : Layout} (C : Counts L)

include C in
/-- A word for a small `Int` is no address. -/
theorem int_unreal {i : Int} (_small : L.Holds i) : ¬ L.real (BitVec.ofNat 64 (L.intOf i)) := C.nat_unreal _ (L.int_num i)

/-- **Math:** the word with t, l, s and n in the four sets of bits, and zeros everywhere else

**English:** the head of a cell for constructor `t`, with `l` links, in `s` boxes, that `n` hold. -/
def head (t l s n : Nat) : Word := C.tag.put t ||| C.links.put l ||| C.size.put s ||| C.count.put n

/-- One holder more. -/
def one : Word := C.count.put 1

variable {C} {t l s n : Nat}

/-- The four numbers fit in their bits. -/
structure Fit (C : Counts L) (t l s n : Nat) : Prop where
  tag   : t < 2 ^ C.tag.width
  links : l < 2 ^ C.links.width
  size  : s < 2 ^ C.size.width
  count : n < 2 ^ C.count.width

private theorem head_bit (_ : C.Fit t l s n) (i : Nat) : (C.head t l s n).toNat.testBit i =
    ((C.tag.put t).toNat.testBit i || (C.links.put l).toNat.testBit i || (C.size.put s).toNat.testBit i || (C.count.put n).toNat.testBit i) := by
  simp only [head, BitVec.toNat_or, Nat.testBit_or]

private theorem get_put {b : Bits} {w : Word} {n : Nat} (h : n < 2 ^ b.width) (is : ∀ i, b.shift ≤ i → i < b.shift + b.width → w.toNat.testBit i = (b.put n).toNat.testBit i) :
    b.get w = BitVec.ofNat 64 n := by
  have small : n < 2 ^ 64 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := b.fits; omega))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  apply Nat.eq_of_testBit_eq; intro i
  rw [b.get_bit]
  by_cases hi : i < b.width
  · rw [is _ (by omega) (by omega), b.put_bit h]; simp [hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [hi]

theorem get_tag (f : C.Fit t l s n) : C.tag.get (C.head t l s n) = BitVec.ofNat 64 t := get_put f.tag fun i a b => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.apart
  simp only [Bits.Apart] at *
  rw [head_bit f, C.links.put_bit_out f.links (by omega), C.size.put_bit_out f.size (by omega), C.count.put_bit_out f.count (by omega)]; simp
theorem get_links (f : C.Fit t l s n) : C.links.get (C.head t l s n) = BitVec.ofNat 64 l := get_put f.links fun i a b => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.apart
  simp only [Bits.Apart] at *
  rw [head_bit f, C.tag.put_bit_out f.tag (by omega), C.size.put_bit_out f.size (by omega), C.count.put_bit_out f.count (by omega)]; simp
theorem get_size (f : C.Fit t l s n) : C.size.get (C.head t l s n) = BitVec.ofNat 64 s := get_put f.size fun i a b => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.apart
  simp only [Bits.Apart] at *
  rw [head_bit f, C.tag.put_bit_out f.tag (by omega), C.links.put_bit_out f.links (by omega), C.count.put_bit_out f.count (by omega)]; simp
theorem get_count (f : C.Fit t l s n) : C.count.get (C.head t l s n) = BitVec.ofNat 64 n := get_put f.count fun i a b => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.apart
  simp only [Bits.Apart] at *
  rw [head_bit f, C.tag.put_bit_out f.tag (by omega), C.links.put_bit_out f.links (by omega), C.size.put_bit_out f.size (by omega)]; simp

/-- The head is a sum: the count, and everything else. -/
theorem head_add (f : C.Fit t l s n) : C.head t l s n = C.head t l s 0 + C.count.put n := by
  have zero : C.count.put 0 = 0 := by simp [Bits.put]
  have f0 : C.Fit t l s 0 := ⟨f.tag, f.links, f.size, Nat.pow_pos (by decide)⟩
  have : C.head t l s 0 &&& C.count.put n = 0 := by
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.apart
    simp only [Bits.Apart] at *
    rw [BitVec.toNat_and, Nat.testBit_and, head_bit f0]
    by_cases hi : C.count.shift ≤ i ∧ i < C.count.shift + C.count.width
    · rw [C.tag.put_bit_out f.tag (by omega), C.links.put_bit_out f.links (by omega), C.size.put_bit_out f.size (by omega), zero]; simp
    · rw [C.count.put_bit_out f.count (by omega)]; simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ this]; simp [head, zero]

theorem put_add (b : Bits) (n m : Nat) : b.put (n + m) = b.put n + b.put m := by
  simp only [Bits.put, Nat.add_mul, BitVec.ofNat_add]

/-- **One holder more** is one more in the head. -/
theorem head_more (f : C.Fit t l s n) (f' : C.Fit t l s (n + 1)) : C.head t l s n + C.one = C.head t l s (n + 1) := by
  rw [head_add f, head_add f', put_add, one, BitVec.add_assoc]
theorem head_less (f : C.Fit t l s n) (f' : C.Fit t l s (n + 1)) : C.head t l s (n + 1) - C.one = C.head t l s n := by
  rw [← head_more f f', BitVec.add_sub_cancel]
/-- The count starts at 0 again. -/
theorem head_zero (f : C.Fit t l s n) : C.head t l s n - C.count.put n = C.head t l s 0 := by rw [head_add f, BitVec.add_sub_cancel]

/-- The box for the constructor's number is a part of the head. -/
theorem head_tag (f : C.Fit t l s n) : (C.head t l s n).extractLsb' (8 * C.tagBox) 8 = BitVec.ofNat 8 t := by
  have h := congrArg BitVec.toNat (get_tag f)
  obtain ⟨_, a, b, _⟩ := C.tag_box
  have t8 : t < 256 := by have := f.tag; rwa [b] at this
  rw [Bits.get_toNat, a, b, BitVec.toNat_ofNat] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat]; omega

/-- **Math:** the word with r and k in the two sets of bits for a big number, and zeros everywhere else

**English:** a big number has `k` words, and there's room for `r`. -/
def bigInfo (C : Counts L) (r k : Nat) : Word := C.bigRoom.put r ||| C.bigSize.put k

theorem get_bigRoom {r k : Nat} (hr : r < 2 ^ C.bigRoom.width) (hk : k < 2 ^ C.bigSize.width) : C.bigRoom.get (C.bigInfo r k) = BitVec.ofNat 64 r := get_put hr fun i a b => by
  have h := C.big_apart
  simp only [Bits.Apart] at h
  rw [bigInfo, BitVec.toNat_or, Nat.testBit_or, C.bigSize.put_bit_out hk (by omega)]; simp
theorem get_bigSize {r k : Nat} (hr : r < 2 ^ C.bigRoom.width) (hk : k < 2 ^ C.bigSize.width) : C.bigSize.get (C.bigInfo r k) = BitVec.ofNat 64 k := get_put hk fun i a b => by
  have h := C.big_apart
  simp only [Bits.Apart] at h
  rw [bigInfo, BitVec.toNat_or, Nat.testBit_or, C.bigRoom.put_bit_out hr (by omega)]; simp

-- No block has 2ˡ words or more: `Obj.In` says so.
set_option linter.panic false in
/-- **Math:** size(k, false) = k and size(k, true) = (2ˡ − k) mod 2ˡ, with l = |bigSize|

**English:** what a big number says in the place for its size. Below 0 that's counted down from the top. -/
def sized (C : Counts L) (k : Nat) (below : Bool) : Nat := if below then (2 ^ C.bigSize.width - k) % 2 ^ C.bigSize.width else k

/-- **Math:** the word with r, size(k, below) and below in the three sets of bits for a big number, and zeros everywhere else

**English:** the same as `bigInfo`, for a number that can be below 0. -/
def bigWord (C : Counts L) (r k : Nat) : Bool → Word
  | false => C.bigInfo r k
  | true => C.bigInfo r (C.sized k true) ||| C.bigSign.put 1

theorem sized_fits {k : Nat} (hk : k < 2 ^ C.bigSize.width) (below : Bool) : C.sized k below < 2 ^ C.bigSize.width := by
  cases below
  · exact hk
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
theorem sized_back {k : Nat} (hk : k < 2 ^ C.bigSize.width) : (2 ^ C.bigSize.width - C.sized k true) % 2 ^ C.bigSize.width = k := by
  show (_ - (_ - k) % _) % _ = k
  by_cases z : k = 0
  · subst z; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := _ - k) (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem sign_fits (C : Counts L) : 1 < 2 ^ C.bigSign.width := by rw [C.big_sign.1]; decide

theorem word_bigRoom {r k : Nat} {below : Bool} (hr : r < 2 ^ C.bigRoom.width) (hk : k < 2 ^ C.bigSize.width) : C.bigRoom.get (C.bigWord r k below) = BitVec.ofNat 64 r := by
  cases below
  · exact get_bigRoom hr hk
  · refine get_put hr fun i a b => ?_
    have h := C.big_apart; have h' := C.big_sign.2.1
    simp only [Bits.Apart] at h h'
    rw [bigWord, bigInfo, BitVec.toNat_or, BitVec.toNat_or, Nat.testBit_or, Nat.testBit_or, C.bigSize.put_bit_out (sized_fits hk true) (by omega), C.bigSign.put_bit_out C.sign_fits (by omega)]; simp
theorem word_bigSize {r k : Nat} {below : Bool} (hr : r < 2 ^ C.bigRoom.width) (hk : k < 2 ^ C.bigSize.width) : C.bigSize.get (C.bigWord r k below) = BitVec.ofNat 64 (C.sized k below) := by
  cases below
  · exact get_bigSize hr hk
  · refine get_put (sized_fits hk true) fun i a b => ?_
    have h := C.big_apart; have h' := C.big_sign.2.2
    simp only [Bits.Apart] at h h'
    rw [bigWord, bigInfo, BitVec.toNat_or, BitVec.toNat_or, Nat.testBit_or, Nat.testBit_or, C.bigRoom.put_bit_out hr (by omega), C.bigSign.put_bit_out C.sign_fits (by omega)]; simp
theorem word_bigSign {r k : Nat} {below : Bool} (hr : r < 2 ^ C.bigRoom.width) (hk : k < 2 ^ C.bigSize.width) : C.bigSign.get (C.bigWord r k below) = BitVec.ofNat 64 below.toNat := by
  have h := C.big_sign.2.1; have h' := C.big_sign.2.2
  simp only [Bits.Apart] at h h'
  refine get_put (by cases below; exact Nat.lt_trans Nat.one_pos C.sign_fits; exact C.sign_fits) fun i a b => ?_
  have none_ (s : Nat) (hs : s < 2 ^ C.bigSize.width) : (C.bigInfo r s).toNat.testBit i = false := by
    rw [bigInfo, BitVec.toNat_or, Nat.testBit_or, C.bigRoom.put_bit_out hr (by omega), C.bigSize.put_bit_out hs (by omega)]; rfl
  cases below
  · rw [bigWord, none_ k hk]; simp [Bits.put]
  · rw [bigWord, BitVec.toNat_or, Nat.testBit_or, none_ _ (sized_fits hk true)]; rfl

end Counts

/-! ## Lean's own way -/

private theorem sum_links (ks : List Kind) (i : Nat) :
    ((List.range ks.length).map fun j => if j < i ∧ ks[j]? = some .linked then 8 else 0).sum = 8 * linksBefore ks i := by
  induction ks generalizing i with
  | nil => simp [linksBefore]
  | cons k ks ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    cases i with
    | zero => simp [linksBefore, Function.comp_def, List.map_const']
    | succ i =>
      have := ih i
      simp only [Function.comp_def, List.getElem?_cons_succ, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right] at this ⊢
      rw [this, linksBefore, linksBefore, List.take_succ_cons, List.count_cons]
      cases k <;> simp <;> omega

open LeanLayout in
private theorem links_first (ks : List Kind) (i : Nat) (small : ∀ s, Kind.inside s ∈ ks → s ≤ 8) (h : ks[i]? = some .linked) : boxes ks (before ks i) = 8 * linksBefore ks i := by
  rw [← sum_links, boxes]
  congr 1; apply List.map_congr_left; intro j hj
  have hj := List.mem_range.1 hj
  have at_ : ks[j]? = some ks[j] := List.getElem?_eq_getElem hj
  simp only [before, h, at_, Option.map_some, Option.getD_some, rank]
  cases e : ks[j] with
  | linked => by_cases lt : j < i <;> simp [lt, Kind.size]
  | inside s =>
    have := small s (e ▸ List.getElem_mem hj)
    simp; omega
  | special k => cases k <;> simp

/-- **Lean's own way to count.**

**Math:** headAt = 0, and the head is count + 2³² · size + 2⁴⁸ · links + 2⁵⁶ · tag, with 32, 16, 8 and 8 bits. most = 2³¹ − 1, mask = 1 and linkAt = 8. For an array the tag is 246, for a `ByteArray` 248, for a
string 249, and roomAt = 16. For a big `Nat` the tag is 250, at 8 it says room + 2³² · size, with 31 bits each and the sign in the last bit, and bigAt = 24.

**English:** the eight boxes that `leanLayout` keeps for Lean's own use. A cell with more than 2³¹ − 1 holders gets a 0 here. In Lean the count goes over the edge
then and says −2³¹. A cell like that stays for good either way. Besides that, a count below 0 is how Lean marks a cell that several threads share. We can't change one of those yet, so nothing
here gives such a count a meaning.

A big `Nat` is what Lean calls an `mpz_object`. After the head comes a number the way the GMP library writes it down: 4 boxes for how many words there's room for, 4 for how many there are, and 8 for the address of the first one. GMP puts
the words in a block of their own. We put them right behind it, and so does Lean when it writes a file with values in it. Whoever follows the address finds them either way. Only somebody who gives the number back has to
know which one it is.

GMP says that a number is below 0 by the sign of its size: −3 there means three words, and the number is below 0. In 4 boxes, −3 is 2³² − 3. So the highest bit is 1 then, and the other 31 say 2³¹ − 3. -/
def leanCounts : Counts leanLayout where
  headAt := 0
  tag    := { shift := 56, width := 8 }
  links  := { shift := 48, width := 8 }
  size   := { shift := 32, width := 16 }
  count  := { shift := 0, width := 32 }
  most   := 2 ^ 31 - 1
  mask   := 1
  linkAt := 8
  tagBox := 7
  roomAt := 16
  arrayTag := 246
  bytesTag := 248
  textTag  := 249
  bigTag   := 250
  refTag   := 253
  bigRoom  := { shift := 0, width := 31 }
  bigSize  := { shift := 32, width := 31 }
  bigSign  := { shift := 63, width := 1 }
  bigAt    := 24
  bigMost  := 2 ^ 29
  bytesMark := 1
  most_pos  := by decide
  most_fits := by decide
  links_fit := by decide
  mask_some := by decide
  apart := by simp only [Bits.Apart]; omega
  tag_box := ⟨by decide, rfl, rfl, rfl⟩
  head_inside ks := by simp only [leanLayout, LeanLayout.size]; omega
  head_apart ks i k _ := .inl (by simp only [leanLayout, LeanLayout.partAt]; omega)
  link_at ks i small h := congrArg (8 + ·) (links_first ks i small h)
  real_iff w := by
    show w.toNat % 2 = 0 ↔ _
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    show _ ↔ w.toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
  real_even w h := by show w.toNat % 2 = 0; omega
  alone_unreal s i n h small := by
    simp only [leanLayout] at h ⊢; split at h
    · cases h
    · cases h; simp only [InWord.of] at *; rw [BitVec.toNat_ofNat]; omega
  int_short := by decide
  nat_unreal n small := by simp only [leanLayout, InWord.of] at *; rw [BitVec.toNat_ofNat]; omega
  row_tags := by decide
  row_apart := by decide
  row_first := by decide
  row_letters := by decide
  row_small := by decide
  big_tags := by decide
  ref_tag := by decide
  big_first := by decide
  big_apart := by simp only [Bits.Apart]; omega
  big_sign := ⟨rfl, by simp only [Bits.Apart]; omega, by simp only [Bits.Apart]; omega⟩
  big_fits := by decide

end LeanLean
