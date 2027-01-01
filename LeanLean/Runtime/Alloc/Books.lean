import LeanLean.Machine.Counts
import LeanLean.Runtime.Alloc.Heap
import LeanLean.Runtime.Core.RowRoom
import LeanLean.Machine.Layout

/-! # Layer 5: keeping books of who holds what

All the values that a program makes live in one pool of cells, and there's one permission for all of it. Many can hold the same cell. This file says when the counts in the cells are right,
and proves what follows: nobody's value changes when somebody else cleans up, and no cell that's counted gets lost.

There are no functions in here, only what's true of a pool's memory. `Pool.lean` has the functions. -/

namespace LeanLean

variable {bits : Nat} {L : Layout}

/-! ## Boxes by their numbers -/

/-- Some boxes in a row: the number of the first one, and how many there are. -/
abbrev Tile := Nat × Nat

namespace Tile
/-- **Math:** t.1 ≤ y < t.1 + t.2 -/
def Has (t : Tile) (y : Address bits) : Prop := t.1 ≤ y.toNat ∧ y.toNat < t.1 + t.2
/-- **Math:** the two rows share no box -/
def Apart (t u : Tile) : Prop := t.1 + t.2 ≤ u.1 ∨ u.1 + u.2 ≤ t.1
theorem Apart.symm {t u : Tile} (h : t.Apart u) : u.Apart t := Or.symm h
end Tile

namespace Piece

/-- The number in the eight boxes from box `n` on. -/
noncomputable def num (c : Piece bits) (n : Nat) : Word := c.number (BitVec.ofNat bits n)

/-- **Math:** c[n + k ↦ byte k of w] for k from 0 to 7 -/
def putNum (c : Piece bits) (a : Address bits) (w : Word) : Piece bits := fun x => if (x - a).toNat < 8 then some (w.extractLsb' (8 * (x - a).toNat) 8) else c x

/-- **Math:** c[a ↦ v] -/
def putByte (c : Piece bits) (a : Address bits) (v : Byte) : Piece bits := fun x => if x = a then some v else c x

end Piece

theorem row_tile {n k : Nat} (room : n + k ≤ 2 ^ bits) {y : Address bits} (pos : 0 < k) : row (BitVec.ofNat bits n) k y ↔ Tile.Has (n, k) y := by
  have e : (BitVec.ofNat bits n).toNat = n := Address.ofNat_small (by omega)
  have := Heap.row_iff (a := BitVec.ofNat bits n) (n := k) (x := y) (by rw [e]; exact room)
  rwa [e] at this

/-- Box `o` of a cell that starts at the word `w`. -/
theorem box_at {w : Word} {o : Nat} (narrow : bits ≤ 64) (h : w.toNat + o < 2 ^ bits) : w.setWidth bits + BitVec.ofNat bits o = BitVec.ofNat bits (w.toNat + o) := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.pow_le_pow_right (n := 2) (by decide) narrow
  rw [Address.add_ofNat (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact h), BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]

namespace Piece
attribute [local instance] lowestFirst

theorem num_same {c d : Piece bits} {n : Nat} (room : n + 8 ≤ 2 ^ bits) (h : ∀ y, Tile.Has (n, 8) y → c y = d y) : c.num n = d.num n := by
  unfold num number
  congr 1; apply congrArg Stored.ofBytes; funext i
  have hi : i.val < 8 := i.2
  rw [h _ ((row_tile room (by decide)).1 (by show (_ : Address bits).toNat < 8; rw [Address.from_start _ (by omega)]; exact hi))]

theorem num_putNum (c : Piece bits) {n : Nat} (room : n + 8 ≤ 2 ^ bits) (w : Word) : (c.putNum (BitVec.ofNat bits n) w).num n = w := by
  refine Compile.number_is (by omega) fun x v hv => ?_
  rw [Compile.Account.holds_word] at hv
  simp only [putNum]; exact hv ▸ by split <;> simp_all

theorem putNum_other {c : Piece bits} {n : Nat} {w : Word} (room : n + 8 ≤ 2 ^ bits) {y : Address bits} (h : ¬ Tile.Has (n, 8) y) : c.putNum (BitVec.ofNat bits n) w y = c y :=
  ite_eq_right fun h' => h ((row_tile room (by decide)).1 h')
theorem num_putNum_other (c : Piece bits) {n m : Nat} (room : n + 8 ≤ 2 ^ bits) (room' : m + 8 ≤ 2 ^ bits) (w : Word) (h : m + 8 ≤ n ∨ n + 8 ≤ m) : (c.putNum (BitVec.ofNat bits n) w).num m = c.num m :=
  num_same room' fun y hy => putNum_other room fun h' => by simp only [Tile.Has] at *; omega
theorem has_putNum {c : Piece bits} {n : Nat} {w : Word} (room : n + 8 ≤ 2 ^ bits) (h : ∀ y, Tile.Has (n, 8) y → c.Has y) (y : Address bits) : (c.putNum (BitVec.ofNat bits n) w).Has y ↔ c.Has y := by
  by_cases hy : Tile.Has (n, 8) y
  · exact ⟨fun _ => h y hy, fun _ => by rw [Has, putNum, ite_eq_left (show (y - BitVec.ofNat bits n).toNat < 8 from (row_tile room (by decide)).2 hy)]; nofun⟩
  · rw [Has, Has, putNum_other room hy]
/-- Each of the eight bytes. -/
theorem num_byte {c : Piece bits} {n k : Nat} (room : n + 8 ≤ 2 ^ bits) (h : ∀ y, Tile.Has (n, 8) y → c.Has y) (hk : k < 8) :
    c (BitVec.ofNat bits (n + k)) = some ((c.num n).extractLsb' (8 * k) 8) := by
  have := Compile.Account.at_word (word_part (c := c) (a := BitVec.ofNat bits n) fun x hx => h x ((row_tile room (by decide)).1 hx)) (b := BitVec.ofNat bits (n + k))
    ((row_tile room (by decide)).2 (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega))
  rw [this, show (BitVec.ofNat bits (n + k) - (⟨BitVec.ofNat bits n⟩ : Ptr UInt64 bits).addr).toNat = k by
    show (BitVec.ofNat bits (n + k) - BitVec.ofNat bits n).toNat = k
    rw [BitVec.ofNat_add]; exact Address.from_start _ (by omega)]; rfl

theorem putByte_other {c : Piece bits} {n : Nat} {v : Byte} (room : n < 2 ^ bits) {y : Address bits} (h : ¬ y.toNat = n) : c.putByte (BitVec.ofNat bits n) v y = c y :=
  ite_eq_right fun e => h (by rw [e, Address.ofNat_small room])

end Piece

/-! ## Cells -/

/-- **Math:** the smallest multiple of 8 that's at least 16 and at least size(ks)

**English:** how many boxes a cell with such parts gets. Every cell starts at a multiple of 8 and is that long, so that no word for an address is ever taken for a number. -/
def Layout.room (L : Layout) (ks : List Kind) : Nat := max 16 (8 * ((L.size ks + 7) / 8))

/-- The word, if this part is a link. -/
def Part.link? : Part Word → Option Word
  | .linked w => some w
  | .inside .. | .special .. => none

namespace Obj
def kinds (o : Obj) : List Kind := o.parts.map Part.kind
def links (o : Obj) : List Word := o.parts.filterMap Part.link?
/-- How many boxes it has. -/
def room (L : Layout) (o : Obj) : Nat := match o.form with
  | .cell | .ref _ => L.room o.kinds
  | .array r | .bytes r _ | .text r _ _ | .big r _ _ => r
/-- What its head says about its links and its size. For a reference it says 0 links, and everybody knows that it has one. -/
def marks {L : Layout} (C : Counts L) (o : Obj) : Nat × Nat := match o.form with
  | .cell => (o.links.length, L.room o.kinds)
  | .ref _ => (0, L.room o.kinds)
  | .bytes .. => (C.bytesMark, 0)
  | .array _ | .text .. | .big .. => (0, 0)
def tile (L : Layout) (o : Obj) : Tile := (o.at_.toNat, o.room L)
end Obj

theorem Layout.size_le_room (L : Layout) (ks : List Kind) : L.size ks ≤ L.room ks := by simp only [room]; omega

/-- The cells of `M` are in `M'` too, maybe with other counts, and maybe with something else in a reference. -/
def Within (M M' : List Obj) : Prop := ∀ o ∈ M, ∃ p ∈ M', p.at_ = o.at_ ∧ p.tag = o.tag ∧ (o.form.isRef = false → p.parts = o.parts) ∧ p.form = o.form

/-- Whatever a cell of `M` links to is in `M`. -/
def Closed (L : Layout) (M : List Obj) : Prop := ∀ o ∈ M, ∀ a ∈ o.links, L.real a → a ∈ M.map Obj.at_

/-- **Math:** if P(M, w) and the cells of M are in M', then P(M', w). If P(M, w), and M' has some of the cells of M, w among them if it's an address, and everything that those link to, then P(M', w).

**English:** what `P` says about a word depends only on the cells that you can get to from there. More cells, other counts, or something else in a reference change nothing, and neither does it when a cell goes that nobody could get to. -/
structure Stays (L : Layout) (P : List Obj → Word → Prop) : Prop where
  grow : ∀ {M M' w}, Within M M' → P M w → P M' w
  keep : ∀ {M M' w}, (M.map Obj.at_).Nodup → Within M' M → Closed L M' → (∀ o ∈ M, L.real o.at_) → P M w → (L.real w → w ∈ M'.map Obj.at_) → P M' w

/-- **Which word stands for which value, by the books.** It's `Stands`, but with cells and not with bytes. And here a `Nat` and an `Int` can have any size: if one doesn't fit in a word, there's a block that has it in as many words as
it needs, and no more. For an `Int` the words say how far it is from 0, and the block also says whether it's below. -/
inductive Is (L : Layout) (M : List Obj) : Word → Made → Prop where
  | number {w : Word} {s n : Nat} (i : InWord) (is : L.alone s = some i) (small : i.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (i.of n)) : Is L M w (.number s n)
  | nat {w : Word} {n : Nat} (small : L.nat.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (L.nat.of n)) : Is L M w (.nat n)
  | int {w : Word} {i : Int} (small : L.Holds i) (word : w = BitVec.ofNat 64 (L.intOf i)) : Is L M w (.int i)
  | big {w : Word} {n : Nat} (o : Obj) (r : Nat) (ws : List Word) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .big r ws false) (is : n = wordsNat ws) (none_ : 2 ^ 64 ≤ L.nat.of n) (top : ws.getLast? ≠ some 0) : Is L M w (.nat n)
  | bigInt {w : Word} {i : Int} (o : Obj) (r : Nat) (ws : List Word) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .big r ws (decide (i < 0))) (is : i.natAbs = wordsNat ws) (none_ : ¬ L.Holds i) (top : ws.getLast? ≠ some 0) :
      Is L M w (.int i)
  | bare {w : Word} (i : Nat) (small : i < 256) (word : w = L.bare i) : Is L M w (.cell i [])
  | boxed {w : Word} {s n : Nat} (o : Obj) (mem : o ∈ M) (is : L.alone s = none) (at_ : o.at_ = w) (tag : o.tag = 0) (form : o.form = .cell) (parts : o.parts = [.inside s n]) : Is L M w (.number s n)
  | cell {w : Word} {i : Nat} {ps : List (Part Made)} (o : Obj) (mem : o ∈ M) (some_ : ps ≠ []) (at_ : o.at_ = w) (tag : o.tag = i) (form : o.form = .cell) (words : Nat → Word) (parts : o.parts = linkedTo words ps)
      (links : ∀ (j : Nat) (m : Made), ps[j]? = some (.linked m) → Is L M (words j) m) (reads : Reads words ps) : Is L M w (.cell i ps)
  | array {w : Word} {ms : List Made} (o : Obj) (r : Nat) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .array r) (words : Nat → Word) (parts : o.parts = linkedTo words (ms.map .linked))
      (links : ∀ (j : Nat) (m : Made), (ms.map Part.linked)[j]? = some (.linked m) → Is L M (words j) m) : Is L M w (.array ms)
  | bytes {w : Word} {bs : List UInt8} (o : Obj) (r : Nat) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .bytes r bs) : Is L M w (.bytes bs)
  | text {w : Word} {bs : List UInt8} {l : Nat} (o : Obj) (r : Nat) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .text r bs l) : Is L M w (.text bs l)
  /-- For a function, the value itself says which words stand for it. It can only go by what's in the cells that the word leads to, and there's always an ordinary value there too. -/
  | fn {w : Word} {m : Made} {stands : List Obj → Word → Prop} (cell : Is L M w m) (stays : Stays L stands) (is : stands M w) : Is L M w (.fn stands)
  | ref {w : Word} {i : Nat} (o : Obj) (mem : o ∈ M) (at_ : o.at_ = w) (form : o.form = .ref i) : Is L M w (.ref i)

variable {M M' : List Obj} {R T : List Word} {a w : Word}

theorem links_linkedTo (words : Nat → Word) (ps : List (Part Made)) (o : Obj) (e : o.parts = linkedTo words ps) : a ∈ o.links ↔ ∃ (j : Nat) (m : Made), ps[j]? = some (.linked m) ∧ words j = a := by
  rw [Obj.links, List.mem_filterMap, e]
  constructor
  · rintro ⟨p, hp, l⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
    rw [linkedTo_at] at hj
    cases h : ps[j]? with
    | none => rw [h] at hj; cases hj
    | some q =>
      rw [h] at hj
      cases q with
      | inside | special => cases hj; cases l
      | linked m => cases hj; cases l; exact ⟨j, m, h, rfl⟩
  · rintro ⟨j, m, h, rfl⟩
    exact ⟨.linked (words j), List.mem_iff_getElem?.2 ⟨j, by rw [linkedTo_at, h]; rfl⟩, rfl⟩

/-! ## Counts that are right -/

/-- **Math:** uses(M, a) = |{(o, j) : o ∈ M, and link j of o is a}|

**English:** how many links in cells lead to `a`. -/
def uses (M : List Obj) (a : Word) : Nat := (M.map fun o => o.links.count a).sum

/-- **Math:** for every cell o in M with a count, count(o) = uses(M, o) + |{holders in R that have o}| > 0. Every address that somebody has is a cell in M. Every cell in M stands for a value.

**English:** the counts are right. `R` has one entry for each holder outside: an argument, a variable, somebody who waits further up. Every cell that's counted has at least one
holder. So when nobody can get to a cell any more, it isn't in here, but for two kinds: one that stays for good, and a reference that leads to itself. -/
structure Right (L : Layout) (M : List Obj) (R : List Word) : Prop where
  once  : (M.map Obj.at_).Nodup
  real  : ∀ o ∈ M, L.real o.at_
  right : ∀ o ∈ M, ∀ n, o.count = some n → 0 < n ∧ n = uses M o.at_ + R.count o.at_
  there : ∀ a, L.real a → 0 < uses M a + R.count a → a ∈ M.map Obj.at_
  value : ∀ o ∈ M, ∃ m, Is L M o.at_ m

theorem uses_cons (o : Obj) (a) : uses (o :: M) a = o.links.count a + uses M a := by simp [uses]
theorem uses_perm (p : M.Perm M') (a) : uses M a = uses M' a := (p.map _).sum_nat

theorem same_obj {o p : Obj} (h : (M.map Obj.at_).Nodup) (x : o ∈ M) (y : p ∈ M) (e : o.at_ = p.at_) : o = p := by
  induction M with
  | nil => cases x
  | cons q M ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 x with rfl | x' <;> rcases List.mem_cons.1 y with rfl | y'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem (f := Obj.at_) y') h.1
    · exact absurd (e ▸ List.mem_map_of_mem (f := Obj.at_) x') h.1
    · exact ih h.2 x' y'

theorem Within.refl : Within M M := fun o h => ⟨o, h, rfl, rfl, fun _ => rfl, rfl⟩
theorem Within.perm (p : M.Perm M') : Within M M' := fun o h => ⟨o, p.mem_iff.1 h, rfl, rfl, fun _ => rfl, rfl⟩
theorem Within.tail (o : Obj) : Within M (o :: M) := fun p h => ⟨p, .tail _ h, rfl, rfl, fun _ => rfl, rfl⟩

theorem Is.grow (h : Within M M') {w : Word} {m : Made} (i : Is L M w m) : Is L M' w m := by
  induction i with
  | number i is small word => exact .number i is small word
  | nat small word => exact .nat small word
  | int small word => exact .int small word
  | big o r ws mem at_ form is none_ top => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .big p r ws k (a.trans at_) (d.trans form) is none_ top
  | bigInt o r ws mem at_ form is none_ top => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .bigInt p r ws k (a.trans at_) (d.trans form) is none_ top
  | bare i small word => exact .bare i small word
  | boxed o mem is at_ tag form parts => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .boxed p k is (a.trans at_) (b.trans tag) (d.trans form) ((c (by rw [form]; rfl)).trans parts)
  | cell o mem some_ at_ tag form words parts _ reads ih => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .cell p k some_ (a.trans at_) (b.trans tag) (d.trans form) words ((c (by rw [form]; rfl)).trans parts) ih reads
  | array o r mem at_ form words parts _ ih => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .array p r k (a.trans at_) (d.trans form) words ((c (by rw [form]; rfl)).trans parts) ih
  | bytes o r mem at_ form => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .bytes p r k (a.trans at_) (d.trans form)
  | text o r mem at_ form => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .text p r k (a.trans at_) (d.trans form)
  | fn _ stays is ih => exact .fn ih stays (stays.grow h is)
  | ref o mem at_ form => let ⟨p, k, a, b, c, d⟩ := h o mem; exact .ref p k (a.trans at_) (d.trans form)

theorem uses_pos {o : Obj} (h : o ∈ M) (m : a ∈ o.links) : 0 < uses M a := by
  induction M with
  | nil => cases h
  | cons p M ih =>
    rw [uses_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have := List.count_pos_iff.2 m; omega
    · have := ih h; omega
theorem Right.closed (h : Right L M R) : Closed L M := fun _ m a ha e => h.there a e (by have := uses_pos m ha; omega)

/-- **Nothing that's still in use is lost.** If some cells are gone, but what's left is closed, then whatever is left stands for what it stood for. -/
theorem Is.keep (once : (M.map Obj.at_).Nodup) (h : Within M' M) (c : Closed L M') (real : ∀ o ∈ M, L.real o.at_) {w : Word} {m : Made} (i : Is L M w m) :
    (L.real w → w ∈ M'.map Obj.at_) → Is L M' w m := by
  have find {o : Obj} (mem : o ∈ M) {w : Word} (at_ : o.at_ = w) (l : L.real w → w ∈ M'.map Obj.at_) : ∃ p ∈ M', p.at_ = w ∧ p.tag = o.tag ∧ (o.form.isRef = false → p.parts = o.parts) ∧ p.form = o.form := by
    obtain ⟨p, k, x⟩ := List.mem_map.1 (l (at_ ▸ real o mem))
    obtain ⟨q, n, a, b, d, e⟩ := h p k
    have : q = o := same_obj once n mem (by rw [a, x, at_])
    subst this; exact ⟨p, k, x, b.symm, fun f => (d (e ▸ f)).symm, e.symm⟩
  induction i with
  | number i is small word => exact fun _ => .number i is small word
  | nat small word => exact fun _ => .nat small word
  | int small word => exact fun _ => .int small word
  | big o r ws mem at_ form is none_ top => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .big p r ws k a (d.trans form) is none_ top
  | bigInt o r ws mem at_ form is none_ top => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .bigInt p r ws k a (d.trans form) is none_ top
  | bare i small word => exact fun _ => .bare i small word
  | fn _ stays is ih => exact fun l => .fn (ih l) stays (stays.keep once h c real is l)
  | boxed o mem is at_ tag form parts => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .boxed p k is a (b.trans tag) (d.trans form) ((c (by rw [form]; rfl)).trans parts)
  | bytes o r mem at_ form => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .bytes p r k a (d.trans form)
  | text o r mem at_ form => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .text p r k a (d.trans form)
  | ref o mem at_ form => exact fun l => let ⟨p, k, a, b, c, d⟩ := find mem at_ l; .ref p k a (d.trans form)
  | array o r mem at_ form words parts _ ih =>
    intro l
    obtain ⟨p, k, a, b, d, e⟩ := find mem at_ l
    have d := d (by rw [form]; rfl)
    exact .array p r k a (e.trans form) words (d.trans parts) fun j m hj => ih j m hj fun r => c p k _ ((links_linkedTo words _ p (d.trans parts)).2 ⟨j, m, hj, rfl⟩) r
  | cell o mem some_ at_ tag form words parts _ reads ih =>
    intro l
    obtain ⟨p, k, a, b, d, e⟩ := find mem at_ l
    have d := d (by rw [form]; rfl)
    exact .cell p k some_ a (b.trans tag) (e.trans form) words (d.trans parts) (fun j m hj => ih j m hj fun r => c p k _ ((links_linkedTo words _ p (d.trans parts)).2 ⟨j, m, hj, rfl⟩) r) reads

/-! ### The steps -/

theorem Right.perm (p : M.Perm M') (h : Right L M R) : Right L M' R where
  once := (p.map _).nodup_iff.1 h.once
  real o m := h.real o (p.mem_iff.2 m)
  right o m n e := by rw [← uses_perm p]; exact h.right o (p.mem_iff.2 m) n e
  there a e g := (p.map _).mem_iff.1 (h.there a e (by rwa [uses_perm p]))
  value o m := let ⟨v, i⟩ := h.value o (p.mem_iff.2 m); ⟨v, i.grow (.perm p)⟩
theorem Right.outside {R'} (p : ∀ a, L.real a → R.count a = R'.count a) (h : Right L M R) : Right L M R' where
  once := h.once
  real := h.real
  right o m n e := by rw [← p _ (h.real o m)]; exact h.right o m n e
  there a e g := h.there a e (by rwa [p a e])
  value := h.value
/-- A word that isn't an address has no holders to count. -/
theorem Right.number (n : ¬ L.real a) : Right L M (a :: R) ↔ Right L M R := by
  have : ∀ b, L.real b → (a :: R).count b = R.count b := fun b e => List.count_cons_of_ne (by rintro rfl; exact n e)
  exact ⟨.outside this, .outside fun b e => (this b e).symm⟩

theorem Right.holds (h : Right L M R) (m : a ∈ R) (e : L.real a) : a ∈ M.map Obj.at_ := h.there a e (by have := List.count_pos_iff.2 m; omega)

theorem Right.find (h : Right L M R) (m : a ∈ M.map Obj.at_) : ∃ o M', o.at_ = a ∧ M.Perm (o :: M') := by
  obtain ⟨o, m, e⟩ := List.mem_map.1 m
  obtain ⟨s, t, rfl⟩ := List.append_of_mem m
  exact ⟨o, s ++ t, e, List.perm_middle⟩

theorem other {b : Word} {L : List Word} (m : b ∈ L) (n : a ∉ L) : (a :: R).count b = R.count b :=
  List.count_cons_of_ne (by rintro rfl; exact n m)

theorem Right.notin {o : Obj} (h : Right L (o :: M) R) : o.at_ ∉ M.map Obj.at_ := (List.nodup_cons.1 h.once).1

/-- Change only the count. -/
theorem recount {o : Obj} {n : Option Nat} : Within (o :: M) ({ o with count := n } :: M) := fun p m => by
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨_, .head _, rfl, rfl, fun _ => rfl, rfl⟩
  · exact ⟨p, .tail _ m, rfl, rfl, fun _ => rfl, rfl⟩
theorem recount' {o : Obj} {n : Option Nat} : Within ({ o with count := n } :: M) (o :: M) := fun p m => by
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨_, .head _, rfl, rfl, fun _ => rfl, rfl⟩
  · exact ⟨p, .tail _ m, rfl, rfl, fun _ => rfl, rfl⟩

/-- **Kept for good:** one holder more or less changes nothing. -/
theorem Right.skip {o : Obj} (h : Right L (o :: M) (o.at_ :: R)) (c : o.count = none) : Right L (o :: M) R := by
  refine ⟨h.once, h.real, fun p m n e => ?_, fun a e g => h.there a e (by rw [List.count_cons]; omega), h.value⟩
  rcases List.mem_cons.1 m with rfl | k
  · rw [c] at e; cases e
  · have := h.right p m n e
    rwa [other (List.mem_map_of_mem k) h.notin] at this

/-- One holder more or less, or nobody counts any more. `R'` and `R` are the same for all other cells. -/
theorem Right.recounted {o : Obj} {c : Option Nat} {R' : List Word} (h : Right L (o :: M) R)
    (own : ∀ k, c = some k → 0 < k ∧ k = uses (o :: M) o.at_ + R'.count o.at_) (rest : ∀ b, b ≠ o.at_ → R'.count b = R.count b) : Right L ({ o with count := c } :: M) R' := by
  have u : ∀ b, uses ({ o with count := c } :: M) b = uses (o :: M) b := fun b => by rw [uses_cons, uses_cons]; rfl
  refine ⟨h.once, fun p m => ?_, fun p m j e => ?_, fun b eb g => ?_, fun p m => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact h.real o (.head _)
    · exact h.real p (.tail _ m)
  · rw [u]
    rcases List.mem_cons.1 m with rfl | m
    · exact own j e
    · rw [rest _ fun e => h.notin (e ▸ List.mem_map_of_mem m)]; exact h.right p (.tail _ m) j e
  · rw [u] at g
    by_cases x : b = o.at_
    · subst x; exact .head _
    · rw [rest b x] at g; exact h.there b eb g
  · have : ∃ q ∈ o :: M, q.at_ = p.at_ := by
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, .head _, rfl⟩
      · exact ⟨p, .tail _ m, rfl⟩
    obtain ⟨q, k, e⟩ := this
    obtain ⟨v, i⟩ := h.value q k
    exact ⟨v, e ▸ i.grow recount⟩

/-- **Nobody else has it.** Then you can take the cell out of the books. Its boxes are yours alone now, and so is one share of everything that it links to. -/
theorem Right.gone {o : Obj} (c : o.count = some 1) (h : Right L (o :: M) (o.at_ :: R)) : Right L M (o.links ++ R) := by
  have o' := h.once; rw [List.map_cons, List.nodup_cons] at o'
  have z := (h.right _ (List.mem_cons_self) _ c).2
  rw [List.count_cons_self, uses_cons] at z
  have there : ∀ b, L.real b → 0 < uses M b + (o.links ++ R).count b → b ∈ M.map Obj.at_ := fun b e g => by
    rw [List.count_append] at g
    have := h.there b e (by rw [uses_cons, List.count_cons]; omega)
    rcases List.mem_cons.1 this with rfl | m
    · exfalso; omega
    · exact m
  refine ⟨o'.2, fun p m => h.real p (.tail _ m), fun p m k e => ?_, there, fun p m => ?_⟩
  · have := h.right p (List.mem_cons_of_mem _ m) k e
    rw [uses_cons, other (List.mem_map_of_mem m) o'.1] at this
    rw [List.count_append]; omega
  · obtain ⟨v, i⟩ := h.value p (.tail _ m)
    exact ⟨v, i.keep h.once (.tail o) (fun q k b hb e => there b e (by have := uses_pos k hb; omega)) h.real (fun _ => List.mem_map_of_mem m)⟩

/-- **A new cell.** You hand in your shares of what it links to, and get the one share of the whole. -/
theorem Right.made {o : Obj} {m : Made} (c : o.count = some 1) (new : o.at_ ∉ M.map Obj.at_) (real : L.real o.at_) (h : Right L M (o.links ++ R)) (v : Is L (o :: M) o.at_ m) :
    Right L (o :: M) (o.at_ :: R) := by
  -- Nobody can link to something that isn't there.
  have zero : uses M o.at_ + (o.links ++ R).count o.at_ = 0 := Nat.eq_zero_of_not_pos fun g => new (h.there _ real g)
  rw [List.count_append] at zero
  refine ⟨List.nodup_cons.2 ⟨new, h.once⟩, fun p m => ?_, fun p m k e => ?_, fun b e g => ?_, fun p m => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact real
    · exact h.real p m
  · rw [uses_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [c] at e; cases e; rw [List.count_cons_self]; omega
    · rw [other (List.mem_map_of_mem m) new]
      have := h.right p m k e; rw [List.count_append] at this; omega
  · by_cases x : o.at_ = b
    · subst x; exact .head _
    · rw [uses_cons, List.count_cons_of_ne x] at g
      exact .tail _ (h.there b e (by rw [List.count_append]; omega))
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, v⟩
    · obtain ⟨v, i⟩ := h.value p m; exact ⟨v, i.grow (.tail o)⟩

/-! ## What the boxes say

A pool has a desk, which is a row of boxes at a fixed place. It says where the memory is that nobody has ever used, and for each size of cell where the first free one is. Every free cell says where
the next one of its size is. -/

/-- How long the desk is. -/
def deskSize : Nat := 4096

/-- Cells have to be smaller than this. The places on the desk from here on are for blocks that are bigger. -/
def cellTop : Nat := 3672

/-- The last place on the desk. Whoever has a pool may write a number down there, and the pool's own functions never touch it. -/
def noteAt : Nat := 4088

/-- **Math:** n is a multiple of 8 with 16 ≤ n < 3672, or n = 2ᵏ with 12 ≤ k < 64

**English:** the sizes that a block can have. A small one can have any multiple of 8. There are only a few big ones, so that the desk has a place for each. -/
def IsSize (n : Nat) : Prop := (n % 8 = 0 ∧ 16 ≤ n ∧ n < cellTop) ∨ ∃ k, 12 ≤ k ∧ k < 64 ∧ n = 2 ^ k

/-- The room that a row gets is one of them. -/
theorem rowRoom_size {n : Nat} (h : n ≤ 2 ^ 63) : IsSize (rowRoom n) ∧ rowRoom n ≤ 2 ^ 63 := by
  obtain ⟨k, k5, e, least⟩ := rowRoom_power n
  have k63 : k ≤ 63 := Nat.le_of_not_lt fun h' => absurd (least 63 (by decide) h') (by omega)
  rw [e]
  refine ⟨?_, Nat.pow_le_pow_right (by decide) k63⟩
  by_cases k12 : 12 ≤ k
  · exact .inr ⟨k, k12, by omega, rfl⟩
  · have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    refine .inl ?_
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Only sizes that a block can have go in here, and by `IsSize` a big one is 2ᵏ with 12 ≤ k. `IsSize.spot` proves that the answer is on the desk then.
set_option linter.panic false in
/-- **Math:** slotOf(n) = n if n < 3672, and otherwise 3672 + 8 · (⌊log₂ n⌋ − 12)

**English:** where on the desk it says which block of this size is the first free one. -/
def slotOf (n : Nat) : Nat := if n < cellTop then n else cellTop + 8 * (n.log2 - 12)

theorem slotOf_small {n : Nat} (h : n < cellTop) : slotOf n = n := ite_eq_left h
theorem slotOf_big {k : Nat} (h : 12 ≤ k) : slotOf (2 ^ k) = cellTop + 8 * (k - 12) := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [slotOf, ite_eq_right (by unfold cellTop; omega), Nat.log2_two_pow]
theorem IsSize.big {k : Nat} (h : 12 ≤ k) : 2 ^ k % 8 = 0 ∧ 4096 ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have : 0 < 2 ^ j := Nat.pow_pos (by decide)
  rw [Nat.pow_add]; omega
theorem IsSize.spot {n : Nat} (h : IsSize n) : n % 8 = 0 ∧ 16 ≤ n ∧ 16 ≤ slotOf n ∧ slotOf n + 8 ≤ deskSize ∧ slotOf n % 8 = 0 := by
  rcases h with ⟨a, b, c⟩ | ⟨k, a, b, rfl⟩
  · rw [slotOf_small c]; unfold cellTop deskSize at *; omega
  · have := IsSize.big a; rw [slotOf_big a]; unfold cellTop deskSize; omega
/-- The note is on the desk too, and no size of block has its place there. -/
theorem IsSize.no_note {n : Nat} (h : IsSize n) : slotOf n + 8 ≤ noteAt := by
  rcases h with ⟨a, b, c⟩ | ⟨k, a, b, rfl⟩
  · rw [slotOf_small c]; unfold cellTop noteAt at *; omega
  · rw [slotOf_big a]; unfold cellTop noteAt; omega
theorem IsSize.top {n : Nat} (h : IsSize n) : n ≤ 2 ^ 63 := by
  rcases h with ⟨a, b, c⟩ | ⟨k, a, b, rfl⟩
  · unfold cellTop at c; omega
  · exact Nat.pow_le_pow_right (by decide) (by omega)
theorem IsSize.once {n m : Nat} (h : IsSize n) (h' : IsSize m) (e : slotOf n = slotOf m) : n = m := by
  rcases h with ⟨a, b, c⟩ | ⟨k, a, b, rfl⟩ <;> rcases h' with ⟨a', b', c'⟩ | ⟨k', a', b', rfl⟩
  · rwa [slotOf_small c, slotOf_small c'] at e
  · rw [slotOf_small c, slotOf_big a'] at e; omega
  · rw [slotOf_big a, slotOf_small c'] at e; omega
  · rw [slotOf_big a, slotOf_big a'] at e; rw [show k = k' by omega]
theorem IsSize.apart {n m : Nat} (h : IsSize n) (h' : IsSize m) (ne : n ≠ m) : slotOf n + 8 ≤ slotOf m ∨ slotOf m + 8 ≤ slotOf n := by
  have := h.spot; have := h'.spot; have : slotOf n ≠ slotOf m := fun e => ne (h.once h' e); omega

/-- **Math:** the rows ts share no box, their boxes are exactly the ones of c, and each one starts at a multiple of 8 that isn't 0, has a multiple of 8 boxes, and ends below 2ⁿ -/
structure Tiled (c : Piece bits) (ts : List Tile) : Prop where
  has    : ∀ y, c.Has y ↔ ∃ t ∈ ts, t.Has y
  apart  : ts.Pairwise Tile.Apart
  inside : ∀ t ∈ ts, 1 ≤ t.1 ∧ t.1 % 8 = 0 ∧ t.2 % 8 = 0 ∧ t.1 + t.2 < 2 ^ bits

/-- **English:** the free cells `l` are linked, one after the other. `w` leads to the first one, and the last one says 0. -/
def Chain (c : Piece bits) : Word → List Word → Prop
  | w, [] => w = 0
  | w, a :: l => w = a ∧ Chain c (c.num a.toNat) l

/-- What the books say about what's in a block, for each form. `n` is the number of its first box.

**English:** a cell has its parts where the layout says, and so has a reference. A row has its size and its room, and then what's in it. A string has its letters too, and at its end what the layout says. A big number says how many words it has and how many there's
room for, whether it's below 0, and where its words are. -/
def Obj.In (C : Counts L) (c : Piece bits) (o : Obj) : Prop :=
  let n := o.at_.toNat
  match o.form with
  | .cell => (L.bytes (o.at_.setWidth bits) ⟨o.tag, o.parts⟩).PartOf c ∧ o.parts ≠ [] ∧ (∀ s, Kind.inside s ∈ o.kinds → s ≤ 8) ∧ L.room o.kinds < cellTop ∧ o.tag ≠ C.refTag
  | .ref _ => (L.bytes (o.at_.setWidth bits) ⟨o.tag, o.parts⟩).PartOf c ∧ o.tag = C.refTag ∧ (∃ w, o.parts = [.linked w]) ∧ L.room o.kinds < cellTop
  | .array r => o.tag = C.arrayTag ∧ o.parts = o.links.map .linked ∧ L.rows.linksAt + 8 * o.links.length ≤ r ∧
      c.num (n + L.rows.sizeAt) = BitVec.ofNat 64 o.links.length ∧ c.num (n + C.roomAt) = BitVec.ofNat 64 ((r - L.rows.linksAt) / 8) ∧
      ∀ i (h : i < o.links.length), c.num (n + (L.rows.linksAt + 8 * i)) = o.links[i]
  | .bytes r bs => o.tag = C.bytesTag ∧ o.parts = [] ∧ L.rows.bytesAt + bs.length ≤ r ∧
      c.num (n + L.rows.sizeAt) = BitVec.ofNat 64 bs.length ∧ c.num (n + C.roomAt) = BitVec.ofNat 64 (r - L.rows.bytesAt) ∧
      ∀ i (h : i < bs.length), c (BitVec.ofNat bits (n + (L.rows.bytesAt + i))) = some bs[i].toBitVec
  | .text r bs l => o.tag = C.textTag ∧ o.parts = [] ∧ L.rows.textAt + (bs ++ L.rows.ends).length ≤ r ∧
      c.num (n + L.rows.sizeAt) = BitVec.ofNat 64 (bs ++ L.rows.ends).length ∧ c.num (n + C.roomAt) = BitVec.ofNat 64 (r - L.rows.textAt) ∧
      c.num (n + L.rows.lettersAt) = BitVec.ofNat 64 l ∧ l < 2 ^ 64 ∧ ∀ i (h : i < (bs ++ L.rows.ends).length), c (BitVec.ofNat bits (n + (L.rows.textAt + i))) = some (bs ++ L.rows.ends)[i].toBitVec
  | .big r ws below => o.tag = C.bigTag ∧ o.parts = [] ∧ C.bigAt + 8 * ws.length ≤ r ∧ (r - C.bigAt) / 8 < 2 ^ C.bigRoom.width ∧ ws.length < 2 ^ C.bigSize.width ∧
      c.num (n + L.rows.sizeAt) = C.bigWord ((r - C.bigAt) / 8) ws.length below ∧ c.num (n + C.roomAt) = o.at_ + BitVec.ofNat 64 C.bigAt ∧
      ∀ i (h : i < ws.length), c.num (n + (C.bigAt + 8 * i)) = ws[i]

/-- The boxes of a cell say what the books say. -/
structure Shown (C : Counts L) (c : Piece bits) (o : Obj) : Prop where
  head : c.num (o.at_.toNat + C.headAt) = C.head o.tag (o.marks C).1 (o.marks C).2 (o.count.getD 0)
  in_  : o.In C c
  fit  : C.Fit o.tag (o.marks C).1 (o.marks C).2 (o.count.getD 0)
  most : ∀ n, o.count = some n → n ≤ C.most
  size : IsSize (o.room L)
  heads : C.headAt + 8 ≤ o.room L

abbrev place (f : Word × Nat) : Tile := (f.1.toNat, f.2)

-- In `Good`, `order` says that `lo` isn't above `hi`.
set_option linter.panic false in
/-- All the rows of a pool: the desk, what nobody has ever used, the free cells, the empty cells that somebody has in hand, and the cells with something in them. -/
def tiles (L : Layout) (desk : Word) (M : List Obj) (free rooms : List (Word × Nat)) (lo hi : Nat) : List Tile :=
  (desk.toNat, deskSize) :: (lo, hi - lo) :: (free.map place ++ (rooms.map place ++ M.map (Obj.tile L)))

/-- The free cells with `s` boxes. -/
def shelf (free : List (Word × Nat)) (s : Nat) : List Word := (free.filter (·.2 = s)).map (·.1)

/-- **What's in the references.** It's a list, and thing number i in it is what's in reference number i.

**Math:** for every reference o in M with number i, its link stands for Sᵢ. No two of them have the same number.

**English:** `S` says what's in each reference that this pool has. A pool belongs to one thread, so nobody else can change any of these. -/
structure Agrees (L : Layout) (M : List Obj) (S : List Made) : Prop where
  says : ∀ o ∈ M, ∀ i, o.form = .ref i → ∃ w m, o.parts = [.linked w] ∧ S[i]? = some m ∧ Is L M w m
  once : ∀ o ∈ M, ∀ p ∈ M, ∀ i, o.form = .ref i → p.form = .ref i → o.at_ = p.at_

/-- Something that's known about a pool: what the note at the end of the desk says, or what's in the references. -/
inductive Note where
  | word (s : Word)
  | store (S : List Made)
  /-- There may be references, and nobody says what's in them. No holder has this: it's only for a moment, while one of them changes. -/
  | refs
  /-- Which cells stay for good: only ones in `K`. Also, all boxes of the pool lie in a row of `n`. -/
  | forGood (K : Word → Prop) (n : Nat)

namespace Note
def word? : Note → Option Word
  | word s => some s
  | store _ | refs | forGood .. => none
def store? : Note → Option (List Made)
  | word _ | refs | forGood .. => none
  | store S => some S
/-- Does somebody know that there may be references? -/
def Refs (notes : List Note) : Prop := ∃ n ∈ notes, n matches .store _ | .refs
/-- What a note says about the memory `c` and the cells in it.

**Math:** forGood(K, n) says that there's an s with s ≤ y < s + n for every box y of c, and that at(o) ∈ K for every cell o in M without a count -/
def Says (L : Layout) (desk : Word) (c : Piece bits) (M : List Obj) : Note → Prop
  | word s => c.num (desk.toNat + noteAt) = s
  | store S => Agrees L M S
  | refs => True
  | forGood K n => (∃ s, ∀ y, c.Has y → s ≤ y.toNat ∧ y.toNat < s + n) ∧ ∀ o ∈ M, o.count = none → K o.at_
/-- There's one note, and each reference has one thing in it, so only one can know each. -/
def Once (notes : List Note) : Prop := (notes.filterMap word?).length ≤ 1 ∧ (notes.filterMap store?).length ≤ 1
end Note

/-- **English:** the memory `c` says what the books say: `M` are the cells with something in them, `free` the free ones, and `rooms` the empty ones that somebody has in hand. The boxes from `lo` to
`hi` are the ones that nobody has ever used. `notes` is what's known about the note at the end of the desk and about the references: nothing, or what they say. If there's a reference, then somebody knows what's in it. -/
structure Good (C : Counts L) (desk : Word) (c : Piece bits) (M : List Obj) (free rooms : List (Word × Nat)) (lo hi : Nat) (notes : List Note) : Prop where
  narrow : bits ≤ 64
  tiled  : Tiled c (tiles L desk M free rooms lo hi)
  order  : lo ≤ hi
  low    : c.num desk.toNat = BitVec.ofNat 64 lo
  high   : c.num (desk.toNat + 8) = BitVec.ofNat 64 hi
  shelf  : ∀ s, IsSize s → Chain c (c.num (desk.toNat + slotOf s)) (shelf free s)
  sizes  : ∀ f ∈ free, IsSize f.2
  shown  : ∀ o ∈ M, Shown C c o
  noted  : ∀ s ∈ notes, s.Says L desk c M
  one    : Note.Once notes
  known  : ∀ o ∈ M, o.form.isRef = true → Note.Refs notes

variable {C : Counts L} {desk : Word} {c d : Piece bits} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes notes' : List Note}

theorem Agrees.grow {S : List Made} (h : Within M M') (back : ∀ p ∈ M', ∀ i, p.form = .ref i → ∃ o ∈ M, o.at_ = p.at_ ∧ o.form = p.form ∧ o.parts = p.parts) (a : Agrees L M S) : Agrees L M' S where
  says p m i f :=
    let ⟨o, k, _, e, e'⟩ := back p m i f
    let ⟨w, m, x, y, z⟩ := a.says o k i (e.trans f)
    ⟨w, m, e' ▸ x, y, z.grow h⟩
  once p m q n i f g :=
    let ⟨o, k, x, e, _⟩ := back p m i f
    let ⟨o', k', x', e', _⟩ := back q n i g
    x.symm.trans ((a.once o k o' k' i (e.trans f) (e'.trans g)).trans x')

theorem Agrees.perm {S : List Made} (p : M.Perm M') (a : Agrees L M S) : Agrees L M' S := a.grow (.perm p) fun q m _ _ => ⟨q, p.mem_iff.2 m, rfl, rfl, rfl⟩
/-- A new cell that's no reference. -/
theorem Agrees.more {S : List Made} {o : Obj} (plain : o.form.isRef = false) (a : Agrees L M S) : Agrees L (o :: M) S := a.grow (.tail o) fun p m i f => by
  rcases List.mem_cons.1 m with rfl | m
  · rw [f] at plain; cases plain
  · exact ⟨p, m, rfl, rfl, rfl⟩
theorem Agrees.recount {S : List Made} {o : Obj} {n : Option Nat} (a : Agrees L (o :: M) S) : Agrees L ({ o with count := n } :: M) S := a.grow LeanLean.recount fun p m i f => by
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨o, .head _, rfl, rfl, rfl⟩
  · exact ⟨p, .tail _ m, rfl, rfl, rfl⟩
/-- Nobody has this cell any more. -/
theorem Agrees.gone {S : List Made} {o : Obj} (r : Right L (o :: M) (o.at_ :: R)) (one : o.count = some 1) (a : Agrees L (o :: M) S) : Agrees L M S where
  says p m i f :=
    let ⟨w, n, x, y, z⟩ := a.says p (.tail _ m) i f
    have c := (r.gone one).closed
    ⟨w, n, x, y, z.keep r.once (.tail o) c r.real (c p m w (by rw [Obj.links, x]; exact .head _))⟩
  once p m q n := a.once p (.tail _ m) q (.tail _ n)

/-- What you know, or less than that. -/
structure Note.Fewer (notes' notes : List Note) : Prop where
  sub    : ∀ t ∈ notes', t ∈ notes ∨ t = .refs
  words  : (notes'.filterMap Note.word?).length ≤ (notes.filterMap Note.word?).length
  stores : (notes'.filterMap Note.store?).length ≤ (notes.filterMap Note.store?).length
  refs   : Note.Refs notes → Note.Refs notes'

theorem Note.Fewer.perm (p : notes.Perm notes') : Note.Fewer notes' notes := ⟨fun _ h => .inl (p.mem_iff.2 h), Nat.le_of_eq (p.filterMap _).length_eq.symm, Nat.le_of_eq (p.filterMap _).length_eq.symm, fun ⟨n, h, r⟩ => ⟨n, p.mem_iff.1 h, r⟩⟩
/-- What's in the references gets forgotten for a moment, and more if you like. -/
theorem Note.Fewer.forget (p : Note → Bool) (notes : List Note) : Note.Fewer (.refs :: notes.filter p) notes :=
  ⟨fun _ h => (List.mem_cons.1 h).elim .inr fun h => .inl (List.mem_filter.1 h).1, (List.filter_sublist.filterMap _).length_le, (List.filter_sublist.filterMap _).length_le, fun _ => ⟨.refs, .head _, rfl⟩⟩
theorem Note.Once.right (more : List Note) (h : Note.Once (more ++ notes)) : Note.Once notes :=
  ⟨Nat.le_trans (by rw [List.filterMap_append, List.length_append]; exact Nat.le_add_left ..) h.1, Nat.le_trans (by rw [List.filterMap_append, List.length_append]; exact Nat.le_add_left ..) h.2⟩

/-- Somebody writes `s` into the note. -/
def Note.write (s : Word) : Note → Note
  | .word _ => .word s
  | .store S => .store S
  | .refs => .refs
  | .forGood K n => .forGood K n
theorem Note.written (s : Word) (notes : List Note) : ((notes.map (Note.write s)).filterMap Note.word?).length = (notes.filterMap Note.word?).length ∧
    ((notes.map (Note.write s)).filterMap Note.store?).length = (notes.filterMap Note.store?).length := by
  induction notes with
  | nil => exact ⟨rfl, rfl⟩
  | cons n notes ih => cases n <;> simp only [List.map_cons, List.filterMap_cons, Note.write, Note.word?, Note.store?, List.length_cons, ih, and_self]

/-- The note doesn't change, and no cell does. -/
theorem Note.Says.same (h : d.num (desk.toNat + noteAt) = c.num (desk.toNat + noteAt)) (has : ∀ y, d.Has y → c.Has y) : ∀ {s : Note}, s.Says L desk c M → s.Says L desk d M
  | .word _, k => h.trans k
  | .store _, k => k
  | .refs, _ => trivial
  | .forGood .., ⟨⟨s, k⟩, l⟩ => ⟨⟨s, fun y hy => k y (has y hy)⟩, l⟩

theorem Chain.same {l : List Word} (h : ∀ a ∈ l, d.num a.toNat = c.num a.toNat) : ∀ {w : Word}, Chain c w l → Chain d w l := by
  induction l with
  | nil => exact id
  | cons a l ih => exact fun ⟨e, r⟩ => ⟨e, by rw [h a (.head _)]; exact ih (fun b hb => h b (.tail _ hb)) r⟩

/-- **What's in a block depends on its own boxes only.** -/
theorem Obj.In.same {o : Obj} (fits : (o.tile L).1 + (o.tile L).2 < 2 ^ bits) (h : o.In C c) (same : ∀ y, (o.tile L).Has y → d y = c y) : o.In C d := by
  obtain ⟨⟨l1, l2, l3, _⟩, ⟨b1, b2, b3⟩, t1, t2, t3, t4⟩ := C.row_first
  have big := C.big_first
  have near (i : Nat) (hi : i + 8 ≤ o.room L) : d.num (o.at_.toNat + i) = c.num (o.at_.toNat + i) :=
    Piece.num_same (by simp only [Obj.tile] at fits; omega) fun y hy => same y (by simp only [Tile.Has, Obj.tile] at *; omega)
  have one (i : Nat) (hi : i < o.room L) : d (BitVec.ofNat bits (o.at_.toNat + i)) = c (BitVec.ofNat bits (o.at_.toNat + i)) :=
    same _ (by simp only [Tile.Has, Obj.tile] at *; rw [Address.ofNat_small (by omega)]; omega)
  cases form : o.form <;> simp only [Obj.In, Obj.room, Obj.tile, form] at *
  case cell | ref =>
    refine ⟨fun y v hv => (same y ?_).trans (h.1 y v hv), h.2⟩
    have r := L.bytes_inside _ _ _ (show (L.bytes (o.at_.setWidth bits) ⟨o.tag, o.parts⟩).Has y by rw [Piece.Has, hv]; nofun)
    have le := L.size_le_room o.kinds
    have pos : 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
    have e : o.at_.setWidth bits = BitVec.ofNat bits o.at_.toNat := by apply BitVec.eq_of_toNat_eq; simp
    rw [e] at r
    exact (row_tile (by omega) (by omega)).1 (Nat.lt_of_lt_of_le r le)
  case array r =>
    obtain ⟨a, b, e, s, t, l⟩ := h
    exact ⟨a, b, e, (near _ (by omega)).trans s, (near _ (by omega)).trans t, fun i hi => (near _ (by omega)).trans (l i hi)⟩
  case bytes r bs =>
    obtain ⟨a, b, e, s, t, l⟩ := h
    exact ⟨a, b, e, (near _ (by omega)).trans s, (near _ (by omega)).trans t, fun i hi => (one _ (by omega)).trans (l i hi)⟩
  case text r bs k =>
    obtain ⟨a, b, e, s, t, z, z', l⟩ := h
    exact ⟨a, b, e, (near _ (by omega)).trans s, (near _ (by omega)).trans t, (near _ (by omega)).trans z, z', fun i hi => (one _ (by omega)).trans (l i hi)⟩
  case big r ws below =>
    obtain ⟨a, b, e, m, m', s, t, l⟩ := h
    exact ⟨a, b, e, m, m', (near _ (by omega)).trans s, (near _ (by omega)).trans t, fun i hi => (near _ (by omega)).trans (l i hi)⟩

theorem Shown.same {o : Obj} (fits : (o.tile L).1 + (o.tile L).2 < 2 ^ bits) (h : Shown C c o) (same : ∀ y, (o.tile L).Has y → d y = c y) : Shown C d o where
  head := (Piece.num_same (by have := h.heads; simp only [Obj.tile] at *; omega) fun y hy => same y (by have := h.heads; simp only [Obj.tile, Tile.Has] at *; omega)).trans h.head
  in_ := h.in_.same fits same
  fit := h.fit
  most := h.most
  size := h.size
  heads := h.heads

namespace Good

theorem apart_iff : (tiles L desk M free rooms lo hi).Pairwise Tile.Apart ↔
    (Tile.Apart (desk.toNat, deskSize) (lo, hi - lo) ∧ (∀ f ∈ free, Tile.Apart (desk.toNat, deskSize) (place f)) ∧ (∀ f ∈ rooms, Tile.Apart (desk.toNat, deskSize) (place f)) ∧
      ∀ o ∈ M, Tile.Apart (desk.toNat, deskSize) (o.tile L)) ∧
    ((∀ f ∈ free, Tile.Apart (lo, hi - lo) (place f)) ∧ (∀ f ∈ rooms, Tile.Apart (lo, hi - lo) (place f)) ∧ ∀ o ∈ M, Tile.Apart (lo, hi - lo) (o.tile L)) ∧
    (free.map place).Pairwise Tile.Apart ∧ (rooms.map place).Pairwise Tile.Apart ∧ (M.map (Obj.tile L)).Pairwise Tile.Apart ∧
    (∀ f ∈ rooms, ∀ o ∈ M, Tile.Apart (place f) (o.tile L)) ∧ (∀ f ∈ free, ∀ g ∈ rooms, Tile.Apart (place f) (place g)) ∧ ∀ f ∈ free, ∀ o ∈ M, Tile.Apart (place f) (o.tile L) := by
  simp only [tiles, List.pairwise_cons, List.pairwise_append, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨a, b, f, ⟨r, m, rm⟩, x⟩
    refine ⟨⟨a _ (.inl rfl), fun f h => a _ (.inr (.inl ⟨f, h, rfl⟩)), fun f h => a _ (.inr (.inr (.inl ⟨f, h, rfl⟩))), fun f h => a _ (.inr (.inr (.inr ⟨f, h, rfl⟩)))⟩,
      ⟨fun f h => b _ (.inl ⟨f, h, rfl⟩), fun f h => b _ (.inr (.inl ⟨f, h, rfl⟩)), fun f h => b _ (.inr (.inr ⟨f, h, rfl⟩))⟩, f, r, m,
      fun f h o k => rm _ ⟨f, h, rfl⟩ _ ⟨o, k, rfl⟩, fun f h o k => x _ ⟨f, h, rfl⟩ _ (.inl ⟨o, k, rfl⟩), fun f h o k => x _ ⟨f, h, rfl⟩ _ (.inr ⟨o, k, rfl⟩)⟩
  · rintro ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₂, b₃, b₄⟩, f, r, m, rm, x₁, x₂⟩
    refine ⟨?_, ?_, f, ⟨r, m, ?_⟩, ?_⟩
    · rintro _ (rfl | ⟨f, h, rfl⟩ | ⟨f, h, rfl⟩ | ⟨f, h, rfl⟩)
      · exact a₁
      · exact a₂ f h
      · exact a₃ f h
      · exact a₄ f h
    · rintro _ (⟨f, h, rfl⟩ | ⟨f, h, rfl⟩ | ⟨f, h, rfl⟩)
      · exact b₂ f h
      · exact b₃ f h
      · exact b₄ f h
    · rintro _ ⟨f, h, rfl⟩ _ ⟨o, k, rfl⟩; exact rm f h o k
    · rintro _ ⟨f, h, rfl⟩ _ (⟨o, k, rfl⟩ | ⟨o, k, rfl⟩)
      · exact x₁ f h o k
      · exact x₂ f h o k

variable (g : Good C desk c M free rooms lo hi notes)
include g

theorem desk_in : 1 ≤ desk.toNat ∧ desk.toNat % 8 = 0 ∧ desk.toNat + deskSize < 2 ^ bits := let ⟨a, b, _, e⟩ := g.tiled.inside _ (.head _); ⟨a, b, e⟩
theorem new_in : 1 ≤ lo ∧ lo % 8 = 0 ∧ (hi - lo) % 8 = 0 ∧ lo + (hi - lo) < 2 ^ bits := g.tiled.inside _ (.tail _ (.head _))
theorem free_in {f : Word × Nat} (h : f ∈ free) : 1 ≤ f.1.toNat ∧ f.1.toNat % 8 = 0 ∧ f.2 % 8 = 0 ∧ f.1.toNat + f.2 < 2 ^ bits :=
  g.tiled.inside (place f) (by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inl ⟨f, h, rfl⟩)))
theorem room_in {f : Word × Nat} (h : f ∈ rooms) : 1 ≤ f.1.toNat ∧ f.1.toNat % 8 = 0 ∧ f.2 % 8 = 0 ∧ f.1.toNat + f.2 < 2 ^ bits :=
  g.tiled.inside (place f) (by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inr (.inl ⟨f, h, rfl⟩))))
theorem cell_in {o : Obj} (h : o ∈ M) : 1 ≤ o.at_.toNat ∧ o.at_.toNat % 8 = 0 ∧ o.room L % 8 = 0 ∧ o.at_.toNat + o.room L < 2 ^ bits :=
  g.tiled.inside (o.tile L) (by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨o, h, rfl⟩))))

theorem desk_has {y : Address bits} (h : Tile.Has (desk.toNat, deskSize) y) : c.Has y := (g.tiled.has y).2 ⟨_, .head _, h⟩
theorem free_has {f : Word × Nat} (hf : f ∈ free) {y : Address bits} (h : (place f).Has y) : c.Has y :=
  (g.tiled.has y).2 ⟨_, by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inl ⟨f, hf, rfl⟩)), h⟩
theorem room_has {f : Word × Nat} (hf : f ∈ rooms) {y : Address bits} (h : (place f).Has y) : c.Has y :=
  (g.tiled.has y).2 ⟨_, by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inr (.inl ⟨f, hf, rfl⟩))), h⟩
theorem cell_has {o : Obj} (ho : o ∈ M) {y : Address bits} (h : (o.tile L).Has y) : c.Has y :=
  (g.tiled.has y).2 ⟨_, by simp only [tiles, List.mem_cons, List.mem_append, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨o, ho, rfl⟩))), h⟩

/-- The same rows in another order. The order of the free ones matters, so that stays. -/
theorem perm {M'} {rooms'} (p : M.Perm M') (q : rooms.Perm rooms') : Good C desk c M' free rooms' lo hi notes := by
  have r : (tiles L desk M free rooms lo hi).Perm (tiles L desk M' free rooms' lo hi) :=
    .cons _ (.cons _ (.append_left _ (.append (q.map _) (p.map _))))
  exact { g with
    tiled := ⟨fun y => (g.tiled.has y).trans ⟨fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.1 h, k⟩, fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.2 h, k⟩⟩, (r.pairwise_iff Tile.Apart.symm).1 g.tiled.apart,
      fun t h => g.tiled.inside t (r.mem_iff.2 h)⟩
    shown := fun o h => g.shown o (p.mem_iff.2 h)
    noted := fun s h => match s, g.noted s h with | .word _, k => k | .store _, k => Agrees.perm p k | .refs, _ => trivial | .forGood .., k => ⟨k.1, fun o h => k.2 o (p.mem_iff.2 h)⟩
    known := fun o h => g.known o (p.mem_iff.2 h) }

/-- It doesn't matter in which order you know things, and you may forget some. -/
theorem fewer (few : Note.Fewer notes' notes) : Good C desk c M free rooms lo hi notes' :=
  { g with
    noted := fun t h => (few.sub t h).elim (g.noted t) fun e => e ▸ trivial
    one := ⟨Nat.le_trans few.words g.one.1, Nat.le_trans few.stores g.one.2⟩
    known := fun o h r => few.refs (g.known o h r) }

/-- **You may do what you like with an empty cell in your hand.** Nothing else notices. -/
theorem scribble {f : Word × Nat} (hf : f ∈ rooms) (same : ∀ y, ¬ (place f).Has y → d y = c y) (has : ∀ y, d.Has y ↔ c.Has y) : Good C desk d M free rooms lo hi notes := by
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₂, b₃, b₄⟩, -, -, -, rm, x₁, x₂⟩ := apart_iff.1 g.tiled.apart
  have := g.desk_in; have := g.room_in hf
  have ds : deskSize = 4096 := rfl
  have num (n : Nat) (h : n + 8 ≤ deskSize) : d.num (desk.toNat + n) = c.num (desk.toNat + n) := Piece.num_same (by omega) fun y hy => same y fun h' => by
    have := a₃ f hf; simp only [Tile.Has, Tile.Apart] at *; omega
  refine ⟨g.narrow, ⟨fun y => (has y).trans (g.tiled.has y), g.tiled.apart, g.tiled.inside⟩, g.order, (num 0 (by decide)).trans g.low, (num 8 (by decide)).trans g.high, fun s hs => ?_, g.sizes, fun o ho => ?_, fun s hs => (g.noted s hs).same (num _ (by decide)) fun y => (has y).1, g.one, g.known⟩
  · rw [num _ hs.spot.2.2.2.1]
    refine (g.shelf s hs).same fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    have he := (List.mem_filter.1 he).1
    have := (g.sizes e he).spot; have := g.free_in he
    exact Piece.num_same (by omega) fun y hy => same y fun h' => by have := x₁ e he f hf; simp only [Tile.Has, Tile.Apart] at *; omega
  · exact (g.shown o ho).same (g.cell_in ho).2.2.2 fun y hy => same y fun h' => by have := rm f hf o ho; simp only [Tile.Has, Tile.Apart] at *; omega

omit g

/-- **A cell that nobody holds any more** is an empty one, in the hand of whoever let go of it last. -/
theorem gone {o : Obj} (g : Good C desk c (o :: M) free rooms lo hi notes) (ok : ∀ S, .store S ∈ notes → Agrees L M S) : Good C desk c M free ((o.at_, o.room L) :: rooms) lo hi notes := by
  have r : (tiles L desk (o :: M) free rooms lo hi).Perm (tiles L desk M free ((o.at_, o.room L) :: rooms) lo hi) :=
    .cons _ (.cons _ (.append_left _ (by simp only [List.map_cons]; exact List.perm_middle)))
  exact { g with
    tiled := ⟨fun y => (g.tiled.has y).trans ⟨fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.1 h, k⟩, fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.2 h, k⟩⟩, (r.pairwise_iff Tile.Apart.symm).1 g.tiled.apart,
      fun t h => g.tiled.inside t (r.mem_iff.2 h)⟩
    shown := fun p h => g.shown p (.tail _ h)
    noted := fun s h => match s, g.noted s h, h with | .word _, k, _ => k | .store _, _, h => ok _ h | .refs, _, _ => trivial | .forGood .., k, _ => ⟨k.1, fun p h => k.2 p (.tail _ h)⟩
    known := fun p h => g.known p (.tail _ h) }

/-- **An empty cell with the right things in it** is a new cell. If it's a reference, then what's known about the references has to say what's in it. -/
theorem made_any {o : Obj} (g : Good C desk c M free ((o.at_, o.room L) :: rooms) lo hi notes) (words : ∀ s, Note.word s ∈ notes' → Note.word s ∈ notes) (one : Note.Once notes') (s : Shown C c o) (ok : ∀ S, .store S ∈ notes' → Agrees L (o :: M) S)
    (good : ∀ K n, Note.forGood K n ∈ notes' → Note.forGood K n ∈ notes ∧ (o.count = none → K o.at_)) (known : o.form.isRef = true ∨ Note.Refs notes → Note.Refs notes') : Good C desk c (o :: M) free rooms lo hi notes' := by
  have r : (tiles L desk M free ((o.at_, o.room L) :: rooms) lo hi).Perm (tiles L desk (o :: M) free rooms lo hi) :=
    .cons _ (.cons _ (.append_left _ (by simp only [List.map_cons]; exact List.perm_middle.symm)))
  exact { g with
    tiled := ⟨fun y => (g.tiled.has y).trans ⟨fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.1 h, k⟩, fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.2 h, k⟩⟩, (r.pairwise_iff Tile.Apart.symm).1 g.tiled.apart,
      fun t h => g.tiled.inside t (r.mem_iff.2 h)⟩
    shown := fun p h => (List.mem_cons.1 h).elim (· ▸ s) (g.shown p)
    noted := fun s h => match s, h with
      | .word s, h => g.noted (.word s) (words s h)
      | .store _, h => ok _ h
      | .refs, _ => trivial
      | .forGood K n, h => ⟨(g.noted _ (good K n h).1).1, fun p m e => (List.mem_cons.1 m).elim (fun x => (good K n h).2 (x ▸ e) |> (x ▸ ·)) fun m => (g.noted _ (good K n h).1).2 p m e⟩
    one := one
    known := fun p h r => known ((List.mem_cons.1 h).elim (fun e => .inl (e ▸ r)) fun h => .inr (g.known p h r)) }

theorem made {o : Obj} (g : Good C desk c M free ((o.at_, o.room L) :: rooms) lo hi notes) (s : Shown C c o) (plain : o.form.isRef = false) (counted : o.count ≠ none) : Good C desk c (o :: M) free rooms lo hi notes :=
  g.made_any (fun _ h => h) g.one s (fun _ h => Agrees.more plain (g.noted _ h)) (fun _ _ h => ⟨h, fun e => absurd e counted⟩) fun h => h.elim (fun r => by rw [plain] at r; cases r) id

/-- Something changes on the desk, and nowhere else. -/
private theorem desk_only {t : Nat} (g : Good C desk c M free rooms lo hi notes) (ht : t + 8 ≤ deskSize) (same : ∀ y, ¬ Tile.Has (desk.toNat + t, 8) y → d y = c y) :
    (∀ s, s + 8 ≤ deskSize → s + 8 ≤ t ∨ t + 8 ≤ s → d.num (desk.toNat + s) = c.num (desk.toNat + s)) ∧ (∀ f ∈ free, ∀ y, (place f).Has y → d y = c y) ∧
      (∀ f ∈ rooms, ∀ y, (place f).Has y → d y = c y) ∧ ∀ o ∈ M, ∀ y, (o.tile L).Has y → d y = c y := by
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, -⟩ := apart_iff.1 g.tiled.apart
  have := g.desk_in
  have off {u : Tile} (h : Tile.Apart (desk.toNat, deskSize) u) (y : Address bits) (hy : u.Has y) : d y = c y := same y fun h' => by simp only [Tile.Has, Tile.Apart] at *; omega
  exact ⟨fun s hs h => Piece.num_same (by omega) fun y hy => same y fun h' => by simp only [Tile.Has] at *; omega, fun f hf => off (a₂ f hf), fun f hf => off (a₃ f hf), fun o ho => off (a₄ o ho)⟩

private theorem chain_free {l : List Word} {w : Word} (g : Good C desk c M free rooms lo hi notes) {s : Nat} (sub : ∀ a ∈ l, (a, s) ∈ free) (same : ∀ f ∈ free, ∀ y, (place f).Has y → d y = c y) (h : Chain c w l) :
    Chain d w l := h.same fun a ha => by
  have := g.free_in (sub a ha); have := (g.sizes _ (sub a ha)).spot
  simp only at *
  exact Piece.num_same (by omega) fun y hy => same _ (sub a ha) y (by simp only [Tile.Has] at *; omega)

theorem mem_shelf {s : Nat} {a : Word} (h : a ∈ LeanLean.shelf free s) : (a, s) ∈ free := by
  obtain ⟨⟨b, t⟩, m, rfl⟩ := List.mem_map.1 h
  have := List.mem_filter.1 m
  have e : t = s := by simpa using this.2
  exact e ▸ this.1

/-- **Take the first free cell of this size.** -/
theorem pop {n : Nat} {a : Word} (g : Good C desk c M free rooms lo hi notes) (size : IsSize n) (is : c.num (desk.toNat + slotOf n) = a) (ne : a ≠ 0) :
    ∃ free', Good C desk (c.putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) (c.num a.toNat)) M free' ((a, n) :: rooms) lo hi notes := by
  have ds : deskSize = 4096 := rfl
  have din := g.desk_in
  have chain := g.shelf n size
  have spot := size.spot
  rw [is] at chain
  obtain ⟨l, e⟩ : ∃ l, LeanLean.shelf free n = a :: l := by
    cases h : LeanLean.shelf free n with
    | nil => rw [h] at chain; exact absurd chain ne
    | cons b l => rw [h] at chain; exact ⟨l, by rw [chain.1]⟩
  rw [e] at chain
  obtain ⟨⟨b, t⟩, k, e₁, rfl, e₂⟩ := List.map_eq_cons_iff.1 e
  obtain ⟨l₁, l₂, rfl, none₁, bt, rfl⟩ := List.filter_eq_cons_iff.1 e₁
  obtain rfl : t = n := by simpa using bt
  have room : desk.toNat + slotOf t + 8 ≤ 2 ^ bits := by omega
  have same (y : Address bits) (h : ¬ Tile.Has (desk.toNat + slotOf t, 8) y) := Piece.putNum_other (c := c) (w := c.num b.toNat) room h
  have fine := desk_only (d := c.putNum (BitVec.ofNat bits (desk.toNat + slotOf t)) (c.num b.toNat)) g (by omega) same
  have r : (tiles L desk M (l₁ ++ (b, t) :: l₂) rooms lo hi).Perm (tiles L desk M (l₁ ++ l₂) ((b, t) :: rooms) lo hi) := by
    refine .cons _ (.cons _ ?_)
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    refine .append_left _ (List.Perm.trans ?_ List.perm_middle.symm)
    exact .refl _
  have has := Piece.has_putNum (c := c) (w := c.num b.toNat) room fun y hy => g.desk_has (by simp only [Tile.Has] at *; omega)
  have sub (s : Nat) : ∀ x ∈ LeanLean.shelf (l₁ ++ l₂) s, (x, s) ∈ l₁ ++ (b, t) :: l₂ := fun x hx => by
    rcases List.mem_append.1 (mem_shelf hx) with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  refine ⟨l₁ ++ l₂, g.narrow, ⟨fun y => (has y).trans ((g.tiled.has y).trans ⟨fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.1 h, k⟩, fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.2 h, k⟩⟩),
    (r.pairwise_iff Tile.Apart.symm).1 g.tiled.apart, fun t h => g.tiled.inside t (r.mem_iff.2 h)⟩, g.order, (fine.1 0 (by omega) (by omega)).trans g.low, (fine.1 8 (by omega) (by omega)).trans g.high, ?_, ?_, ?_, fun s hs => (g.noted s hs).same (fine.1 _ (by decide) (.inr size.no_note)) fun y => (has y).1, g.one, g.known⟩
  · intro s hs
    refine chain_free g (sub s) fine.2.1 ?_
    by_cases st : s = t
    · subst st
      rw [Piece.num_putNum _ room]
      have : LeanLean.shelf (l₁ ++ l₂) s = (l₂.filter (·.2 = s)).map (·.1) := by
        rw [LeanLean.shelf, List.filter_append, List.filter_eq_nil_iff.2 none₁, List.nil_append]
      rw [this, e₂]; exact chain.2
    · have := hs.spot
      rw [fine.1 _ this.2.2.2.1 (hs.apart size st)]
      have := g.shelf s hs
      rw [show LeanLean.shelf (l₁ ++ (b, t) :: l₂) s = LeanLean.shelf (l₁ ++ l₂) s by
        simp only [LeanLean.shelf, List.filter_append, List.filter_cons]; simp [Ne.symm st]] at this
      exact this
  · intro f hf
    refine g.sizes f ?_
    rcases List.mem_append.1 hf with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  · exact fun o ho => (g.shown o ho).same (g.cell_in ho).2.2.2 (fine.2.2.2 o ho)

/-- **Take boxes that nobody has ever used.** -/
theorem bump {n : Nat} (g : Good C desk c M free rooms lo hi notes) (n8 : n % 8 = 0) (fits : n ≤ hi - lo) :
    Good C desk (c.putNum (BitVec.ofNat bits desk.toNat) (BitVec.ofNat 64 (lo + n))) M free ((BitVec.ofNat 64 lo, n) :: rooms) (lo + n) hi notes := by
  have ds : deskSize = 4096 := rfl
  have din := g.desk_in; have nin := g.new_in; have ord := g.order
  have big := Nat.pow_le_pow_right (n := 2) (by decide) g.narrow
  have lo_is : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
  have room : desk.toNat + 0 + 8 ≤ 2 ^ bits := by omega
  have same (y : Address bits) (h : ¬ Tile.Has (desk.toNat + 0, 8) y) := Piece.putNum_other (c := c) (w := BitVec.ofNat 64 (lo + n)) room h
  have fine := desk_only (d := c.putNum (BitVec.ofNat bits (desk.toNat + 0)) (BitVec.ofNat 64 (lo + n))) g (by omega) same
  simp only [Nat.add_zero] at fine room
  have has := Piece.has_putNum (c := c) (w := BitVec.ofNat 64 (lo + n)) room fun y hy => g.desk_has (by simp only [Tile.Has] at *; omega)
  have one (y : Address bits) : Tile.Has (lo, hi - lo) y ↔ Tile.Has (lo + n, hi - (lo + n)) y ∨ Tile.Has (place (BitVec.ofNat 64 lo, n)) y := by
    simp only [Tile.Has, lo_is]; omega
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₂, b₃, b₄⟩, f, r, m, rm, x₁, x₂⟩ := apart_iff.1 g.tiled.apart
  refine ⟨g.narrow, ⟨fun y => (has y).trans ((g.tiled.has y).trans ?_), apart_iff.2 ⟨⟨?_, a₂, ?_, a₄⟩, ⟨?_, ?_, ?_⟩, f, ?_, m, ?_, ?_, x₂⟩, ?_⟩, by omega, Piece.num_putNum _ room _, (fine.1 8 (by omega) (by omega)).trans g.high,
    ?_, g.sizes, fun o ho => (g.shown o ho).same (g.cell_in ho).2.2.2 (fine.2.2.2 o ho), fun s hs => (g.noted s hs).same (fine.1 _ (by decide) (.inr (by decide))) fun y => (has y).1, g.one, g.known⟩
  · simp only [tiles, List.mem_cons, List.mem_append, List.map_cons, or_and_right, exists_or, exists_eq_left, one]
    constructor
    · rintro (h | (h | h) | h | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inl (.inl h))))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl (.inr h))))
      · exact .inr (.inr (.inr (.inr h)))
    · rintro (h | h | h | (h | h) | h)
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  · simp only [Tile.Apart] at *; omega
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · simp only [Tile.Apart, place, lo_is] at *; omega
    · exact a₃ f hf
  · intro f hf; have := b₂ f hf; simp only [Tile.Apart] at *; omega
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · simp only [Tile.Apart, place, lo_is] at *; omega
    · have := b₃ f hf; simp only [Tile.Apart] at *; omega
  · intro f hf; have := b₄ f hf; simp only [Tile.Apart] at *; omega
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun t ht => ?_, r⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht
    have := b₃ f hf; simp only [Tile.Apart, place, lo_is] at *; omega
  · intro f hf o ho
    rcases List.mem_cons.1 hf with rfl | hf
    · have := b₄ o ho; simp only [Tile.Apart, place, lo_is] at *; omega
    · exact rm f hf o ho
  · intro f hf e he
    rcases List.mem_cons.1 he with rfl | he
    · have := b₂ f hf; simp only [Tile.Apart, place, lo_is] at *; omega
    · exact x₁ f hf e he
  · intro t ht
    simp only [tiles, List.mem_cons, List.mem_append, List.map_cons] at ht
    rcases ht with rfl | rfl | h | (rfl | h) | h
    · exact ⟨din.1, din.2.1, (by decide : 4096 % 8 = 0), din.2.2⟩
    · simp only; omega
    · exact g.tiled.inside t (by simp only [tiles, List.mem_cons, List.mem_append]; exact .inr (.inr (.inl h)))
    · simp only [lo_is]; omega
    · exact g.tiled.inside t (by simp only [tiles, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl h))))
    · exact g.tiled.inside t (by simp only [tiles, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr h))))
  · intro s hs
    have := hs.spot
    rw [fine.1 _ this.2.2.2.1 (by omega)]
    exact chain_free g (fun a => mem_shelf) fine.2.1 (g.shelf s hs)

/-- **Put an empty cell back** in front of the free ones of its size. -/
theorem push {n : Nat} {a : Word} (g : Good C desk c M free ((a, n) :: rooms) lo hi notes) (size : IsSize n) :
    Good C desk ((c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))).putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) a) M ((a, n) :: free) rooms lo hi notes := by
  have ds : deskSize = 4096 := rfl
  have din := g.desk_in; have spot := size.spot
  have ain := g.room_in (.head _)
  simp only at ain
  have off := (apart_iff.1 g.tiled.apart).1.2.2.1 _ (.head _)
  -- First the empty cell.
  have g₁ : Good C desk (c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))) M free ((a, n) :: rooms) lo hi notes :=
    g.scribble (.head _) (fun y hy => Piece.putNum_other (by omega) fun h => hy (by simp only [Tile.Has, place] at *; omega))
      (Piece.has_putNum (by omega) fun y hy => g.room_has (.head _) (by simp only [Tile.Has, place] at *; omega))
  have says : (c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))).num a.toNat = c.num (desk.toNat + slotOf n) := Piece.num_putNum _ (by omega) _
  have still : (c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n))).num (desk.toNat + slotOf n) = c.num (desk.toNat + slotOf n) :=
    Piece.num_putNum_other _ (by omega) (by omega) _ (by simp only [Tile.Apart] at *; omega)
  generalize c.putNum (BitVec.ofNat bits a.toNat) (c.num (desk.toNat + slotOf n)) = e at *
  -- Then the desk.
  have room : desk.toNat + slotOf n + 8 ≤ 2 ^ bits := by omega
  have same (y : Address bits) (h : ¬ Tile.Has (desk.toNat + slotOf n, 8) y) := Piece.putNum_other (c := e) (w := a) room h
  have fine := desk_only (d := e.putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) a) g₁ (by omega) same
  have has := Piece.has_putNum (c := e) (w := a) room fun y hy => g₁.desk_has (by simp only [Tile.Has] at *; omega)
  have r : (tiles L desk M free ((a, n) :: rooms) lo hi).Perm (tiles L desk M ((a, n) :: free) rooms lo hi) := by
    refine .cons _ (.cons _ ?_)
    simp only [List.map_cons, List.cons_append]
    exact List.perm_middle
  have fromA : (e.putNum (BitVec.ofNat bits (desk.toNat + slotOf n)) a).num a.toNat = e.num a.toNat :=
    Piece.num_same (by omega) fun y hy => fine.2.2.1 _ (.head _) y (by simp only [Tile.Has, place] at *; omega)
  refine ⟨g.narrow, ⟨fun y => (has y).trans ((g₁.tiled.has y).trans ⟨fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.1 h, k⟩, fun ⟨t, h, k⟩ => ⟨t, r.mem_iff.2 h, k⟩⟩),
    (r.pairwise_iff Tile.Apart.symm).1 g₁.tiled.apart, fun t h => g₁.tiled.inside t (r.mem_iff.2 h)⟩, g.order, (fine.1 0 (by omega) (by omega)).trans g₁.low, (fine.1 8 (by omega) (by omega)).trans g₁.high, ?_, ?_, ?_, fun s hs => (g₁.noted s hs).same (fine.1 _ (by decide) (.inr size.no_note)) fun y => (has y).1, g.one, g.known⟩
  · intro s hs
    have old := chain_free g₁ (fun a => mem_shelf) fine.2.1 (g₁.shelf s hs)
    by_cases st : s = n
    · subst st
      rw [Piece.num_putNum _ room, show LeanLean.shelf ((a, s) :: free) s = a :: LeanLean.shelf free s by simp [LeanLean.shelf]]
      refine ⟨rfl, ?_⟩
      rw [fromA, says, ← still]; exact old
    · rw [fine.1 _ hs.spot.2.2.2.1 (hs.apart size st), show LeanLean.shelf ((a, n) :: free) s = LeanLean.shelf free s by simp [LeanLean.shelf, Ne.symm st]]; exact old
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact size
    · exact g.sizes f hf
  · exact fun o ho => (g₁.shown o ho).same (g₁.cell_in ho).2.2.2 (fine.2.2.2 o ho)

/-- **Write something else into the note.** -/
theorem renote (g : Good C desk c M free rooms lo hi notes) (s : Word) : Good C desk (c.putNum (BitVec.ofNat bits (desk.toNat + noteAt)) s) M free rooms lo hi (notes.map (Note.write s)) := by
  have ds : deskSize = 4096 := rfl
  have nt : noteAt = 4088 := rfl
  have din := g.desk_in
  have room : desk.toNat + noteAt + 8 ≤ 2 ^ bits := by omega
  have same (y : Address bits) (h : ¬ Tile.Has (desk.toNat + noteAt, 8) y) := Piece.putNum_other (c := c) (w := s) room h
  have fine := desk_only (d := c.putNum (BitVec.ofNat bits (desk.toNat + noteAt)) s) g (by omega) same
  have has := Piece.has_putNum (c := c) (w := s) room fun y hy => g.desk_has (by simp only [Tile.Has] at *; omega)
  refine ⟨g.narrow, ⟨fun y => (has y).trans (g.tiled.has y), g.tiled.apart, g.tiled.inside⟩, g.order, (fine.1 0 (by omega) (by omega)).trans g.low, (fine.1 8 (by omega) (by omega)).trans g.high, fun t ht => ?_,
    g.sizes, fun o ho => (g.shown o ho).same (g.cell_in ho).2.2.2 (fine.2.2.2 o ho), fun t ht => ?_, by rw [Note.Once, (Note.written s notes).1, (Note.written s notes).2]; exact g.one,
    fun o ho r => let ⟨n, h, k⟩ := g.known o ho r; ⟨n.write s, List.mem_map_of_mem h, by cases n <;> first | exact k | cases k⟩⟩
  · rw [fine.1 _ ht.spot.2.2.2.1 (.inl ht.no_note)]
    exact chain_free g (fun a => mem_shelf) fine.2.1 (g.shelf t ht)
  · obtain ⟨n, h, rfl⟩ := List.mem_map.1 ht
    cases n with
    | word => exact Piece.num_putNum _ room _
    | store S => exact g.noted _ h
    | refs => trivial
    | forGood K n => exact let ⟨⟨s, k⟩, l⟩ : (∃ s, _) ∧ _ := g.noted _ h; ⟨⟨s, fun y hy => k y ((has y).1 hy)⟩, l⟩

/-- A new head changes nothing about what's in the block, if it's for the same constructor. -/
theorem _root_.LeanLean.Obj.In.headed {o : Obj} {w : Word} (fits : o.at_.toNat + o.room L < 2 ^ bits) (heads : C.headAt + 8 ≤ o.room L)
    (has : ∀ y, Tile.Has (o.at_.toNat + C.headAt, 8) y → c.Has y) (tag : w.extractLsb' (8 * C.tagBox) 8 = BitVec.ofNat 8 o.tag) (h : o.In C c) :
    o.In C (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) w) := by
  have room : o.at_.toNat + C.headAt + 8 ≤ 2 ^ bits := by omega
  obtain ⟨⟨l1, l2, l3, _⟩, ⟨b1, b2, b3⟩, t1, t2, t3, t4⟩ := C.row_first
  obtain ⟨a1, a2, _⟩ := C.row_apart
  have a3 := C.row_letters.1
  have big := C.big_first
  have near (i : Nat) (hi : i + 8 ≤ o.room L) (off : C.headAt + 8 ≤ i ∨ i + 8 ≤ C.headAt) :
      (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) w).num (o.at_.toNat + i) = c.num (o.at_.toNat + i) := Piece.num_putNum_other _ room (by omega) _ (by omega)
  have one (i : Nat) (hi : i < o.room L) (off : C.headAt + 8 ≤ i) : (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) w) (BitVec.ofNat bits (o.at_.toNat + i)) = c (BitVec.ofNat bits (o.at_.toNat + i)) :=
    Piece.putNum_other room (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)
  cases form : o.form <;> simp only [Obj.In, Obj.room, form] at *
  case array r =>
    obtain ⟨a, b, e, s, t, l⟩ := h
    exact ⟨a, b, e, (near _ (by omega) (by omega)).trans s, (near _ (by omega) (by omega)).trans t, fun i hi => (near _ (by omega) (by omega)).trans (l i hi)⟩
  case bytes r bs =>
    obtain ⟨a, b, e, s, t, l⟩ := h
    exact ⟨a, b, e, (near _ (by omega) (by omega)).trans s, (near _ (by omega) (by omega)).trans t, fun i hi => (one _ (by omega) (by omega)).trans (l i hi)⟩
  case text r bs k =>
    obtain ⟨a, b, e, s, t, z, z', l⟩ := h
    exact ⟨a, b, e, (near _ (by omega) (by omega)).trans s, (near _ (by omega) (by omega)).trans t, (near _ (by omega) (by omega)).trans z, z', fun i hi => (one _ (by omega) (by omega)).trans (l i hi)⟩
  case big r ws below =>
    obtain ⟨a, b, e, m, m', s, t, l⟩ := h
    exact ⟨a, b, e, m, m', (near _ (by omega) (by omega)).trans s, (near _ (by omega) (by omega)).trans t, fun i hi => (near _ (by omega) (by omega)).trans (l i hi)⟩
  case cell | ref =>
  refine ⟨?_, h.2⟩
  have inside := C.head_inside o.kinds
  have le := L.size_le_room o.kinds
  -- The head has the box for the constructor's number in it, and no other part.
  intro y v hv
  have old := h.1 y v hv
  by_cases hy : Tile.Has (o.at_.toNat + C.headAt, 8) y
  · obtain ⟨tb, -, -, ta⟩ := C.tag_box
    have ya : y = BitVec.ofNat bits (o.at_.toNat + C.headAt + (y.toNat - (o.at_.toNat + C.headAt))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Tile.Has] at hy
      rw [Address.ofNat_small (by omega)]; omega
    have k8 : y.toNat - (o.at_.toNat + C.headAt) < 8 := by simp only [Tile.Has] at hy; omega
    have e : o.at_.setWidth bits = BitVec.ofNat bits o.at_.toNat := by apply BitVec.eq_of_toNat_eq; simp
    have d : (y - o.at_.setWidth bits).toNat = y.toNat - o.at_.toNat := by
      have a := (Address.sub_either y (o.at_.setWidth bits))
      rw [e, Address.ofNat_small (by omega)] at *
      simp only [Tile.Has] at hy; omega
    have yt : y.toNat - (o.at_.toNat + C.headAt) = C.tagBox := by
      simp only [Layout.bytes, d] at hv
      split at hv
      · omega
      · obtain ⟨⟨p, i⟩, m, e⟩ := List.exists_of_findSome?_eq_some hv
        have m := List.mem_zipIdx_iff_getElem?.1 m
        have := C.head_apart o.kinds i p.kind (by rw [Obj.kinds, List.getElem?_map, m]; rfl)
        simp only at e; split at e
        · simp only [Tile.Has, Obj.kinds] at *; omega
        · cases e
    have there := Piece.num_byte (c := c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) w) room
      (fun z hz => (Piece.has_putNum room has z).2 (has z hz)) k8
    rw [← ya, Piece.num_putNum _ room, yt, tag] at there
    simp only [Layout.bytes, d] at hv
    rw [ite_eq_left (by simp only [Tile.Has] at hy; omega)] at hv
    exact there.trans hv
  · exact (Piece.putNum_other room hy).trans old

/-- **Change the count** of a cell. -/
theorem recount {o : Obj} {k : Option Nat} (g : Good C desk c (o :: M) free rooms lo hi notes) (most : ∀ n, k = some n → n ≤ C.most)
    (good : k = none → ∀ K n, Note.forGood K n ∈ notes → K o.at_) :
    Good C desk (c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag (o.marks C).1 (o.marks C).2 (k.getD 0))) ({ o with count := k } :: M) free rooms lo hi notes := by
  have oin := g.cell_in (.head _)
  have s := g.shown o (.head _)
  have inside := s.heads
  have room : o.at_.toNat + C.headAt + 8 ≤ 2 ^ bits := by omega
  have few : k.getD 0 < 2 ^ C.count.width := by
    have := C.most_fits
    cases k with
    | none => exact Nat.pow_pos (by decide)
    | some n => have := most n rfl; simp only [Option.getD_some]; omega
  have fit : C.Fit o.tag (o.marks C).1 (o.marks C).2 (k.getD 0) := ⟨s.fit.tag, s.fit.links, s.fit.size, few⟩
  have has (y : Address bits) (hy : Tile.Has (o.at_.toNat + C.headAt, 8) y) : c.Has y := g.cell_has (.head _) (by simp only [Tile.Has, Obj.tile] at *; omega)
  -- For the others, it's as if this one was empty.
  have few := Note.Fewer.forget (fun n => n.word?.isSome) notes
  have words : ∀ S, Note.store S ∉ Note.refs :: notes.filter fun n => n.word?.isSome := fun S h => by cases (List.mem_filter.1 ((List.mem_cons.1 h).resolve_left nofun)).2
  have g' := ((g.fewer few).gone fun S h => absurd h (words S)).scribble (d := c.putNum (BitVec.ofNat bits (o.at_.toNat + C.headAt)) (C.head o.tag (o.marks C).1 (o.marks C).2 (k.getD 0))) (.head _)
    (fun y hy => Piece.putNum_other room fun h => hy (by simp only [Tile.Has] at *; omega)) (Piece.has_putNum room has)
  have in_ := s.in_.headed oin.2.2.2 inside has (Counts.head_tag fit)
  have none_ : ∀ K n, Note.forGood K n ∉ Note.refs :: notes.filter fun n => n.word?.isSome := fun K n h => by cases (List.mem_filter.1 ((List.mem_cons.1 h).resolve_left nofun)).2
  have g' := g'.made_any (o := { o with count := k }) (fun _ h => h) (g.fewer few).one ⟨Piece.num_putNum _ room _, in_, fit, most, s.size, s.heads⟩ (fun S h => absurd h (words S)) (fun K n h => absurd h (none_ K n)) fun _ => ⟨.refs, .head _, rfl⟩
  exact { g' with
    noted := fun n h => match n, h with
      | .word s, h => g'.noted (.word s) (.tail _ (List.mem_filter.2 ⟨h, rfl⟩))
      | .store S, h => Agrees.recount (g.noted _ h)
      | .refs, _ => trivial
      | .forGood K n, h => let ⟨⟨s, a⟩, l⟩ : (∃ s, _) ∧ _ := g.noted _ h
        ⟨⟨s, fun y hy => a y ((Piece.has_putNum room has y).1 hy)⟩, fun p m e => (List.mem_cons.1 m).elim (fun x => by subst x; exact good e K n h) fun m => l p (.tail _ m) e⟩
    one := g.one
    known := fun p h => (List.mem_cons.1 h).elim (fun e => e ▸ g.known o (.head _)) fun h => g.known p (.tail _ h) }
end Good

end LeanLean
