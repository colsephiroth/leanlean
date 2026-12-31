import LeanLean.Runtime.Cells
import LeanLean.Runtime.New

/-! # Layer 5: what a function that makes values is made of

The compiler writes a second function for each function that makes values. That one has the pool in its hands, and it takes one step after the other: look at a cell, take it apart, fill a new one, let go of
something. Each step is a small function or a theorem in here, and they fit together: what one of them leaves is what the next one wants. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {R R' : List Holder} {w : Word} {m : Made}

attribute [local instance] lowestFirst

/-! ## Things that are only there for the proofs -/

theorem Erased.into.{u} {α : Sort u} {p : α → Prop} {a : α} (h : p a) : p (Erased.mk a).out := by rwa [Erased.out_mk]
theorem Erased.outOf.{u} {α : Sort u} {p : α → Prop} {a : α} (h : p (Erased.mk a).out) : p a := by rwa [Erased.out_mk] at h

/-- `x`, where its type speaks of `a` and somebody wants to hear about `(Erased.mk a).out`, which is the same.

**Math:** x ∈ T(a), and a = a′, so x ∈ T(a′)

**English:** a place in the list `xs` is also a place in what's called `xs` elsewhere. -/
noncomputable def Erased.along {α : Type} (T : α → Type) {a : α} (x : T a) : T (Erased.mk a).out := (Erased.out_mk a).symm ▸ x
theorem Erased.along_same {α : Type} (T : α → Type) {a : α} (x : T a) : HEq (Erased.along T x) x := by
  have there {a b : α} (h : a = b) (x : T a) : HEq (h ▸ x : T b) x := by cases h; rfl
  exact there _ x
theorem of_heq {α : Type} {p : α → Prop} {x w : α} (h : p x) (same : HEq w x) : p w := eq_of_heq same ▸ h

/-! ## The answer -/

/-- What one of these functions promises. `r` is a word and the pool.

**Math:** if r₁ ≠ 0, then Fine(r₂, (r₁, y) :: R) and b ≤ left(r₂) + n. If r₁ = 0, then Fine(r₂, R) and b < n.

**English:** the word stands for the right answer, and whoever called has it now. 0 means that there wasn't enough room, and then everything that went in is cleaned up. The rest is for the claim about how much room is
enough: if there were `b` boxes at the start that nobody had ever used, then at most `n` of them are used now, and it fails only if there were fewer than `n`. Cells that somebody gave back don't count. -/
structure Gives (C : Counts L) (desk : Word) (y : Made) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 y :: R) ∧ b ≤ r.2.bytes.out.left desk + n
  none  : r.1 = 0 → Fine C desk r.2.bytes.out R ∧ b < n

/-- If more stack was allowed, somebody may know less. -/
theorem Gives.deeper {y : Made} {b n less more : Nat} {r : Word × Pool} (h : Gives C desk y (still C R less) b n r) (le : less ≤ more) : Gives C desk y (still C R more) b n r := by
  rw [← still_still C R le]
  exact ⟨fun z => ⟨Fine.still (A := [_]) (h.found z).1, (h.found z).2⟩, fun z => ⟨Fine.still (A := []) (h.none z).1, (h.none z).2⟩⟩

/-- No value has the word 0. -/
theorem Fine.not_zero {c : Piece} (h : Fine C desk c (.value w m :: R)) : w ≠ 0 := by
  rintro rfl
  obtain ⟨o, M, free, lo, hi, e, g, -⟩ := h.cell (C.real_even 0 rfl)
  have := (g.cell_in (.head _)).1
  rw [e] at this; exact absurd this (by decide)

theorem Gives.done {y : Made} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out (.value w m :: R)) (e : y = m) (left : b ≤ P.bytes.out.left desk + n) : Gives C desk y R b n (w, P) :=
  ⟨fun _ => ⟨e ▸ h, left⟩, fun z => absurd z h.not_zero⟩
theorem Gives.fail {y : Made} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out R) (few : b < n) : Gives C desk y R b n (0, P) :=
  ⟨fun z => absurd rfl z, fun _ => ⟨h, few⟩⟩

/-- The same for a function in `New`, where running out of memory isn't always the end.

**Math:** let enough be n ≤ b. If r₁ ≠ 0, then there's a v with m ⇝ ok v and Fine(r₂, (r₁, v) :: R). If r₁ = 0, then m ⇝ error and Fine(r₂, R). In both cases, b ≤ left(r₂) + n.

**English:** the word stands for an answer that the function really can have, and 0 is the error. If there were `n` boxes at the start that nobody had ever used, then no `make` failed. -/
structure GivesNew (C : Counts L) (desk : Word) {β : Type} (made : β → Made) (m : Asks 64 β) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → ∃ v, m.Comes (n ≤ b) (.ok v) ∧ Fine C desk r.2.bytes.out (.value r.1 (made v) :: R)
  none  : r.1 = 0 → m.Comes (n ≤ b) (.error .outOfMemory) ∧ Fine C desk r.2.bytes.out R
  left  : b ≤ r.2.bytes.out.left desk + n

theorem GivesNew.done {β : Type} {made : β → Made} {m : Asks 64 β} {v : β} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out (.value w (made v) :: R)) (t : m.Toward (n ≤ b) (.done v))
    (left : b ≤ P.bytes.out.left desk + n) : GivesNew C desk made m R b n (w, P) :=
  ⟨fun _ => ⟨v, t _ .done, h⟩, fun z => absurd z h.not_zero, left⟩
theorem GivesNew.fail {β : Type} {made : β → Made} {m : Asks 64 β} {e : OutOfMemory} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out R) (t : m.Toward (n ≤ b) (.fail e))
    (left : b ≤ P.bytes.out.left desk + n) : GivesNew C desk made m R b n (0, P) :=
  ⟨fun z => absurd rfl z, fun _ => ⟨t _ .fail, h⟩, left⟩

/-! ## Numbers in a word -/

theorem InWord.back (i : InWord) {n : Nat} (small : i.of n < 2 ^ 64) : BitVec.ofNat 64 (i.of n) >>> i.shift = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have pos : 0 < 2 ^ i.shift := Nat.pow_pos (by decide)
  have le : n ≤ i.of n := Nat.le_trans (Nat.le_mul_of_pos_left n pos) (Nat.le_add_right ..)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, InWord.of,
    Nat.mul_add_div pos, Nat.div_eq_of_lt i.fits, Nat.add_zero]

theorem InWord.le (i : InWord) (n : Nat) : n ≤ i.of n := Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide))) (Nat.le_add_right ..)

/-- A word that isn't an address costs nothing to have, and nothing to forget. -/
theorem Fine.add {c : Piece} (h : Fine C desk c R) (real : ¬ L.real w) (is : ∀ M, Is L M w m) : Fine C desk c (.value w m :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, g, (Right.number real).2 r, fun x k e => ?_⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact is M
  · exact v x k e
theorem Fine.forget {c : Piece} (h : Fine C desk c (.value w m :: R)) (real : ¬ L.real w) : Fine C desk c R := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  exact ⟨M, free, lo, hi, g, (Right.number real).1 r, fun x k e => v x k (.tail _ e)⟩
theorem Fine.nothing_left {c : Piece} {a : Word} {n : Nat} (h : Fine C desk c (.room a n :: R)) (z : a = 0) : Fine C desk c R := Fine.nothing.1 (z ▸ h)
/-- What a word stands for, said another way. -/
theorem Fine.now {c : Piece} {m' : Made} (h : Fine C desk c (.value w m :: R)) (e : m = m') : Fine C desk c (.value w m' :: R) := e ▸ h
/-- One more holder, of a word that isn't an address. -/
theorem Fine.again {c : Piece} (h : Fine C desk c (.value w m :: R)) (real : ¬ L.real w) : Fine C desk c (.value w m :: .value w m :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, g, (Right.number real).2 r, fun x k e => ?_⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact v w m (.head _)
  · exact v x k e

theorem Fine.addNat {c : Piece} {n : Nat} (h : Fine C desk c R) (small : L.nat.of n < 2 ^ 64) : Fine C desk c (.value (BitVec.ofNat 64 (L.nat.of n)) (.nat n) :: R) :=
  h.add (C.nat_unreal n small) fun _ => .nat small rfl
theorem Fine.addNumber {c : Piece} {s n : Nat} {i : InWord} (h : Fine C desk c R) (is : L.alone s = some i) (small : i.of n < 2 ^ 64) : Fine C desk c (.value (BitVec.ofNat 64 (i.of n)) (.number s n) :: R) :=
  h.add (C.alone_unreal s i n is small) fun _ => .number i is small rfl
theorem Fine.sameWord {c : Piece} {v : Word} (h : Fine C desk c (.value w m :: R)) (e : v = w) : Fine C desk c (.value v m :: R) := e ▸ h
theorem Fine.addBare {c : Piece} (h : Fine C desk c R) (i : Nat) (small : i < 256) : Fine C desk c (.value (L.bare i) (.cell i []) :: R) :=
  h.add (L.bare_unreal i small) fun _ => .bare i small rfl

/-- **A `Nat` fits in its word exactly if the word isn't an address.** Then the word is the one for that number. -/
theorem Fine.nat_word {c : Piece} {n : Nat} (h : Fine C desk c R) (mem : .value w (.nat n) ∈ R) : (L.nat.of n < 2 ^ 64 ↔ ¬ L.real w) ∧ (L.nat.of n < 2 ^ 64 → w = BitVec.ofNat 64 (L.nat.of n)) := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h
  have is := is _ _ mem
  cases is with
  | nat small word => exact ⟨⟨fun _ => word ▸ C.nat_unreal n small, fun _ => small⟩, fun _ => word⟩
  | big o r' ws mem at_ form is none_ => exact ⟨⟨fun s => absurd s (Nat.not_lt.2 none_), fun e => absurd (at_ ▸ r.real o mem) e⟩, fun s => absurd s (Nat.not_lt.2 none_)⟩
/-- A small `Nat` in a word: what the word is, and that it's no address. -/
theorem Fine.nat {c : Piece} {n : Nat} (h : Fine C desk c (.value w (.nat n) :: R)) (small : L.nat.of n < 2 ^ 64) : (w >>> L.nat.shift).toNat = n ∧ ¬ L.real w := by
  have k := h.nat_word (.head _)
  refine ⟨?_, k.1.1 small⟩
  rw [k.2 small, L.nat.back small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (L.nat.le n) small)]
/-- The same for a number of a fixed size, if it goes into the link itself. -/
theorem Fine.number_in {c : Piece} {s n : Nat} {i : InWord} (h : Fine C desk c (.value w (.number s n) :: R)) (is : L.alone s = some i) :
    w >>> i.shift = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧ ¬ L.real w := by
  obtain ⟨M, free, lo, hi, g, r, is'⟩ := h.is
  cases is' with
  | number j is' small word =>
    rw [is] at is'; cases is'
    exact ⟨by rw [word, i.back small], Nat.lt_of_le_of_lt (i.le n) small, word ▸ C.alone_unreal s i n is small⟩
  | boxed o mem none_ => rw [is] at none_; cases none_

theorem Fine.nat_free {c : Piece} {n : Nat} (h : Fine C desk c (.value w (.nat n) :: R)) (small : L.nat.of n < 2 ^ 64) : ¬ L.real w := (h.nat small).2
theorem Fine.number_free {c : Piece} {s n : Nat} (h : Fine C desk c (.value w (.number s n) :: R)) (is : (L.alone s).isSome = true) : ¬ L.real w := by
  obtain ⟨i, is⟩ := Option.isSome_iff_exists.1 is
  exact (h.number_in is).2.2
theorem Fine.bare_free {c : Piece} (h : Fine C desk c (.value w m :: R)) (bare : m.bare = true) : ¬ L.real w := fun e => by
  have cell : m.isCell = true := by cases m with | cell => rfl | _ => cases bare
  have := (h.real_tag cell e).1; rw [bare] at this; cases this

theorem Same.went {P P' : Pool} (h : Same C desk P R P') : Went C desk (P.bytes.out.left desk) R P' := ⟨h.fine, h.left⟩

/-! ## Looking into a cell -/

theorem Fine.can_slot {c : Piece} (h : Fine C desk c R) (mem : .value w m ∈ R) (s : Nat × Made) (hs : s ∈ m.slots L) : Can c w s.1 := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have is := vals w m mem
  obtain ⟨o, hm, rfl⟩ := is.there (List.ne_nil_of_mem hs)
  exact g.can_cell hm ((g.slots r hm is (Made.not_row (List.ne_nil_of_mem hs))).2.2.2.2 s hs).1

/-- A part of a cell, and the bytes of it. -/
theorem Fine.part {c : Piece} {i j : Nat} {p : Part Made} {ps : List (Part Made)} (h : Fine C desk c (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some p) :
    ∃ words, Reads words ps ∧ ∀ q, (linkedTo words ps)[j]? = some q →
      w.toNat + L.partAt (ps.map Part.kind) j + q.kind.size ≤ 2 ^ 64 ∧ ∀ k, k < q.kind.size → c (BitVec.ofNat 64 (w.toNat + (L.partAt (ps.map Part.kind) j + k))) = some (BitVec.ofNat 8 (q.number / 2 ^ (8 * k))) := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h.is
  cases is with
  | bare => cases at_
  | cell o mem some_ at_' tag form words parts links reads =>
    subst at_'
    refine ⟨words, reads, fun q hq => ?_⟩
    have sh := (g.shown o mem).cell form
    rw [← Obj.room_cell form] at sh
    have kinds : o.kinds = ps.map Part.kind := by rw [Obj.kinds, parts, linkedTo_kinds]
    have fit := (g.cell_in mem).2.2.2; have le := L.size_le_room o.kinds; rw [Obj.room_cell form] at fit
    rw [kinds] at fit le
    have ins := L.part_inside (ps.map Part.kind) j q.kind (by rw [← linkedTo_kinds words, List.getElem?_map, hq]; rfl)
    refine ⟨by omega, fun k hk => ?_⟩
    have p : o.parts[j]? = some q := by rw [parts]; exact hq
    have t := L.part_there (o.at_.setWidth 64) ⟨o.tag, o.parts⟩ (by show L.size o.kinds ≤ _; rw [kinds]; omega) p (k := k) hk
    rw [show o.parts.map Part.kind = o.kinds from rfl, kinds, box_at (Nat.le_refl _) (by omega)] at t
    exact sh.1 _ _ t

/-- A number that's in the cell. -/
theorem Fine.inside {c : Piece} {i j s n : Nat} {ps : List (Part Made)} (h : Fine C desk c (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside s n)) :
    w.toNat + L.partAt (ps.map Part.kind) j + s ≤ 2 ^ 64 ∧ ∀ k, k < s → c (BitVec.ofNat 64 (w.toNat + (L.partAt (ps.map Part.kind) j + k))) = some (BitVec.ofNat 8 (n / 2 ^ (8 * k))) :=
  let ⟨_, _, k⟩ := h.part at_
  k (.inside s n) (by rw [linkedTo_at, at_]; rfl)

/-- A `USize` or a `Float` that's in the cell: there are eight boxes with bits that stand for it. -/
theorem Fine.special {c : Piece} {i j n : Nat} {s : Special} {ps : List (Part Made)} (h : Fine C desk c (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.special s n)) :
    ∃ v : UInt64, (s.reads v).toNat = n ∧ w.toNat + L.partAt (ps.map Part.kind) j + 8 ≤ 2 ^ 64 ∧
      ∀ k, k < 8 → c (BitVec.ofNat 64 (w.toNat + (L.partAt (ps.map Part.kind) j + k))) = some (BitVec.ofNat 8 (v.toNat / 2 ^ (8 * k))) :=
  let ⟨words, reads, k⟩ := h.part at_
  ⟨⟨words j⟩, reads j s n at_, k (.special s (words j).toNat) (by rw [linkedTo_at, at_]; rfl)⟩

/-- A number that has a cell of its own. -/
theorem Fine.box {c : Piece} {s n : Nat} (h : Fine C desk c (.value w (.number s n) :: R)) (is : L.alone s = none) :
    L.real w ∧ w.toNat + L.partAt [.inside s] 0 + s ≤ 2 ^ 64 ∧ ∀ k, k < s → c (BitVec.ofNat 64 (w.toNat + (L.partAt [.inside s] 0 + k))) = some (BitVec.ofNat 8 (n / 2 ^ (8 * k))) := by
  obtain ⟨M, free, lo, hi, g, r, is'⟩ := h.is
  cases is' with
  | number i is' => rw [is] at is'; cases is'
  | boxed o mem _ at_ tag form parts =>
    subst at_
    have sh := (g.shown o mem).cell form
    have real := r.real o mem
    have kinds : o.kinds = [.inside s] := by rw [Obj.kinds, parts]; rfl
    have fit := (g.cell_in mem).2.2.2; have le := L.size_le_room o.kinds; rw [Obj.room_cell form] at fit
    rw [kinds] at fit le
    have ins := L.part_inside [.inside s] 0 (.inside s) rfl
    simp only [Kind.size] at ins
    refine ⟨r.real o mem, by omega, fun k hk => ?_⟩
    have p : o.parts[0]? = some (.inside s n) := by rw [parts]; rfl
    have t := L.part_there (o.at_.setWidth 64) ⟨o.tag, o.parts⟩ (by show L.size o.kinds ≤ _; rw [kinds]; omega) p (k := k) hk
    rw [show o.parts.map Part.kind = o.kinds from rfl, kinds, box_at (Nat.le_refl _) (by omega)] at t
    exact sh.1 _ _ t

/-- The number in a box, as a byte. -/
def Pool.getByte (p : @& Pool) (w : Word) (o : Nat) (v : Erased UInt8) (h : w.toNat + o < 2 ^ 64 ∧ p.bytes.out (BitVec.ofNat 64 (w.toNat + o)) = some v.out.toBitVec) : UInt8 :=
  (⟨w.setWidth 64 + BitVec.ofNat 64 o⟩ : Ptr UInt8).readIn v p.own (by
    intro x b hb
    simp only [Ptr.holds] at hb
    split at hb <;> rename_i hx
    · have e := one_box.1 hx
      cases hb
      show p.bytes.out x = some v.out.toBitVec
      rw [e, box_at (Nat.le_refl _) h.1]; exact h.2
    · cases hb)
theorem Pool.getByte_eq (p : Pool) (w : Word) (o : Nat) (v : Erased UInt8) (h) : p.getByte w o v h = v.out := rfl

theorem byte_there {c : Piece} {a o : Nat} {x : UInt8} (h : a + o + 1 ≤ 2 ^ 64 ∧ ∀ k, k < 1 → c (BitVec.ofNat 64 (a + (o + k))) = some (BitVec.ofNat 8 (x.toNat / 2 ^ (8 * k)))) :
    a + o < 2 ^ 64 ∧ c (BitVec.ofNat 64 (a + o)) = some (Erased.mk x).out.toBitVec := by
  refine ⟨by omega, ?_⟩
  have := h.2 0 (by decide)
  rw [Nat.add_zero] at this
  rw [this, Erased.out_mk]; exact congrArg some (BitVec.eq_of_toNat_eq (by simp))

theorem word_there {P : Pool} {w : Word} {o : Nat} {x : UInt64} (h : w.toNat + o + 8 ≤ 2 ^ 64 ∧ ∀ k, k < 8 → P.bytes.out (BitVec.ofNat 64 (w.toNat + (o + k))) = some (BitVec.ofNat 8 (x.toNat / 2 ^ (8 * k)))) :
    ∃ can : Can P.bytes.out w o, P.get w o can = x.toBitVec := by
  have eight {y : Address 64} (hy : Tile.Has (w.toNat + o, 8) y) : y = BitVec.ofNat 64 (w.toNat + (o + (y.toNat - (w.toNat + o)))) ∧ y.toNat - (w.toNat + o) < 8 := by
    simp only [Tile.Has] at hy
    exact ⟨BitVec.eq_of_toNat_eq (by rw [Address.ofNat_small (by omega)]; omega), by omega⟩
  refine ⟨⟨Nat.le_refl _, h.1, fun y hy => ?_⟩, ?_⟩
  · rw [Piece.Has, (eight hy).1, h.2 _ (eight hy).2]; nofun
  · rw [Pool.get_eq]
    refine Compile.number_is (by decide) fun y v hv => ?_
    rw [Compile.Account.holds_word] at hv
    split at hv <;> rename_i hx
    · have hy := (row_tile (bits := 64) (n := w.toNat + o) (k := 8) h.1 (by decide)).1 hx
      have e := eight hy
      rw [e.1, h.2 _ e.2, ← hv]
      have at_ : (y - BitVec.ofNat 64 (w.toNat + o)).toNat = y.toNat - (w.toNat + o) := by
        conv => lhs; rw [e.1, ← Nat.add_assoc, BitVec.ofNat_add]
        exact Address.from_start _ (by omega)
      show _ = some ((x.toBitVec).extractLsb' (8 * (y - BitVec.ofNat 64 (w.toNat + o)).toNat) 8)
      rw [at_]; exact congrArg some (Filling.byte_of (x := x.toBitVec) e.2)
    · cases hv

theorem Fine.can_head' {c : Piece} (h : Fine C desk c (.value w m :: R)) (real : L.real w) : Can c w C.headAt := h.can_head real

/-! ## Which constructor it is -/

private theorem small_tag (C : Counts L) {c : Piece} (h : Fine C desk c (.value w m :: R)) (cell : m.isCell = true) : m.tag < 256 := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h.is
  cases is with
  | number | nat | int | big | bigInt | boxed | array | bytes | text | fn | ref => cases cell
  | bare i small => exact small
  | cell o mem _ _ tag =>
    have := (g.shown o mem).fit.tag
    rw [C.tag_box.2.2.1, tag] at this; exact this

/-- The number in the cell says which constructor it is. -/
theorem Fine.tag_is {P : Pool} {i : Nat} (h : Fine C desk P.bytes.out (.value w m :: R)) (cell : m.isCell = true) (real : L.real w) (small : i < 256) (can : Can P.bytes.out w C.headAt) :
    C.tag.get (P.get w C.headAt can) = BitVec.ofNat 64 i ↔ m.tag = i := by
  have t := small_tag C h cell
  rw [Pool.get_eq, (h.real_tag cell real).2, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
/-- For a constructor without parts, the word does. -/
theorem Fine.bare_is {c : Piece} {i : Nat} (h : Fine C desk c (.value w m :: R)) (cell : m.isCell = true) (real : ¬ L.real w) (small : i < 256) : w = L.bare i ↔ m.tag = i := by
  have t := small_tag C h cell
  rw [(h.bare_tag cell real).2]
  exact ⟨L.bare_once _ _ t small, congrArg _⟩

/-! ## Taking one apart -/

/-- Read all the links. -/
theorem slots_cons {c : Piece} {s : Nat × Made} {l : List (Nat × Made)} {x : Word} {ws : List Word} (a : x = c.num (w.toNat + s.1)) (b : ws = l.map fun s => c.num (w.toNat + s.1)) :
    x :: ws = (s :: l).map fun s => c.num (w.toNat + s.1) := by rw [a, b]; rfl

theorem Fine.only {P : Pool} {ws : List Word} (h : Fine C desk P.bytes.out (.value w m :: R)) (real : L.real w) (can : Can P.bytes.out w C.headAt) (n1 : C.count.get (P.get w C.headAt can) = 1)
    (e : ws = (m.slots L).map fun s => P.bytes.out.num (w.toNat + s.1)) (row : m.row = false) : w ≠ 0 ∧ Fine C desk P.bytes.out (.room w (m.room L) :: (holders ws ((m.slots L).map (·.2)) ++ R)) := by
  rw [Pool.get_eq] at n1; rw [e]; exact h.last real n1 row

/-- **Look at a link** of something that you keep. -/
theorem Fine.see {P : Pool} (h : Fine C desk P.bytes.out R) (mem : .value w m ∈ R) (s : Nat × Made) (hs : s ∈ m.slots L) (can : Can P.bytes.out w s.1) :
    Seen C desk P.bytes.out R [(P.get w s.1 can, s.2)] := by rw [Pool.get_eq]; exact .of_slot h mem s hs

/-- A number that isn't an address costs nothing to have. So whoever can look at the cell that it's in may just take it, and the cell stays as it is. -/
theorem Seen.take {c : Piece} (h : Seen C desk c R [(w, m)]) (real : ∀ M, Is L M w m → ¬ L.real w) : Fine C desk c (.value w m :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v, s⟩ := h
  have is := (s _ (.head _)).1
  refine ⟨M, free, lo, hi, g, (Right.number (real M is)).2 r, fun x k e => ?_⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact is
  · exact v x k e
theorem Seen.take_nat {c : Piece} {n : Nat} (h : Seen C desk c R [(w, .nat n)]) (small : L.nat.of n < 2 ^ 64) : Fine C desk c (.value w (.nat n) :: R) :=
  h.take fun _ is => by
    cases is with
    | nat small word => exact word ▸ C.nat_unreal n small
    | big o r ws mem at_ form is none_ => exact absurd small (Nat.not_lt.2 none_)
theorem Seen.take_number {c : Piece} {s n : Nat} {i : InWord} (h : Seen C desk c R [(w, .number s n)]) (alone : L.alone s = some i) :
    Fine C desk c (.value w (.number s n) :: R) :=
  h.take fun _ is => by
    cases is with
    | number j is small word => obtain rfl := Option.some.inj (is.symm.trans alone); exact word ▸ C.alone_unreal s j n is small
    | boxed _ _ none_ => rw [alone] at none_; cases none_

/-! ## A `Nat` that still fits -/

/-- **Math:** ⌊n / 2⁶³⌋ = 0 ⇒ n < 2⁶³ -/
theorem still_fits {n k : Nat} (h : n >>> k = 0) : n < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow] at h; exact Nat.lt_of_div_eq_zero (Nat.pow_pos (by decide)) h
theorem fits_still {n k : Nat} (h : n < 2 ^ k) : n >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h

/-- More boxes than there are. A function needs that many if a number in its answer doesn't fit in a word: then it always gives the error. -/
abbrev tooMuch : Nat := 18446744073709551616
theorem Piece.left_lt (c : Piece) (desk : Word) : c.left desk < tooMuch := Nat.lt_of_le_of_lt (Nat.sub_le ..) (BitVec.isLt _)

theorem turned_out.{u} {α : Sort u} {v now : α} (f : ∀ z, v = z → Nat) (is : v = now) : f v rfl = f now is := by subst is; rfl

/-- A `Bool` as the byte that's in a cell. -/
theorem bool_byte (x : Bool) : x.toNat = (UInt8.ofNat x.toNat).toNat := by cases x <;> rfl
theorem bool_of_byte {x : Bool} {b : UInt8} (h : b = UInt8.ofNat x.toNat) : x = (b != 0) := by subst h; cases x <;> decide

/-! ## Getting a number out -/

section
variable {P : Pool} {c : Piece}

theorem Fine.nat_is {n : Nat} (h : Fine C desk c (.value w (.nat n) :: R)) (small : L.nat.of n < 2 ^ 64) : n = (w >>> L.nat.shift).toNat := (h.nat small).1.symm

theorem Fine.u8_in {x : UInt8} {i : InWord} (h : Fine C desk c (.value w (.number 1 x.toNat) :: R)) (is : L.alone 1 = some i) : x = (UInt64.ofBitVec (w >>> i.shift)).toUInt8 := by
  rw [(h.number_in is).1]
  apply UInt8.toNat_inj.1
  rw [UInt64.toNat_toUInt8, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat]; have := x.toNat_lt; omega
theorem Fine.u16_in {x : UInt16} {i : InWord} (h : Fine C desk c (.value w (.number 2 x.toNat) :: R)) (is : L.alone 2 = some i) : x = (UInt64.ofBitVec (w >>> i.shift)).toUInt16 := by
  rw [(h.number_in is).1]
  apply UInt16.toNat_inj.1
  rw [UInt64.toNat_toUInt16, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat]; have := x.toNat_lt; omega
theorem Fine.u32_in {x : UInt32} {i : InWord} (h : Fine C desk c (.value w (.number 4 x.toNat) :: R)) (is : L.alone 4 = some i) : x = (UInt64.ofBitVec (w >>> i.shift)).toUInt32 := by
  rw [(h.number_in is).1]
  apply UInt32.toNat_inj.1
  rw [UInt64.toNat_toUInt32, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat]; have := x.toNat_lt; omega
theorem Fine.bool_in {x : Bool} {i : InWord} (h : Fine C desk c (.value w (.number 1 x.toNat) :: R)) (is : L.alone 1 = some i) : x = (UInt64.ofBitVec (w >>> i.shift) != 0) := by
  rw [(h.number_in is).1]; cases x <;> decide
/-- A letter, from its number. Only the number is there when the program runs. -/
theorem letter_is {x : Char} {n : UInt32} (h : x.val = n) : x = ⟨n, h ▸ x.valid⟩ := Char.ext h
theorem Fine.char_in {x : Char} {i : InWord} (h : Fine C desk c (.value w (.number 4 x.toNat) :: R)) (is : L.alone 4 = some i) : x.val = (UInt64.ofBitVec (w >>> i.shift)).toUInt32 :=
  Fine.u32_in (x := x.val) h is
theorem Fine.which_in {α : Type} [Choice α] {x : α} {i : InWord} (h : Fine C desk c (.value w (.number 1 (which x)) :: R)) (is : L.alone 1 = some i) : which x = (UInt64.ofBitVec (w >>> i.shift)).toUInt8.toNat := by
  rw [(h.number_in is).1, UInt64.toNat_toUInt8, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat]; have := Choice.small x; omega

theorem Fine.u64_can {x : UInt64} (h : Fine C desk P.bytes.out (.value w (.number 8 x.toNat) :: R)) (is : L.alone 8 = none) : Can P.bytes.out w (L.partAt [.inside 8] 0) := let ⟨a, _⟩ := word_there (h.box is).2; a
theorem Fine.u64_is {x : UInt64} (h : Fine C desk P.bytes.out (.value w (.number 8 x.toNat) :: R)) (is : L.alone 8 = none) (can : Can P.bytes.out w (L.partAt [.inside 8] 0)) :
    x = UInt64.ofBitVec (P.get w _ can) := let ⟨_, b⟩ := word_there (h.box is).2; by rw [b]
theorem Fine.u64_real {x : UInt64} (h : Fine C desk c (.value w (.number 8 x.toNat) :: R)) (is : L.alone 8 = none) : L.real w := (h.box is).1

theorem Fine.word_can {i j : Nat} {ps : List (Part Made)} {x : UInt64} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 8 x.toNat)) :
    Can P.bytes.out w (L.partAt (ps.map Part.kind) j) := let ⟨a, _⟩ := word_there (h.inside at_); a
theorem Fine.word_is {i j : Nat} {ps : List (Part Made)} {x : UInt64} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 8 x.toNat)) (can) :
    x = UInt64.ofBitVec (P.get w (L.partAt (ps.map Part.kind) j) can) := let ⟨_, b⟩ := word_there (h.inside at_); by rw [b]
theorem Fine.along_can {α : Type} [Along α] {i j : Nat} {ps : List (Part Made)} {x : α} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.special (Along.special α) (plain x).toNat)) :
    Can P.bytes.out w (L.partAt (ps.map Part.kind) j) := let ⟨_, _, h⟩ := h.special at_; let ⟨a, _⟩ := word_there h; a
theorem Fine.along_is {α : Type} [Along α] {i j : Nat} {ps : List (Part Made)} {x : α} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.special (Along.special α) (plain x).toNat)) (can) :
    plain x = (Along.special α).reads (UInt64.ofBitVec (P.get w (L.partAt (ps.map Part.kind) j) can)) := let ⟨_, e, h⟩ := h.special at_; let ⟨_, b⟩ := word_there h; by rw [b]; exact (UInt64.toNat_inj.1 e).symm
theorem Fine.byte_can {i j : Nat} {ps : List (Part Made)} {x : UInt8} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 1 x.toNat)) :
    w.toNat + L.partAt (ps.map Part.kind) j < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 (w.toNat + L.partAt (ps.map Part.kind) j)) = some (Erased.mk x).out.toBitVec := byte_there (h.inside at_)
theorem Fine.bool_can {i j : Nat} {ps : List (Part Made)} {x : Bool} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 1 x.toNat)) :
    w.toNat + L.partAt (ps.map Part.kind) j < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 (w.toNat + L.partAt (ps.map Part.kind) j)) = some (Erased.mk (UInt8.ofNat x.toNat)).out.toBitVec :=
  h.byte_can (at_.trans (by rw [← bool_byte]))
theorem Fine.which_can {α : Type} [Choice α] {i j : Nat} {ps : List (Part Made)} {x : α} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 1 (which x))) :
    w.toNat + L.partAt (ps.map Part.kind) j < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 (w.toNat + L.partAt (ps.map Part.kind) j)) = some (Erased.mk (UInt8.ofNat (which x))).out.toBitVec :=
  h.byte_can (at_.trans (by rw [← Choice.in_byte]))
/-! A number of two or four boxes in a cell gets loaded one box at a time, because a chip here only loads one or eight. `Pool.getTwo_is` and `Pool.getFour_is` put it together again. -/

theorem Fine.two_can {i j : Nat} {ps : List (Part Made)} {x : UInt16} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 2 x.toNat)) (k : Nat) (hk : k < 2) :
    w.toNat + (L.partAt (ps.map Part.kind) j + k) < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 (w.toNat + (L.partAt (ps.map Part.kind) j + k))) = some (Erased.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * k)))).out.toBitVec := by
  have ⟨a, b⟩ := h.inside at_
  exact ⟨by omega, by rw [b k hk, Erased.out_mk]; exact congrArg some (BitVec.eq_of_toNat_eq (by simp))⟩
theorem Fine.four_can {i j : Nat} {ps : List (Part Made)} {x : UInt32} (h : Fine C desk P.bytes.out (.value w (.cell i ps) :: R)) (at_ : ps[j]? = some (.inside 4 x.toNat)) (k : Nat) (hk : k < 4) :
    w.toNat + (L.partAt (ps.map Part.kind) j + k) < 2 ^ 64 ∧ P.bytes.out (BitVec.ofNat 64 (w.toNat + (L.partAt (ps.map Part.kind) j + k))) = some (Erased.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * k)))).out.toBitVec := by
  have ⟨a, b⟩ := h.inside at_
  exact ⟨by omega, by rw [b k hk, Erased.out_mk]; exact congrArg some (BitVec.eq_of_toNat_eq (by simp))⟩

/-- **Math:** a or b · 2ˢ = a + b · 2ˢ, if a < 2ˢ -/
theorem or_up {a b s : Nat} (h : a < 2 ^ s) : a ||| b * 2 ^ s = a + b * 2 ^ s := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.add_comm]
theorem Pool.getTwo_is {x : UInt16} {o p : Nat} (can₀ can₁) :
    x = (P.getByte w o (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 0)))) can₀).toUInt16 ||| (P.getByte w p (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 1)))) can₁).toUInt16 <<< 8 := by
  simp only [Pool.getByte_eq, Erased.out_mk]
  apply UInt16.toNat_inj.1
  have := x.toNat_lt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_ofNat', Nat.shiftLeft_eq]
  simp only [UInt16.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.div_one]
  rw [Nat.mod_eq_of_lt (a := _ * 256) (by omega)]
  have h₁ := or_up (a := x.toNat % 256) (b := x.toNat / 256 % 256) (s := 8) (by omega)
  simp only [Nat.reducePow] at h₁
  rw [h₁]; omega
theorem Pool.getFour_is {x : UInt32} {o p q r : Nat} (can₀ can₁ can₂ can₃) :
    x = (P.getByte w o (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 0)))) can₀).toUInt32 ||| (P.getByte w p (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 1)))) can₁).toUInt32 <<< 8 |||
      (P.getByte w q (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 2)))) can₂).toUInt32 <<< 16 ||| (P.getByte w r (.mk (UInt8.ofNat (x.toNat / 2 ^ (8 * 3)))) can₃).toUInt32 <<< 24 := by
  simp only [Pool.getByte_eq, Erased.out_mk]
  apply UInt32.toNat_inj.1
  have := x.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_ofNat', Nat.shiftLeft_eq]
  simp only [UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.div_one]
  rw [Nat.mod_eq_of_lt (a := _ * 256) (by omega), Nat.mod_eq_of_lt (a := _ * 65536) (by omega), Nat.mod_eq_of_lt (a := _ * 16777216) (by omega)]
  have h₁ := or_up (a := x.toNat % 256) (b := x.toNat / 256 % 256) (s := 8) (by omega)
  have h₂ := or_up (a := x.toNat % 256 + x.toNat / 256 % 256 * 256) (b := x.toNat / 65536 % 256) (s := 16) (by omega)
  have h₃ := or_up (a := x.toNat % 256 + x.toNat / 256 % 256 * 256 + x.toNat / 65536 % 256 * 65536) (b := x.toNat / 16777216 % 256) (s := 24) (by omega)
  simp only [Nat.reducePow] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]; omega
theorem Pool.getWhich_is {α : Type} [Choice α] {x : α} {o : Nat} (can) : which x = (P.getByte w o (.mk (UInt8.ofNat (which x))) can).toNat := by rw [Pool.getByte_eq, Erased.out_mk, ← Choice.in_byte]
theorem Pool.getBool_is {x : Bool} {o : Nat} (can) : x = (P.getByte w o (.mk (UInt8.ofNat x.toNat)) can != 0) := by rw [Pool.getByte_eq, Erased.out_mk]; exact bool_of_byte rfl
theorem Pool.getByte_is {x : UInt8} {o : Nat} (can) : x = P.getByte w o (.mk x) can := by rw [Pool.getByte_eq, Erased.out_mk]

end

/-- A number below k still fits in a register after it was moved to make room for a mark. -/
theorem word_small {n k s p : Nat} (h : n < k) (enough : s * k + p < 2 ^ 64) : s * n + p < 2 ^ 64 := by have := Nat.mul_le_mul_left s (Nat.le_of_lt h); omega
theorem bit_small (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem not_true {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

theorem one_less {n : Nat} (h : ¬ n = 0) : n = Nat.succ (n - 1) := by omega

/-! `if`, once the answer is there. -/

theorem when_ite_yes.{u} {α : Sort u} {p : Prop} {inst : Decidable p} (h : p) (a b : α) : (if p then a else b) = a := ite_eq_left h
theorem when_ite_no.{u} {α : Sort u} {p : Prop} {inst : Decidable p} (h : ¬ p) (a b : α) : (if p then a else b) = b := ite_eq_right h
theorem when_dite_yes.{u} {α : Sort u} {p : Prop} {inst : Decidable p} (h : p) (a : p → α) (b : ¬ p → α) : dite p a b = a h := dite_eq_left h
theorem when_dite_no.{u} {α : Sort u} {p : Prop} {inst : Decidable p} (h : ¬ p) (a : p → α) (b : ¬ p → α) : dite p a b = b h := dite_eq_right h

/-! ## Functions that call themselves -/

/-- **Math:** f(x) = F(x, f restricted to {y : size(y) < size(x)})

**English:** a function that may call itself, as long as `size` gets smaller each time. -/
noncomputable def bySize.{v, u} {α : Type u} {C : α → Type v} (size : α → Nat) (F : ∀ x, (∀ y, size y < size x → C y) → C x) (x : α) : C x := (measure size).wf.fix F x
theorem bySize_eq.{v, u} {α : Type u} {C : α → Type v} (size : α → Nat) (F : ∀ x, (∀ y, size y < size x → C y) → C x) (x : α) : bySize size F x = F x fun y _ => bySize size F y := (measure size).wf.fix_eq F x

/-! ## Numbers that are worked out once -/

theorem noted_nat {n : Nat} (h : n < 2 ^ 64) : n = (noted (BitVec.ofNat 64 n)).toNat := by rw [noted, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem noted_u64 (n : UInt64) : n = UInt64.ofBitVec (noted n.toBitVec) := rfl

/-! ## How many values somebody has at once -/

/-- One level further down there are at most `k` more. -/
theorem fewer_below {k d m m' c : Nat} (less : m' < m) (fits : c ≤ k) : k * m' + d + c ≤ k * m + d := by
  have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt less); rw [Nat.mul_succ] at this; omega
theorem fewer_there {k d m c : Nat} (fits : c ≤ d) : c ≤ k * m + d := Nat.le_trans fits (Nat.le_add_left ..)

/-! ## The claim -/

/-- What `f.compiled` says about a function that makes a value.

**Math:** ∃ r. Returns(code, x, r) ∧ Gives(desk, v, still(others, stack), left(P), room, r) ∧ dom(P) ⊆ dom(r₂)

**English:** call this code with `x`, which has the desk, the words of the arguments and the pool in it. It always comes back, it's safe, and it changes nothing outside the pool. What it answers is a word and the pool:

- If the word isn't 0, it stands for `v`, and whoever called has it now.
- If it's 0, there wasn't enough room. That happens only if there were fewer than `room` boxes that nobody had ever used. Free cells don't count: the code uses them first, but this doesn't say so. `Tests/X86/PoolCheats.lean`
  shows what that leaves open.

Either way, everybody else in `others` still has exactly what they had. The arguments belong to the function: it changes them in place, uses their cells again or gives them back, and it can do that only with cells that
nobody else has. None is given back twice, and the pool still has all the boxes that it had.

Nothing gets lost either. A cell that nobody has any more is free again, or it stays for good. Whoever knows which cells stay for good, with a `.forGood K n` in `others`, still knows it afterwards: the call added none. The
word `still` in there takes that away only if there's so much memory that one cell could get more holders than a count can say, and then it would have to stay. A reference that leads to itself is the one other way to lose
something: it still has a holder. -/
def Makes (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (v : β) (others : List Holder) (P : Pool 64) (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool 64, Returns T code x r stack ∧ Gives C desk (MadeOf.made v) (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- What `f.compiled` says about a function in `New` that works with values.

**Math:** ∃ r. Returns(code, x, r) ∧ GivesNew(desk, m, still(others, stack), left(P), room, r) ∧ dom(P) ⊆ dom(r₂)

**English:** the same promise, and 0 is the function's own error. Everything that `make` says is in `m`: which value there is if there was room, and what the function does if there wasn't. If there were
`room` boxes that nobody had ever used, every `make` got its value. If not, some of them may have failed, and nothing here says which. -/
def MakesNew (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (m : Asks 64 β) (others : List Holder) (P : Pool 64) (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool 64, Returns T code x r stack ∧ GivesNew C desk MadeOf.made m (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- What's true for an answer with a proof is true for the answer. -/
theorem _root_.LeanLean.Returns.without {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [Passed β 64] {p : β → Prop} {x : α} {y : {y // p y}} {stack : Nat} (h : Returns T code x y stack) :
    Returns T code x y.1 stack := ⟨fun p b s c => let ⟨t, a, b, k, r⟩ := h.answers p b s c; ⟨t, a, b, ⟨k.1, k.2, k.3⟩, r⟩, h.safe, h.yours, h.over, h.fits, h.stays, h.small, h.whole, h.accepted⟩

theorem none_first {c : Piece 64} {a : Address 64} : (Piece.empty.join c).Has a ↔ c.Has a := by simp [Piece.Has, Piece.join, Piece.empty]
theorem comes_last {α β : Type} [Passed α 64] [Passed β 64] (x : α) (y : β) {c : Piece 64} (e : (Passed.memory x : Piece 64) = .empty) (h : ∀ a, c.Has a → (Passed.memory y : Piece 64).Has a) :
    ∀ a, c.Has a → (Passed.memory (x, y) : Piece 64).Has a := fun a ha => by
  show ((Passed.memory x).join (Passed.memory y)).Has a
  rw [e]; exact none_first.2 (h a ha)

theorem Makes.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {v : β} {others : List Holder} {P : Pool 64} {room : Nat} {stack : Nat} {R : List Holder} (is : R = still C others stack)
    (y : {r : Word × Pool 64 // Gives C desk (Erased.mk (MadeOf.made v)).out R (Erased.mk (P.bytes.out.left desk)).out (Erased.mk room).out r})
    (h : Returns T code x y stack) (keeps : Compile.Keeps 64 x y) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : Makes T code C desk x v others P room stack := by
  refine ⟨y.1, h.without, ?_, fun a ha => ?_⟩
  case refine_2 => have k : (Piece.empty.join y.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k
  have := y.2
  simp only [Erased.out_mk] at this
  exact is ▸ this

/-- For a function that only does one `make`, that's the same promise as for one without `New`. -/
theorem MakesNew.made {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {v : β} {others : List Holder} {P : Pool 64} {room : Nat} {stack : Nat}
    (h : MakesNew T code C desk x (LeanLean.make v) others P room stack) : Makes T code C desk x v others P room stack := by
  obtain ⟨r, runs, gives, all⟩ := h
  refine ⟨r, runs, ⟨fun z => ?_, fun z => ?_⟩, all⟩
  · obtain ⟨v', comes, fine⟩ := gives.found z
    cases comes with
    | yes c => cases c; exact ⟨fine, gives.left⟩
    | no _ c => cases c
  · obtain ⟨comes, fine⟩ := gives.none z
    cases comes with
    | yes c => cases c
    | no few _ => exact ⟨fine, Nat.lt_of_not_le few⟩

theorem MakesNew.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {m : Asks 64 β} {others : List Holder} {P : Pool 64} {room : Nat} {stack : Nat} {R : List Holder} (is : R = still C others stack)
    (y : {r : Word × Pool 64 // GivesNew C desk MadeOf.made (Erased.mk m).out R (Erased.mk (P.bytes.out.left desk)).out (Erased.mk room).out r})
    (h : Returns T code x y stack) (keeps : Compile.Keeps 64 x y) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : MakesNew T code C desk x m others P room stack := by
  refine ⟨y.1, h.without, ?_, fun a ha => ?_⟩
  case refine_2 => have k : (Piece.empty.join y.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k
  have := y.2
  simp only [Erased.out_mk] at this
  exact is ▸ this

end LeanLean
