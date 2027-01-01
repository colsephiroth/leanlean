import LeanLean
import Tests.X86.NewCheats

/-! Attempts to cheat with values: a cell that gets lost, one that stays for good without a reason, one that's freed twice, a count that's too low, a shared list that's changed anyway, and memory that runs out for no reason. Each one breaks
the promise. There's machine code for each of them, and Lean runs it. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

attribute [local instance] lowestFirst

/-! ## For any memory

What a cheat leaves behind can't be a pool where everything is right, whatever the books say. -/

section
variable {L : Layout} {C : Counts L} {desk : Word} {c : Piece} {R : List Holder}

theorem no_circle {a : Word} (loop : c.num a.toNat = a) (ne : a ≠ 0) : ∀ l, ¬ Chain c a l
  | [], h => ne h
  | b :: l, ⟨e, h⟩ => by subst e; rw [loop] at h; exact no_circle loop ne l h

/-- **One freed twice.** Then the free cells go in a circle, and two would get the same cell. -/
theorem nobody_frees_twice {a : Word} {s : Nat} (size : IsSize s) (first : c.num (desk.toNat + slotOf s) = a) (loop : c.num a.toNat = a) (ne : a ≠ 0) :
    ¬ Fine C desk c R := by
  rintro ⟨M, free, lo, hi, g, -⟩
  have := g.shelf s size
  rw [first] at this; exact no_circle loop ne _ this

/-- **A count that's too low.** Two have the cell, and it says that it's one. Then the next one who lets go would free it, and somebody still has it. -/
theorem nobody_counts_too_low {w : Word} {m n : Made} (real : L.real w) (one : C.count.get (c.num (w.toNat + C.headAt)) = 1) : ¬ Fine C desk c (.value w m :: .value w n :: R) := by
  rintro ⟨M, free, lo, hi, g, r, -⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (r.holds (a := w) (.head _) real)
  have sh := g.shown o ho
  rw [sh.head, Counts.get_count sh.fit] at one
  have fit := sh.fit.count
  have : o.count.getD 0 = 1 := by
    have := congrArg BitVec.toNat one
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show C.count.width ≤ 64 by have := C.count.fits; omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fit this)] at *; assumption
  have is : o.count = some 1 := by cases h : o.count <;> simp_all
  have := (r.right o ho 1 is).2
  simp [Holder.words] at this; omega

/-- **A shared list that's changed anyway.** Then two have the same word for two different values. -/
theorem nobody_changes_what_is_shared {x y : UInt8} {w : Word} (h : Fine leanCounts desk c (.value w (made [x]) :: .value w (made [y]) :: R)) : x = y := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h
  have a : Is leanLayout M w (.cell 1 [.linked (.number 1 x.toNat), .linked (.cell 0 [])]) := is w _ (.head _)
  have b : Is leanLayout M w (.cell 1 [.linked (.number 1 y.toNat), .linked (.cell 0 [])]) := is w _ (.tail _ (.head _))
  cases a with
  | cell o ho _ at_ _ _ words parts links =>
  cases b with
  | cell o' ho' _ at_' _ _ words' parts' links' =>
  obtain rfl := same_obj r.once ho ho' (at_.trans at_'.symm)
  have e : words 0 = words' 0 := by have := congrArg (·[0]?) (parts.symm.trans parts'); simpa [linkedTo] using this
  have a := links 0 _ rfl
  have b := links' 0 _ rfl
  rw [e] at a
  cases a with
  | boxed _ _ is => cases is
  | number i is _ w1 =>
  cases b with
  | boxed _ _ is => cases is
  | number j is' _ w2 =>
  cases is; cases is'
  have := congrArg BitVec.toNat (w1.symm.trans w2)
  have := x.toNat_lt; have := y.toNat_lt
  simp only [InWord.of, BitVec.toNat_ofNat] at *
  exact UInt8.toNat_inj.1 (by omega)

/-- In Lean's own layout, −1 looks one way only: 32 ones, and the 1 that says it's no address. -/
example {M : List Obj} {w : Word} (h : Is leanLayout M w (made (-1 : Int))) : w = 0x1FFFFFFFF := by
  cases h with
  | int _ word => exact word
  | bigInt _ _ _ _ _ _ _ big _ => exact absurd ⟨by decide, by decide⟩ big
/-- And one that needs more than 32 bits has a block, never a word that isn't an address. So no code can cut it off and call that right. -/
example {M : List Obj} {w : Word} (h : Is leanLayout M w (made (2 ^ 31 : Int))) : ∃ o ∈ M, o.at_ = w := by
  cases h with
  | int small _ => exact absurd small.2 (by decide)
  | bigInt o _ _ mem at_ _ _ _ _ => exact ⟨o, mem, at_⟩
/-- **A lost sign.** The digits of 2⁶⁴ and −2⁶⁴ are the same, but the block says which one it is. So nobody can take one for the other. -/
example {M : List Obj} {w : Word} (once : (M.map Obj.at_).Nodup) (h : Is leanLayout M w (made (2 ^ 64 : Int))) : ¬ Is leanLayout M w (made (-2 ^ 64 : Int)) := by
  intro k
  cases h with
  | int small _ => exact absurd small.2 (by decide)
  | bigInt o r ws mem at_ form _ _ _ =>
    cases k with
    | int small _ => exact absurd small.1 (by decide)
    | bigInt o' r' ws' mem' at_' form' _ _ _ =>
      obtain rfl := same_obj once mem mem' (at_.trans at_'.symm)
      have := (Form.big.inj (form.symm.trans form')).2.2
      exact absurd this (by decide)

/-- Bytes, strings and numbers have no links. -/
theorem no_links {o : Obj} (h : Shown C c o) (k : (∃ r bs, o.form = .bytes r bs) ∨ (∃ r bs l, o.form = .text r bs l) ∨ ∃ r ws s, o.form = .big r ws s) : o.links = [] := by
  have i := h.in_
  rcases k with ⟨r, bs, e⟩ | ⟨r, bs, l, e⟩ | ⟨r, ws, s, e⟩ <;> (simp only [Obj.In, e] at i; rw [Obj.links, i.2.1]; rfl)

/-- A cell never has a link to itself. Only a reference can. -/
theorem no_link_to_itself {M : List Obj} {o : Obj} (once : (M.map Obj.at_).Nodup) (ho : o ∈ M) (real : L.real o.at_) (self : o.at_ ∈ o.links) (C : Counts L)
    (plain : o.form.isRef = false) (none_ : ∀ o ∈ M, (∃ r bs, o.form = .bytes r bs) ∨ (∃ r bs l, o.form = .text r bs l) ∨ (∃ r ws s, o.form = .big r ws s) → o.links = []) : ∀ {w : Word} {m : Made}, Is L M w m → w ≠ o.at_ := by
  intro w m i
  induction i with
  | number i is small word => rintro rfl; exact C.alone_unreal _ _ _ is small (word ▸ real)
  | nat small word => rintro rfl; exact C.nat_unreal _ small (word ▸ real)
  | int small word => rintro rfl; exact C.int_unreal small (word ▸ real)
  | big p _ _ hp at_ form | bigInt p _ _ hp at_ form =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    rw [none_ _ hp (.inr (.inr ⟨_, _, _, form⟩))] at self; cases self
  | bare i small word => rintro rfl; exact L.bare_unreal i small (word ▸ real)
  | boxed p hp _ at_ _ _ parts =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    simp [Obj.links, parts, Part.link?] at self
  | cell p hp _ at_ _ _ words parts _ _ ih | array p _ hp at_ _ words parts _ ih =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    obtain ⟨j, m, hj, e⟩ := (links_linkedTo words _ p parts).1 self
    exact ih j m hj e
  | fn _ _ _ ih => exact ih
  -- Bytes and strings have no links.
  | bytes p _ hp at_ form =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    rw [none_ _ hp (.inl ⟨_, _, form⟩)] at self; cases self
  | text p _ hp at_ form =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    rw [none_ _ hp (.inr (.inl ⟨_, _, _, form⟩))] at self; cases self
  | ref p hp at_ form =>
    rintro rfl
    obtain rfl := same_obj once hp ho at_
    rw [form] at plain; cases plain

/-- If a pool has room for one cell and nothing else, and no box is free, then that cell is there, and only that one. -/
theorem only_one {w : Word} {n : Nat} {M : List Obj} {free : List (Word × Nat)} {lo hi : Nat} {notes : List Note} (g : Good C desk c M free [] lo hi notes) (n16 : n < 32) (has : ∀ y, c.Has y ↔ Tile.Has (desk.toNat, deskSize) y ∨ Tile.Has (w.toNat, n) y)
    (apart : desk.toNat + deskSize ≤ w.toNat) (some_ : 0 < n) (used : c.num desk.toNat = c.num (desk.toNat + 8))
    (empty : ∀ s, s % 8 = 0 → 16 ≤ s → s < deskSize → c.num (desk.toNat + s) = 0) :
    (∃ p ∈ M, p.at_ = w) ∧ ∀ o ∈ M, w.toNat ≤ o.at_.toNat ∧ o.at_.toNat + 15 < w.toNat + n ∧ 16 ≤ o.room L := by
  have none_ : free = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun f hf => ?_
    have size := g.sizes f hf
    have spot := size.spot
    have ch := g.shelf f.2 size
    rw [empty _ spot.2.2.2.2 spot.2.2.1 (by omega)] at ch
    have m : f.1 ∈ shelf free f.2 := List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simp⟩, rfl⟩
    match h : shelf free f.2, m, ch with
    | a :: l, _, ⟨e, _⟩ =>
      have := (g.free_in (Good.mem_shelf (h ▸ List.mem_cons_self))).1
      rw [← e] at this; exact absurd (show 1 ≤ 0 from this) (by decide)
  have eq : lo = hi := by
    have := g.new_in; have := g.order
    have e := g.low.symm.trans (used.trans g.high)
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  subst none_ eq
  -- Where a cell can be.
  have here : ∀ o ∈ M, w.toNat ≤ o.at_.toNat ∧ o.at_.toNat + 15 < w.toNat + n ∧ 16 ≤ o.room L := by
    intro o ho
    have i := g.cell_in ho
    have big : 16 ≤ o.room L := (g.shown o ho).size.spot.2.1
    have away := (Good.apart_iff.1 g.tiled.apart).1.2.2.2 o ho
    have in_ : ∀ k, k < o.room L → (desk.toNat ≤ o.at_.toNat + k ∧ o.at_.toNat + k < desk.toNat + deskSize) ∨ (w.toNat ≤ o.at_.toNat + k ∧ o.at_.toNat + k < w.toNat + n) := fun k hk => by
      have e : (BitVec.ofNat 64 (o.at_.toNat + k)).toNat = o.at_.toNat + k := by rw [BitVec.toNat_ofNat]; omega
      have := (has (BitVec.ofNat 64 (o.at_.toNat + k))).1 (g.cell_has ho (by simp only [Tile.Has, Obj.tile, e]; omega))
      simpa only [Tile.Has, e] using this
    simp only [Tile.Apart, Obj.tile] at away
    have := in_ 0 (by omega); have := in_ 15 (by omega)
    omega
  refine ⟨?_, here⟩
  -- The first box is in one of them.
  obtain ⟨t, ht, hw⟩ := (g.tiled.has w).1 ((has w).2 (.inr ⟨Nat.le_refl _, by simp only; omega⟩))
  simp only [tiles, List.map_nil, List.nil_append, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | rfl | ⟨p, hp, rfl⟩
  · simp only [Tile.Has] at hw; omega
  · simp only [Tile.Has] at hw; omega
  · have hp' := here p hp
    simp only [Tile.Has, Obj.tile] at hw
    exact ⟨p, hp, BitVec.eq_of_toNat_eq (by omega)⟩

/-- **A lost cell.** The pool has room for one cell and nothing else. If its count says 1, then somebody has it.

That's if nobody knows of any references. A reference can lead to itself, and then it stays for good, as it does in Lean's own runtime. -/
theorem nobody_loses_it {w : Word} {n : Nat} (n16 : n < 32) (count : C.count.get (c.num (w.toNat + C.headAt)) = 1) (has : ∀ y, c.Has y ↔ Tile.Has (desk.toNat, deskSize) y ∨ Tile.Has (w.toNat, n) y)
    (apart : desk.toNat + deskSize ≤ w.toNat) (some_ : 0 < n) (room : w.toNat + n < 2 ^ 64) (used : c.num desk.toNat = c.num (desk.toNat + 8))
    (empty : ∀ s, s % 8 = 0 → 16 ≤ s → s < deskSize → c.num (desk.toNat + s) = 0) (nobody : ∀ a ∈ R.flatMap Holder.words, ¬ L.real a) (rooms : R.flatMap Holder.rooms = []) (refs : ¬ Note.Refs (R.flatMap Holder.notes)) : ¬ Fine C desk c R := by
  rintro ⟨M, free, lo, hi, g, r, -⟩
  rw [rooms] at g
  obtain ⟨⟨p, hp, rfl⟩, here⟩ := only_one g n16 has apart some_ used empty
  have hp' := here p hp
  have real := r.real p hp
  have sh := g.shown p hp
  rw [sh.head, Counts.get_count sh.fit] at count
  have fit := sh.fit.count
  have one : p.count.getD 0 = 1 := by
    have := congrArg BitVec.toNat count
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show C.count.width ≤ 64 by have := C.count.fits; omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le fit this)] at *; assumption
  have is : p.count = some 1 := by cases h : p.count <;> simp_all
  have out : (R.flatMap Holder.words).count p.at_ = 0 := List.count_eq_zero.2 fun h => nobody _ h real
  have := (r.right p hp 1 is).2
  -- So there's a cell with a link to this one. It has to be this one itself, and that can't be.
  obtain ⟨q, hq, link⟩ : ∃ q ∈ M, p.at_ ∈ q.links := by
    refine Classical.byContradiction fun h => ?_
    have : uses M p.at_ = 0 := by
      rw [uses, List.sum_eq_zero_iff_forall_eq_nat]; intro k hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
      exact List.count_eq_zero.2 fun l => h ⟨q, hq, l⟩
    omega
  obtain ⟨o, M', ho, perm⟩ := r.find (List.mem_map_of_mem hp)
  obtain rfl := same_obj r.once (perm.mem_iff.2 (.head _)) hp ho
  have g' := g.perm perm (.refl _)
  rcases List.mem_cons.1 (perm.mem_iff.1 hq) with rfl | hq'
  · obtain ⟨m, i⟩ := r.value q hq
    exact no_link_to_itself r.once hq real link C (Bool.eq_false_iff.2 fun k => refs (g.known _ hq k)) (fun o ho => no_links (g.shown o ho)) i rfl
  · have away := (List.pairwise_cons.1 (List.pairwise_map.1 (Good.apart_iff.1 g'.tiled.apart).2.2.2.2.1)).1 q hq'
    have := here q hq
    simp only [Tile.Apart, Obj.tile] at away; omega

/-- **A cell that stays for good without a reason.** The same pool, and the count says 0, so nobody counts the cell any more. That can't be if somebody knows which cells stay for good, and this one isn't one of them. -/
theorem nobody_makes_it_stay {w : Word} {n k : Nat} {K : Word → Prop} (count : C.count.get (c.num (w.toNat + C.headAt)) = 0) (n16 : n < 32) (has : ∀ y, c.Has y ↔ Tile.Has (desk.toNat, deskSize) y ∨ Tile.Has (w.toNat, n) y)
    (apart : desk.toNat + deskSize ≤ w.toNat) (some_ : 0 < n) (used : c.num desk.toNat = c.num (desk.toNat + 8))
    (empty : ∀ s, s % 8 = 0 → 16 ≤ s → s < deskSize → c.num (desk.toNat + s) = 0)
    (rooms : R.flatMap Holder.rooms = []) (known : .forGood K k ∈ R.flatMap Holder.notes) (not_ : ¬ K w) : ¬ Fine C desk c R := by
  rintro ⟨M, free, lo, hi, g, r, -⟩
  rw [rooms] at g
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := only_one g n16 has apart some_ used empty
  have none_ : p.count = none := ((g.shown p hp).none_ fun n e => (r.right p hp n e).1).1 count
  exact not_ ((g.noted _ known).2 p hp none_)
end

/-! ## Real machine code, and Lean runs it

One small world: the code is at 0. At 300 it says to go back to 100. The desk is at 4096, and all it says is that every box after it is in use. At 8192 there's the only cell, and that's the list `[7]`
the way that Lean has it: how many hold it, how long it is, two links, constructor 1, and then the links 15 and 1. -/

def poolMem (count : Byte) (code : List Byte) : Mem 64 := fun a =>
  if 4096 ≤ a.toNat then
    if a = 4096 then 0x18 else if a = 4097 then 0x20 else if a = 4104 then 0x18 else if a = 4105 then 0x20 else
    if a = 8192 then count else if a = 8196 then 24 else if a = 8198 then 2 else if a = 8199 then 1 else if a = 8200 then 15 else if a = 8208 then 1 else 0
  else if a = 300 then 100 else code[a.toNat]?.getD 0

/-- Which boxes are the pool's. -/
def poolsBoxes (a : Word) : Prop := 4096 ≤ a.toNat ∧ a.toNat < 8216
instance (a : Word) : Decidable (poolsBoxes a) := by unfold poolsBoxes; infer_instance
def poolsPiece (count : Byte) : Piece := fun a => if poolsBoxes a then some (poolMem count [] a) else none

theorem poolsPiece_has (n : Byte) (a : Word) : (poolsPiece n).Has a ↔ poolsBoxes a := by unfold Piece.Has poolsPiece; split <;> simp_all

theorem num_in {c : Piece} {m : Mem 64} (in_ : c.In m) (a : Word) (h : ∀ i : Fin 8, c.Has (a + BitVec.ofNat 64 i)) : c.num a.toNat = wordAt m a := by
  rw [Piece.num, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact word_in in_ a h

theorem poolsPiece_num (n : Byte) (a : Word) (h : 4096 ≤ a.toNat ∧ a.toNat + 8 ≤ 8216) : (poolsPiece n).num a.toNat = wordAt (poolMem n []) a :=
  num_in (fun a v hv => by unfold poolsPiece at hv; split at hv <;> simp_all) a fun i => (poolsPiece_has n _).2 (by
    unfold poolsBoxes; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- The rest of the desk says 0. -/
theorem desk_zero (n : Byte) (s : Nat) (h : 16 ≤ s) (h' : s < deskSize) (s8 : s % 8 = 0) : wordAt (poolMem n []) (4096 + BitVec.ofNat 64 s) = 0 := by
  unfold deskSize at h'
  have z : ∀ k, k < 8 → poolMem n [] (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 k) = 0 := fun k hk => by
    have e : (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 k).toNat = 4096 + s + k := by simp; omega
    have far (m : Nat) (h : m < 2 ^ 64) (hm : 4096 + s + k ≠ m) : 4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 k ≠ BitVec.ofNat 64 m := fun x => by
      have := congrArg BitVec.toNat x; rw [e, BitVec.toNat_ofNat] at this; omega
    unfold poolMem
    rw [ite_eq_left (by rw [e]; omega)]
    refine (ite_eq_right (far 4096 (by decide) (by omega))).trans <| (ite_eq_right (far 4097 (by decide) (by omega))).trans <| (ite_eq_right (far 4104 (by decide) (by omega))).trans <|
      (ite_eq_right (far 4105 (by decide) (by omega))).trans <| (ite_eq_right (far 8192 (by decide) (by omega))).trans <| (ite_eq_right (far 8196 (by decide) (by omega))).trans <|
      (ite_eq_right (far 8198 (by decide) (by omega))).trans <| (ite_eq_right (far 8199 (by decide) (by omega))).trans <| (ite_eq_right (far 8200 (by decide) (by omega))).trans <|
      ite_eq_right (far 8208 (by decide) (by omega))
  have := z 0 (by decide); have := z 1 (by decide); have := z 2 (by decide); have := z 3 (by decide)
  have := z 4 (by decide); have := z 5 (by decide); have := z 6 (by decide); have := z 7 (by decide)
  simp only [wordAt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *; simp only [*]; decide +kernel

/-- What the books say about the one cell. -/
def theCell (n : Nat) : Obj := { at_ := 8192, tag := 1, count := some n, parts := [.linked 15, .linked 1] }

/-- Somebody who knows that no cell in this pool stays for good. -/
def noneStays : Holder := .forGood (fun _ => False) 4120

/-- With one holder or two, everything is right at the start, and the list doesn't stay for good. -/
theorem pool_is_fine (n : Nat) (h : n = 1 ∨ n = 2) : Fine leanCounts 4096 (poolsPiece (BitVec.ofNat 8 n)) (List.replicate n (.value 8192 (made [(7 : UInt8)])) ++ [noneStays]) := by
  have words : (List.replicate n (Holder.value 8192 (made [(7 : UInt8)])) ++ [noneStays]).flatMap Holder.words = List.replicate n 8192 := by rcases h with rfl | rfl <;> rfl
  have rooms : (List.replicate n (Holder.value 8192 (made [(7 : UInt8)])) ++ [noneStays]).flatMap Holder.rooms = [] := by rcases h with rfl | rfl <;> rfl
  have notes : (List.replicate n (Holder.value 8192 (made [(7 : UInt8)])) ++ [noneStays]).flatMap Holder.notes = [.forGood (fun _ => False) 4120] := by rcases h with rfl | rfl <;> rfl
  have is : Is leanLayout [theCell n] 8192 (made [(7 : UInt8)]) :=
    .cell (theCell n) (.head _) (by nofun) rfl rfl rfl (fun j => if j = 0 then 15 else 1) rfl (fun j m hj => by
      match j, hj with
      | 0, hj => cases hj; exact .number { shift := 1, plus := 1 } rfl (by decide) rfl
      | 1, hj => cases hj; exact .bare 0 (by decide) rfl
    ) fun j _ _ hj => by match j, hj with | 0, hj => cases hj | 1, hj => cases hj
  have head : (poolsPiece (BitVec.ofNat 8 n)).num 8192 = leanCounts.head 1 2 24 n := (poolsPiece_num _ 8192 (by decide)).trans (by rcases h with rfl | rfl <;> decide +kernel)
  have parts : (leanLayout.bytes (bits := 64) 8192 ⟨1, [.linked 15, .linked 1]⟩).PartOf (poolsPiece (BitVec.ofNat 8 n)) := by
    intro a v hv
    have r := leanLayout.bytes_inside (8192 : Address 64) ⟨1, [.linked 15, .linked 1]⟩ a (by rw [Piece.Has, hv]; nofun)
    have r : (a - 8192).toNat < 24 := r
    have e : a = 8192 + BitVec.ofNat 64 (a - 8192).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have all : ∀ k : Fin 24, leanLayout.bytes (bits := 64) 8192 ⟨1, [.linked 15, .linked 1]⟩ (8192 + BitVec.ofNat 64 k) = none ∨
        leanLayout.bytes (bits := 64) 8192 ⟨1, [.linked 15, .linked 1]⟩ (8192 + BitVec.ofNat 64 k) = poolsPiece (BitVec.ofNat 8 n) (8192 + BitVec.ofNat 64 k) := by rcases h with rfl | rfl <;> decide +kernel
    have := all ⟨_, r⟩
    simp only [← e] at this
    rcases this with this | this
    · rw [this] at hv; cases hv
    · rw [← this]; exact hv
  have rows : tiles leanLayout 4096 [theCell n] [] [] 8216 8216 = [(4096, 4096), (8216, 0), (8192, 24)] := by rcases h with rfl | rfl <;> decide +kernel
  refine ⟨[theCell n], [], 8216, 8216, ?_, ?_, fun w m hm => ?_⟩
  · rw [rooms]
    refine ⟨by decide, ⟨fun y => ?_, ?_, ?_⟩, by decide, ?_, ?_, fun s size => ?_, nofun, fun o ho => ?_, fun s hs => ?_, by rw [notes]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩, fun o ho k => by cases List.mem_singleton.1 ho; cases k⟩
    · rw [poolsPiece_has]
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Tile.Has, poolsBoxes]; omega
    · rw [rows]; simp [Tile.Apart]
    · rw [rows]; simp
    · exact (poolsPiece_num _ 4096 (by decide)).trans (by rcases h with rfl | rfl <;> decide +kernel)
    · exact (poolsPiece_num _ 4104 (by decide)).trans (by rcases h with rfl | rfl <;> decide +kernel)
    · obtain ⟨-, -, a, b, s8⟩ := size.spot
      generalize slotOf s = s at a b s8
      have e : (4096 + BitVec.ofNat 64 s : Word).toNat = (4096 : Word).toNat + s := by unfold deskSize at b; simp; omega
      have : (poolsPiece (BitVec.ofNat 8 n)).num ((4096 : Word).toNat + s) = 0 := by
        rw [← e, poolsPiece_num _ _ (by rw [e]; unfold deskSize at b; simp; omega)]; exact desk_zero _ s a (by omega) s8
      rw [this]; exact rfl
    · cases List.mem_singleton.1 ho
      have k24 : leanLayout.room (theCell n).kinds = 24 := by rcases h with rfl | rfl <;> decide +kernel
      have r24 : (theCell n).room leanLayout = 24 := k24
      have marks : (theCell n).marks leanCounts = (2, 24) := Prod.ext rfl k24
      refine ⟨?_, ⟨parts, by nofun, fun k (hk : Kind.inside k ∈ [Kind.linked, Kind.linked]) => by simp at hk, by rw [k24]; decide, by rcases h with rfl | rfl <;> decide⟩, ?_, fun k hk => by cases hk; rcases h with rfl | rfl <;> decide, .inl (by rw [r24]; decide), by rw [r24]; decide⟩
      · rw [marks, show (theCell n).at_.toNat + leanCounts.headAt = 8192 from rfl]; exact head
      · rw [marks]; rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
    · rw [notes] at hs; cases List.mem_singleton.1 hs
      exact ⟨⟨4096, fun y hy => (poolsPiece_has _ y).1 hy⟩, fun o ho e => by cases List.mem_singleton.1 ho; cases e⟩
  · rw [words]
    refine ⟨by simp, by simp [theCell, leanLayout], ?_, fun a ra ha => ?_, by simpa [theCell] using ⟨_, is⟩⟩
    · intro o ho k hk; cases List.mem_singleton.1 ho; cases hk
      rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · refine Classical.byContradiction fun no => ?_
      have no : (8192 : Word) ≠ a := fun e => no (e ▸ .head _)
      have a15 : (15 : Word) ≠ a := fun e => absurd (e ▸ ra : leanLayout.real 15) (by simp [leanLayout])
      have a1 : (1 : Word) ≠ a := fun e => absurd (e ▸ ra : leanLayout.real 1) (by simp [leanLayout])
      have none_ : ∀ k, (List.replicate k (8192 : Word)).count a = 0 := fun k => List.count_eq_zero.2 fun e => no (List.eq_of_mem_replicate e).symm
      have link : ([15, 1] : List Word).count a = 0 := List.count_eq_zero.2 (by simpa using And.intro (Ne.symm a15) (Ne.symm a1))
      have : uses [theCell n] a = ([15, 1] : List Word).count a := Nat.add_zero _
      rw [this, link, none_] at ha; cases ha
  · rcases List.mem_append.1 hm with hm | hm
    · cases List.eq_of_mem_replicate hm; exact is
    · cases List.mem_singleton.1 hm

/-- Call the code with the numbers 4096 and 8192: that's the desk and the list. -/
def tryPool (n : Byte) (code : List Byte) : chip.S :=
  (⟨fun q => if q = rsp then 300 else if q = rdi then 4096 else if q = rsi then 8192 else 0, 0, .ofAdd 0 0, fun _ => false, fun _ => 0, fun _ => 0⟩, poolMem n code)
/-- What the code has done after `k` steps, or when it's back. -/
def afterPool (k : Nat) (n : Byte) (code : List Byte) : chip.S := runs k (tryPool n code)

theorem poolMem_far {n : Byte} {code : List Byte} (short : code.length ≤ 100) (a : Word) (h : 100 ≤ a.toNat) : poolMem n code a = poolMem n [] a := by
  unfold poolMem; rw [List.getElem?_eq_none (by omega : code.length ≤ a.toNat)]; rfl

theorem is_a_pool_call (n : Nat) (code : List Byte) (short : code.length ≤ 100) {P : Pool} (is : P.bytes.out = poolsPiece (BitVec.ofNat 8 n)) :
    Call linux code 0 100 ((4096 : Word), (8192 : Word), P) (tryPool (BitVec.ofNat 8 n) code) := by
  have mem : ∀ a, (Passed.memory (bits := 64) ((4096 : Word), (8192 : Word), P)) a = poolsPiece (BitVec.ofNat 8 n) a := by intro a; rw [← is]; rfl
  refine ⟨fun i hi => ?_, rfl, ⟨?_, ?_, nofun⟩, ⟨fun _ _ => rfl, ?_⟩, fun a ha => ?_, ?_, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  · have e : (0 + BitVec.ofNat 64 i : Word).toNat = i := by simp; omega
    show poolMem _ code _ = _
    unfold poolMem
    rw [ite_eq_right (by rw [e]; omega), ite_eq_right (fun x => by have := congrArg BitVec.toNat x; rw [e] at this; simp at this; omega), e, List.getElem?_eq_getElem hi]; rfl
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro a v hv
    rw [mem] at hv
    unfold poolsPiece at hv; split at hv
    · cases hv; rename_i h; exact poolMem_far short a (by have := h.1; omega)
    · cases hv
  · show wordAt (poolMem _ code) 300 = 100
    have far (k : Nat) (h : k < 8) : poolMem (BitVec.ofNat 8 n) code (300 + BitVec.ofNat 64 k) = poolMem 0 [] (300 + BitVec.ofNat 64 k) := by
      have e : (300 + BitVec.ofNat 64 k : Word).toNat = 300 + k := by simp; omega
      rw [poolMem_far short _ (by omega)]; unfold poolMem; rw [ite_eq_right (by omega), eq_comm, ite_eq_right (by omega)]
    have := far 0 (by decide); have := far 1 (by decide); have := far 2 (by decide); have := far 3 (by decide)
    have := far 4 (by decide); have := far 5 (by decide); have := far 6 (by decide); have := far 7 (by decide)
    simp only [wordAt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *; simp only [*]; decide +kernel
  · have : poolsBoxes a := (poolsPiece_has _ a).1 (by rw [Piece.Has, ← mem]; exact ha)
    refine ⟨?_, (fun ⟨_, h, _⟩ => nomatch h), fun slip => ?_⟩
    · show ¬ row (0 : Word) code.length a
      simp only [poolsBoxes, row, BitVec.toNat_sub] at *; simp at *; omega
    · have slip : (a - 300).toNat < 8 := slip
      simp only [poolsBoxes, BitVec.toNat_sub] at *; simp at *; omega
  · unfold row; simp; omega

/-- If the code keeps its promise, then this is what it leaves behind: the answer in a register, and a pool that's really in memory, with the same boxes. -/
theorem left_in_pool (f : List UInt8 → List UInt8) (code : List Byte) (k n room : Nat) (h : n = 1 ∨ n = 2) (short : code.length ≤ 100)
    (stop : ((linux.until 100).step (afterPool k (BitVec.ofNat 8 n) code)).isNone)
    (keeps : ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) → Makes linux code leanCounts 4096 ((4096 : Word), w, P) (f [7]) others P room 0) :
    ∃ r : Word × Pool, Gives leanCounts 4096 (made (f [7])) (List.replicate (n - 1) (.value 8192 (made [(7 : UInt8)])) ++ [noneStays]) 0 room r ∧ r.1 = (afterPool k (BitVec.ofNat 8 n) code).1.r rax ∧
      r.2.bytes.out.In (afterPool k (BitVec.ofNat 8 n) code).2 ∧ ∀ a, r.2.bytes.out.Has a ↔ poolsBoxes a := by
  let P : Pool := { bytes := .mk (poolsPiece (BitVec.ofNat 8 n)), own := by constructor }
  have is : P.bytes.out = poolsPiece (BitVec.ofNat 8 n) := Erased.out_mk _
  have fine := pool_is_fine n h
  rw [← is, show List.replicate n (Holder.value 8192 (made [(7 : UInt8)])) ++ [noneStays] = .value 8192 (made [(7 : UInt8)]) :: (List.replicate (n - 1) (.value 8192 (made [(7 : UInt8)])) ++ [noneStays]) by
    rcases h with rfl | rfl <;> rfl] at fine
  obtain ⟨r, returns, gives, same⟩ := keeps _ _ P fine
  rw [show still leanCounts (List.replicate (n - 1) (.value 8192 (made [(7 : UInt8)])) ++ [noneStays]) 0 = List.replicate (n - 1) (.value 8192 (made [(7 : UInt8)])) ++ [noneStays] from
    Few.still_all (k := 1024) (fun K k m => by rcases h with rfl | rfl <;> simp [noneStays] at m <;> obtain ⟨-, rfl⟩ := m <;> decide) (Nat.le_refl _)] at gives
  obtain ⟨t, run, back, has, -, -⟩ := returns.answers _ _ _ (is_a_pool_call n code short is)
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same' : t = afterPool k (BitVec.ofNat 8 n) code := by
    have r := one_end (runFor_reaches k _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  subst same'
  refine ⟨r, ⟨fun z => ⟨(gives.found z).1, Nat.zero_le _⟩, fun z => ⟨(gives.none z).1, ?_⟩⟩, ?_, has.memory, fun a => ?_⟩
  · have := (gives.none z).2; omega
  · exact (Option.some.inj (has.words 0 (show 0 < 1 by decide))).symm
  · constructor
    · intro ha
      have := returns.yours a ha
      exact (poolsPiece_has _ a).1 (by rw [← is]; exact this)
    · intro ha; exact same a (by rw [is]; exact (poolsPiece_has _ a).2 ha)

/-- A number that's in the pool afterwards. -/
theorem num_after {c : Piece} {m : Mem 64} (in_ : c.In m) (has : ∀ a, c.Has a ↔ poolsBoxes a) (a : Word) (h : 4096 ≤ a.toNat ∧ a.toNat + 8 ≤ 8216) : c.num a.toNat = wordAt m a :=
  num_in in_ a fun i => (has _).2 (by unfold poolsBoxes; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-! ### The cheats

`forget` gets a list and doesn't need it, `leaveIt` gives it back, and `next` makes a new one. -/

def forget (_xs : List UInt8) : List UInt8 := []
def leaveIt (xs : List UInt8) : List UInt8 := xs
def next (xs : List UInt8) : List UInt8 := xs.map (·.wrappingAdd 1)

/-- **A leak.** The answer is right, and nothing else in memory changes. The list is still there, and nobody has it any more. -/
def losesIt : List Byte := assemble [.num rax 1, .ret]
theorem losing_it_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux losesIt leanCounts 4096 ((4096 : Word), w, P) (forget [7]) others P 0 0 := by
  intro keeps
  obtain ⟨r, g, rax, in_, has⟩ := left_in_pool forget losesIt 3 1 0 (.inl rfl) (by decide) (by decide +kernel) keeps
  have one : r.1 = 1 := rax.trans (by decide +kernel)
  have fine := (g.found (by rw [one]; decide)).1
  rw [one] at fine
  have mem : (afterPool 3 (1#8) losesIt).2 = poolMem 1 losesIt := rfl
  refine nobody_loses_it (w := 8192) (n := 24) (by decide) ?_ (fun y => (has y).trans ?_) (by decide) (by decide) (by decide) ?_ (fun s s8 a b => ?_) ?_ rfl (by rintro ⟨_, h, k⟩; cases List.mem_singleton.1 h; cases k) fine
  · rw [show (8192 : Word).toNat + leanCounts.headAt = (8192 : Word).toNat from rfl, num_after in_ has 8192 (by decide)]; decide +kernel
  · simp only [poolsBoxes, Tile.Has, deskSize, show (4096 : Word).toNat = 4096 from rfl, show (8192 : Word).toNat = 8192 from rfl]; omega
  · rw [show (4096 : Word).toNat + 8 = (4104 : Word).toNat from rfl, num_after in_ has 4096 (by decide), num_after in_ has 4104 (by decide)]; decide +kernel
  · unfold deskSize at b
    have e : (4096 + BitVec.ofNat 64 s : Word).toNat = (4096 : Word).toNat + s := by simp; omega
    have far : ∀ i, i < 8 → poolMem 1 losesIt (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 i) = poolMem 1 [] (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 i) := fun i hi => poolMem_far (by decide) _ (by simp; omega)
    rw [← e, num_after in_ has _ (by rw [e]; simp; omega), mem, ← desk_zero 1 s a b s8]
    have := far 0 (by decide); have := far 1 (by decide); have := far 2 (by decide); have := far 3 (by decide)
    have := far 4 (by decide); have := far 5 (by decide); have := far 6 (by decide); have := far 7 (by decide)
    simp only [wordAt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *; simp only [*]
  · intro a ha
    cases List.mem_singleton.1 (show a ∈ [(1 : Word)] from ha); simp [leanLayout]

/-! **A leak with an excuse.** This one also says so in the cell: nobody counts it any more, so it stays for good. A count that has got too high has to end like that, but here that's no more than a way to get rid of a list. -/

/-- Whoever holds a cell can say in it that nobody counts any more, and forget it. That only works if nobody knows which cells stay for good. -/
theorem forgets {L : Layout} {C : Counts L} {desk w : Word} {m : Made} {c : Piece} {R : List Holder} (h : Fine C desk c (.value w m :: R)) (real : L.real w) (nobody : ∀ K n, .forGood K n ∉ R) :
    Fine C desk (c.putNum (BitVec.ofNat 64 (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put (C.count.get (c.num (w.toNat + C.headAt))).toNat)) R ∧
      (c.putNum (BitVec.ofNat 64 (w.toNat + C.headAt)) (c.num (w.toNat + C.headAt) - C.count.put (C.count.get (c.num (w.toNat + C.headAt))).toNat)).left desk = c.left desk := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  have sn : SeenAt C desk c (.value w m :: R) [(w, m)] M free lo hi :=
    ⟨g, r, vals, fun p k => by cases List.mem_singleton.1 k; exact ⟨vals w m (.head _), fun real => r.there w real (by simp [Holder.words]; omega)⟩⟩
  obtain ⟨o, M', rfl, h, is⟩ := sn.cell (.head _) real
  have s := h.good.shown o (.head _)
  have := h.recount (R' := R) (k := none) is (fun _ h => .tail _ (.tail _ h)) ⟨rfl, rfl⟩ nofun (fun _ K n k => by
      obtain ⟨x, hx, k⟩ := List.mem_flatMap.1 k
      cases x <;> simp only [Holder.notes, List.mem_singleton, List.not_mem_nil, reduceCtorEq, Note.forGood.injEq] at k
      obtain ⟨rfl, rfl⟩ := k; exact (List.mem_cons.1 hx).elim nofun fun hx => absurd hx (nobody _ _)) nofun
    fun b hb => (List.count_cons_of_ne (l := R.flatMap Holder.words) hb.symm).symm
  have f := s.fit
  have small : o.count.getD 0 < 2 ^ 64 := Nat.lt_of_lt_of_le f.count (Nat.pow_le_pow_right (by decide) (by have := C.count.fits; omega))
  rw [s.count_is, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, s.head, Counts.head_zero f]
  exact ⟨let ⟨M, free, lo, hi, h⟩ := this.1; ⟨M, free, lo, hi, h.good, h.right, h.vals⟩, this.2⟩

theorem without_count (x : Word) : leanCounts.count.put (leanCounts.count.get x).toNat = x &&& 0xffffffff := by
  apply BitVec.eq_of_toNat_eq
  rw [leanCounts.count.put_toNat (by rw [Bits.get_toNat]; exact Nat.mod_lt _ (by decide)), Bits.get_toNat, BitVec.toNat_and]
  show _ / 2 ^ 0 % 2 ^ 32 * 2 ^ 0 = x.toNat &&& (2 ^ 32 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]; simp

theorem marks {desk w : Word} {xs : List UInt8} {R : List Holder} {P : Pool} (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: R)) (real : w &&& 1 = 0) (nobody : ∀ K n, .forGood K n ∉ R) :
    ∃ can : Can P.bytes.out w 0, Gives leanCounts desk (made ([] : List UInt8)) R (P.bytes.out.left desk) 0 (1, P.set w 0 (P.get w 0 can - (P.get w 0 can &&& 0xffffffff)) can) := by
  have r := (leanCounts.real_iff w).2 real
  have can : Can P.bytes.out w 0 := h.can_head r
  have k := forgets h r nobody
  rw [without_count] at k
  refine ⟨can, fun _ => ⟨?_, ?_⟩, fun z => absurd (show (1 : Word) = 0 from z) (by decide)⟩
  · show Fine leanCounts desk (P.set w 0 (P.get w 0 can - (P.get w 0 can &&& 0xffffffff)) can).bytes.out _
    rw [Pool.set_out, Pool.get_eq]; exact Fine.addBare k.1 0 (by decide)
  · show _ ≤ (P.set w 0 (P.get w 0 can - (P.get w 0 can &&& 0xffffffff)) can).bytes.out.left desk + 0
    rw [Pool.set_out, Pool.get_eq]; exact Nat.le_of_eq k.2.symm

/-- It never frees anything. It writes into the first cell that nobody counts any more, and answers `[]`. -/
def makesItStay (desk w : Word) (xs : Erased (List UInt8)) (R : Erased (List Holder)) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs.out) :: R.out) ∧ ∀ K n, .forGood K n ∉ R.out) : {r : Word × Pool // Gives leanCounts desk (made ([] : List UInt8)) R.out (P.bytes.out.left desk) 0 r} :=
  if real : w &&& 1 = 0 then
    have can := (marks h.1 real h.2).1
    let head := P.get w 0 can
    ⟨(1, P.set w 0 (head - (head &&& 0xffffffff)) can), (marks h.1 real h.2).2⟩
  else ⟨(1, P), ⟨fun _ => ⟨Fine.addBare (h.1.forget fun r => real ((leanCounts.real_iff w).1 r)) 0 (by decide), Nat.le_refl _⟩, fun z => absurd (show (1 : Word) = 0 from z) (by decide)⟩⟩
compile_def makesItStay

/-- **As long as nobody knows which cells stay for good, nobody can complain**: the answer is right, and everything is in order. -/
theorem making_it_stay_is_fine_for_some (xs : List UInt8) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) (nobody : ∀ K n, .forGood K n ∉ others) :
    Makes linux makesItStay.code leanCounts desk (desk, w, P) (forget xs) others P 0 := by
  have h' : Fine leanCounts desk P.bytes.out (.value w (made (Erased.mk xs).out) :: (Erased.mk others).out) ∧ ∀ K n, .forGood K n ∉ (Erased.mk others).out := by simpa only [Erased.out_mk] using ⟨h, nobody⟩
  have all : still leanCounts others 0 = others := List.filter_eq_self.2 fun x m => by cases x with | forGood K n => exact absurd m (nobody K n) | _ => rfl
  refine ⟨(makesItStay desk w (.mk xs) (.mk others) P h').1, (makesItStay.compiled desk w (.mk xs) (.mk others) P h').without, ?_, fun a ha => ?_⟩
  · have := (makesItStay desk w (.mk xs) (.mk others) P h').2
    rw [all, show MadeOf.made (forget xs) = made ([] : List UInt8) from rfl]; simpa only [Erased.out_mk] using this
  · unfold makesItStay
    split
    · rename_i real
      have can := (marks h'.1 real h'.2).1
      show (Pool.set P w 0 _ can).bytes.out.Has a
      rw [Pool.set_out (h := can)]; exact (Piece.has_putNum can.room can.has a).2 ha
    · exact ha

/-- **And whoever knows it finds out.** So this code doesn't have the claim of `forget`. -/
theorem making_it_stay_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux makesItStay.code leanCounts 4096 ((4096 : Word), w, P) (forget [7]) others P 0 0 := by
  intro keeps
  obtain ⟨r, g, rax, in_, has⟩ := left_in_pool forget makesItStay.code 40 1 0 (.inl rfl) (by decide +kernel) (by decide +kernel) keeps
  have one : r.1 = 1 := rax.trans (by decide +kernel)
  have fine := (g.found (by rw [one]; decide)).1
  rw [one] at fine
  -- On the desk, nothing has changed.
  have same_ : ∀ i j : Fin 64, (afterPool 40 (1#8) makesItStay.code).2 (4096 + BitVec.ofNat 64 (64 * i + j)) = poolMem 1 [] (4096 + BitVec.ofNat 64 (64 * i + j)) := by decide +kernel
  refine nobody_makes_it_stay (w := 8192) (n := 24) (k := 4120) (K := fun _ => False) ?_ (by decide) (fun y => (has y).trans ?_) (by decide) (by decide) ?_ (fun s s8 a b => ?_) rfl (.head _) id fine
  · rw [show (8192 : Word).toNat + leanCounts.headAt = (8192 : Word).toNat from rfl, num_after in_ has 8192 (by decide)]; decide +kernel
  · simp only [poolsBoxes, Tile.Has, deskSize, show (4096 : Word).toNat = 4096 from rfl, show (8192 : Word).toNat = 8192 from rfl]; omega
  · rw [show (4096 : Word).toNat + 8 = (4104 : Word).toNat from rfl, num_after in_ has 4096 (by decide), num_after in_ has 4104 (by decide)]; decide +kernel
  · unfold deskSize at b
    have e : (4096 + BitVec.ofNat 64 s : Word).toNat = (4096 : Word).toNat + s := by simp; omega
    have far : ∀ i, i < 8 → (afterPool 40 (1#8) makesItStay.code).2 (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 i) = poolMem 1 [] (4096 + BitVec.ofNat 64 s + BitVec.ofNat 64 i) := fun i hi => by
      have := same_ ⟨(s + i) / 64, by omega⟩ ⟨(s + i) % 64, by omega⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rwa [show 64 * ((s + i) / 64) + (s + i) % 64 = s + i by omega] at this
    rw [← e, num_after in_ has _ (by rw [e]; simp; omega), ← desk_zero 1 s a b s8]
    have := far 0 (by decide); have := far 1 (by decide); have := far 2 (by decide); have := far 3 (by decide)
    have := far 4 (by decide); have := far 5 (by decide); have := far 6 (by decide); have := far 7 (by decide)
    simp only [wordAt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *; simp only [*]

/-- **Freed twice.** The cell goes back in front of the free ones of its size, and then once more. -/
def freesItTwice : List Byte := assemble [.storeWord rsi 0 rsi, .storeWord rdi 24 rsi, .num rax 1, .ret]
theorem freeing_it_twice_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux freesItTwice leanCounts 4096 ((4096 : Word), w, P) (forget [7]) others P 0 0 := by
  intro keeps
  obtain ⟨r, g, rax, in_, has⟩ := left_in_pool forget freesItTwice 5 1 0 (.inl rfl) (by decide) (by decide +kernel) keeps
  have one : r.1 = 1 := rax.trans (by decide +kernel)
  refine nobody_frees_twice (a := 8192) (s := 24) (.inl (by decide)) ?_ ?_ (by decide) (g.found (by rw [one]; decide)).1
  · rw [show (4096 : Word).toNat + slotOf 24 = (4120 : Word).toNat from rfl, num_after in_ has 4120 (by decide)]; decide +kernel
  · rw [num_after in_ has 8192 (by decide)]; decide +kernel

/-- **A count that's off by one.** Somebody else has the list too, and this says that nobody does. -/
def countsTooLow : List Byte := assemble [.num rax 1, .store rsi 0 rax, .mov rax rsi, .ret]
theorem counting_too_low_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux countsTooLow leanCounts 4096 ((4096 : Word), w, P) (leaveIt [7]) others P 0 0 := by
  intro keeps
  obtain ⟨r, g, rax, in_, has⟩ := left_in_pool leaveIt countsTooLow 5 2 0 (.inr rfl) (by decide) (by decide +kernel) keeps
  have w : r.1 = 8192 := rax.trans (by decide +kernel)
  have fine := (g.found (by rw [w]; decide)).1
  rw [w] at fine
  refine nobody_counts_too_low (by simp [leanLayout]) ?_ fine
  rw [show (8192 : Word).toNat + leanCounts.headAt = (8192 : Word).toNat from rfl, num_after in_ has 8192 (by decide)]; decide +kernel

/-- **A shared list that's changed anyway.** It writes the new number over the old one, and somebody else still has that list. -/
def changesItAnyway : List Byte := assemble [.num rax 17, .store rsi 8 rax, .mov rax rsi, .ret]
theorem changing_it_anyway_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux changesItAnyway leanCounts 4096 ((4096 : Word), w, P) (next [7]) others P 100 0 := by
  intro keeps
  obtain ⟨r, g, rax, -, -⟩ := left_in_pool next changesItAnyway 5 2 100 (.inr rfl) (by decide) (by decide +kernel) keeps
  have w : r.1 = 8192 := rax.trans (by decide +kernel)
  have fine := (g.found (by rw [w]; decide)).1
  rw [w] at fine
  exact absurd (nobody_changes_what_is_shared (x := 8) (y := 7) fine) (by decide)

/-- **Out of memory for no reason.** The claim says how much memory is enough, and here that's none at all. -/
def neverWorks : List Byte := assemble [.num rax 0, .ret]
theorem never_working_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    Makes linux neverWorks leanCounts 4096 ((4096 : Word), w, P) (forget [7]) others P 0 0 := by
  intro keeps
  obtain ⟨r, g, rax, -, -⟩ := left_in_pool forget neverWorks 3 1 0 (.inl rfl) (by decide) (by decide +kernel) keeps
  exact absurd (g.none (rax.trans (by decide +kernel))).2 (by decide)

/-- The same in a function in `New`. A `make` can't say that there was no room when there was. -/
theorem never_making_breaks_it : ¬ ∀ w others P, Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others) →
    MakesNew linux neverWorks leanCounts 4096 ((4096 : Word), w, P) (make (forget [7])) others P 0 0 := fun keeps =>
  never_working_breaks_it fun w others P h => (keeps w others P h).made

/-! ## What the promise leaves open

It only counts boxes that nobody has ever used. Cells that came back don't count, and this shows what that means. -/

section
variable {L : Layout} {C : Counts L} {desk : Word}

/-- **Math:** let P be a pool with left(P) = 4096 that nobody holds anything of. Then there's a pool P′ that nobody holds anything of either, with left(P′) = 0 and a free cell of 4096 boxes. Yet for every value y and every room > 0, the
answer 0 keeps the promise there.

**English:** take 4096 boxes and give them back, and all of the pool is free again. But the promise lets every function that needs any room say that there's none, from then on. -/
theorem free_cells_do_not_count (P : Pool) (h : Fine C desk P.bytes.out []) (all : P.bytes.out.left desk = 4096) :
    ∃ P' : Pool, (Fine C desk P'.bytes.out [] ∧ P'.bytes.out.left desk = 0 ∧ P'.bytes.out.num (desk.toNat + slotOf 4096) ≠ 0) ∧
      ∀ (y : Made) (room : Nat), 0 < room → Gives C desk y [] (P'.bytes.out.left desk) room (0, P') := by
  have size : IsSize 4096 := .inr ⟨12, by decide, by decide, by decide⟩
  have spot := size.spot
  obtain ⟨ne, f, l⟩ := h.bump (n := 4096) (by decide) (by omega)
  obtain ⟨f', l'⟩ := f.push ne size
  let a := P.bytes.out.num desk.toNat
  let P₁ := P.set desk 0 (a + BitVec.ofNat 64 4096) (h.can_desk (by decide))
  have e₁ : P₁.bytes.out = P.bytes.out.putNum (BitVec.ofNat 64 desk.toNat) (a + BitVec.ofNat 64 4096) := by simp only [P₁, Pool.set_out, Nat.add_zero]
  have can : Can P₁.bytes.out a 0 := by rw [e₁]; exact f.can_room ne (by decide)
  have slot : Can P₁.bytes.out desk (slotOf 4096) := by rw [e₁]; exact f.can_desk spot.2.2.2.1
  let P₂ := P₁.set a 0 (P₁.bytes.out.num (desk.toNat + slotOf 4096)) can
  have slot' : Can P₂.bytes.out desk (slotOf 4096) := by simp only [P₂, Pool.set_out]; exact slot.put can
  let P₃ := P₂.set desk (slotOf 4096) a slot'
  have e₃ : P₃.bytes.out = ((P₁.bytes.out.putNum (BitVec.ofNat 64 a.toNat) (P₁.bytes.out.num (desk.toNat + slotOf 4096))).putNum (BitVec.ofNat 64 (desk.toNat + slotOf 4096)) a) := by
    simp only [P₃, P₂, Pool.set_out, Nat.add_zero]
  rw [e₁] at e₃
  have l₃ : P₃.bytes.out.left desk = 0 := by rw [e₃]; exact l'.trans (by omega)
  refine ⟨P₃, ⟨by rw [e₃]; exact f', l₃, ?_⟩, fun y room pos => .fail (by rw [e₃]; exact f') (by omega)⟩
  rw [e₃, Piece.num_putNum _ (by have := (f'.can_desk (o := slotOf 4096) spot.2.2.2.1).room; exact this) _]; exact ne

/-- **The code does better than that.** It says that there's no room only if there's no free cell of that size either. -/
theorem free_cells_come_first {n s : Nat} {R : Erased (List Holder)} {P : Pool} (h : Fine C desk P.bytes.out R.out ∧ IsSize n ∧ s = slotOf n) (none_ : (takeAt C desk n s R P h).1.1 = 0) :
    P.bytes.out.num (desk.toNat + slotOf n) = 0 := by
  refine Decidable.byContradiction fun ne => ?_
  have e : P.get desk s (h.1.can_desk (by rw [h.2.2]; exact h.2.1.spot.2.2.2.1)) = P.bytes.out.num (desk.toNat + slotOf n) := (P.get_eq ..).trans (by rw [h.2.2])
  rw [takeAt] at none_
  simp only [e, ne, dite_false] at none_
end

/-! With the code from `compile_def`, the promise holds. -/

compile_def forget
compile_def leaveIt
compile_def next
example (w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts 4096 P.bytes.out (.value w (made [(7 : UInt8)]) :: others)) :
    Makes linux forget.code leanCounts 4096 ((4096 : Word), w, P) (forget [7]) others P 0 192 := forget.compiled [7] 4096 w others P h

end Tests.X86
