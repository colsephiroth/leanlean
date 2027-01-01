import LeanLean.Runtime.Alloc.LetGo

/-! # Layer 5: taking a cell apart, and filling a new one

These are the steps that a function on ordinary values is made of. It holds some values, and it takes one apart to get what's in it. If nobody else holds the cell, then the empty cell is left over, and a new value can
go right there. That's how a list gets changed in place. Otherwise the cell stays as it is for the others. -/

namespace LeanLean

variable {bits : Nat} {L : Layout} {C : Counts L} {desk : Word} {c d : Piece bits} {R R' : List Holder} {M : List Obj} {free rooms : List (Word × Nat)} {lo hi : Nat} {notes : List Note} {o : Obj} {w a : Word} {m : Made} {n : Nat}

attribute [local instance] lowestFirst

/-- It doesn't matter in which order you say who holds what. -/
theorem Fine.perm (p : R.Perm R') (h : Fine C desk c R) : Fine C desk c R' := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, (g.perm (.refl _) ?_).fewer (.perm (p.flatMap_right _)), r.outside fun a _ => List.Perm.count_eq ?_ a, fun w m k => v w m (p.mem_iff.2 k)⟩
  · exact p.flatMap_right _
  · exact p.flatMap_right _

/-! ## Looking at a value that you hold -/

/-- **Math:** tag(cell(i, ps)) = i -/
def Made.tag : Made → Nat
  | .cell i _ => i
  | _ => 0

/-- **Math:** bare(cell(i, ps)) ⇔ ps = () -/
def Made.bare : Made → Bool
  | .cell _ [] => true
  | _ => false

/-- **Math:** isCell(cell(i, ps)) ⇔ true -/
def Made.isCell : Made → Bool
  | .cell .. => true
  | _ => false

theorem Fine.is (h : Fine C desk c (.value w m :: R)) : ∃ M free lo hi, Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) ∧ Right L M (w :: R.flatMap Holder.words) ∧ Is L M w m :=
  let ⟨M, free, lo, hi, g, r, v⟩ := h; ⟨M, free, lo, hi, g, r, v w m (.head _)⟩

/-- A word that's an address stands for a constructor with something in it, and the cell says which one. -/
theorem Fine.real_tag (h : Fine C desk c (.value w m :: R)) (cell : m.isCell = true) (real : L.real w) :
    m.bare = false ∧ C.tag.get (c.num (w.toNat + C.headAt)) = BitVec.ofNat 64 m.tag := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h.is
  cases is with
  | number | nat | int | big | bigInt | boxed | array | bytes | text | fn | ref => cases cell
  | bare i small word => exact absurd (word ▸ real) (L.bare_unreal i small)
  | @cell _ i ps o mem some_ at_ tag form =>
    subst at_
    refine ⟨by cases ps with | nil => exact absurd rfl some_ | cons => rfl, ?_⟩
    have s := g.shown o mem
    rw [s.head, Counts.get_tag s.fit, tag]; rfl

/-- A word that isn't an address stands for a constructor without parts, and it's the word for that one. -/
theorem Fine.bare_tag (h : Fine C desk c (.value w m :: R)) (cell : m.isCell = true) (real : ¬ L.real w) : m.bare = true ∧ w = L.bare m.tag := by
  obtain ⟨M, free, lo, hi, g, r, is⟩ := h.is
  cases is with
  | number | nat | int | big | bigInt | boxed | array | bytes | text | fn | ref => cases cell
  | bare i small word => exact ⟨rfl, word⟩
  | cell o mem some_ at_ => exact absurd (at_ ▸ r.real o mem) real

theorem Fine.has_cell (h : Fine C desk c (.value w m :: R)) (cell : m.isCell = true) (bare : m.bare = false) : L.real w := Classical.byContradiction fun e => by
  have := (h.bare_tag cell e).1; rw [bare] at this; cases this

/-! ## Taking a cell apart -/

-- Whoever uses this has as many words as values. In `Sharing`, that's what `words` says.
set_option linter.panic false in
/-- What `apart` leaves behind: a holder for every link. -/
def holders (words : List Word) (ms : List Made) : List Holder := List.zipWith .value words ms
theorem holders_notes : ∀ (words : List Word) (ms : List Made), (holders words ms).flatMap Holder.notes = []
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: ws, _ :: ms => holders_notes ws ms

theorem holders_parts : ∀ (words : List Word) (ms : List Made), ((holders words ms).flatMap Holder.words).length ≤ words.length ∧ (holders words ms).flatMap Holder.rooms = []
  | [], _ => ⟨Nat.le_refl _, rfl⟩
  | _ :: _, [] => ⟨Nat.zero_le _, rfl⟩
  | _ :: ws, _ :: ms => ⟨Nat.succ_le_succ (holders_parts ws ms).1, (holders_parts ws ms).2⟩
/-- A few values more. -/
theorem Space.holders {words : List Word} {ms : List Made} {k n : Nat} (h : Space C R (k + n)) (le : words.length ≤ n) : Space C (LeanLean.holders words ms ++ R) k := fun K i m => by
  have none_ : Holder.forGood K i ∉ LeanLean.holders words ms := fun m => by
    have : Note.forGood K i ∈ (LeanLean.holders words ms).flatMap Holder.notes := List.mem_flatMap.2 ⟨_, m, .head _⟩
    rw [holders_notes] at this; cases this
  have := h K i ((List.mem_append.1 m).resolve_left none_)
  have p := holders_parts words ms
  rw [List.flatMap_append, p.2, List.nil_append, held, List.flatMap_append, List.length_append]
  rw [held] at this; omega

/-- **Nobody else holds it.** Then you have the empty cell, and everything that it links to. -/
theorem Fine.last (h : Fine C desk c (.value w m :: R)) (real : L.real w) (n1 : C.count.get (c.num (w.toNat + C.headAt)) = 1) (row : m.row = false) :
    w ≠ 0 ∧ Fine C desk c (.room w (m.room L) :: (holders ((m.slots L).map fun s => c.num (w.toNat + s.1)) ((m.slots L).map (·.2)) ++ R)) := by
  obtain ⟨o, M, free, lo, hi, rfl, g, r, is, vals⟩ := h.cell real
  have sh := g.shown o (.head _)
  have one := (sh.says (by decide) C.most_pos).1 n1
  have gone := r.gone one
  have k := (g.slots (R := .value o.at_ m :: R) r (.head _) is row).2
  have ne : o.at_ ≠ 0 := fun e => by have := (g.cell_in (.head _)).1; rw [e] at this; exact absurd this (by decide)
  have keep {v : Word} {n : Made} (i : Is L (o :: M) v n) (there : v ∈ o.links ++ R.flatMap Holder.words) : Is L M v n := i.keep r.once (.tail o) gone.closed r.real fun e => gone.holds there e
  have words : ∀ l : List (Nat × Made), (holders (l.map fun s => c.num (o.at_.toNat + s.1)) (l.map (·.2))).flatMap Holder.words = l.map fun s => c.num (o.at_.toNat + s.1) := fun l => by
    induction l with
    | nil => rfl
    | cons s l ih => simp only [holders, List.map_cons, List.zipWith_cons_cons, List.flatMap_cons, Holder.words] at *; rw [ih]; rfl
  have none_ : ∀ l : List (Nat × Made), (holders (l.map fun s => c.num (o.at_.toNat + s.1)) (l.map (·.2))).flatMap Holder.rooms = [] := fun l => by
    induction l with
    | nil => rfl
    | cons s l ih => simp only [holders, List.map_cons, List.zipWith_cons_cons, List.flatMap_cons, Holder.rooms] at *; rw [ih]; rfl
  refine ⟨ne, M, free, lo, hi, ?_, ?_, fun v n q => ?_⟩
  · rw [rooms_cons ne, List.flatMap_append, none_, List.nil_append, ← k.1, List.flatMap_cons, List.flatMap_append, holders_notes]; exact g.gone fun S h => Agrees.gone r one (g.noted _ h)
  · show Right L M (List.flatMap Holder.words (_ ++ R)); rw [List.flatMap_append, words, ← k.2.1]; exact gone
  · rcases List.mem_cons.1 q with q | q
    · cases q
    rcases List.mem_append.1 q with q | q
    · obtain ⟨s, hs, e⟩ : ∃ s ∈ m.slots L, Holder.value (c.num (o.at_.toNat + s.1)) s.2 = .value v n := by
        rw [holders, List.zipWith_map] at q
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 q
        rw [List.getElem?_zipWith] at hi
        cases e : (m.slots L)[i]? with
        | none => rw [e] at hi; cases hi
        | some s => rw [e] at hi; exact ⟨s, List.mem_iff_getElem?.2 ⟨i, e⟩, Option.some.inj hi⟩
      cases e
      exact keep (k.2.2.2 s hs).2.2 (List.mem_append_left _ (by rw [k.2.1]; exact List.mem_map.2 ⟨s, hs, rfl⟩))
    · exact keep (vals v n q) (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, q, .head _⟩))

/-! ### If others hold it too -/

/-- A cell behind something that you hold. -/
theorem Is.there (is : Is L M w m) (hs : m.slots L ≠ []) : ∃ o ∈ M, o.at_ = w := by
  cases is with
  | cell o there _ at_ => exact ⟨o, there, at_⟩
  | _ => exact absurd rfl hs

/-- A count that changes in a cell doesn't touch any link. -/
theorem Fine.slot_same (h : Fine C desk c R) (mem : .value w m ∈ R) {s t : Nat × Made} (hs : s ∈ m.slots L) (ht : t ∈ m.slots L) (real : L.real (c.num (w.toNat + s.1))) (v : Word) :
    (c.putNum (BitVec.ofNat bits ((c.num (w.toNat + s.1)).toNat + C.headAt)) v).num (w.toNat + t.1) = c.num (w.toNat + t.1) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  obtain ⟨o, hm, rfl⟩ := (vals w m mem).there (List.ne_nil_of_mem hs)
  have k := (g.slots r hm (vals _ m mem) (Made.not_row (List.ne_nil_of_mem hs))).2
  obtain ⟨p, hp, e⟩ := List.mem_map.1 (r.closed o hm _ (by rw [k.2.1]; exact List.mem_map.2 ⟨s, hs, rfl⟩) real)
  rw [← e]
  have cp := g.cell_in hp; have co := g.cell_in hm
  have hin := (g.shown p hp).heads
  have tt := k.2.2.2 t ht
  refine Piece.num_putNum_other _ (by omega) (by omega) _ ?_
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

-- `upto` says that there are at least `i` links, and `words` that there are as many words.
set_option linter.panic false in
/-- **What's true each time around the loop.** `ws` are the words of all the links, and the first `i` of them have one holder more by now. -/
structure Sharing (C : Counts L) (desk : Word) (c : Piece bits) (w : Word) (m : Made) (ws : List Word) (i : Nat) (R : List Holder) : Prop where
  row   : m.row = false
  fine  : Fine C desk c (holders (ws.take i) (((m.slots L).map (·.2)).take i) ++ .value w m :: R)
  words : ws = (m.slots L).map fun s => c.num (w.toNat + s.1)
  upto  : i ≤ (m.slots L).length

/-- What the loop promises. -/
structure Took (C : Counts L) (desk : Word) (l : Nat) (R : List Holder) (P' : Pool bits) : Prop where
  fine : Fine C desk P'.bytes.out R
  left : P'.bytes.out.left desk = l

/-- What link number `i` leads to. -/
def linkMade (L : Layout) (m : Made) (i : Nat) : Made := ((m.slots L)[i]?.map (·.2)).getD .other
theorem linkMade_eq {i : Nat} (h : i < (m.slots L).length) : linkMade L m i = (m.slots L)[i].2 := by rw [linkMade, List.getElem?_eq_getElem h]; rfl

namespace Sharing
variable {ws : List Word} {i : Nat}

theorem can (h : Sharing C desk c w m ws i R) (more : i < (m.slots L).length) : Can c w (C.linkAt + 8 * i) ∧ i < 2 ^ 32 := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h.fine
  have is := vals w m (List.mem_append_right _ (.head _))
  obtain ⟨o, hm, rfl⟩ := is.there (fun e => by rw [e] at more; exact absurd more (Nat.not_lt_zero _))
  obtain ⟨form, k⟩ := g.slots r hm is h.row
  have t := k.2.2.2 _ (List.getElem_mem more)
  rw [k.2.2.1 i more] at t
  have := ((g.shown o hm).cell form).2.2.2; rw [← Obj.room_cell form] at this; unfold cellTop at this
  exact ⟨g.can_cell hm t.1, by omega⟩

theorem word (h : Sharing C desk c w m ws i R) (more : i < (m.slots L).length) : c.num (w.toNat + (C.linkAt + 8 * i)) = c.num (w.toNat + (m.slots L)[i].1) := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h.fine
  have is := vals w m (List.mem_append_right _ (.head _))
  obtain ⟨o, hm, rfl⟩ := is.there (fun e => by rw [e] at more; exact absurd more (Nat.not_lt_zero _))
  rw [(g.slots r hm is h.row).2.2.2.1 i more]

theorem seen (h : Sharing C desk c w m ws i R) (more : i < (m.slots L).length) :
    Seen C desk c (holders (ws.take i) (((m.slots L).map (·.2)).take i) ++ .value w m :: R) [(c.num (w.toNat + (C.linkAt + 8 * i)), (m.slots L)[i].2)] := by
  rw [h.word more]; exact .of_slot h.fine (List.mem_append_right _ (.head _)) _ (List.getElem_mem more)

theorem next {Q P : Pool bits} (e : Q.bytes.out = c) (h : Sharing C desk c w m ws i R) (more : i < (m.slots L).length)
    (s : Shared C desk Q (c.num (w.toNat + (C.linkAt + 8 * i))) (.value (c.num (w.toNat + (C.linkAt + 8 * i))) (m.slots L)[i].2 :: (holders (ws.take i) (((m.slots L).map (·.2)).take i) ++ .value w m :: R)) P) :
    Sharing C desk P.bytes.out w m ws (i + 1) R := by
  have at_ := h.word more
  have len : ws.length = (m.slots L).length := by rw [h.words, List.length_map]
  refine ⟨h.row, s.fine.perm ?_, ?_, more⟩
  · have e₁ : ws[i]? = some (c.num (w.toNat + (C.linkAt + 8 * i))) := by rw [at_, h.words, List.getElem?_map, List.getElem?_eq_getElem more]; rfl
    have e₂ : ((m.slots L).map (·.2))[i]? = some (m.slots L)[i].2 := by rw [List.getElem?_map, List.getElem?_eq_getElem more]; rfl
    rw [List.take_add_one, List.take_add_one, e₁, e₂, holders, holders, List.zipWith_append (by simp [len])]
    simp only [Option.toList_some, List.zipWith_cons_cons, List.zipWith_nil_left, List.append_assoc, List.cons_append, List.nil_append]
    exact List.perm_middle.symm
  · rw [h.words]
    apply List.map_congr_left; intro t ht
    subst c
    rcases s.only with e | ⟨real, v, e⟩
    · rw [e]
    · rw [e, at_]; rw [at_] at real
      exact (h.fine.slot_same (List.mem_append_right _ (.head _)) (List.getElem_mem more) ht real v).symm

end Sharing

-- `h` says the same as in `Sharing`: there are at least `i` of each.
set_option linter.panic false in
/-- **The loop.** One holder more for every link of `w` from number `i` on. There are `n` of them. -/
def shareFrom (C : Counts L) (desk w i n : Word) (m : Erased Made) (ws : Erased (List Word)) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Sharing C desk P.bytes.out w m.out ws.out i.toNat R.out ∧ n.toNat = (m.out.slots L).length ∧ P.bytes.out.left desk = l.out ∧ Few C R.out (m.out.slots L).length) :
    {P' : Pool bits // Took C desk l.out (holders ws.out ((m.out.slots L).map (·.2)) ++ .value w m.out :: R.out) P'} :=
  if e : i = n then ⟨P, by
    have := h.1.fine
    rw [e, h.2.1, List.take_of_length_le (by rw [h.1.words, List.length_map]; exact Nat.le_refl _), List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)] at this
    exact ⟨this, h.2.2.1⟩⟩
  else
    have more : i.toNat < (m.out.slots L).length := Nat.lt_of_le_of_ne h.1.upto fun k => e (BitVec.eq_of_toNat_eq (k.trans h.2.1.symm))
    let x := P.next w i C.linkAt (h.1.can more).1
    let P' := share C desk x (.mk (linkMade L m.out i.toNat)) (.mk (holders (ws.out.take i.toNat) (((m.out.slots L).map (·.2)).take i.toNat) ++ .value w m.out :: R.out)) P (by
      simp only [x, Pool.next_eq, Erased.out_mk, linkMade_eq more]
      exact ⟨h.1.seen more, Space.holders (n := i.toNat) (h.2.2.2.less (by omega : 0 + i.toNat + 1 ≤ _)).value.space (by rw [List.length_take]; omega)⟩)
    shareFrom C desk w (i + 1) n m ws l R P'.1 (by
      have s := P'.2
      simp only [x, Pool.next_eq, Erased.out_mk, linkMade_eq more] at s
      have small := (h.1.can more).2
      have e : (i + 1).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; show (i.toNat + 1) % 2 ^ 64 = _; omega
      exact ⟨by rw [e]; exact h.1.next rfl more s, h.2.1, s.left.trans h.2.2.1, h.2.2.2⟩)
termination_by n.toNat - i.toNat
decreasing_by
  have small := (h.1.can more).2
  have e : (i + 1).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; show (i.toNat + 1) % 2 ^ 64 = _; omega
  rw [e, h.2.1]; omega

/-- What's in the head of something that you hold: how many links there are. -/
theorem Fine.links_is (h : Fine C desk c (.value w m :: R)) (real : L.real w) (row : m.row = false) :
    (C.links.get (c.num (w.toNat + C.headAt))).toNat = (m.slots L).length := by
  obtain ⟨o, M, free, lo, hi, rfl, g, r, is, vals⟩ := h.cell real
  obtain ⟨form, k⟩ := g.slots (R := .value o.at_ m :: R) r (.head _) is row
  have f := (g.shown o (.head _)).fit.links
  have := C.links.fits
  rw [Obj.marks_cell C form] at f
  rw [(g.shown o (.head _)).links_is, Obj.marks_cell C form, k.2.1, List.length_map, BitVec.toNat_ofNat]
  rw [k.2.1, List.length_map] at f
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Took.same {l l' : Nat} {P : Pool bits} (h : Took C desk l R P) (e : l = l') (e' : R = R') : Took C desk l' R' P := e ▸ e' ▸ h
theorem Went.same {l : Nat} {P : Pool bits} (h : Went C desk l R P) (e : R = R') : Went C desk l R' P := e ▸ h

theorem Fine.ghost' (h : Fine C desk c R) : Fine C desk c (Erased.mk R).out := by rwa [Erased.out_mk]
theorem Fine.ghost {h' : Holder} (h : Fine C desk c (h' :: R)) : Fine C desk c (h' :: (Erased.mk R).out) := by rwa [Erased.out_mk]

/-- **Get everything that a cell links to, and let go of the cell.** The cell can stay where it is for whoever else holds it. -/
def unshare (C : Counts L) (desk w : Word) (m : Erased Made) (ws : Erased (List Word)) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ L.real w ∧ ws.out = ((m.out.slots L).map fun s => P.bytes.out.num (w.toNat + s.1)) ∧ l.out ≤ P.bytes.out.left desk ∧ m.out.row = false ∧
      Few C R.out (m.out.slots L).length) :
    {P' : Pool bits // Went C desk l.out (holders ws.out ((m.out.slots L).map (·.2)) ++ R.out) P'} :=
  let head := P.get w C.headAt (h.1.can_head h.2.1)
  let P₁ := shareFrom C desk w 0 (C.links.get head) m ws (.mk (P.bytes.out.left desk)) R P (by
    refine ⟨⟨h.2.2.2.2.1, h.1, h.2.2.1, Nat.zero_le _⟩, ?_, by simp, h.2.2.2.2.2⟩
    simp only [head, Pool.get_eq]; exact h.1.links_is h.2.1 h.2.2.2.2.1)
  let P₂ := letGo C desk w m l (.mk (holders ws.out ((m.out.slots L).map (·.2)) ++ R.out)) P₁.1 (by
    have t := P₁.2.same (Erased.out_mk _) rfl
    exact ⟨(t.fine.perm List.perm_middle).ghost, by rw [t.left]; exact h.2.2.2.1⟩)
  ⟨P₂.1, P₂.2.same (Erased.out_mk _)⟩

/-! ## Filling a cell -/

theorem one_box {x a : Address bits} : (x - a).toNat < 1 ↔ x = a := by
  constructor
  · intro h
    have : x - a = 0#bits := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.zero_mod]; omega)
    rw [← BitVec.sub_add_cancel x a, this, BitVec.zero_add]
  · rintro rfl; rw [BitVec.sub_self]; simp

/-- One box of a pool gets a new number.

**Math:** p becomes p[w + o ↦ v] -/
def Pool.setByte (p : Pool bits) (w : Word) (o : Nat) (v : UInt8) (h : bits ≤ 64 ∧ w.toNat + o < 2 ^ bits ∧ p.bytes.out.Has (BitVec.ofNat bits (w.toNat + o))) : Pool bits :=
  let q : Ptr UInt8 bits := ⟨w.setWidth bits + BitVec.ofNat bits o⟩
  let old : Erased UInt8 := .mk ⟨(p.bytes.out q.addr).getD 0⟩
  let (one, rest) := p.own.cut (.mk (q.holds old.out)) (by
    intro x v hv
    simp only [Erased.out_mk, Ptr.holds] at hv
    split at hv <;> rename_i hx
    · have e : x = q.addr := one_box.1 hx
      have there := h.2.2
      rw [← box_at h.1 h.2.1] at there
      cases k : p.bytes.out q.addr with
      | none => exact absurd k there
      | some b => cases hv; subst e; rw [k]; simp [old, k]; rfl
    · cases hv)
  let one := q.write (x := old) (one.as _ (by simp)) v
  ⟨.mk (p.bytes.out.putByte (BitVec.ofNat bits (w.toNat + o)) v.toBitVec), (one.join rest (by
    intro x
    simp only [Erased.out_mk, Piece.without, Ptr.holds]
    split <;> simp_all)).as _ (by
    funext x
    have e : (x - q.addr).toNat < 1 ↔ x = q.addr := one_box
    simp only [Erased.out_mk, Piece.join, Piece.without, Piece.putByte, Ptr.holds, ← box_at h.1 h.2.1]
    by_cases hx : x = q.addr
    · have k : (x - q.addr).toNat < Stored.size UInt8 := e.2 hx
      simp only [k, dite_true]; rw [ite_eq_left hx]; rfl
    · have k : ¬ (x - q.addr).toNat < Stored.size UInt8 := fun k => hx (e.1 k)
      simp only [k, dite_false, Option.none_or, Option.isSome_none, Bool.false_eq_true, ite_false]; rw [ite_eq_right hx])⟩

theorem Pool.setByte_out (p : Pool bits) (w : Word) (o : Nat) (v : UInt8) (h) : (p.setByte w o v h).bytes.out = p.bytes.out.putByte (BitVec.ofNat bits (w.toNat + o)) v.toBitVec := by simp [setByte]

theorem Piece.has_still {c : Piece bits} {x y : Address bits} {v : Byte} (h : c.Has y) : (c.putByte x v).Has y := by
  simp only [Piece.Has, Piece.putByte]; split
  · nofun
  · exact h

/-- The boxes from w + o on, s of them, are there. -/
def Boxes (c : Piece bits) (w : Word) (o s : Nat) : Prop := bits ≤ 64 ∧ w.toNat + o + s ≤ 2 ^ bits ∧ ∀ k, k < s → c.Has (BitVec.ofNat bits (w.toNat + (o + k)))
theorem Boxes.at_ {c : Piece bits} {w : Word} {o s : Nat} (h : Boxes c w o s) (k : Nat) (hk : k < s) :
    bits ≤ 64 ∧ w.toNat + (o + k) < 2 ^ bits ∧ c.Has (BitVec.ofNat bits (w.toNat + (o + k))) := ⟨h.1, by have := h.2.1; omega, h.2.2 k hk⟩
theorem Boxes.still {c : Piece bits} {w : Word} {o s : Nat} {x : Address bits} {v : Byte} (h : Boxes c w o s) : Boxes (c.putByte x v) w o s := ⟨h.1, h.2.1, fun k hk => Piece.has_still (h.2.2 k hk)⟩

/-- Two boxes get a number of two bytes, the lowest byte first. A chip here only stores one box or eight, so that's one after the other.

**Math:** p becomes p[w + o ↦ x mod 256, w + o + 1 ↦ ⌊x / 256⌋] -/
def Pool.setTwo (p : Pool bits) (w : Word) (o : Nat) (x : UInt16) (h : Boxes p.bytes.out w o 2) : Pool bits :=
  let p₁ := p.setByte w (o + 0) x.toUInt8Wrapping (h.at_ 0 (by decide))
  p₁.setByte w (o + 1) (x >>> 8).toUInt8Wrapping ((show Boxes p₁.bytes.out w o 2 by rw [Pool.setByte_out]; exact h.still).at_ 1 (by decide))

/-- Four boxes get a number of four bytes, the lowest byte first.

**Math:** p becomes p[w + o + k ↦ ⌊x / 2⁸ᵏ⌋ mod 256, for k = 0 … 3] -/
def Pool.setFour (p : Pool bits) (w : Word) (o : Nat) (x : UInt32) (h : Boxes p.bytes.out w o 4) : Pool bits :=
  let p₁ := p.setByte w (o + 0) x.toUInt8Wrapping (h.at_ 0 (by decide))
  have h₁ : Boxes p₁.bytes.out w o 4 := by rw [Pool.setByte_out]; exact h.still
  let p₂ := p₁.setByte w (o + 1) (x >>> 8).toUInt8Wrapping (h₁.at_ 1 (by decide))
  have h₂ : Boxes p₂.bytes.out w o 4 := by rw [Pool.setByte_out]; exact h₁.still
  let p₃ := p₂.setByte w (o + 2) (x >>> 16).toUInt8Wrapping (h₂.at_ 2 (by decide))
  have h₃ : Boxes p₃.bytes.out w o 4 := by rw [Pool.setByte_out]; exact h₂.still
  p₃.setByte w (o + 3) (x >>> 24).toUInt8 (h₃.at_ 3 (by decide))

/-- What goes into one place of a new cell. -/
inductive Field where
  | link (w : Word) (m : Erased Made)
  | eight (x : UInt64)
  | special (k : Special) (x : UInt64)
  | one (x : UInt8)
  | two (x : UInt16)
  | four (x : UInt32)

namespace Field
/-- What the cell will have there. -/
def part : Field → Part Word
  | link w _ => .linked w
  | eight x => .inside 8 x.toNat
  | special k x => .special k x.toNat
  | one x => .inside 1 x.toNat
  | two x => .inside 2 x.toNat
  | four x => .inside 4 x.toNat
/-- What that part of the value is. For a `USize` or a `Float` it's the number that the bits stand for. -/
noncomputable def made : Field → Part Made
  | link _ m => .linked m.out
  | eight x => .inside 8 x.toNat
  | special k x => .special k (k.reads x).toNat
  | one x => .inside 1 x.toNat
  | two x => .inside 2 x.toNat
  | four x => .inside 4 x.toNat
def kind : Field → Kind
  | link .. => .linked
  | eight _ => .inside 8
  | special k _ => .special k
  | one _ => .inside 1
  | two _ => .inside 2
  | four _ => .inside 4
def word : Field → Word
  | link w _ => w
  | special _ x => x.toBitVec
  | _ => 0
/-- Who holds what goes in. -/
noncomputable def holds : Field → List Holder
  | link w m => [.value w m.out]
  | _ => []
theorem part_kind (f : Field) : f.part.kind = f.kind := by cases f <;> rfl
theorem made_kind (f : Field) : f.made.kind = f.kind := by cases f <;> rfl
theorem small {s : Nat} (f : Field) (h : f.kind = .inside s) : s ≤ 8 := by cases f <;> cases h <;> decide
end Field

/-- Boxes o to o + s − 1 of a cell say the number v. -/
def Wrote (c : Piece bits) (a : Word) (t : Nat × Nat × Nat) : Prop := ∀ k, k < t.2.1 → c (BitVec.ofNat bits (a.toNat + (t.1 + k))) = some (BitVec.ofNat 8 (t.2.2 / 2 ^ (8 * k)))

/-- **An empty cell in your hand**, with some things written in it by now. -/
structure Filling (C : Counts L) (desk : Word) (c : Piece bits) (a : Word) (n : Nat) (ts : List (Nat × Nat × Nat)) (l : Nat) (R : List Holder) : Prop where
  fine  : Fine C desk c (.room a n :: R)
  there : a ≠ 0
  wrote : ∀ t ∈ ts, t.1 + t.2.1 ≤ n ∧ Wrote c a t
  left  : c.left desk = l

namespace Filling
variable {ts : List (Nat × Nat × Nat)} {l off : Nat} {p : Pool bits}

theorem room (h : Filling C desk c a n ts l R) : bits ≤ 64 ∧ a.toNat + n < 2 ^ bits ∧ ∀ y, Tile.Has (a.toNat, n) y → c.Has y := by
  obtain ⟨_, _, _, _, g, _⟩ := h.fine
  rw [rooms_cons h.there] at g
  exact ⟨g.narrow, (g.room_in (.head _)).2.2.2, fun y hy => g.room_has (.head _) hy⟩

/-- Whatever changes in the cell, everybody else is fine. -/
theorem change (h : Filling C desk c a n ts l R) (same : ∀ y, ¬ Tile.Has (a.toNat, n) y → d y = c y) (has : ∀ y, d.Has y ↔ c.Has y) :
    Fine C desk d (.room a n :: R) ∧ d.left desk = l := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h.fine
  rw [rooms_cons h.there] at g
  have g' := g.scribble (.head _) same has
  exact ⟨⟨M, free, lo, hi, by rw [rooms_cons h.there]; exact g', r, v⟩, g'.left.trans (g.left.symm.trans h.left)⟩

theorem byte_of {x : Word} {k : Nat} (_ : k < 8) : BitVec.ofNat 8 (x.toNat / 2 ^ (8 * k)) = x.extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem eight (h : Filling C desk c a n ts l R) (v : Word) (fits : off + 8 ≤ n) (apart : ∀ t ∈ ts, t.1 + t.2.1 ≤ off ∨ off + 8 ≤ t.1) :
    Filling C desk (c.putNum (BitVec.ofNat bits (a.toNat + off)) v) a n ((off, 8, v.toNat) :: ts) l R := by
  obtain ⟨narrow, top, has⟩ := h.room
  have k := h.change (d := c.putNum (BitVec.ofNat bits (a.toNat + off)) v) (fun y hy => Piece.putNum_other (by omega) fun e => hy (by simp only [Tile.Has] at *; omega))
    (Piece.has_putNum (by omega) fun y hy => has y (by simp only [Tile.Has] at *; omega))
  refine ⟨k.1, h.there, fun t ht => ?_, k.2⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · refine ⟨fits, fun k hk => ?_⟩
    have := Piece.num_byte (c := c.putNum (BitVec.ofNat bits (a.toNat + off)) v) (n := a.toNat + off) (by omega) (fun y hy => (Piece.has_putNum (by omega) (fun y hy => has y (by simp only [Tile.Has] at *; omega)) y).2 (has y (by simp only [Tile.Has] at *; omega))) hk
    rw [Piece.num_putNum _ (by omega), Nat.add_assoc] at this
    rw [this, byte_of hk]
  · obtain ⟨le, w⟩ := h.wrote t ht
    have := apart t ht
    exact ⟨le, fun k hk => (Piece.putNum_other (by omega) (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)).trans (w k hk)⟩

theorem one (h : Filling C desk c a n ts l R) (v : UInt8) (fits : off + 1 ≤ n) (apart : ∀ t ∈ ts, t.1 + t.2.1 ≤ off ∨ off + 1 ≤ t.1) :
    Filling C desk (c.putByte (BitVec.ofNat bits (a.toNat + off)) v.toBitVec) a n ((off, 1, v.toNat) :: ts) l R := by
  obtain ⟨narrow, top, has⟩ := h.room
  have own : c.Has (BitVec.ofNat bits (a.toNat + off)) := has _ (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)
  have k := h.change (d := c.putByte (BitVec.ofNat bits (a.toNat + off)) v.toBitVec) (fun y hy => Piece.putByte_other (by omega) fun e => hy (by simp only [Tile.Has] at *; omega))
    (fun y => by
      by_cases e : y = BitVec.ofNat bits (a.toNat + off)
      · subst e; exact ⟨fun _ => own, fun _ => by simp [Piece.Has, Piece.putByte]⟩
      · simp only [Piece.Has, Piece.putByte]; rw [ite_eq_right e])
  refine ⟨k.1, h.there, fun t ht => ?_, k.2⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · refine ⟨fits, fun k hk => ?_⟩
    obtain rfl : k = 0 := by simp only at hk; omega
    rw [Nat.add_zero, Piece.putByte, ite_eq_left rfl]
    exact congrArg some (BitVec.eq_of_toNat_eq (by simp))
  · obtain ⟨le, w⟩ := h.wrote t ht
    have := apart t ht
    exact ⟨le, fun k hk => (Piece.putByte_other (by omega) (by rw [Address.ofNat_small (by omega)]; omega)).trans (w k hk)⟩

/-- **Bytes that got written one after the other** are one number, if each of them is the right one.

**Math:** if box off + k says ⌊v / 2⁸ᵏ⌋ mod 256 for every k < s, then the s boxes from off on say v -/
theorem join {ts' : List (Nat × Nat × Nat)} {s v : Nat} (h : Filling C desk c a n ts' l R) (old : ∀ t ∈ ts, t ∈ ts') (fits : off + s ≤ n)
    (all : ∀ k, k < s → ∃ b, (off + k, 1, b) ∈ ts' ∧ b = v / 2 ^ (8 * k) % 256) : Filling C desk c a n ((off, s, v) :: ts) l R := by
  refine ⟨h.fine, h.there, fun t ht => ?_, h.left⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · refine ⟨fits, fun k hk => ?_⟩
    obtain ⟨b, mem, is⟩ := all k hk
    have w := (h.wrote _ mem).2 0 Nat.one_pos
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at w
    rw [w, is]; exact congrArg some (BitVec.eq_of_toNat_eq (by simp))
  · exact h.wrote t (old t ht)

theorem two (h : Filling C desk p.bytes.out a n ts l R) (x : UInt16) (can) (fits : off + 2 ≤ n) (apart : ∀ t ∈ ts, t.1 + t.2.1 ≤ off ∨ off + 2 ≤ t.1) :
    Filling C desk (p.setTwo a off x can).bytes.out a n ((off, 2, x.toNat) :: ts) l R := by
  simp only [Pool.setTwo, Pool.setByte_out]
  have h₁ := h.one (off := off + 0) x.toUInt8Wrapping (by omega) fun t ht => by have := apart t ht; omega
  have h₂ := h₁.one (off := off + 1) (x >>> 8).toUInt8Wrapping (by omega) fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    · have := apart t ht; omega
  refine h₂.join (fun t ht => .tail _ (.tail _ ht)) fits fun k hk => ?_
  match k, hk with
  | 0, _ => exact ⟨_, .tail _ (.head _), by simp⟩
  | 1, _ => exact ⟨_, .head _, by simp [Nat.shiftRight_eq_div_pow]⟩

theorem four (h : Filling C desk p.bytes.out a n ts l R) (x : UInt32) (can) (fits : off + 4 ≤ n) (apart : ∀ t ∈ ts, t.1 + t.2.1 ≤ off ∨ off + 4 ≤ t.1) :
    Filling C desk (p.setFour a off x can).bytes.out a n ((off, 4, x.toNat) :: ts) l R := by
  simp only [Pool.setFour, Pool.setByte_out]
  have h₁ := h.one (off := off + 0) x.toUInt8Wrapping (by omega) fun t ht => by have := apart t ht; omega
  have h₂ := h₁.one (off := off + 1) (x >>> 8).toUInt8Wrapping (by omega) fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    · have := apart t ht; omega
  have h₃ := h₂.one (off := off + 2) (x >>> 16).toUInt8Wrapping (by omega) fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    · have := apart t ht; omega
  have h₄ := h₃.one (off := off + 3) (x >>> 24).toUInt8 (by omega) fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .inl (by simp)
    · have := apart t ht; omega
  refine h₄.join (fun t ht => .tail _ (.tail _ (.tail _ (.tail _ ht)))) fits fun k hk => ?_
  match k, hk with
  | 0, _ => exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by simp⟩
  | 1, _ => exact ⟨_, .tail _ (.tail _ (.head _)), by simp [Nat.shiftRight_eq_div_pow]⟩
  | 2, _ => exact ⟨_, .tail _ (.head _), by simp [Nat.shiftRight_eq_div_pow]⟩
  | 3, _ => exact ⟨_, .head _, by simp [Nat.shiftRight_eq_div_pow]⟩

end Filling

/-- **Bytes that are right one by one** are the bytes of the cell. -/
theorem Layout.bytes_of (L : Layout) (a : Address bits) (o : Cell) (tag : c (a + BitVec.ofNat bits L.tagAt) = some (BitVec.ofNat 8 o.tag))
    (parts : ∀ i p, o.parts[i]? = some p → ∀ k, k < p.kind.size → c (a + BitVec.ofNat bits (L.partAt (o.parts.map Part.kind) i + k)) = some (BitVec.ofNat 8 (p.number / 2 ^ (8 * k)))) :
    (L.bytes a o).PartOf c := by
  intro x v hv
  have at_ (n : Nat) (h : (x - a).toNat = n) : x = a + BitVec.ofNat bits n := by
    subst h; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  simp only [Layout.bytes] at hv
  split at hv <;> rename_i e
  · rw [at_ _ e, tag]; exact hv
  · obtain ⟨⟨p, i⟩, m, e⟩ := List.exists_of_findSome?_eq_some hv
    have m := List.mem_zipIdx_iff_getElem?.1 m
    simp only at e; split at e <;> rename_i r
    · rw [at_ (L.partAt (o.parts.map Part.kind) i + ((x - a).toNat - L.partAt (o.parts.map Part.kind) i)) (by omega), parts i p m _ (by omega)]; exact e
    · cases e

/-- Where field `i` goes, how many boxes it takes, and what it says there. -/
def placeOf (L : Layout) (ks : List Kind) (i : Nat) (f : Field) : Nat × Nat × Nat := (L.partAt ks i, f.kind.size, f.part.number)

/-- **What's true after `j` fields.** -/
def Filled (C : Counts L) (desk : Word) (c : Piece bits) (a : Word) (n : Nat) (all : List Field) (j : Nat) (l : Nat) (R : List Holder) : Prop :=
  ∃ ts, Filling C desk c a n ts l R ∧ (∀ i f, all[i]? = some f → i < j → placeOf L (all.map Field.kind) i f ∈ ts) ∧
    ∀ t ∈ ts, ∃ i f, i < j ∧ all[i]? = some f ∧ t = placeOf L (all.map Field.kind) i f

namespace Filled
variable {all fs : List Field} {f : Field} {j l : Nat} {p : Pool bits}

theorem kind_at {i : Nat} (h : all[i]? = some f) : (all.map Field.kind)[i]? = some f.kind := by rw [List.getElem?_map, h]; rfl

theorem off {ts : List (Nat × Nat × Nat)} (h : ∀ t ∈ ts, ∃ i f, i < j ∧ all[i]? = some f ∧ t = placeOf L (all.map Field.kind) i f) (e : all[j]? = some f) :
    ∀ t ∈ ts, t.1 + t.2.1 ≤ L.partAt (all.map Field.kind) j ∨ L.partAt (all.map Field.kind) j + f.kind.size ≤ t.1 := by
  intro t ht
  obtain ⟨i, g, lt, a, rfl⟩ := h t ht
  exact L.parts_apart _ i j _ _ (by omega) (kind_at a) (kind_at e)

theorem more {c' : Piece bits} (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (k : ∀ ts, Filling C desk c a n ts l R →
    (∀ t ∈ ts, t.1 + t.2.1 ≤ L.partAt (all.map Field.kind) j ∨ L.partAt (all.map Field.kind) j + f.kind.size ≤ t.1) → Filling C desk c' a n (placeOf L (all.map Field.kind) j f :: ts) l R) :
    Filled C desk c' a n all (j + 1) l R := by
  obtain ⟨ts, x, y, z⟩ := h
  refine ⟨_, k ts x (off z e), fun i g hg hi => ?_, fun t ht => ?_⟩
  · by_cases ij : i = j
    · subst ij; rw [e] at hg; cases hg; exact .head _
    · exact .tail _ (y i g hg (by omega))
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨j, f, Nat.lt_succ_self _, e, rfl⟩
    · obtain ⟨i, g, lt, a, b⟩ := z t ht; exact ⟨i, g, by omega, a, b⟩

theorem can (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (fits : L.size (all.map Field.kind) ≤ n) (eight : f.kind.size = 8) : Can c a (L.partAt (all.map Field.kind) j) := by
  obtain ⟨ts, x, -⟩ := h
  have := L.part_inside _ j _ (kind_at e)
  exact x.fine.can_room x.there (by omega)
theorem can_one (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (fits : L.size (all.map Field.kind) ≤ n) (one : f.kind.size = 1) :
    bits ≤ 64 ∧ a.toNat + L.partAt (all.map Field.kind) j < 2 ^ bits ∧ c.Has (BitVec.ofNat bits (a.toNat + L.partAt (all.map Field.kind) j)) := by
  obtain ⟨ts, x, -⟩ := h
  have := L.part_inside _ j _ (kind_at e)
  have r := x.room
  exact ⟨r.1, by omega, r.2.2 _ (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)⟩

theorem set (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (fits : L.size (all.map Field.kind) ≤ n) (eight : f.kind.size = 8) {v : Word} (is : v.toNat = f.part.number) :
    Filled C desk (c.putNum (BitVec.ofNat bits (a.toNat + L.partAt (all.map Field.kind) j)) v) a n all (j + 1) l R := h.more e fun ts x off => by
  have := L.part_inside _ j _ (kind_at e)
  rw [placeOf, ← is, eight]; rw [eight] at off
  exact x.eight v (by omega) off
theorem setOne (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (fits : L.size (all.map Field.kind) ≤ n) (one : f.kind.size = 1) {v : UInt8} (is : v.toNat = f.part.number) :
    Filled C desk (c.putByte (BitVec.ofNat bits (a.toNat + L.partAt (all.map Field.kind) j)) v.toBitVec) a n all (j + 1) l R := h.more e fun ts x off => by
  have := L.part_inside _ j _ (kind_at e)
  rw [placeOf, ← is, one]; rw [one] at off
  exact x.one v (by omega) off

theorem can_all {s : Nat} (h : Filled C desk c a n all j l R) (e : all[j]? = some f) (fits : L.size (all.map Field.kind) ≤ n) (is : f.kind.size = s) :
    Boxes c a (L.partAt (all.map Field.kind) j) s := by
  obtain ⟨ts, x, -⟩ := h
  have := L.part_inside _ j _ (kind_at e)
  have r := x.room
  exact ⟨r.1, by omega, fun k hk => r.2.2 _ (by simp only [Tile.Has]; rw [Address.ofNat_small (by omega)]; omega)⟩
theorem setTwo {x : UInt16} (h : Filled C desk p.bytes.out a n all j l R) (e : all[j]? = some (.two x)) (fits : L.size (all.map Field.kind) ≤ n) (can) :
    Filled C desk (p.setTwo a (L.partAt (all.map Field.kind) j) x can).bytes.out a n all (j + 1) l R := h.more e fun _ y off => by
  have := L.part_inside _ j _ (kind_at e)
  exact y.two x can (Nat.le_trans this fits) off
theorem setFour {x : UInt32} (h : Filled C desk p.bytes.out a n all j l R) (e : all[j]? = some (.four x)) (fits : L.size (all.map Field.kind) ≤ n) (can) :
    Filled C desk (p.setFour a (L.partAt (all.map Field.kind) j) x can).bytes.out a n all (j + 1) l R := h.more e fun _ y off => by
  have := L.part_inside _ j _ (kind_at e)
  exact y.four x can (Nat.le_trans this fits) off

end Filled

theorem drop_head {all fs : List Field} {f : Field} {j : Nat} (h : all.drop j = f :: fs) : all[j]? = some f ∧ all.drop (j + 1) = fs :=
  ⟨by have := congrArg (·[0]?) h; simpa using this, by rw [← List.drop_drop, h]; rfl⟩

/-- **Write all fields**, from number `j` on. -/
def Pool.fill (C : Counts L) (desk a : Word) (n : Nat) (all : List Field) (l : Erased Nat) (R : Erased (List Holder)) : (fs : List Field) → (j : Nat) → (P : Pool bits) →
    Filled C desk P.bytes.out a n all j l.out R.out ∧ all.drop j = fs ∧ L.size (all.map Field.kind) ≤ n → {P' : Pool bits // Filled C desk P'.bytes.out a n all all.length l.out R.out}
  | [], j, P, h => ⟨P, by
    obtain ⟨⟨ts, x, y, z⟩, e, -⟩ := h
    have := List.drop_eq_nil_iff.1 e
    exact ⟨ts, x, fun i f hf _ => y i f hf (by have := (List.getElem?_eq_some_iff.1 hf).1; omega), fun t ht => let ⟨i, f, _, b, c⟩ := z t ht; ⟨i, f, (List.getElem?_eq_some_iff.1 b).1, b, c⟩⟩⟩
  | .link w m :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.set a (L.partAt (all.map Field.kind) j) w (h.1.can e.1 h.2.2 rfl)) ⟨by rw [Pool.set_out]; exact h.1.set e.1 h.2.2 rfl rfl, e.2, h.2.2⟩
  | .eight x :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.set a (L.partAt (all.map Field.kind) j) x.toBitVec (h.1.can e.1 h.2.2 rfl)) ⟨by rw [Pool.set_out]; exact h.1.set e.1 h.2.2 rfl rfl, e.2, h.2.2⟩
  | .special k x :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.set a (L.partAt (all.map Field.kind) j) x.toBitVec (h.1.can e.1 h.2.2 rfl)) ⟨by rw [Pool.set_out]; exact h.1.set e.1 h.2.2 rfl rfl, e.2, h.2.2⟩
  | .one x :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.setByte a (L.partAt (all.map Field.kind) j) x (h.1.can_one e.1 h.2.2 rfl)) ⟨by rw [Pool.setByte_out]; exact h.1.setOne e.1 h.2.2 rfl rfl, e.2, h.2.2⟩
  | .two x :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.setTwo a (L.partAt (all.map Field.kind) j) x (h.1.can_all e.1 h.2.2 rfl)) ⟨h.1.setTwo e.1 h.2.2 _, e.2, h.2.2⟩
  | .four x :: fs, j, P, h =>
    have e := drop_head h.2.1
    fill C desk a n all l R fs (j + 1) (P.setFour a (L.partAt (all.map Field.kind) j) x (h.1.can_all e.1 h.2.2 rfl)) ⟨h.1.setFour e.1 h.2.2 _, e.2, h.2.2⟩

/-! ## A new cell -/

/-- Do the constructor's number and the sizes fit in the head of a cell with such parts? -/
def Counts.fits (C : Counts L) (i : Nat) (ks : List Kind) : Bool :=
  !ks.isEmpty && i < 2 ^ C.tag.width && ks.count .linked < 2 ^ C.links.width && L.room ks < 2 ^ C.size.width && 1 < 2 ^ C.count.width && L.room ks < cellTop && i != C.refTag

/-- The head of a new cell: one holder. -/
def Counts.newHead (C : Counts L) (i : Nat) (ks : List Kind) : Word := C.head i (ks.count .linked) (L.room ks) 1

theorem holds_words (fs : List Field) : (fs.flatMap Field.holds).flatMap Holder.words = (fs.map Field.part).filterMap Part.link? ∧ (fs.flatMap Field.holds).flatMap Holder.rooms = [] := by
  induction fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, ih.1, ih.2, List.map_cons, List.filterMap_cons]
    cases f <;> exact ⟨rfl, rfl⟩

theorem links_count (fs : List Field) : ((fs.map Field.part).filterMap Part.link?).length = (fs.map Field.kind).count .linked := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.filterMap_cons, List.map_cons, List.count_cons, ← ih]
    cases f <;> rfl

theorem fields_linked (fs : List Field) : fs.map Field.part = linkedTo (fun j => (fs[j]?.map Field.word).getD 0) (fs.map Field.made) := by
  apply List.ext_getElem?; intro j
  rw [linkedTo_at, List.getElem?_map, List.getElem?_map]
  cases h : fs[j]? with
  | none => rfl
  | some f => cases f <;> simp [Field.part, Field.made, Field.word]

/-- An empty block with the right things in it is a new value. If it's a reference, then what's known about the references changes too: that's `R'`. -/
theorem Fine.close_any {o : Obj} {m : Made} {H : List Holder} (h : Fine C desk c (.room o.at_ (o.room L) :: (H ++ R))) (ne : o.at_ ≠ 0) (words : H.flatMap Holder.words = o.links) (none_ : H.flatMap Holder.rooms = [])
    (one : o.count = some 1) (shown : Shown C c o) (is : ∀ M, (∀ w m, .value w m ∈ H → Is L M w m) → Is L (o :: M) o.at_ m) {R' : List Holder} (words' : R'.flatMap Holder.words = R.flatMap Holder.words)
    (rooms' : R'.flatMap Holder.rooms = R.flatMap Holder.rooms) (vals' : ∀ w m, .value w m ∈ R' → .value w m ∈ R) (notes' : ∀ s, .word s ∈ R'.flatMap Holder.notes → .word s ∈ R.flatMap Holder.notes)
    (goods' : ∀ K n, .forGood K n ∈ R'.flatMap Holder.notes → .forGood K n ∈ R.flatMap Holder.notes) (once : Note.Once ((H ++ R).flatMap Holder.notes) → Note.Once (R'.flatMap Holder.notes))
    (ok : ∀ M, (∀ w m, .value w m ∈ H → Is L M w m) → (∀ S, .store S ∈ R.flatMap Holder.notes → Agrees L M S) → ∀ S, .store S ∈ R'.flatMap Holder.notes → Agrees L (o :: M) S)
    (known : o.form.isRef = true ∨ Note.Refs ((H ++ R).flatMap Holder.notes) → Note.Refs (R'.flatMap Holder.notes)) : Fine C desk c (.value o.at_ m :: R') := by
  obtain ⟨M, free, lo, hi, g, r, vals⟩ := h
  rw [rooms_cons ne, List.flatMap_append, none_, List.nil_append] at g
  have r : Right L M (o.links ++ R.flatMap Holder.words) := by
    have r : Right L M ((H ++ R).flatMap Holder.words) := r
    rwa [List.flatMap_append, words] at r
  have even : L.real o.at_ := C.real_even _ (g.room_in (.head _)).2.1
  have new : o.at_ ∉ M.map Obj.at_ := fun e => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 e
    obtain ⟨-, -, -, -, -, rm, -⟩ := Good.apart_iff.1 g.tiled.apart
    have := rm _ (.head _) p hp
    simp only [Tile.Apart, Obj.tile] at this
    rw [e] at this
    have := (g.shown p hp).size.spot; have := shown.size.spot
    omega
  have hs := fun w m e => vals w m (.tail _ (List.mem_append_left _ e))
  have v : Is L (o :: M) o.at_ m := is M hs
  have more {s : Note} (h : s ∈ R.flatMap Holder.notes) : s ∈ (H ++ R).flatMap Holder.notes := by rw [List.flatMap_append]; exact List.mem_append_right _ h
  refine ⟨o :: M, free, lo, hi, ?_, ?_, fun x n k => ?_⟩
  · show Good C desk c (o :: M) free (R'.flatMap Holder.rooms) lo hi (R'.flatMap Holder.notes)
    rw [rooms']; exact g.made_any (fun s h => more (notes' s h)) (once g.one) shown (ok M hs fun S h => g.noted _ (more h)) (fun K n h => ⟨more (goods' K n h), fun e => by rw [one] at e; cases e⟩) known
  · show Right L (o :: M) (o.at_ :: R'.flatMap Holder.words)
    rw [words']; exact r.made one new even v
  rcases List.mem_cons.1 k with e | k
  · cases e; exact v
  · exact (vals x n (.tail _ (List.mem_append_right _ (vals' x n k)))).grow (.tail o)

/-- **An empty block with the right things in it is a new value.** You hand in everything that it links to, and get the one share of the whole. -/
theorem Fine.close {o : Obj} {m : Made} {H : List Holder} (h : Fine C desk c (.room o.at_ (o.room L) :: (H ++ R))) (ne : o.at_ ≠ 0) (words : H.flatMap Holder.words = o.links) (none_ : H.flatMap Holder.rooms = [])
    (quiet : H.flatMap Holder.notes = []) (one : o.count = some 1) (shown : Shown C c o) (plain : o.form.isRef = false) (is : ∀ M, (∀ w m, .value w m ∈ H → Is L M w m) → Is L (o :: M) o.at_ m) : Fine C desk c (.value o.at_ m :: R) :=
  h.close_any ne words none_ one shown is rfl rfl (fun _ _ h => h) (fun _ h => h) (fun _ _ h => h) (fun o => (List.flatMap_append ▸ o).right) (fun _ _ a S h => (a S h).more plain) fun h =>
    h.elim (fun r => by rw [plain] at r; cases r) fun k => by rwa [List.flatMap_append, quiet, List.nil_append] at k

/-- **A new cell.** All fields are written, and now the head. You hand in what goes in, and get the whole. -/
theorem Filled.finish {all : List Field} {i l : Nat} {m : Made} (h : Filled C desk c a (L.room (all.map Field.kind)) all all.length l (all.flatMap Field.holds ++ R)) (ok : C.fits i (all.map Field.kind) = true)
    (is : ∀ M, (∀ (j : Nat) (w : Word) (m : Erased Made), all[j]? = some (.link w m) → Is L M w m.out) → Is L (⟨a, i, some 1, all.map Field.part, .cell⟩ :: M) a m) :
    Fine C desk (c.putNum (BitVec.ofNat bits (a.toNat + C.headAt)) (C.newHead i (all.map Field.kind))) (.value a m :: R) ∧
      (c.putNum (BitVec.ofNat bits (a.toNat + C.headAt)) (C.newHead i (all.map Field.kind))).left desk = l := by
  obtain ⟨ts, x, y, z⟩ := h
  simp only [Counts.fits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨some_, tag⟩, links⟩, size⟩, count⟩, top⟩, noRef⟩ := ok
  have noRef : i ≠ C.refTag := by simpa using noRef
  have hin := C.head_inside (all.map Field.kind); have hle := L.size_le_room (all.map Field.kind)
  have w := x.eight (off := C.headAt) (C.newHead i (all.map Field.kind)) (by omega) fun t ht => by
    obtain ⟨j, f, _, e, rfl⟩ := z t ht
    exact (C.head_apart _ j _ (Filled.kind_at e)).symm
  obtain ⟨narrow, roomy, has⟩ := w.room
  let o : Obj := ⟨a, i, some 1, all.map Field.part, .cell⟩
  have form : o.form = .cell := rfl
  have kinds : o.kinds = all.map Field.kind := by simp only [Obj.kinds, o, List.map_map]; exact List.map_congr_left fun f _ => f.part_kind
  have fit : C.Fit o.tag o.links.length (L.room o.kinds) (o.count.getD 0) := by rw [kinds]; exact ⟨tag, by simp only [Obj.links, o, links_count]; exact links, size, count⟩
  have hd := (w.wrote _ (.head _)).2
  have num : (c.putNum (BitVec.ofNat bits (a.toNat + C.headAt)) (C.newHead i (all.map Field.kind))).num (a.toNat + C.headAt) = C.newHead i (all.map Field.kind) := Piece.num_putNum _ (by omega) _
  have a_at (k : Nat) (hk : a.toNat + k < 2 ^ bits) := box_at (w := a) (o := k) narrow hk
  have tagin := L.tag_inside (all.map Field.kind)
  have shown : Shown C (c.putNum (BitVec.ofNat bits (a.toNat + C.headAt)) (C.newHead i (all.map Field.kind))) o := by
    have room : L.room o.kinds % 8 = 0 ∧ 16 ≤ L.room o.kinds := by simp only [Layout.room]; omega
    refine ⟨?_, (show _ ∧ _ from ⟨?_, by simpa [o] using some_, fun s hs => ?_, by rw [kinds]; exact top, noRef⟩), by rw [Obj.marks_cell C form, Obj.room_cell form]; exact fit, ?_, .inl ⟨by rw [Obj.room_cell form]; exact room.1, by rw [Obj.room_cell form]; exact room.2, by rw [Obj.room_cell form, kinds]; exact top⟩, by rw [Obj.room_cell form, kinds]; omega⟩
    · rw [Obj.marks_cell C form, Obj.room_cell form, kinds]; simp only [o, Obj.links, links_count]; exact num
    · refine L.bytes_of _ _ ?_ fun j p hp k hk => ?_
      · obtain ⟨t8, _, _, te⟩ := C.tag_box
        rw [a_at _ (by omega), te]
        have := hd C.tagBox t8
        rw [this, Filling.byte_of t8]
        have ht := Counts.head_tag fit
        rw [show C.newHead i (all.map Field.kind) = C.head o.tag o.links.length (L.room o.kinds) (o.count.getD 0) by rw [kinds]; simp only [o, Obj.links, links_count]; rfl, ht]
      · have ks : (⟨o.tag, o.parts⟩ : Cell).parts.map Part.kind = all.map Field.kind := kinds
        rw [ks]
        simp only [o, List.getElem?_map] at hp
        cases e : all[j]? with
        | none => rw [e] at hp; cases hp
        | some f =>
          rw [e] at hp; cases hp
          rw [Field.part_kind] at hk
          have ins := L.part_inside _ j _ (Filled.kind_at e)
          rw [a_at _ (by omega)]
          exact (w.wrote _ (.tail _ (y j f e (List.getElem?_eq_some_iff.1 e).1))).2 k hk
    · rw [kinds] at hs
      obtain ⟨f, _, e⟩ := List.mem_map.1 hs
      exact f.small e
    · rintro _ ⟨⟩; exact C.most_pos
  obtain ⟨hw, hr⟩ := holds_words all
  have hn : (all.flatMap Field.holds).flatMap Holder.notes = [] := by
    refine List.flatMap_eq_nil_iff.2 fun h k => ?_
    obtain ⟨f, -, k⟩ := List.mem_flatMap.1 k
    cases f with
    | link => cases List.mem_singleton.1 k; rfl
    | _ => cases k
  refine ⟨Fine.close (o := o) (H := all.flatMap Field.holds) (by rw [Obj.room_cell form, kinds]; exact w.fine) x.there hw hr hn rfl shown rfl fun M vals => is M fun j w m e => ?_, w.left⟩
  exact vals w m.out (List.mem_flatMap.2 ⟨_, List.mem_iff_getElem?.2 ⟨j, e⟩, .head _⟩)

/-- The cell of a constructor stands for the value. -/
theorem is_cell {all : List Field} {i : Nat} (some_ : all ≠ []) (M : List Obj) (h : ∀ (j : Nat) (w : Word) (m : Erased Made), all[j]? = some (.link w m) → Is L M w m.out) :
    Is L (⟨a, i, some 1, all.map Field.part, .cell⟩ :: M) a (.cell i (all.map Field.made)) := by
  refine .cell _ (.head _) (by simpa using some_) rfl rfl rfl _ (fields_linked all) (fun j m e => ?_) fun j s n e => ?_
  all_goals
    rw [List.getElem?_map] at e
    cases k : all[j]? with
    | none => rw [k] at e; cases e
    | some f =>
      rw [k] at e
      cases f <;> cases e
      first | exact (h j _ _ k).grow (.tail _) | rfl

/-- A number with a cell of its own. -/
theorem is_box {x : UInt64} (alone : L.alone 8 = none) (M : List Obj) : Is L (⟨a, 0, some 1, [Field.eight x].map Field.part, .cell⟩ :: M) a (.number 8 x.toNat) := .boxed _ (.head _) alone rfl rfl rfl rfl

theorem Filled.same {all : List Field} {j l : Nat} (h : Filled C desk c a n all j l R) (e : R = R') : Filled C desk c a n all j l R' := e ▸ h

/-- **Make a cell**, in the empty cell `a`. Its head is worked out already. -/
def Pool.cell (C : Counts L) (desk a : Word) (i : Nat) (all : List Field) (head : Word) (m : Erased Made) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : head = C.newHead i (all.map Field.kind) ∧ Fine C desk P.bytes.out (.room a (L.room (all.map Field.kind)) :: (all.flatMap Field.holds ++ R.out)) ∧ a ≠ 0 ∧ C.fits i (all.map Field.kind) = true ∧ P.bytes.out.left desk = l.out ∧
      ∀ M, (∀ (j : Nat) (w : Word) (m : Erased Made), all[j]? = some (.link w m) → Is L M w m.out) → Is L (⟨a, i, some 1, all.map Field.part, .cell⟩ :: M) a m.out) :
    {P' : Pool bits // Took C desk l.out (.value a m.out :: R.out) P'} :=
  have in_ := L.size_le_room (all.map Field.kind)
  have hd := h.1
  have h := h.2
  let P₁ := P.fill C desk a (L.room (all.map Field.kind)) all l (.mk (all.flatMap Field.holds ++ R.out)) all 0
    ⟨⟨[], ⟨h.1.ghost, h.2.1, nofun, h.2.2.2.1⟩, fun _ _ _ h => absurd h (Nat.not_lt_zero _), nofun⟩, rfl, in_⟩
  have f := P₁.2.same (Erased.out_mk _)
  ⟨P₁.1.set a C.headAt head (by
    obtain ⟨ts, x, -⟩ := f
    exact x.fine.can_room x.there (by have := C.head_inside (all.map Field.kind); omega)), by
    have k := f.finish h.2.2.1 h.2.2.2.2
    subst hd
    exact ⟨by rw [Pool.set_out]; exact k.1, by rw [Pool.set_out]; exact k.2⟩⟩

/-- **Make a cell** for constructor `i`. -/
def Pool.cellOf (C : Counts L) (desk a : Word) (i : Nat) (all : List Field) (head : Word) (ok : head = C.newHead i (all.map Field.kind) ∧ C.fits i (all.map Field.kind) = true)
    (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out (.room a (L.room (all.map Field.kind)) :: (all.flatMap Field.holds ++ R.out)) ∧ a ≠ 0 ∧ P.bytes.out.left desk = l.out) :
    {P' : Pool bits // Took C desk l.out (.value a (.cell i (all.map Field.made)) :: R.out) P'} :=
  let P' := P.cell C desk a i all head (.mk (.cell i (all.map Field.made))) l R ⟨ok.1, h.1, h.2.1, ok.2, h.2.2, by
    rw [Erased.out_mk]
    refine is_cell fun e => ?_
    have := ok.2; rw [e] at this; cases this⟩
  ⟨P'.1, P'.2.same rfl (by rw [Erased.out_mk])⟩

/-- **Make a cell** for a number of eight boxes that somebody links to. -/
def Pool.box (C : Counts L) (desk a : Word) (x : UInt64) (head : Word) (ok : head = C.newHead 0 [.inside 8] ∧ C.fits 0 [.inside 8] = true ∧ L.alone 8 = none)
    (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits) (h : Fine C desk P.bytes.out (.room a (L.room [.inside 8]) :: R.out) ∧ a ≠ 0 ∧ P.bytes.out.left desk = l.out) :
    {P' : Pool bits // Took C desk l.out (.value a (.number 8 x.toNat) :: R.out) P'} :=
  let P' := P.cell C desk a 0 [.eight x] head (.mk (.number 8 x.toNat)) l R ⟨ok.1, h.1, h.2.1, ok.2.1, h.2.2, by rw [Erased.out_mk]; exact fun M _ => is_box ok.2.2 M⟩
  ⟨P'.1, P'.2.same rfl (by rw [Erased.out_mk])⟩

/-- **Take a value apart** when there's no use for the empty cell: you get everything that it links to. -/
def split (C : Counts L) (desk w : Word) (n : Word) (m : Erased Made) (ws : Erased (List Word)) (l : Erased Nat) (R : Erased (List Holder)) (P : Pool bits)
    (h : Fine C desk P.bytes.out (.value w m.out :: R.out) ∧ L.real w ∧ ws.out = ((m.out.slots L).map fun s => P.bytes.out.num (w.toNat + s.1)) ∧ l.out ≤ P.bytes.out.left desk ∧
      n.toNat = m.out.room L ∧ n.toNat % 8 = 0 ∧ 16 ≤ n.toNat ∧ n.toNat < cellTop ∧ m.out.row = false ∧ Few C R.out (m.out.slots L).length) :
    {P' : Pool bits // Went C desk l.out (holders ws.out ((m.out.slots L).map (·.2)) ++ R.out) P'} :=
  have can := h.1.can_head h.2.1
  have size : IsSize n.toNat := small_size ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  have slot := slotOf_small h.2.2.2.2.2.2.2.1
  have row := h.2.2.2.2.2.2.2.2.1
  if one : C.count.get (P.get w C.headAt can) = 1 then
    have k := h.1.last h.2.1 (by rw [Pool.get_eq] at one; exact one) row
    have f : Fine C desk P.bytes.out (.room w n.toNat :: (holders ws.out ((m.out.slots L).map (·.2)) ++ R.out)) := by rw [h.2.2.2.2.1, h.2.2.1]; exact k.2
    let P' := P.give desk w n (f.can_room k.1 (by omega)) (f.can_desk (by have := size.spot; omega))
    ⟨P'.1, by
      have t := f.push k.1 size
      rw [slot] at t
      exact ⟨by rw [P'.2]; exact t.1, by rw [P'.2]; exact Nat.le_trans h.2.2.2.1 (Nat.le_of_eq t.2.symm)⟩⟩
  else unshare C desk w m ws l R P ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, row, h.2.2.2.2.2.2.2.2.2⟩

end LeanLean
