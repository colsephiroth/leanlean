import LeanLean.Runtime.Alloc.RowOwn

/-! # Layer 5: making and changing arrays

`push`, `set`, `pop` and `swap`, for a pool. Each one gets an array to itself first, and then it changes a few boxes. They have the same shape as the functions that the compiler writes, so those can call them like any
other function that makes values. -/

namespace LeanLean

variable {L : Layout} {C : Counts L} {desk : Word} {c d : Piece} {R R' : List Holder} {w a : Word} {m : Made} {n r : Nat} {ws : List Word} {ms : List Made}

attribute [local instance] lowestFirst

/-! ## Holders that change places -/

theorem holders_set {x : Word} {i : Nat} (h : i < ws.length) (len : ws.length = ms.length) : holders (ws.set i x) (ms.set i m) = (holders ws ms).set i (.value x m) := by
  have l : (holders ws ms).length = ws.length := by rw [holders, List.length_zipWith]; omega
  apply List.ext_getElem?; intro j
  rw [holders, List.getElem?_zipWith, List.getElem?_set, List.getElem?_set, List.getElem?_set, l]
  by_cases e : i = j
  · subst e; simp [h, len ▸ h]
  · simp only [e, ite_false]; rw [holders, List.getElem?_zipWith]

theorem set_perm {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x : α) : (x :: l).Perm (l[i] :: l.set i x) := by
  induction l generalizing i with
  | nil => cases h
  | cons y l ih =>
    cases i with
    | zero => exact List.Perm.swap ..
    | succ i =>
      have := ih (Nat.lt_of_succ_lt_succ h)
      simp only [List.getElem_cons_succ, List.set_cons_succ]
      exact (List.Perm.swap ..).trans ((this.cons y).trans (List.Perm.swap ..))

/-- One thing goes into the array, and what was there comes out. -/
theorem holders_change {x : Word} {i : Nat} (h : i < ws.length) (len : ws.length = ms.length) :
    (.value x m :: (holders ws ms ++ R)).Perm (.value ws[i] (ms[i]'(len ▸ h)) :: (holders (ws.set i x) (ms.set i m) ++ R)) := by
  have l : i < (holders ws ms).length := by rw [holders, List.length_zipWith]; omega
  have e : (holders ws ms)[i] = .value ws[i] (ms[i]'(len ▸ h)) := by simp only [holders, List.getElem_zipWith]
  rw [holders_set h len, ← e]; exact (set_perm l _).append_right R

theorem Fine.as {m' : Made} (h : Fine C desk c (.value w m :: R)) (e : m = m') : Fine C desk c (.value w m' :: R) := e ▸ h

/-! ## Changing an array that's taken apart -/

namespace OpenArray

/-- The boxes that a change can touch. -/
theorem spots (h : OpenArray C desk c a n ws ms R) : a.toNat + n < 2 ^ 64 ∧ C.headAt + 8 ≤ L.rows.linksAt ∧ L.rows.sizeAt + 8 ≤ L.rows.linksAt ∧ C.roomAt + 8 ≤ L.rows.linksAt ∧
    L.rows.linksAt + 8 * ws.length ≤ n := by
  have f := C.row_first.1; exact ⟨h.in_.below, f.1, f.2.1, f.2.2.1, h.in_.fits⟩

/-- Something else at place `i`. What was there is yours now. -/
theorem set {x : Word} {i : Nat} (h : OpenArray C desk c a n ws ms (.value x m :: R)) (hi : i < ws.length) :
    Can c a (L.rows.linksAt + 8 * i) ∧ c.num (a.toNat + (L.rows.linksAt + 8 * i)) = ws[i] ∧
      OpenArray C desk (c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i))) x) a n (ws.set i x) (ms.set i m) (.value ws[i] (ms[i]'(h.len ▸ hi)) :: R) ∧
      (c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i))) x).left desk = c.left desk := by
  obtain ⟨big, f1, f2, f3, fits⟩ := h.spots
  have k := h.fine.write h.there x (i := L.rows.linksAt + 8 * i) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), h.in_.items i hi, ⟨h.there, (num_far _ (by omega) (by omega) (by omega)).trans h.head, ⟨?_, (num_far _ (by omega) (by omega) (by omega)).trans h.in_.room, fun j hj => ?_, ?_, h.in_.ok, big⟩, ?_, ?_⟩, k.2⟩
  · rw [List.length_set]; exact (num_far _ (by omega) (by omega) (by omega)).trans h.in_.size
  · rw [List.length_set] at hj
    rw [List.getElem_set]
    split <;> rename_i e
    · subst e; exact Piece.num_putNum _ (by omega) _
    · exact (num_far _ (by omega) (by omega) (by omega)).trans (h.in_.items j hj)
  · rw [List.length_set]; exact fits
  · rw [List.length_set, List.length_set, h.len]
  · exact k.1.perm (.cons _ ((List.perm_middle.trans (holders_change hi h.len)).trans List.perm_middle.symm))

/-- One more at the end. -/
theorem push {x : Word} (h : OpenArray C desk c a n ws ms (.value x m :: R)) (room : L.rows.linksAt + 8 * (ws.length + 1) ≤ n) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * ws.length))) x
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (BitVec.ofNat 64 (ws.length + 1))
    Can c a (L.rows.linksAt + 8 * ws.length) ∧ Can c₁ a L.rows.sizeAt ∧ OpenArray C desk c₂ a n (ws ++ [x]) (ms ++ [m]) R ∧ c₂.left desk = c.left desk := by
  obtain ⟨big, f1, f2, f3, fits⟩ := h.spots
  have ap := C.row_apart
  have k := h.fine.write h.there x (i := L.rows.linksAt + 8 * ws.length) (by omega)
  have k' := k.1.write h.there (BitVec.ofNat 64 (ws.length + 1)) (i := L.rows.sizeAt) (by omega)
  have len : (ws ++ [x]).length = ws.length + 1 := by simp
  refine ⟨h.fine.can_room h.there (by omega), k.1.can_room h.there (by omega), ⟨h.there, ?_, ⟨?_, ?_, fun j hj => ?_, ?_, h.in_.ok, big⟩, ?_, ?_⟩, k'.2.trans k.2⟩
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans h.head
  · rw [len]; exact Piece.num_putNum _ (by omega) _
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans h.in_.room
  · rw [len] at hj
    refine (num_far _ (by omega) (by omega) (by omega)).trans ?_
    by_cases e : j = ws.length
    · subst e; rw [List.getElem_concat_length rfl]; exact Piece.num_putNum _ (by omega) _
    · rw [List.getElem_append_left (by omega)]; exact (num_far _ (by omega) (by omega) (by omega)).trans (h.in_.items j (by omega))
  · rw [len]; exact room
  · rw [len, List.length_append, h.len]; rfl
  · refine k'.1.perm (.cons _ ?_)
    show (holders ws ms ++ .value x m :: R).Perm (List.zipWith .value (ws ++ [x]) (ms ++ [m]) ++ R)
    rw [List.zipWith_append h.len, List.append_assoc]; exact .refl _

/-- The last one comes out. -/
theorem pop (h : OpenArray C desk c a n ws ms R) (some_ : ws.length ≠ 0) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (BitVec.ofNat 64 (ws.length - 1))
    Can c a (L.rows.linksAt + 8 * (ws.length - 1)) ∧ Can c a L.rows.sizeAt ∧ ∃ x m, c.num (a.toNat + (L.rows.linksAt + 8 * (ws.length - 1))) = x ∧
      OpenArray C desk c₁ a n ws.dropLast ms.dropLast (.value x m :: R) ∧ c₁.left desk = c.left desk := by
  obtain ⟨big, f1, f2, f3, fits⟩ := h.spots
  have ap := C.row_apart; have l := h.len
  have k := h.fine.write h.there (BitVec.ofNat 64 (ws.length - 1)) (i := L.rows.sizeAt) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), h.fine.can_room h.there (by omega), _, ms[ws.length - 1], h.in_.items _ (by omega), ⟨h.there, (num_far _ (by omega) (by omega) (by omega)).trans h.head,
    ⟨?_, (num_far _ (by omega) (by omega) (by omega)).trans h.in_.room, fun j hj => ?_, ?_, h.in_.ok, big⟩, ?_, ?_⟩, k.2⟩
  · rw [List.length_dropLast]; exact Piece.num_putNum _ (by omega) _
  · rw [List.length_dropLast] at hj
    rw [List.getElem_dropLast]; exact (num_far _ (by omega) (by omega) (by omega)).trans (h.in_.items j (by omega))
  · rw [List.length_dropLast]; omega
  · rw [List.length_dropLast, List.length_dropLast, l]
  · refine k.1.perm (.cons _ ?_)
    have := holders_take (ws := ws) (ms := ms) (i := ws.length - 1) (by omega) (by omega) l
    rw [show ws.length - 1 + 1 = ws.length by omega, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_of_eq l.symm)] at this
    rw [List.dropLast_eq_take, show ms.dropLast = ms.take (ws.length - 1) by rw [List.dropLast_eq_take, l]]
    exact (this.append_right R).trans List.perm_middle.symm

end OpenArray

/-! ## What comes out of `ownArray` -/

namespace Owned
variable {P : Pool} {k : Nat} {r : Word × Word × Pool}

/-- How many boxes the block has. -/
noncomputable def boxes (o : Owned C desk w ms k P R r) (z : r.1 ≠ 0) : Nat := (o.found z).choose
/-- The array's links. -/
noncomputable def links (o : Owned C desk w ms k P R r) (z : r.1 ≠ 0) : List Word := (o.found z).choose_spec.choose
/-- What's left to let go of. -/
noncomputable def old (o : Owned C desk w ms k P R r) (z : r.1 ≠ 0) : Made := (o.found z).choose_spec.choose_spec.choose

theorem ok (o : Owned C desk w ms k P R r) (z : r.1 ≠ 0) : OpenArray C desk r.2.2.bytes.out r.1 (o.boxes z) (o.links z) ms (.value r.2.1 (o.old z) :: R) ∧ L.rows.linksAt + 8 * k ≤ o.boxes z ∧
    P.bytes.out.left desk ≤ r.2.2.bytes.out.left desk + rowRoom (L.rows.linksAt + 8 * max k ms.length) := (o.found z).choose_spec.choose_spec.choose_spec

theorem same (o : Owned C desk w ms k P R r) (e : R = R') : Owned C desk w ms k P R' r := e ▸ o
end Owned

theorem OpenArray.rest {R R' : List Holder} (h : OpenArray C desk c a n ws ms R) (p : R.Perm R') : OpenArray C desk c a n ws ms R' :=
  ⟨h.there, h.head, h.in_, h.len, h.fine.perm (.cons _ (p.append_left _))⟩

/-- **Put it together, and let go of the old one.** -/
def closeArray (C : Counts L) (desk a old : Word) (mo : Erased Made) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : (∃ k ws ms, OpenArray C desk P.bytes.out a k ws ms (.value old mo.out :: R.out) ∧ y.out = .array ms) ∧ b.out ≤ P.bytes.out.left desk + n.out) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have f : Fine C desk P.bytes.out (.value a y.out :: .value old mo.out :: R.out) := by obtain ⟨⟨k, ws, ms, o, e⟩, _⟩ := h; rw [e]; exact o.close
  let P' := letGo C desk old mo (.mk (P.bytes.out.left desk)) (.mk (.value a y.out :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨f.perm (List.Perm.swap ..), Nat.le_refl _⟩)
  ⟨(a, P'.1), by
    have t : Went C desk (P.bytes.out.left desk) (.value a y.out :: R.out) P'.1 := by have := P'.2; simpa only [Erased.out_mk] using this
    exact ⟨fun _ => ⟨t.fine, by have := h.2; have := t.left; simp only; omega⟩, fun e => absurd e f.not_zero⟩⟩

/-- **There's no room.** Let go of the array, and say so. -/
def noArray (C : Counts L) (desk w : Word) (ms : Erased (List Made)) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: R.out) ∧ b.out < n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  let P' := letGo C desk w (.mk (.array ms.out)) (.mk 0) R P (by rw [Erased.out_mk, Erased.out_mk]; exact ⟨h.1, Nat.zero_le _⟩)
  ⟨(0, P'.1), .fail P'.2.fine h.2⟩

/-! ## The functions -/

theorem Fine.array_size {P : Pool} (h : Fine C desk P.bytes.out (.value w (.array ms) :: R)) (can) : (P.get w L.rows.sizeAt can).toNat = ms.length ∧ L.rows.linksAt + 8 * ms.length < 2 ^ 64 ∧
    L.rows.linksAt + 8 * (ms.length + 1) < 2 ^ 64 := by
  obtain ⟨-, -, -, -, s, n, ws, a, len, -⟩ := h.can_array
  rw [Pool.get_eq]
  have := a.fits; have := a.below; have ok := a.ok.top
  exact ⟨s, by omega, by omega⟩

/-- A push, with the numbers in registers. -/
theorem OpenArray.push_word {x s : Word} (h : OpenArray C desk c a n ws ms (.value x m :: R)) (hs : s.toNat = ms.length) (room : L.rows.linksAt + 8 * (ms.length + 1) ≤ n) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * s.toNat))) x
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (s + 1)
    Can c a (L.rows.linksAt + 8 * s.toNat) ∧ Can c₁ a L.rows.sizeAt ∧ OpenArray C desk c₂ a n (ws ++ [x]) (ms ++ [m]) R ∧ c₂.left desk = c.left desk := by
  have e : s.toNat = ws.length := hs.trans h.len.symm
  have below := h.in_.below
  have e' : s + 1 = BitVec.ofNat 64 (ws.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    have := h.len
    rw [word_next (n := ws.length + 1) (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e]
  rw [e, e']; exact h.push (by rw [h.len]; exact room)

/-- **`xs.push x`**, for a pool.

**Math:** pushArray([x₁, …, xₙ], x) = [x₁, …, xₙ, x]

**English:** the machine code for `xs.push x` gives an array with `x` behind everything in `xs`. If nobody else has the array and there's space in its block, that happens in place. Whoever else has it
never notices.

**Goal:** most arrays in Lean's source grow with `push`, one thing at a time. If each of those made a copy, compiling a large file would take forever.

**Ways:**
- `own.val.fst = 0`: if there's no room for a new block, clean up and say so.
  Why: the code lets go of the array and of the new thing, and answers 0. So nothing is lost.
- `else`: write the new thing behind the others, and say that the array is one longer.
  Why: now there's an array that's only ours, with space for it.

**Proof:** a pool that's in order, in which you hold the array and the new thing. An array is a block that says how many things are in it, and has a word for each.
- `ownArray`, `Owned`: first, get an array that's only yours.
  Why: if the count in its block says 1, nobody else has it. If the block has space for one more too, you keep it. If not, the words get copied to a new block, and each thing in the array is now held
  by one more, or it moves over.
- `OpenArray`: take the array apart.
  Why: now you hold the empty block and each thing in it by itself. So the proof can talk about single words, and it knows that nobody else looks at this block.
- `OpenArray.push`: write the new word behind the last one, and then the new size.
  Why: there's space, so this is inside the block. The place is right behind the words that are there, so none of them gets lost. And you held `x`, so now the block holds it. The size is one more than
  before. Its eight boxes are apart from the words, so the words stay as they are.
- `OpenArray.close`: put it together again.
  Why: a block with these words in it, and a right size and count, stands for an array with those things in it. That's what this theorem says.
- `letGo`: let go of the old array, if there was one.
  Why: letting go of a value has a proof of its own.

All of that is about a Lean function, and `compile_def` proved that its machine code does the same. `set`, `pop` and `swap` go the same way: get the array to yourself, take it apart, change a word or
two, and put it together. -/
def pushArray (C : Counts L) (desk : Word) (ms : Erased (List Made)) (w : Word) (m : Erased Made) (x : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: .value x m.out :: R.out) ∧ y.out = .array (ms.out ++ [m.out]) ∧ b.out + rowRoom (L.rows.linksAt + 8 * (ms.out.length + 1)) ≤ P.bytes.out.left desk + n.out ∧ Few C R.out 2) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  let size := P.get w L.rows.sizeAt h.1.can_array.2.2.1
  have hs := h.1.array_size h.1.can_array.2.2.1
  have hk : (size + 1).toNat = ms.out.length + 1 := (word_next (n := ms.out.length + 1) (Nat.lt_succ_of_le (Nat.le_of_eq hs.1)) (by omega)).trans (congrArg (· + 1) hs.1)
  let own := ownArray C desk w (size + 1) ms (.mk (.value x m.out :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, by omega, h.2.2.2.value⟩)
  have o : Owned C desk w ms.out (size + 1).toNat P (.value x m.out :: R.out) own.1 := own.2.same (Erased.out_mk _)
  have big : max (size + 1).toNat ms.out.length = ms.out.length + 1 := by omega
  have need : rowRoom (L.rows.linksAt + 8 * max (size + 1).toNat ms.out.length) = rowRoom (L.rows.linksAt + 8 * (ms.out.length + 1)) := congrArg (fun k => rowRoom (L.rows.linksAt + 8 * k)) big
  if z : own.1.1 = 0 then
    have t := o.none z
    let P' := letGo C desk x m (.mk 0) (.mk (.value own.1.2.1 (.array ms.out) :: R.out)) own.1.2.2 (by simp only [Erased.out_mk]; exact ⟨t.1.perm (List.Perm.swap ..), Nat.zero_le _⟩)
    noArray C desk own.1.2.1 ms y R b n P'.1 ⟨by have := P'.2.fine; simpa only [Erased.out_mk] using this, by have := t.2; have := h.2.2.1; omega⟩
  else
    have k := o.ok z
    have q := (k.1.rest (List.Perm.swap ..)).push_word hs.1 (by have := k.2.1; omega)
    let P₁ := own.1.2.2.setNext own.1.1 size L.rows.linksAt x q.1
    have e₁ : P₁.bytes.out = _ := Pool.setNext_out ..
    let P₂ := P₁.set own.1.1 L.rows.sizeAt (size + 1) (by rw [e₁]; exact q.2.1)
    have e₂ : P₂.bytes.out = _ := Pool.set_out ..
    closeArray C desk own.1.1 own.1.2.1 (.mk (o.old z)) y R b n P₂ (by
      rw [e₂, e₁]; simp only [Erased.out_mk]
      refine ⟨⟨_, _, _, q.2.2.1, h.2.1⟩, Nat.le_trans ?_ (Nat.add_le_add_right (Nat.le_of_eq q.2.2.2.symm) _)⟩
      have := k.2.2; have := h.2.2.1; omega)

/-- Put `x` in link `i` of `a`, and get what was there. -/
def swapIn (C : Counts L) (a i x : Word) (P : Pool) (h : Can P.bytes.out a (L.rows.linksAt + 8 * i.toNat)) :
    {r : Word × Pool // r.1 = P.bytes.out.num (a.toNat + (L.rows.linksAt + 8 * i.toNat)) ∧ r.2.bytes.out = P.bytes.out.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i.toNat))) x} :=
  have _ := C
  let was := P.next a i L.rows.linksAt h
  ⟨(was, P.setNext a i L.rows.linksAt x h), Pool.next_eq P a i _ h, Pool.setNext_out (h := h) ..⟩

/-- A `set`, with the numbers in registers. -/
theorem OpenArray.set_word {x i : Word} {j : Nat} (h : OpenArray C desk c a n ws ms (.value x m :: R)) (hi : i = BitVec.ofNat 64 j) (hj : j < ms.length) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i.toNat))) x
    Can c a (L.rows.linksAt + 8 * i.toNat) ∧ OpenArray C desk c₁ a n (ws.set j x) (ms.set j m) (.value (c.num (a.toNat + (L.rows.linksAt + 8 * i.toNat))) (itemMade ms j) :: R) ∧ c₁.left desk = c.left desk := by
  have fits := h.in_.fits; have below := h.in_.below; have l := h.len
  have e : i.toNat = j := by rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have k := h.set (i := j) (by omega)
  rw [e, k.2.1, itemMade_eq hj]; exact ⟨k.1, k.2.2⟩

/-- **`xs.set i x`**, for a pool. -/
def setArray (C : Counts L) (desk : Word) (ms : Erased (List Made)) (w : Word) (j : Erased Nat) (i : Word) (m : Erased Made) (x : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: .value x m.out :: R.out) ∧ y.out = .array (ms.out.set j.out m.out) ∧ b.out + rowRoom (L.rows.linksAt + 8 * ms.out.length) ≤ P.bytes.out.left desk + n.out ∧
      i = BitVec.ofNat 64 j.out ∧ j.out < ms.out.length ∧ Few C R.out 2) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have hs := h.1.array_size h.1.can_array.2.2.1
  let own := ownArray C desk w 0 ms (.mk (.value x m.out :: R.out)) P (by simp only [Erased.out_mk]; exact ⟨h.1, by show _ + 8 * 0 < _; omega, h.2.2.2.2.2.value⟩)
  have o : Owned C desk w ms.out 0 P (.value x m.out :: R.out) own.1 := own.2.same (Erased.out_mk _)
  have need : rowRoom (L.rows.linksAt + 8 * max 0 ms.out.length) = rowRoom (L.rows.linksAt + 8 * ms.out.length) := congrArg (fun k => rowRoom (L.rows.linksAt + 8 * k)) (Nat.zero_max _)
  if z : own.1.1 = 0 then
    have t := o.none z
    let P' := letGo C desk x m (.mk 0) (.mk (.value own.1.2.1 (.array ms.out) :: R.out)) own.1.2.2 (by simp only [Erased.out_mk]; exact ⟨t.1.perm (List.Perm.swap ..), Nat.zero_le _⟩)
    noArray C desk own.1.2.1 ms y R b n P'.1 ⟨by have := P'.2.fine; simpa only [Erased.out_mk] using this, by have := t.2; have := h.2.2.1; omega⟩
  else
    have k := o.ok z
    have q := (k.1.rest (List.Perm.swap ..)).set_word h.2.2.2.1 h.2.2.2.2.1
    let in_ := swapIn C own.1.1 i x own.1.2.2 q.1
    let was := in_.1.1
    have hw : was = _ := in_.2.1
    let P₁ := in_.1.2
    have e₁ : P₁.bytes.out = _ := in_.2.2
    have q' := q.2.1.close
    let P₂ := letGo C desk was (.mk (itemMade ms.out j.out)) (.mk (P₁.bytes.out.left desk)) (.mk (.value own.1.1 y.out :: .value own.1.2.1 (o.old z) :: R.out)) P₁ (by
      simp only [Erased.out_mk]
      refine ⟨?_, Nat.le_refl _⟩
      rw [e₁, hw]; exact (q'.as h.2.1.symm).perm (List.Perm.swap ..))
    have t : Went C desk (P₁.bytes.out.left desk) (.value own.1.1 y.out :: .value own.1.2.1 (o.old z) :: R.out) P₂.1 := by have := P₂.2; simpa only [Erased.out_mk] using this
    let P₃ := letGo C desk own.1.2.1 (.mk (o.old z)) (.mk (P₁.bytes.out.left desk)) (.mk (.value own.1.1 y.out :: R.out)) P₂.1 (by simp only [Erased.out_mk]; exact ⟨t.fine.perm (List.Perm.swap ..), t.left⟩)
    ⟨(own.1.1, P₃.1), by
      have t' : Went C desk (P₁.bytes.out.left desk) (.value own.1.1 y.out :: R.out) P₃.1 := by have := P₃.2; simpa only [Erased.out_mk] using this
      have l : P₁.bytes.out.left desk = _ := (congrArg (Piece.left · desk) e₁).trans q.2.2
      exact ⟨fun _ => ⟨t'.fine, by have := t'.left; have := k.2.2; have := h.2.2.1; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- A `pop`, with the numbers in registers. -/
theorem OpenArray.pop_word {s : Word} (h : OpenArray C desk c a n ws ms R) (hs : s.toNat = ms.length) (some_ : s ≠ 0) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) (s - 1)
    Can c a (L.rows.linksAt + 8 * (s - 1).toNat) ∧ Can c a L.rows.sizeAt ∧ ∃ m, OpenArray C desk c₁ a n ws.dropLast ms.dropLast (.value (c.num (a.toNat + (L.rows.linksAt + 8 * (s - 1).toNat))) m :: R) ∧ c₁.left desk = c.left desk := by
  have e : s.toNat = ws.length := hs.trans h.len.symm
  have pos : s.toNat ≠ 0 := fun z => some_ (BitVec.eq_of_toNat_eq z)
  have small := s.isLt
  have e₁ : (s - 1).toNat = ws.length - 1 := by rw [BitVec.toNat_sub]; show (2 ^ 64 - 1 + _) % 2 ^ 64 = _; omega
  have e₂ : s - 1 = BitVec.ofNat 64 (ws.length - 1) := by apply BitVec.eq_of_toNat_eq; rw [e₁, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨a, b, x, m, rfl, d⟩ := h.pop (by omega)
  rw [e₁, e₂]; exact ⟨a, b, m, d⟩

/-- **`xs.pop`**, for a pool. -/
def popArray (C : Counts L) (desk : Word) (ms : Erased (List Made)) (w : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: R.out) ∧ y.out = .array ms.out.dropLast ∧ b.out + rowRoom (L.rows.linksAt + 8 * ms.out.length) ≤ P.bytes.out.left desk + n.out ∧ Few C R.out 1) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  let size := P.get w L.rows.sizeAt h.1.can_array.2.2.1
  have hs := h.1.array_size h.1.can_array.2.2.1
  if empty : size = 0 then ⟨(w, P), .done h.1 (by
    have : ms.out = [] := List.eq_nil_of_length_eq_zero (hs.1.symm.trans (congrArg BitVec.toNat empty))
    rw [h.2.1, this]; rfl) (by have := h.2.2.1; omega)⟩ else
  let own := ownArray C desk w 0 ms R P ⟨h.1, by show _ + 8 * 0 < _; omega, h.2.2.2⟩
  have need : rowRoom (L.rows.linksAt + 8 * max 0 ms.out.length) = rowRoom (L.rows.linksAt + 8 * ms.out.length) := congrArg (fun k => rowRoom (L.rows.linksAt + 8 * k)) (Nat.zero_max _)
  have o : Owned C desk w ms.out 0 P R.out own.1 := own.2
  if z : own.1.1 = 0 then
    have t := o.none z
    noArray C desk own.1.2.1 ms y R b n own.1.2.2 ⟨t.1, by have := t.2; have := h.2.2.1; omega⟩
  else
    have k := o.ok z
    have q := k.1.pop_word hs.1 empty
    let last := own.1.2.2.next own.1.1 (size - 1) L.rows.linksAt q.1
    have hl : last = _ := Pool.next_eq ..
    let P₁ := own.1.2.2.set own.1.1 L.rows.sizeAt (size - 1) q.2.1
    have e₁ : P₁.bytes.out = _ := Pool.set_out ..
    have q' := q.2.2.choose_spec.1.close
    let P₂ := letGo C desk last (.mk q.2.2.choose) (.mk (P₁.bytes.out.left desk)) (.mk (.value own.1.1 y.out :: .value own.1.2.1 (o.old z) :: R.out)) P₁ (by
      simp only [Erased.out_mk]
      refine ⟨?_, Nat.le_refl _⟩
      rw [e₁, hl]; exact (q'.as h.2.1.symm).perm (List.Perm.swap ..))
    have t : Went C desk (P₁.bytes.out.left desk) (.value own.1.1 y.out :: .value own.1.2.1 (o.old z) :: R.out) P₂.1 := by have := P₂.2; simpa only [Erased.out_mk] using this
    let P₃ := letGo C desk own.1.2.1 (.mk (o.old z)) (.mk (P₁.bytes.out.left desk)) (.mk (.value own.1.1 y.out :: R.out)) P₂.1 (by simp only [Erased.out_mk]; exact ⟨t.fine.perm (List.Perm.swap ..), t.left⟩)
    ⟨(own.1.1, P₃.1), by
      have t' : Went C desk (P₁.bytes.out.left desk) (.value own.1.1 y.out :: R.out) P₃.1 := by have := P₃.2; simpa only [Erased.out_mk] using this
      have l : P₁.bytes.out.left desk = _ := (congrArg (Piece.left · desk) e₁).trans q.2.2.choose_spec.2
      exact ⟨fun _ => ⟨t'.fine, by have := t'.left; have := k.2.2; have := h.2.2.1; simp only; omega⟩, fun e => absurd e z⟩⟩

/-- **An array with nothing in it**, in a new block. -/
theorem Fine.new_array {a : Word} {r : Nat} (h : Fine C desk c (.room a r :: R)) (ne : a ≠ 0) (ok : IsSize r) (fits : L.rows.linksAt ≤ r) :
    let c₁ := c.putNum (BitVec.ofNat 64 (a.toNat + C.headAt)) C.arrayHead
    let c₂ := c₁.putNum (BitVec.ofNat 64 (a.toNat + L.rows.sizeAt)) 0
    let c₃ := c₂.putNum (BitVec.ofNat 64 (a.toNat + C.roomAt)) (BitVec.ofNat 64 ((r - L.rows.linksAt) / 8))
    Can c a C.headAt ∧ Can c₁ a L.rows.sizeAt ∧ Can c₂ a C.roomAt ∧ OpenArray C desk c₃ a r [] [] R ∧ c₃.left desk = c.left desk := by
  have f := C.row_first.1; have ap := C.row_apart
  have below := (h.room_has ne).1
  have w₁ := h.write ne C.arrayHead (i := C.headAt) (by omega)
  have w₂ := w₁.1.write ne 0 (i := L.rows.sizeAt) (by omega)
  have w₃ := w₂.1.write ne (BitVec.ofNat 64 ((r - L.rows.linksAt) / 8)) (i := C.roomAt) (by omega)
  refine ⟨h.can_room ne (by omega), w₁.1.can_room ne (by omega), w₂.1.can_room ne (by omega), ⟨ne, ?_, ⟨?_, ?_, nofun, ?_, ok, below⟩, rfl, w₃.1⟩, w₃.2.trans (w₂.2.trans w₁.2)⟩
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans (Piece.num_putNum _ (by omega) _)
  · exact (num_far _ (by omega) (by omega) (by omega)).trans (Piece.num_putNum _ (by omega) _)
  · exact Piece.num_putNum _ (by omega) _
  · simpa using fits

/-- **`#[]`**, for a pool: a small block. -/
def emptyArray (C : Counts L) (desk : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out R.out ∧ y.out = .array [] ∧ b.out + rowRoom L.rows.linksAt ≤ P.bytes.out.left desk + n.out) : {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have small : L.rows.linksAt < 2 ^ 64 := by have := C.row_small.1; omega
  have e : (BitVec.ofNat 64 L.rows.linksAt : Word).toNat = L.rows.linksAt := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  let new := newRow C desk (BitVec.ofNat 64 L.rows.linksAt) R P h.1
  have t : Taken C desk (rowRoom (BitVec.ofNat 64 L.rows.linksAt : Word).toNat) P R.out new.1.1 new.1.2.2 := new.2.1
  have need : rowRoom (BitVec.ofNat 64 L.rows.linksAt : Word).toNat = rowRoom L.rows.linksAt := congrArg rowRoom e
  if z : new.1.1 = 0 then ⟨(0, new.1.2.2), .fail (Fine.nothing.1 (z ▸ t.fine)) (by have := t.full z; have := h.2.2; omega)⟩
  else
    let a := new.1.1
    let r := new.1.2.1
    have ok := new.2.2 z
    have big : L.rows.linksAt ≤ r.toNat := by rw [ok.1, need]; exact le_rowRoom _
    have fine : Fine C desk new.1.2.2.bytes.out (.room a r.toNat :: R.out) := by rw [ok.1]; exact t.fine
    have k := fine.new_array z (ok.1 ▸ ok.2) big
    have hr : (r - BitVec.ofNat 64 L.rows.linksAt) >>> 3 = BitVec.ofNat 64 ((r.toNat - L.rows.linksAt) / 8) := by
      have := r.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    let P₁ := new.1.2.2.set a C.headAt C.arrayHead k.1
    have e₁ : P₁.bytes.out = _ := Pool.set_out ..
    let P₂ := P₁.set a L.rows.sizeAt 0 (by rw [e₁]; exact k.2.1)
    have e₂ : P₂.bytes.out = _ := Pool.set_out ..
    let P₃ := P₂.set a C.roomAt ((r - BitVec.ofNat 64 L.rows.linksAt) >>> 3) (by rw [e₂, e₁]; exact k.2.2.1)
    have e₃ : P₃.bytes.out = _ := Pool.set_out ..
    have o : OpenArray C desk P₃.bytes.out a r.toNat [] [] R.out := by rw [e₃, e₂, e₁, hr]; exact k.2.2.2.1
    have l : P₃.bytes.out.left desk = new.1.2.2.bytes.out.left desk := by rw [e₃, e₂, e₁, hr]; exact k.2.2.2.2
    ⟨(a, P₃), .done o.close h.2.1 (by have := t.left z; have := h.2.2; omega)⟩

/-! ### Two of them change places -/

theorem holders_swap {i j : Nat} (hi : i < ws.length) (hj : j < ws.length) (len : ws.length = ms.length) :
    (holders ((ws.set i ws[j]).set j ws[i]) ((ms.set i (ms[j]'(len ▸ hj))).set j (ms[i]'(len ▸ hi))) ++ R).Perm (holders ws ms ++ R) := by
  have a := holders_change (R := R) (x := ws[j]) (m := ms[j]'(len ▸ hj)) hi len
  have b := holders_change (R := R) (ws := ws.set i ws[j]) (ms := ms.set i (ms[j]'(len ▸ hj))) (x := ws[i]) (m := ms[i]'(len ▸ hi)) (i := j) (by simpa using hj) (by simpa using len)
  have w : (ws.set i ws[j])[j]'(by simpa using hj) = ws[j] := by rw [List.getElem_set]; split <;> rfl
  have m : (ms.set i (ms[j]'(len ▸ hj)))[j]'(by simpa using len ▸ hj) = ms[j]'(len ▸ hj) := by rw [List.getElem_set]; split <;> rfl
  rw [w, m] at b
  exact ((a.trans b).cons_inv).symm

theorem OpenArray.swap_word {i j : Word} {i' j' : Nat} (h : OpenArray C desk c a n ws ms R) (hi : i = BitVec.ofNat 64 i') (li : i' < ms.length) (hj : j = BitVec.ofNat 64 j') (lj : j' < ms.length) :
    let at_ (k : Word) := a.toNat + (L.rows.linksAt + 8 * k.toNat)
    let c₁ := c.putNum (BitVec.ofNat 64 (at_ i)) (c.num (at_ j))
    let c₂ := c₁.putNum (BitVec.ofNat 64 (at_ j)) (c.num (at_ i))
    Can c a (L.rows.linksAt + 8 * i.toNat) ∧ Can c a (L.rows.linksAt + 8 * j.toNat) ∧ Can c₁ a (L.rows.linksAt + 8 * j.toNat) ∧
      (∃ ws', OpenArray C desk c₂ a n ws' ((ms.set i' ms[j']).set j' ms[i']) R) ∧ c₂.left desk = c.left desk := by
  obtain ⟨big, f1, f2, f3, fits⟩ := h.spots
  have l := h.len
  have ei : i.toNat = i' := by rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ej : j.toNat = j' := by rw [hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  subst ei; subst ej
  have wi := h.in_.items i.toNat (by omega); have wj := h.in_.items j.toNat (by omega)
  simp only [wi, wj]
  have k := h.fine.write h.there ws[j.toNat] (i := L.rows.linksAt + 8 * i.toNat) (by omega)
  have k' := k.1.write h.there ws[i.toNat] (i := L.rows.linksAt + 8 * j.toNat) (by omega)
  refine ⟨h.fine.can_room h.there (by omega), h.fine.can_room h.there (by omega), k.1.can_room h.there (by omega), ⟨(ws.set i.toNat ws[j.toNat]).set j.toNat ws[i.toNat], h.there, ?_, ⟨?_, ?_, fun x hx => ?_, ?_, h.in_.ok, big⟩, ?_, ?_⟩, k'.2.trans k.2⟩
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans h.head
  · rw [List.length_set, List.length_set]; exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans h.in_.size
  · exact ((num_far _ (by omega) (by omega) (by omega)).trans (num_far _ (by omega) (by omega) (by omega))).trans h.in_.room
  · rw [List.length_set, List.length_set] at hx
    rw [List.getElem_set]
    split <;> rename_i e
    · subst e; exact Piece.num_putNum _ (by omega) _
    · refine (num_far _ (by omega) (by omega) (by omega)).trans ?_
      rw [List.getElem_set]
      split <;> rename_i e'
      · subst e'; exact Piece.num_putNum _ (by omega) _
      · exact (num_far _ (by omega) (by omega) (by omega)).trans (h.in_.items x hx)
  · rw [List.length_set, List.length_set]; exact fits
  · simp only [List.length_set]; exact l
  · exact k'.1.perm (.cons _ (holders_swap (by omega) (by omega) l).symm)

/-- Links `i` and `j` of `a` change places. -/
def swapLinks (C : Counts L) (a i j : Word) (P : Pool) (h : Can P.bytes.out a (L.rows.linksAt + 8 * i.toNat) ∧ Can P.bytes.out a (L.rows.linksAt + 8 * j.toNat) ∧
      Can (P.bytes.out.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i.toNat))) (P.bytes.out.num (a.toNat + (L.rows.linksAt + 8 * j.toNat)))) a (L.rows.linksAt + 8 * j.toNat)) :
    {P' : Pool // P'.bytes.out = (P.bytes.out.putNum (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * i.toNat))) (P.bytes.out.num (a.toNat + (L.rows.linksAt + 8 * j.toNat)))).putNum
      (BitVec.ofNat 64 (a.toNat + (L.rows.linksAt + 8 * j.toNat))) (P.bytes.out.num (a.toNat + (L.rows.linksAt + 8 * i.toNat)))} :=
  have _ := C
  let x := P.next a i L.rows.linksAt h.1
  have hx : x = _ := Pool.next_eq ..
  let x' := P.next a j L.rows.linksAt h.2.1
  have hx' : x' = _ := Pool.next_eq ..
  let P₁ := P.setNext a i L.rows.linksAt x' h.1
  have e₁ : P₁.bytes.out = _ := Pool.setNext_out ..
  let P₂ := P₁.setNext a j L.rows.linksAt x (by rw [e₁, hx']; exact h.2.2)
  have e₂ : P₂.bytes.out = _ := Pool.setNext_out ..
  ⟨P₂, by rw [e₂, e₁, hx, hx']⟩

/-- **`xs.swap i j`**, for a pool. -/
def swapArray (C : Counts L) (desk : Word) (ms : Erased (List Made)) (w : Word) (i' : Erased Nat) (i : Word) (j' : Erased Nat) (j : Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: R.out) ∧ (∃ (li : i'.out < ms.out.length) (lj : j'.out < ms.out.length), y.out = .array ((ms.out.set i'.out ms.out[j'.out]).set j'.out ms.out[i'.out])) ∧
      b.out + rowRoom (L.rows.linksAt + 8 * ms.out.length) ≤ P.bytes.out.left desk + n.out ∧ i = BitVec.ofNat 64 i'.out ∧ j = BitVec.ofNat 64 j'.out ∧ Few C R.out 1) :
    {r : Word × Pool // Gives C desk y.out R.out b.out n.out r} :=
  have hs := h.1.array_size h.1.can_array.2.2.1
  let own := ownArray C desk w 0 ms R P ⟨h.1, by show _ + 8 * 0 < _; omega, h.2.2.2.2.2⟩
  have need : rowRoom (L.rows.linksAt + 8 * max 0 ms.out.length) = rowRoom (L.rows.linksAt + 8 * ms.out.length) := congrArg (fun k => rowRoom (L.rows.linksAt + 8 * k)) (Nat.zero_max _)
  have o : Owned C desk w ms.out 0 P R.out own.1 := own.2
  if z : own.1.1 = 0 then
    have t := o.none z
    noArray C desk own.1.2.1 ms y R b n own.1.2.2 ⟨t.1, by have := t.2; have := h.2.2.1; omega⟩
  else
    have k := o.ok z
    have q := k.1.swap_word h.2.2.2.1 h.2.1.choose h.2.2.2.2.1 h.2.1.choose_spec.choose
    let P₂ := swapLinks C own.1.1 i j own.1.2.2 ⟨q.1, q.2.1, q.2.2.1⟩
    closeArray C desk own.1.1 own.1.2.1 (.mk (o.old z)) y R b n P₂.1 (by
      rw [P₂.2]; simp only [Erased.out_mk]
      refine ⟨⟨_, _, _, q.2.2.2.1.choose_spec, h.2.1.choose_spec.choose_spec⟩, Nat.le_trans ?_ (Nat.add_le_add_right (Nat.le_of_eq q.2.2.2.2.symm) _)⟩
      have := k.2.2; have := h.2.2.1; omega)

/-! ### Looking at one thing -/

/-- What `getArray` promises. -/
structure Got (C : Counts L) (desk : Word) (P : Pool) (m : Made) (R : List Holder) (r : Word × Pool) : Prop where
  fine : Fine C desk r.2.bytes.out (.value r.1 m :: R)
  left : r.2.bytes.out.left desk = P.bytes.out.left desk

/-- **`xs[i]`**, for a pool: one more holder for what's there. The array stays as it is. -/
def getArray (C : Counts L) (desk : Word) (ms : Erased (List Made)) (w : Word) (j : Erased Nat) (i : Word) (R : Erased (List Holder)) (P : Pool)
    (h : Fine C desk P.bytes.out (.value w (.array ms.out) :: R.out) ∧ i = BitVec.ofNat 64 j.out ∧ j.out < ms.out.length ∧ Few C R.out 1) :
    {r : Word × Pool // Got C desk P (itemMade ms.out j.out) (.value w (.array ms.out) :: R.out) r} :=
  have k : Can P.bytes.out w (L.rows.linksAt + 8 * i.toNat) ∧ Seen C desk P.bytes.out (.value w (.array ms.out) :: R.out) [(P.bytes.out.num (w.toNat + (L.rows.linksAt + 8 * i.toNat)), itemMade ms.out j.out)] := by
    obtain ⟨real, n, ws, a, len, has, seen, -⟩ := h.1.array_at (.head _)
    have := a.fits; have := a.below; have := h.2.2.1
    have e : i.toNat = j.out := by rw [h.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e, a.items _ (by omega), itemMade_eq h.2.2.1]
    exact ⟨⟨Nat.le_refl _, by omega, fun y hy => has y (by simp only [Tile.Has] at *; omega)⟩, seen _ h.2.2.1 (by omega)⟩
  let x := P.next w i L.rows.linksAt k.1
  have hx : x = _ := Pool.next_eq ..
  let P' := share C desk x (.mk (itemMade ms.out j.out)) (.mk (.value w (.array ms.out) :: R.out)) P (by simp only [Erased.out_mk]; rw [hx]; exact ⟨k.2, h.2.2.2.value.space⟩)
  ⟨(x, P'.1), by have s := P'.2; simp only [Erased.out_mk] at s; exact ⟨s.fine, s.left⟩⟩

/-- **`xs.size`**, for a pool. -/
theorem Fine.size_is {P : Pool} (h : Fine C desk P.bytes.out (.value w (.array ms) :: R)) : P.get w L.rows.sizeAt h.can_array.2.2.1 = BitVec.ofNat 64 ms.length := by
  apply BitVec.eq_of_toNat_eq
  have := (h.array_size h.can_array.2.2.1); rw [this.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end LeanLean
