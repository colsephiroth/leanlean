import LeanLean.Layout
import LeanLean.Glue

/-! # Layer 5: small steps for looking at a value

Like `Glue.lean`, this is what the command puts proofs together out of, and nobody has to read it. It says what the code finds where a layout tells it to look, and it holds for every
layout. -/

namespace LeanLean.Compile

variable {bits : Nat} {L : Layout} {c : Piece bits} {w : Word}

attribute [local instance] lowestFirst

/-- What's in eight boxes is the number that `number` says. -/
theorem number_is {a : Address bits} {x : Word} (room : 8 ≤ 2 ^ bits) (part : ((⟨a⟩ : Ptr UInt64 bits).holds ⟨x⟩).PartOf c) : c.number a = x := by
  have at_ (i : Nat) (hi : i < 8) : (c (a + BitVec.ofNat bits i)).getD 0 = x.extractLsb' (8 * i) 8 := by
    have := Account.at_word part (b := a + BitVec.ofNat bits i) (by show (_ : Address bits).toNat < 8; rw [Address.from_start a (by omega)]; exact hi)
    rw [this, Address.from_start a (by omega)]; rfl
  have : (fun i : Fin 8 => (c (a + BitVec.ofNat bits i)).getD 0) = Stored.toBytes (⟨x⟩ : UInt64) := funext fun i => at_ i i.2
  exact congrArg UInt64.toBitVec ((congrArg _ this).trans (Stored.back (⟨x⟩ : UInt64)))

/-- Where part `j` of the cell at `w` is, if the layout says `o`. -/
abbrev partAt (w : Word) (o : Nat) : Address bits := w.setWidth bits + BitVec.ofNat bits o

private theorem eight_room {parts : List (Part Made)} {j : Nat} {p : Part Made} (hp : parts[j]? = some p) (eight : p.kind.size = 8) (room : L.size (parts.map Part.kind) ≤ 2 ^ bits) : 8 ≤ 2 ^ bits := by
  have := L.part_inside (parts.map Part.kind) j p.kind (by rw [List.getElem?_map, hp]; rfl); omega

/-- A link: the word that's there stands for what the cell links to. -/
theorem Stands.link {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {m : Made} {o : Nat} (hp : parts[j]? = some (.linked m))
    (ho : L.partAt (parts.map Part.kind) j = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨c.number (partAt w o)⟩).PartOf c ∧ Stands L c (c.number (partAt w o)) m := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words links there =>
    have at_ : (linkedTo words parts)[j]? = some (.linked (words j)) := by rw [linkedTo_at, hp]; rfl
    have h := L.word_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    have h : ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨words j⟩).PartOf c := fun x v e => there x v (h x v e)
    have e := number_is (eight_room hp rfl room) h
    rw [e]; exact ⟨h, links j m hp⟩

/-- A number of eight boxes in a cell. -/
theorem Stands.inside_word {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {n o : Nat} (hp : parts[j]? = some (.inside 8 n))
    (ho : L.partAt (parts.map Part.kind) j = o) : ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 n⟩).PartOf c := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words links there =>
    have at_ : (linkedTo words parts)[j]? = some (.inside 8 n) := by rw [linkedTo_at, hp]; rfl
    have h := L.word_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number] at h
    exact fun x v e => there x v (h x v e)

private theorem one_box {a : Address bits} {b : Byte} (h : c a = some b) : ((⟨a⟩ : Ptr UInt8 bits).holds ⟨b⟩).PartOf c := by
  intro x v hv; rw [Account.holds_byte] at hv
  split at hv <;> rename_i e
  · cases hv; rw [e]; exact h
  · cases hv

/-- A number of one box in a cell. -/
theorem Stands.inside_byte {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {n o : Nat} (hp : parts[j]? = some (.inside 1 n))
    (ho : L.partAt (parts.map Part.kind) j = o) : ((⟨partAt w o⟩ : Ptr UInt8 bits).holds (.ofNat n)).PartOf c := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words links there =>
    have at_ : (linkedTo words parts)[j]? = some (.inside 1 n) := by rw [linkedTo_at, hp]; rfl
    have h := L.byte_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number] at h
    exact one_box (there _ _ h)

/-- A number that got a cell of its own. -/
theorem Stands.box_word {n o : Nat} (s : Stands L c w (.number 8 n)) (is : L.alone 8 = none) (ho : L.partAt [.inside 8] 0 = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 n⟩).PartOf c := by
  cases s with
  | number _ is' => rw [is] at is'; cases is'
  | boxed _ _ room there =>
    have h := L.word_there (w.setWidth bits) ⟨0, [.inside 8 n]⟩ room (i := 0) rfl rfl
    exact fun x v e => there x v (h x v (by rw [show L.partAt (([.inside 8 n] : List (Part Word)).map Part.kind) 0 = o from ho]; exact e))
theorem Stands.box_byte {n o : Nat} (s : Stands L c w (.number 1 n)) (is : L.alone 1 = none) (ho : L.partAt [.inside 1] 0 = o) :
    ((⟨partAt w o⟩ : Ptr UInt8 bits).holds (.ofNat n)).PartOf c := by
  cases s with
  | number _ is' => rw [is] at is'; cases is'
  | boxed _ _ room there =>
    have h := L.byte_there (w.setWidth bits) ⟨0, [.inside 1 n]⟩ room (i := 0) rfl rfl
    exact one_box (there _ _ (by rw [← ho]; exact h))

/-! ## Numbers in a word -/

private theorem moved_down (i : InWord) {n : Nat} (small : i.of n < 2 ^ 64) : BitVec.ofNat 64 (i.of n) >>> i.shift = BitVec.ofNat 64 n := by
  have := i.fits
  have pos : 0 < 2 ^ i.shift := Nat.pow_pos (by decide)
  have le : n ≤ i.of n := by rw [InWord.of]; exact Nat.le_trans (Nat.le_mul_of_pos_left n pos) (Nat.le_add_right ..)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, InWord.of, Nat.mul_add_div pos,
    Nat.div_eq_of_lt this, Nat.add_zero]

theorem Stands.number_in {s n : Nat} (h : Stands L c w (.number s n)) (shift : Nat) (is : (L.alone s).map InWord.shift = some shift) : w >>> shift = BitVec.ofNat 64 n := by
  cases h with
  | number i is' small word => rw [is'] at is; cases is; rw [word]; exact moved_down i small
  | boxed is' => rw [is'] at is; cases is
theorem Stands.nat_in {n : Nat} (h : Stands L c w (.nat n)) : w >>> L.nat.shift = BitVec.ofNat 64 n := by
  cases h with | nat small word => rw [word]; exact moved_down L.nat small
theorem Stands.nat_fits {n : Nat} (h : Stands L c w (.nat n)) : n < 2 ^ 64 := by
  cases h with
  | nat small => exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide))) (Nat.le_add_right ..)) small

variable {xs : List Word} {gs : List (Got bits)} {a : Num}

theorem bool_small (x : Bool) : x.toNat < 256 := by cases x <;> decide

/-- What the code does to get a number back out of a word: move it down, unless it's at the bottom already. -/
def down (a : Num) (shift : Nat) : Num := if shift = 0 then a else .two .shr a (.lit shift)
theorem down_is {shift : Nat} {v : Word} (ha : a.eval xs gs = w) (short : shift < 64) (is : w >>> shift = v) : (down a shift).eval xs gs = v := by
  unfold down; split <;> rename_i h
  · rw [ha, ← is, h]; simp
  · rw [shr_is ha (n := shift) rfl short, is]

/-- What a byte says is a number below 256. -/
theorem byte_number {k n : Nat} (small : n < 256) (h : (gs[k]?.getD default).value = .byte (UInt8.ofNat n).toBitVec) : (Num.got k).eval xs gs = BitVec.ofNat 64 n := by
  rw [byte_is k (.ofNat n) h]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem u64_from {x : UInt64} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toBitVec := by rw [h]; simp
theorem u8_from {x : UInt8} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toBitVec.setWidth 64 := by rw [h]; apply BitVec.eq_of_toNat_eq; simp
theorem bool_from {x : Bool} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = if x then 1 else 0 := by rw [h]; cases x <;> rfl

/-- As a number, `true` is 1. -/
theorem bool_u64 {x : Bool} (h : a.eval xs gs = if x then 1 else 0) : a.eval xs gs = x.toUInt64.toBitVec := by rw [h]; cases x <;> rfl

theorem word_from {x : Word} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x := by rw [h]; simp

/-! ## Which constructor is it? -/

/-- What's known about a value before anybody looked at it, from its type alone.

**Math:** m = cell(t, ps) for some ps, and ps = [] exactly if t ∈ empty

**English:** `m` is a cell for constructor number `t`, and `empty` are the numbers of the constructors that have no parts. -/
def Shaped (m : Made) (t : Nat) (empty : List Nat) : Prop := ∃ parts, m = .cell t parts ∧ parts.isEmpty = empty.contains t

theorem Shaped.small {m : Made} {t : Nat} {empty : List Nat} (h : Shaped m t empty) (s : Stands L c w m) : t < 256 := by
  obtain ⟨parts, rfl, -⟩ := h; cases s <;> assumption

theorem is_bare {m : Made} {t i b : Nat} {empty : List Nat} (ha : a.eval xs gs = w) (s : Stands L c w m) (h : Shaped m t empty) (hi : empty.contains i = true) (small : i < 256)
    (hb : L.bare i = BitVec.ofNat 64 b) : (Cond.same a (.lit b)).holds xs gs ↔ t = i := by
  refine (same_word ha (lit_is b)).trans ?_
  rw [← hb]
  obtain ⟨parts, rfl, e⟩ := h
  cases s with
  | bare _ small' word => rw [word]; exact ⟨L.bare_once _ _ small' small, congrArg _⟩
  | cell some_ _ real =>
    refine ⟨fun h => absurd real (h ▸ L.bare_unreal i small), fun h => ?_⟩
    subst h; rw [hi] at e; exact absurd (List.isEmpty_iff.1 e) some_

/-- If it's none of the constructors without parts, there's a cell, and it says which one it is. -/
theorem tag_there {m : Made} {t : Nat} {empty : List Nat} (s : Stands L c w m) (h : Shaped m t empty) (no : empty.contains t = false) :
    ((⟨partAt w L.tagAt⟩ : Ptr UInt8 bits).holds (.ofNat t)).PartOf c := by
  obtain ⟨parts, rfl, e⟩ := h
  rw [no] at e
  cases s with
  | bare => cases e
  | cell _ _ _ room words _ there =>
    have h := L.tag_there (w.setWidth bits) ⟨t, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room)
    exact one_box (there _ _ h)

theorem is_tag {t i : Nat} (ht : t < 256) (hi : i < 256) (ha : a.eval xs gs = BitVec.ofNat 64 t) : (Cond.same a (.lit i)).holds xs gs ↔ t = i :=
  same_nat ha (lit_is i) (by omega) (by omega)

theorem not_nil (t : Nat) : ([] : List Nat).contains t = false := rfl
theorem not_more {t i : Nat} {rest : List Nat} (h : ¬ t = i) (more : rest.contains t = false) : (i :: rest).contains t = false := by
  rw [List.contains_cons, more, Bool.or_false]; exact beq_eq_false_iff_ne.2 h

/-- Knowing which value it is, `m` can be written another way. -/
theorem Stands.now {α : Type} [MadeOf α] {v v' : α} (s : Stands L c w (made v)) (h : v = v') : Stands L c w (made v') := h ▸ s

/-! ## Looking at what's on loan, for the account -/

theorem Account.seeWord {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held) (i : Nat)
    {l : Piece bits} (is : lent[i]? = some l) (p : Ptr UInt64 bits) (x : UInt64) (part : (p.holds x).PartOf l) : Account start lent (ws ++ [.gotWord p.addr x.toBitVec]) held := by
  simpa using h.lookLentWord (c := .mk l) (on_loan i is) p (.mk x) (by simpa using part)
theorem Account.seeByte {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Option (Erased (Piece bits)))} (h : Account start lent ws held) (i : Nat)
    {l : Piece bits} (is : lent[i]? = some l) (p : Ptr UInt8 bits) (x : UInt8) (part : (p.holds x).PartOf l) : Account start lent (ws ++ [.got p.addr x.toBitVec]) held := by
  simpa using h.lookLent (c := .mk l) (on_loan i is) p (.mk x) (by simpa using part)

/-- To compare two names, compare their numbers. -/
theorem same_choice {b : Num} {α : Type} [Choice α] {x y : α} (ha : a.eval xs gs = BitVec.ofNat 64 (which x)) (hb : b.eval xs gs = BitVec.ofNat 64 (which y)) :
    (Cond.same a b).holds xs gs ↔ x = y :=
  (same_nat ha hb (Nat.lt_trans (Choice.small x) (by decide)) (Nat.lt_trans (Choice.small y) (by decide))).trans ⟨Choice.same x y, congrArg which⟩

/-- `F` goes one way for some constructors and `other` for the rest. It's the same for a value that's equal. -/
theorem same_other.{u, v} {α : Sort u} {β : Sort v} (P : α → Prop) (F : (t : α) → (P t → β) → β) {x y : α} (h : x = y) (other : P x → β) : F x other = F y fun p => other (h ▸ p) := by
  cases h; rfl

end LeanLean.Compile
