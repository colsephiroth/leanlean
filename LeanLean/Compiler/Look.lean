import LeanLean.Machine.Layout
import LeanLean.Machine.Wide
import LeanLean.Runtime.Alloc.Heap
import LeanLean.Compiler.Glue

/-! # Layer 5: small steps for looking at a value

Like `Glue.lean`, this is what the command puts proofs together out of, and nobody has to read it. It says what the code finds where a layout tells it to look, and it holds for every
layout. -/

namespace LeanLean.Compile

variable {bits : Nat} {L : Layout} {c : Piece bits} {w : Word}

attribute [local instance] lowestFirst

/-- Where part `j` of the cell at `w` is, if the layout says `o`. -/
abbrev partAt (w : Word) (o : Nat) : Address bits := w.setWidth bits + BitVec.ofNat bits o

private theorem eight_room {parts : List (Part Made)} {j : Nat} {p : Part Made} (hp : parts[j]? = some p) (eight : p.kind.size = 8) (room : L.size (parts.map Part.kind) ≤ 2 ^ bits) : 8 ≤ 2 ^ bits := by
  have := L.part_inside (parts.map Part.kind) j p.kind (by rw [List.getElem?_map, hp]; rfl); omega

/-- **Math:** if the word w stands for a cell whose part j links to m, then the word at w + partAt(j) stands for m

**English:** a cell links to its parts, like a list links to its rest. Load the word at the right place in the cell, and it stands for that part.

**Goal:** Lean's data is cells that link to cells. Each time a function looks into a list, a tree or an expression, its proof takes this step.

**If:**
- `s`: the word `w` stands for a value with these parts.
- `hp`: part number `j` is a link to `m`.
- `ho`: `o` is the place of part `j` in the cell.

**Proof:** a word that stands for a value with parts, in memory that's on loan. And the number `j` of the part.
- `cell`: the value has parts, so there is a cell.
  Why: a constructor without parts has no part number `j`.
  - `at_`: part `j` is a word of its own, and there's one for each link.
    Why: a cell that has parts has a word for each of them. That's what it means that `w` stands for it.
  - `h`: the eight boxes at the place for part `j` have its word in them.
    Why: that's what the layout says about cells, eight times: once for each box.
  - `h (again)`: the code may look at those boxes, and it finds that word in them.
    Why: they're part of what's on loan. The place that the code works out is the same as the layout's.
  - `e`: so the load gives that word, and it stands for the part.
    Why: eight bytes in a row are one word, the lowest byte first. And when a word stands for a value, each link in its cell stands for that part. It's in the definition.

Now the code has a word that stands for a smaller value, and it can go on in the same way. That's how it gets through a list. Whether Lean's runtime really puts its values there is tested and not
proved. -/
theorem Stands.link {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {m : Made} {o : Nat} (hp : parts[j]? = some (.linked m))
    (ho : L.partAt (parts.map Part.kind) j = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨c.number (partAt w o)⟩).PartOf c ∧ Stands L c (c.number (partAt w o)) m := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words links _ there =>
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
  | cell _ _ _ room words links _ there =>
    have at_ : (linkedTo words parts)[j]? = some (.inside 8 n) := by rw [linkedTo_at, hp]; rfl
    have h := L.word_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number] at h
    exact fun x v e => there x v (h x v e)

/-- Load a `USize` or a `Float` from a cell, and the bits stand for the right number.

**Math:** let w stand for the cell(i, p₁ … pₖ) in the piece c, and pⱼ = special(q, n). Then the eight boxes at the place for part j are in c, and reads(q, the word in them) = n

**English:** the code gets a word that says where a value is, and loads eight boxes at the place for part `j`. It may look at those, and what it gets are bits that stand for the number that Lean says is there.

**Goal:** one part like that is enough to stop a function from looking at a value. With this step, it can load such a part like any other number.

**If:**
- `s`: the word `w` stands for a value with these parts.
- `hp`: part number `j` is a `USize` or a `Float`, and `n` is the number that Lean says for it.
- `ho`: `o` is the place of part `j` in the cell.

**Proof:** a word that stands for a value with parts, in memory that's on loan. And the number `j` of the part.
- `cell`: the value has parts, so there is a cell.
  Why: a constructor without parts has no part number `j`.
  - `at_`: part `j` is a word of its own in there.
    Why: a cell has a word for each `USize` and each `Float` in it. That's what it means that `w` stands for it.
  - `h`: the eight boxes at the place for part `j` have that word in them.
    Why: that's what the layout says about cells, eight times: once for each box.
  - `h (again)`: the code may look at those boxes, and it finds that word in them.
    Why: they're part of what's on loan. The place that the code works out is the same as the layout's.
  - `e`: so the load gives that word, and it stands for the number.
    Why: eight bytes in a row are one word, the lowest byte first. And the bits in a cell stand for the number that Lean says. It's in the definition.

For a `Float` that isn't a number, there are many words that the load can give. The next step of the code turns each of them into the one that Lean knows. -/
theorem Stands.special_word {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {k : Special} {n o : Nat} (hp : parts[j]? = some (.special k n))
    (ho : L.partAt (parts.map Part.kind) j = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨c.number (partAt w o)⟩).PartOf c ∧ (k.reads ⟨c.number (partAt w o)⟩).toNat = n := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words _ reads there =>
    have at_ : (linkedTo words parts)[j]? = some (.special k (words j).toNat) := by rw [linkedTo_at, hp]; rfl
    have h := L.word_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    have h : ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨words j⟩).PartOf c := fun x v e => there x v (h x v e)
    have e := number_is (eight_room hp rfl room) h
    rw [e]; exact ⟨h, reads j k n hp⟩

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
  | cell _ _ _ room words links _ there =>
    have at_ : (linkedTo words parts)[j]? = some (.inside 1 n) := by rw [linkedTo_at, hp]; rfl
    have h := L.byte_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ rfl
    simp only [linkedTo_kinds, ho, Part.number] at h
    exact one_box (there _ _ h)

/-- A number of any size in a cell, one box after the other. That's how numbers of two or four boxes get loaded, because a chip here only loads one or eight.

**Math:** let w stand for the cell(i, p₁ … pₖ) in the piece c, and pⱼ = inside(s, n). Then for every k < s, the box at partAt(j) + k is in c and says ⌊n / 2⁸ᵏ⌋ mod 256 -/
theorem Stands.inside_bytes {i : Nat} {parts : List (Part Made)} (s : Stands L c w (.cell i parts)) (j : Nat) {size n o : Nat} (hp : parts[j]? = some (.inside size n))
    (ho : L.partAt (parts.map Part.kind) j = o) (k : Nat) (hk : k < size) : ((⟨partAt w (o + k)⟩ : Ptr UInt8 bits).holds (.ofNat (n / 2 ^ (8 * k)))).PartOf c := by
  cases s with
  | bare => cases hp
  | cell _ _ _ room words links _ there =>
    have at_ : (linkedTo words parts)[j]? = some (.inside size n) := by rw [linkedTo_at, hp]; rfl
    have h := L.part_there (w.setWidth bits) ⟨i, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room) at_ hk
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

/-! ## Arrays, bytes and strings -/

/-- Where something is that comes `n` boxes after box `o` of the row at `w`. The number that changes stands first, because then a machine can add the other one while it loads. -/
abbrev itemAt (w : Word) (n o : Nat) : Address bits := (BitVec.ofNat bits n + w.setWidth bits) + BitVec.ofNat bits o

private theorem item_box (w : Word) (n o k : Nat) : (itemAt w n o : Address bits) + BitVec.ofNat bits k = w.setWidth bits + BitVec.ofNat bits (o + n + k) := by
  simp only [itemAt, BitVec.ofNat_add]; ac_rfl

private theorem says_word {a : Address bits} {o n : Nat} (h : Says c a o 8 n) {b : Address bits} (hb : ∀ k, b + BitVec.ofNat bits k = a + BitVec.ofNat bits (o + k)) :
    ((⟨b⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 n⟩).PartOf c := by
  intro x v hv
  rw [Account.holds_word] at hv
  split at hv <;> rename_i hx
  · have e : x = b + BitVec.ofNat bits (x - b).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← Option.some.inj hv]
    generalize (x - b).toNat = k at *
    rw [e, hb, h k hx]
    apply congrArg some; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    match k, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  · cases hv

private theorem says_byte {a : Address bits} {o : Nat} {b : UInt8} (h : Says c a o 1 b.toNat) {q : Address bits} (hq : q = a + BitVec.ofNat bits o) : ((⟨q⟩ : Ptr UInt8 bits).holds b).PartOf c := by
  have := h 0 (by decide)
  rw [Nat.add_zero, ← hq] at this
  exact one_box (by rw [this]; exact congrArg some (BitVec.eq_of_toNat_eq (by simp)))

private theorem item_first (w : Word) (n o : Nat) : (itemAt w n o : Address bits) = w.setWidth bits + BitVec.ofNat bits (o + n) := by simpa using item_box (bits := bits) w n o 0

/-- How many things there are in an array: the number that's there, and it fits. -/
theorem Stands.array_size {ms : List Made} (s : Stands L c w (.array ms)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o : Nat} (ho : L.rows.sizeAt = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 ms.length⟩).PartOf c ∧ L.rows.linksAt + 8 * ms.length ≤ 2 ^ 64 := by
  cases s with
  | array room size =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.1; have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.2
    exact ⟨says_word size fun k => by rw [partAt, ho, BitVec.add_assoc, BitVec.ofNat_add], by omega⟩
theorem Stands.bytes_size {bs : List UInt8} (s : Stands L c w (.bytes bs)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o : Nat} (ho : L.rows.sizeAt = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 bs.length⟩).PartOf c ∧ L.rows.bytesAt + bs.length ≤ 2 ^ 64 := by
  cases s with
  | bytes room size =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.1; have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.2
    exact ⟨says_word size fun k => by rw [partAt, ho, BitVec.add_assoc, BitVec.ofNat_add], by omega⟩
/-- What a string says there counts what's at its end too. -/
theorem Stands.text_size {bs : List UInt8} {l : Nat} (s : Stands L c w (.text bs l)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o e : Nat} (ho : L.rows.sizeAt = o) (he : L.rows.ends.length = e) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 (bs.length + e)⟩).PartOf c ∧ L.rows.textAt + (bs.length + e) ≤ 2 ^ 64 := by
  cases s with
  | text room size =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.1; have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.2
    rw [List.length_append, he] at room size
    exact ⟨says_word size fun k => by rw [partAt, ho, BitVec.add_assoc, BitVec.ofNat_add], by omega⟩
theorem Stands.text_letters {bs : List UInt8} {l : Nat} (s : Stands L c w (.text bs l)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o : Nat} (ho : L.rows.lettersAt = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 l⟩).PartOf c ∧ l < 2 ^ 64 := by
  cases s with
  | text _ _ letters small =>
    have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.1; have := Nat.pow_le_pow_right (n := 2) (by decide) narrow.2
    exact ⟨says_word letters fun k => by rw [partAt, ho, BitVec.add_assoc, BitVec.ofNat_add], by omega⟩

/-- Link `i` of an array: the word that's there stands for what's at place `i`. -/
theorem Stands.item {ms : List Made} (s : Stands L c w (.array ms)) (narrow : 3 ≤ bits) (i : Nat) {m : Made} {o : Nat} (hm : ms[i]? = some m) (ho : L.rows.linksAt = o) :
    ((⟨itemAt w (i * 8) o⟩ : Ptr UInt64 bits).holds ⟨c.number (itemAt w (i * 8) o)⟩).PartOf c ∧ Stands L c (c.number (itemAt w (i * 8) o)) m := by
  cases s with
  | array _ _ words links there =>
    have p : 8 ≤ 2 ^ bits := Nat.pow_le_pow_right (n := 2) (by decide) narrow
    have h := says_word (there i (List.getElem?_eq_some_iff.1 hm).1) (b := itemAt w (i * 8) o) fun k => by rw [item_box, ho, Nat.mul_comm i 8]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    have e := number_is p h
    rw [e]; exact ⟨h, links i m hm⟩
theorem Stands.byte {bs : List UInt8} (s : Stands L c w (.bytes bs)) (i : Nat) {b : UInt8} {o : Nat} (hb : bs[i]? = some b) (ho : L.rows.bytesAt = o) :
    ((⟨itemAt w i o⟩ : Ptr UInt8 bits).holds b).PartOf c := by
  cases s with | bytes _ _ there => exact says_byte (there i b hb) (by rw [item_first, ho])
theorem Stands.text_byte {bs : List UInt8} {l : Nat} (s : Stands L c w (.text bs l)) (i : Nat) {b : UInt8} {o : Nat} (hb : bs[i]? = some b) (ho : L.rows.textAt = o) :
    ((⟨itemAt w i o⟩ : Ptr UInt8 bits).holds b).PartOf c := by
  cases s with
  | text _ _ _ _ there =>
    exact says_byte (there i b (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb)) (by rw [item_first, ho])

private theorem array_at {α : Type} [MadeOf α] {xs : Array α} {i : Nat} (h : i < xs.size) : (xs.toList.map made)[i]? = some (made (xs.getInternal i h)) := by
  rw [List.getElem?_map, List.getElem?_eq_some_iff.2 ⟨h, rfl⟩]; rfl

/-! The same, said the way that a function says it. The address can be written in any way that comes to the same. -/

section
variable {α : Type} [MadeOf α] {xs : Array α} {b : ByteArray} {t : String}

/-- An array inside a type of its own has another instance, and that one says the same. -/
theorem Stands.as_row {m m' : Made} (s : Stands L c w m) (h : m = m') : Stands L c w m' := h ▸ s

theorem Stands.size_of_array (s : Stands L c w (.array (xs.toList.map made))) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o p : Nat} (ho : L.rows.sizeAt = o) (hp : L.rows.linksAt = p) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 xs.size⟩).PartOf c ∧ p + 8 * xs.size ≤ 2 ^ 64 := by
  have := Stands.array_size s narrow ho
  rwa [List.length_map, hp] at this
theorem Stands.size_of_bytes (s : Stands L c w (made b)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o p : Nat} (ho : L.rows.sizeAt = o) (hp : L.rows.bytesAt = p) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 b.size⟩).PartOf c ∧ p + b.size ≤ 2 ^ 64 := by
  have := Stands.bytes_size s narrow ho
  rwa [hp] at this
theorem Stands.size_of_text (s : Stands L c w (made t)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o p e : Nat} (ho : L.rows.sizeAt = o) (hp : L.rows.textAt = p) (he : L.rows.ends.length = e) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 (t.toByteArray.size + e)⟩).PartOf c ∧ p + (t.toByteArray.size + e) ≤ 2 ^ 64 := by
  have := Stands.text_size s narrow ho he
  rwa [hp] at this
theorem Stands.letters_of_text (s : Stands L c w (made t)) (narrow : 3 ≤ bits ∧ bits ≤ 64) {o : Nat} (ho : L.rows.lettersAt = o) :
    ((⟨partAt w o⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 t.length⟩).PartOf c ∧ t.length < 2 ^ 64 := Stands.text_letters s narrow ho

theorem Stands.item_of_array (s : Stands L c w (.array (xs.toList.map made))) (narrow : 3 ≤ bits) (i : Nat) (h : i < xs.size) {o : Nat} (ho : L.rows.linksAt = o) {a : Address bits} (ha : a = itemAt w (i <<< 3) o) :
    ((⟨a⟩ : Ptr UInt64 bits).holds ⟨c.number a⟩).PartOf c ∧ Stands L c (c.number a) (made (xs.getInternal i h)) := by
  rw [ha, Nat.shiftLeft_eq]
  exact Stands.item s narrow i (array_at h) ho
theorem Stands.byte_of_bytes (s : Stands L c w (made b)) (i : Nat) (h : i < b.size) {o : Nat} (ho : L.rows.bytesAt = o) {a : Address bits} (ha : a = itemAt w i o) :
    ((⟨a⟩ : Ptr UInt8 bits).holds (b.get i h)).PartOf c := by
  rw [ha]
  exact Stands.byte s i (List.getElem?_eq_some_iff.2 ⟨h, rfl⟩) ho
theorem Stands.byte_of_text (s : Stands L c w (made t)) (i : Nat) (h : i < t.toByteArray.size) {o : Nat} (ho : L.rows.textAt = o) {a : Address bits} (ha : a = itemAt w i o) :
    ((⟨a⟩ : Ptr UInt8 bits).holds (t.toByteArray.get i h)).PartOf c := by
  rw [ha]
  exact Stands.text_byte s i (List.getElem?_eq_some_iff.2 ⟨h, rfl⟩) ho
end

/-- If the place is a plain number, the whole way there is one too. -/
theorem straight_there (w : Word) (n o : Nat) : (partAt w (o + n) : Address bits) = itemAt w n o := (item_first w n o).symm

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

/-! In a cell, such a number is two or four bytes. The code loads them one by one, moves each one to its place and lays them over each other. -/

/-- **Math:** m or n · 2ˢ = m + 2ˢ · n, if m < 2ˢ -/
theorem laid_over {a b : Num} {m n s : Nat} (ha : a.eval xs gs = BitVec.ofNat 64 m) (hb : b.eval xs gs = BitVec.ofNat 64 n) (hs : s < 64) (h : m < 2 ^ s) :
    (Num.two .or a (.two .shl b (.lit s))).eval xs gs = BitVec.ofNat 64 (m + 2 ^ s * n) := by
  rw [or_nat ha (shl_nat hb (lit_is s) hs), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
theorem two_there {a b : Num} {u v : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64) :
    (Num.two .or a (.two .shl b (.lit 8))).eval xs gs = BitVec.ofNat 64 (twoBytes u v).toNat := by
  have hu := u.toNat_lt; have hv := v.toNat_lt
  rw [laid_over (nat_of_byte ha) (nat_of_byte hb) (by decide) hu, twoBytes, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem four_there {a b d₂ d₃ : Num} {u v w x : UInt8} (ha : a.eval xs gs = u.toBitVec.setWidth 64) (hb : b.eval xs gs = v.toBitVec.setWidth 64)
    (hc : d₂.eval xs gs = w.toBitVec.setWidth 64) (hd : d₃.eval xs gs = x.toBitVec.setWidth 64) :
    (Num.two .or (.two .or (.two .or a (.two .shl b (.lit 8))) (.two .shl d₂ (.lit 16))) (.two .shl d₃ (.lit 24))).eval xs gs = BitVec.ofNat 64 (fourBytes u v w x).toNat := by
  have hu := u.toNat_lt; have hv := v.toNat_lt; have hw := w.toNat_lt; have hx := x.toNat_lt
  rw [laid_over (laid_over (laid_over (nat_of_byte ha) (nat_of_byte hb) (by decide) hu) (nat_of_byte hc) (by decide) (by omega)) (nat_of_byte hd) (by decide) (by omega),
    fourBytes, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- What a byte says is a number below 256. -/
theorem byte_number {k n : Nat} (small : n < 256) (h : (gs[k]?.getD default).value = .byte (UInt8.ofNat n).toBitVec) : (Num.got k).eval xs gs = BitVec.ofNat 64 n := by
  rw [byte_is k (.ofNat n) h]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem u64_from {x : UInt64} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toBitVec := by rw [h]; simp
theorem u8_from {x : UInt8} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x.toBitVec.setWidth 64 := by rw [h]; apply BitVec.eq_of_toNat_eq; simp
theorem bool_from {x : Bool} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = if x then 1 else 0 := by rw [h]; cases x <;> rfl

/-- As a number, `true` is 1. -/
theorem bool_nat {x : Bool} (h : a.eval xs gs = if x then 1 else 0) : a.eval xs gs = BitVec.ofNat 64 x.toNat := by rw [h]; cases x <;> rfl
theorem bool_u64 {x : Bool} (h : a.eval xs gs = if x then 1 else 0) : a.eval xs gs = x.toUInt64.toBitVec := by rw [h]; cases x <;> rfl

/-- What a string says there counts what's at its end too, so that goes off. -/
theorem without_ends {n e : Nat} (h : a.eval xs gs = BitVec.ofNat 64 (n + e)) : (Num.two .sub a (.lit e)).eval xs gs = BitVec.ofNat 64 n := by
  rw [sub_is h (lit_is e), BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem word_from {x : Word} (h : a.eval xs gs = BitVec.ofNat 64 x.toNat) : a.eval xs gs = x := by rw [h]; simp

/-! ## Which constructor is it? -/

/-- What's known about a value before anybody looked at it, from its type alone.

**Math:** m = cell(t, ps) for some ps, and ps = [] exactly if t ∈ empty

**English:** `m` is a cell for constructor number `t`, and `empty` are the numbers of the constructors that have no parts. -/
def Shaped (m : Made) (t : Nat) (empty : List Nat) : Prop := ∃ parts, m = .cell t parts ∧ parts.isEmpty = empty.contains t

theorem Shaped.small {m : Made} {t : Nat} {empty : List Nat} (h : Shaped m t empty) (s : Stands L c w m) : t < 256 := by
  obtain ⟨parts, rfl, -⟩ := h; cases s <;> assumption

/-- **Math:** if the word a stands for a value with the constructor t, then a = bare(i) ⇔ t = i

**English:** the code compares the word of a value with a fixed number. The two are the same exactly if the value is constructor number `i`, one that has no parts, like the empty list.

**Goal:** Lean's functions ask all the time if a list is empty or a tree has ended. The answer comes from a single compare instruction, and this says that it's the right answer.

**If:**
- `ha`: `w` is the word that the code compares.
- `s`: that word stands for the value.
- `h`: the value was made by constructor `t`.
- `hi`: constructor `i` has no parts.
- `small`: `i` is below 256.
- `hb`: `b` is the fixed number that the code compares with.

**Proof:** a word that stands for a value, and what kind of value it can be. A constructor without parts is only a number in the word. One with parts is the address of a cell.
- `Stands`: there are two cases.
  Why: either the word is a number for a constructor without parts, or it's an address. Those are the only two ways to stand for such a value.
- `bare`: if it's a number, two constructors never have the same one.
  Why: the layout has a proof of that. So the words are the same exactly if the constructors are.
- `cell`: if it's an address, it's never the same as such a number.
  Why: the layout keeps the two apart, and has a proof of that. In Lean's own layout, an address ends in a 0 and those numbers end in a 1.
  - `mp`: so if they were the same, that would be a contradiction, and from that anything follows.
    Why: the layout has the proof that an address never is one of those numbers.
  - `mpr`: and then the value isn't constructor number `i` either.
    Why: it's in a cell, so it has parts, and `i` has none.

So one comparison is enough, and it never says yes for the wrong value. If no such number fits, there is a cell, and the box with the tag says which constructor it is. -/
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
  | cell _ _ _ room words _ _ there =>
    have h := L.tag_there (w.setWidth bits) ⟨t, linkedTo words parts⟩ (by simpa only [linkedTo_kinds] using room)
    exact one_box (there _ _ h)

/-- **Math:** a = b implies a = plain(x), if plain(x) = b -/
theorem along_is {α : Type} [Along α] {x : α} {n : UInt64} (is : plain x = n) (ha : a.eval xs gs = n.toBitVec) : a.eval xs gs = (plain x).toBitVec := by rw [is]; exact ha
theorem along_lit {α : Type} [Along α] {x : α} {n : Nat} (is : plain x = UInt64.ofNat n) (ha : a.eval xs gs = BitVec.ofNat 64 n) : a.eval xs gs = (plain x).toBitVec := by rw [is]; exact ha

/-- The lowest byte of a `USize`. -/
theorem low_of_usize {x : USize} (h : a.eval xs gs = (plain x).toBitVec) : a.low xs gs = x.toUInt8.toBitVec := by
  rw [Num.low, h]; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth]; exact (congrArg (· % 2 ^ 8) (Along.usize_nat x).symm).trans (USize.toNat_toUInt8 x).symm)

/-- What the function loaded are the bits of this `USize`. -/
theorem usize_there {x : USize} {v : Word} (h : (Special.usize.reads ⟨v⟩).toNat = (plain x).toNat) (ha : a.eval xs gs = v) : a.eval xs gs = (plain x).toBitVec := by
  rw [← UInt64.toNat_inj.1 h]; exact ha

/-- The usual bits for a `Float`, as something that a machine can work out. -/
def usualNum (a : Num) : Num :=
  .two .xor (.two .mul (.two .shr (.two .add (.two .and a (.two .shr (.not (.lit 0)) (.lit 1))) (.two .shr (.not (.lit 0)) (.lit 12))) (.lit 63)) (.two .xor a (.two .shl (.lit 0x7ff80000) (.lit 32)))) a
theorem usual_num {v : Word} (ha : a.eval xs gs = v) : (usualNum a).eval xs gs = (Point.fast ⟨v⟩).toBitVec := by
  simp only [usualNum, Num.eval, ha]; rfl
theorem along_usual {α : Type} [Along α] {x : α} {n : UInt64} (is : plain x = Point.fast n) (ha : a.eval xs gs = n.toBitVec) : (usualNum a).eval xs gs = (plain x).toBitVec := by rw [usual_num ha, is]
/-- What the function loaded are bits for this `Float`. Lean's own ones come out of them. -/
theorem float_there {x : Float} {v : Word} (h : (Special.float.reads ⟨v⟩).toNat = (plain x).toNat) (ha : a.eval xs gs = v) : (usualNum a).eval xs gs = (plain x).toBitVec := by
  rw [← UInt64.toNat_inj.1 h, usual_num ha, ← Point.usual_fast]; rfl

theorem is_tag {t i : Nat} (ht : t < 256) (hi : i < 256) (ha : a.eval xs gs = BitVec.ofNat 64 t) : (Cond.same a (.lit i)).holds xs gs ↔ t = i :=
  same_nat ha (lit_is i) (by omega) (by omega)

theorem not_nil (t : Nat) : ([] : List Nat).contains t = false := rfl
theorem not_more {t i : Nat} {rest : List Nat} (h : ¬ t = i) (more : rest.contains t = false) : (i :: rest).contains t = false := by
  rw [List.contains_cons, more, Bool.or_false]; exact beq_eq_false_iff_ne.2 h

/-- Knowing which value it is, `m` can be written another way. -/
theorem Stands.now {α : Type} [MadeOf α] {v v' : α} (s : Stands L c w (made v)) (h : v = v') : Stands L c w (made v') := h ▸ s

/-! ## Looking at what's on loan, for the account -/

theorem Ledger.seeWord {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Erased (Piece bits))} (h : Ledger start lent ws held) (i : Nat)
    {l : Piece bits} (is : lent[i]? = some l) (p : Ptr UInt64 bits) (x : UInt64) (part : (p.holds x).PartOf l) : Ledger start lent (.gotWord p.addr x.toBitVec :: ws) held := by
  simpa using h.lookLentWord (c := .mk l) (on_loan i is) p (.mk x) (by simpa using part)
theorem Ledger.seeByte {start : Piece bits} {lent : List (Piece bits)} {ws : List (Act bits)} {held : List (Erased (Piece bits))} (h : Ledger start lent ws held) (i : Nat)
    {l : Piece bits} (is : lent[i]? = some l) (p : Ptr UInt8 bits) (x : UInt8) (part : (p.holds x).PartOf l) : Ledger start lent (.got p.addr x.toBitVec :: ws) held := by
  simpa using h.lookLent (c := .mk l) (on_loan i is) p (.mk x) (by simpa using part)

/-- A name that's known by its number has that number. -/
theorem which_named {α : Type} [Choice α] {b : UInt8} {x : Erased α} (h : which x.out = b.toNat) (ha : a.eval xs gs = BitVec.ofNat 64 b.toNat) :
    a.eval xs gs = BitVec.ofNat 64 (which (Choice.named b x h)) := ha.trans (congrArg (BitVec.ofNat 64) (Choice.which_named h).symm)
/-- And a `Bool` that's known by its number is that number in a register too. -/
theorem bool_by {n : UInt64} {x : Erased Bool} (h : x.out.toNat = n.toNat) (ha : a.eval xs gs = n.toBitVec) : a.eval xs gs = if boolBy n x h then 1 else 0 :=
  bool_from (ha.trans (by rw [boolBy_toNat]; simp))
/-- **Math:** if a and b hold the numbers of x and y, then a = b ⇔ x = y

**English:** to see if two names are the same, like two days of a week, the code only compares their numbers.

**Goal:** Lean's source has many small types that are only a choice between names, like the kinds of a token. Asking if two are the same has to give the right answer without going through the names.

**If:**
- `ha`: the first register has the number of `x`.
- `hb`: the second one has the number of `y`.

**Proof:** a type that's a choice between names. Lean gives each name a number: the first one is 0, the next one is 1. And it comes with two proofs: the numbers are all below 256, and two names never
have the same number.
- `Compile.same_nat`: nothing got lost on the way in.
  Why: a register has room for numbers up to 2⁶⁴ - 1, and these are below 256. So the registers are the same exactly if the numbers are.
  Math: `which x < 256` is which(x) < 256
- `end`: and the numbers are the same exactly if the names are.
  Why: one way is clear: the same name has the same number. The other way is the proof that comes with the type.
  Math: `which x = which y → x = y` is which(x) = which(y) ⇒ x = y

So a question about names becomes a single compare instruction. For the days of a week, or any other type like that, Lean finds the two proofs by going through all the names. -/
theorem same_choice {b : Num} {α : Type} [Choice α] {x y : α} (ha : a.eval xs gs = BitVec.ofNat 64 (which x)) (hb : b.eval xs gs = BitVec.ofNat 64 (which y)) :
    (Cond.same a b).holds xs gs ↔ x = y :=
  (same_nat ha hb (Nat.lt_trans (Choice.small x) (by decide)) (Nat.lt_trans (Choice.small y) (by decide))).trans ⟨Choice.same x y, congrArg which⟩

/-- `F` goes one way for some constructors and `other` for the rest. It's the same for a value that's equal. -/
theorem same_other.{u, v} {α : Sort u} {β : Sort v} (P : α → Prop) (F : (t : α) → (P t → β) → β) {x y : α} (h : x = y) (other : P x → β) : F x other = F y fun p => other (h ▸ p) := by
  cases h; rfl

end LeanLean.Compile
