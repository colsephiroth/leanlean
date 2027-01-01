import LeanLean.Machine.Buf
import LeanLean.Machine.Account
import LeanLean.Machine.Along

/-! # Layer 5: what a value looks like in memory

A list, an `Option` or a type of your own is made of cells: one for each constructor that has something in it. This file says what that means, in two steps that have nothing to do
with each other:

1. **Which cells there are.** `Made` says what a value is made of. That comes from the type alone, and there's nothing in it about bytes.
2. **Which bytes a cell turns into.** That's a `Layout`, and it can be swapped. Lean's own is the first one, in `LeanLayout.lean`.

`Stands` puts the two together: this word stands for this value, in this piece of memory. All that's proved about it here holds for every layout. The rest of the compiler asks a layout
only where something gets loaded.

To know what a claim about a list promises, read this file and the layout that it's about.
-/

namespace LeanLean

universe u v
variable {bits : Nat}

/-! ## What a value is made of -/

/-- A part of a cell.

**Math:** inside(s, n) for numbers s and n, special(k, n) for a number n and a k ∈ {usize, float}, or linked(x) for an x ∈ α

**English:** either a number that sits right in the cell and takes up `size` boxes there, or a link to something that has its own place. What `α` is depends on who's talking: the value that
the link leads to, or the word that's really there. A `USize` and a `Float` are numbers in the cell too, but `special` ones: `Along.lean` says why. There the `n` also depends on who's talking: the bits that Lean says for
the number, or the ones that are really there. -/
inductive Part (α : Type) where
  | inside (size n : Nat)
  | special (kind : Special) (n : Nat)
  | linked (x : α)
  deriving Inhabited

/-- **Math:** w₀ + 2⁶⁴ · w₁ + 2¹²⁸ · w₂ + …

**English:** the number that these words say, the lowest one first. -/
def wordsNat : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * wordsNat ws

/-- What kind of block it is: a cell for a constructor, one of the three rows, or a big number. All but a cell say how many boxes they have, because they can have more than they need. An array's links are its parts. Bytes, letters
and the words of a number are in here, and so is whether the number is below 0.

Or it's a reference, something that can be changed. Then the books give it a number, and it always has one link, to what's in it now. -/
inductive Form where
  | cell
  | array (room : Nat)
  | bytes (room : Nat) (items : List UInt8)
  | text (room : Nat) (items : List UInt8) (letters : Nat)
  | big (room : Nat) (words : List Word) (below : Bool)
  | ref (number : Nat)

/-- Is it one of the rows, or a big number? Their heads say a size of 0. -/
def Form.isRow : Form → Bool
  | .cell | .ref _ => false
  | _ => true

/-- Is it a reference? -/
def Form.isRef : Form → Bool
  | .ref _ => true
  | _ => false

/-- What the books say about one cell: where it is, which constructor it's for, how many hold it, and its parts. `none` is for a cell that stays for good, so nobody counts any more. -/
structure Obj where
  at_   : Word
  tag   : Nat
  count : Option Nat
  parts : List (Part Word)
  form  : Form := .cell

/-- **Math:** the smallest set with number(s, n), nat(n), int(i), other, fn(P) for a relation P, cell(i, p₁ … pₖ), where each pⱼ is inside(s, n) or linked(m), array(m₁ … mₖ), bytes(b₁ … bₖ) and text(b₁ … bₖ, l) for bytes bⱼ, and ref(i)

**English:** what a value is made of.
- `number`: a number of a fixed size, that many boxes. A `Bool` is one too, and so is a type that's only a choice between names.
- `nat`: a number of any size.
- `int`: a whole number, and it can be below 0.
- `cell`: constructor number `tag`, with these parts. Proofs and types aren't there when a program runs, so they aren't parts. A `USize` or a `Float` that somebody links to has a cell of its own, with only that number in it.
- `array`: an `Array`, with a link for each thing in it.
- `bytes`: a `ByteArray`. The bytes sit right in it.
- `text`: a `String`. That's bytes too, and it also says how many letters they make, because a letter can take up to four bytes.
- `fn`: a function. It says itself which words stand for it, by the cells that the word leads to. `Compiler/Functions.lean` has more on that.
- `ref`: a reference. It says which one it is, and not what's in it, because that can change.
- `other`: something that we can't describe yet. -/
inductive Made where
  | number (size n : Nat)
  | nat (n : Nat)
  | int (i : Int)
  | cell (tag : Nat) (parts : List (Part Made))
  | array (items : List Made)
  | bytes (items : List UInt8)
  | text (items : List UInt8) (letters : Nat)
  | fn (stands : List Obj → Word → Prop)
  | ref (number : Nat)
  | other

/-- The types that we can describe. You never write this yourself: `compile_def` works it out for a type of your own.

**Math:** a map made : α → Made

**English:** what the values of this type are made of. -/
class MadeOf (α : Type u) where
  made : α → Made

export MadeOf (made)

/-- A type that's only a choice between names, like `inductive Color | red | green | blue`. A program has the number of the name, and that's all.

**Math:** an injective map which : α → {0, …, 255}

**English:** the first name is 0, the next one is 1, and so on. -/
class Choice (α : Type) where
  which : α → Nat
  small : ∀ x, which x < 256
  same  : ∀ x y, which x = which y → x = y

export Choice (which)

instance {α : Type} [Choice α] : MadeOf α where
  made x := .number 1 (which x)

/-- `x`, by its number `n`. Machine code only has the number.

**Math:** the x with which(x) = n -/
noncomputable def Choice.named {α : Type} [Choice α] (n : UInt8) (x : Erased α) (_ : which x.out = n.toNat) : α := x.out
theorem Choice.named_is {α : Type} [Choice α] {x : α} {n : UInt8} (h : which x = n.toNat) : x = named n (.mk x) (by rw [Erased.out_mk]; exact h) := (Erased.out_mk x).symm
theorem Choice.which_named {α : Type} [Choice α] {n : UInt8} {x : Erased α} (h : which x.out = n.toNat) : which (named n x h) = n.toNat := h
attribute [irreducible] Choice.named

/-- `x`, by the number `n` that stands for it: 1 for `true`, and 0 for `false`. Machine code only has the number, and nobody has to ask which one it is.

**Math:** the x with toNat(x) = n -/
noncomputable def boolBy (n : UInt64) (x : Erased Bool) (_ : x.out.toNat = n.toNat) : Bool := x.out
theorem boolBy_is {x : Bool} {n : UInt64} (h : x.toNat = n.toNat) : x = boolBy n (.mk x) (by rw [Erased.out_mk]; exact h) := (Erased.out_mk x).symm
theorem boolBy_toNat {n : UInt64} {x : Erased Bool} (h : x.out.toNat = n.toNat) : (boolBy n x h).toNat = n.toNat := h
attribute [irreducible] boolBy

/-- The number fits in one box. -/
theorem Choice.in_byte {α : Type} [Choice α] (x : α) : which x = (UInt8.ofNat (which x)).toNat := by
  rw [UInt8.toNat_ofNat']; exact (Nat.mod_eq_of_lt (small x)).symm

/-- In a register it's that number too. -/
instance {α : Type} [Choice α] : Passed α bits where
  words x := [BitVec.ofNat 64 (which x)]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := Choice.same x y (by
    have := congrArg BitVec.toNat (List.cons.inj h).1
    have := Choice.small x; have := Choice.small y
    simp only [BitVec.toNat_ofNat] at *; omega)

/-- A `USize` or a `Float` is 64 bits in a register too: the ones that Lean says for it. That's how our own functions hand them to each other. Lean's own programs put a `Float` in another kind of register. -/
instance {α : Type} [Along α] : Passed α bits where
  words x := [(plain x).toBitVec]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := Along.same x y (UInt64.toBitVec_inj.1 (List.cons.inj h).1)

instance : MadeOf UInt8 where made x := .number 1 x.toNat
instance : MadeOf UInt16 where made x := .number 2 x.toNat
instance : MadeOf UInt32 where made x := .number 4 x.toNat
instance : MadeOf Char where made x := .number 4 x.toNat
instance : MadeOf UInt64 where made x := .number 8 x.toNat
instance : MadeOf Bool where made x := .number 1 x.toNat
instance : MadeOf Nat where made n := .nat n
/-- **Math:** made(x) = cell(0, special(k, plain(x))), with k = usize for a `USize` and k = float for a `Float` -/
instance {α : Type} [Along α] : MadeOf α where made x := .cell 0 [.special (Along.special α) (plain x).toNat]
instance : MadeOf Int where made i := .int i

/-- **Math:** made([]) = cell(0) and made(x :: xs) = cell(1, linked(made x), linked(made xs))

**English:** `[]` has no parts, and `x :: xs` has two. The numbers in a `List UInt64` are links as well, because a list doesn't know what's in it. -/
instance {α : Type} [MadeOf α] : MadeOf (List α) where
  made := go
where
  go : List α → Made
    | [] => .cell 0 []
    | x :: xs => .cell 1 [.linked (made x), .linked (go xs)]

/-- **Math:** made(none) = cell(0) and made(some x) = cell(1, linked(made x)) -/
instance {α : Type} [MadeOf α] : MadeOf (Option α) where
  made
    | none => .cell 0 []
    | some x => .cell 1 [.linked (made x)]

/-- **Math:** made(x, y) = cell(0, linked(made x), linked(made y)) -/
instance {α : Type u} {β : Type v} [MadeOf α] [MadeOf β] : MadeOf (α × β) where
  made x := .cell 0 [.linked (made x.1), .linked (made x.2)]

/-- **Math:** made(ok(x)) = cell(0, linked(made x)) and made(error(e)) = cell(1, linked(made e))

**English:** what comes of an `IO` or an `EIO`: the answer or the error. In Lean's own logic there's something for the world in there too, and like a proof, that's gone when the program runs. -/
instance {ε σ α : Type} [MadeOf ε] [MadeOf α] : MadeOf (EST.Out ε σ α) where
  made
    | .ok x _ => .cell 0 [.linked (made x)]
    | .error e _ => .cell 1 [.linked (made e)]

/-- **Math:** made(x, world) = made(x)

**English:** what comes of a `BaseIO` or an `ST`, which has no errors. -/
instance {σ α : Type} [MadeOf α] : MadeOf (ST.Out σ α) where
  made x := made x.val

/-- **Math:** made(#[x₁, …, xₖ]) = array(made x₁, …, made xₖ) -/
instance {α : Type} [MadeOf α] : MadeOf (Array α) where made xs := .array (xs.toList.map made)

/-- **Math:** made(b) = bytes(b₁ … bₖ) -/
instance : MadeOf ByteArray where made b := .bytes b.data.toList

/-- **Math:** made(s) = text(b₁ … bₖ, |s|), where b₁ … bₖ are the bytes of s in UTF-8 and |s| is how many letters it has -/
instance : MadeOf String where made s := .text s.toByteArray.data.toList s.length

/-! Nobody can say yet what these look like. A value can still have some of them in it, as long as the function doesn't look there. -/

instance : MadeOf Float32 where made _ := .other
instance : MadeOf FloatArray where made _ := .other
instance {α : Type} : MadeOf (Thunk α) where made _ := .other
instance {α : Type} : MadeOf (Task α) where made _ := .other
instance {α β : Type} : MadeOf (α → β) where made _ := .other

/-- How many cells of a value can sit one in another. That's what gets smaller when a function goes through a value of your own type, so a claim can say how much stack it takes.

**Math:** deep(c) = 0 for a constructor c without a part of the same type, and otherwise 1 + the biggest deep(x) of those parts x

**English:** for a tree, that's how high it is. For a list the claims say `xs.length`, which is the same number. -/
class Deep (α : Type) where
  deep : α → Nat

export Deep (deep)

/-! ## Which bytes that is -/

/-- What a layout knows about a part before it sees the value: how many boxes the number takes, or that it's a link. That comes from the type. -/
inductive Kind where
  | inside (size : Nat)
  | special (kind : Special)
  | linked
  deriving DecidableEq, Repr

/-- **English:** a link always takes eight boxes, whatever size an address has, like the heap's notes. -/
def Kind.size : Kind → Nat
  | inside s => s
  | special _ => 8
  | linked => 8

namespace Part

def kind {α : Type} : Part α → Kind
  | inside s _ => .inside s
  | special k _ => .special k
  | linked _ => .linked

/-- **Math:** number(inside(s, n)) = n and number(linked(w)) = w

**English:** what the boxes of this part have in them, as a number. -/
def number : Part Word → Nat
  | inside _ n => n
  | special _ n => n
  | linked w => w.toNat

end Part

/-- One cell, the way it is in memory: the links are words by now. -/
structure Cell where
  tag   : Nat
  parts : List (Part Word)

/-- How to put a small number in a word, so that nobody takes it for an address.

**Math:** word(n) = 2ˢ · n + p, with p < 2ˢ and s < 64

**English:** move the number up by `shift` bits, and put `plus` in the bits that are free then. To get the number back, move it down again. -/
structure InWord where
  shift : Nat
  plus  : Nat
  fits  : plus < 2 ^ shift := by decide
  short : shift < 64 := by decide

def InWord.of (i : InWord) (n : Nat) : Nat := 2 ^ i.shift * n + i.plus

/-- Where things are in an array, a `ByteArray` and a `String`, counted from where it starts.

**Math:** five numbers, and a list of bytes

**English:** these three have no constructor number, only a size and then one thing after the other.
- `sizeAt`: where it says how many there are, in eight boxes.
- `linksAt`: where the links of an array begin, eight boxes for each.
- `bytesAt`: where the bytes of a `ByteArray` begin.
- `lettersAt`: where a string says how many letters it has, in eight boxes.
- `textAt`: where the bytes of a string begin.
- `ends`: what comes after the last byte of a string. The size of a string counts that too. -/
structure Rows where
  sizeAt    : Nat
  linksAt   : Nat
  bytesAt   : Nat
  lettersAt : Nat
  textAt    : Nat
  ends      : List UInt8

/-- **How cells sit in memory.** Everything about bytes is in here, and nothing else in the compiler knows any of it.

**Math:** numbers tagAt, partAt(ks, i) and size(ks) for every list of kinds ks, an injective map bare : {0, …, 255} → Word, a way to put numbers in words, and a set real ⊆ Word without any
bare(i), such that the box tagAt and the rows {partAt(ks, i), …, partAt(ks, i) + size(ksᵢ) − 1} share no box and end before size(ks)

**English:**
- `size`: how many boxes a cell with such parts takes.
- `tagAt`: which of its boxes says which constructor it is. That's the same for all cells, because you have to look there before you know anything else.
- `partAt`: where part `i` starts.
- `bare`: a constructor with no parts needs no cell, only a word.
- `alone`: a number that somebody links to: does it go into the link itself, or does it get a cell of its own?
- `nat`: the same for a `Nat`, as long as it's small enough.
- `intBits`: an `Int` that fits in so many bits goes into a word too. Below 0, it's counted down from 2 to that power, as chips do it, and then it's put there like a `Nat`.
- `real`: which words can be the address of a cell. No `bare` one can.
- `rows`: where things are in an array, a `ByteArray` and a `String`.

The lowest byte of a number always comes first. -/
structure Layout where
  size   : List Kind → Nat
  tagAt  : Nat
  partAt : List Kind → Nat → Nat
  bare   : Nat → Word
  alone  : (size : Nat) → Option InWord
  nat    : InWord
  intBits : Nat
  real   : Word → Prop
  rows   : Rows
  tag_inside  : ∀ ks, tagAt < size ks
  part_inside : ∀ ks i k, ks[i]? = some k → partAt ks i + k.size ≤ size ks
  tag_apart   : ∀ ks i k, ks[i]? = some k → tagAt < partAt ks i ∨ partAt ks i + k.size ≤ tagAt
  parts_apart : ∀ ks i j k l, i ≠ j → ks[i]? = some k → ks[j]? = some l → partAt ks i + k.size ≤ partAt ks j ∨ partAt ks j + l.size ≤ partAt ks i
  bare_once   : ∀ i j, i < 256 → j < 256 → bare i = bare j → i = j
  bare_unreal : ∀ i, i < 256 → ¬ real (bare i)
  int_fits    : 0 < intBits ∧ nat.of (2 ^ intBits) ≤ 2 ^ 64

namespace Layout

/-- **Math:** −2ᵇ ≤ 2i < 2ᵇ, where b is `intBits`

**English:** is this `Int` small enough for a word? -/
def Holds (L : Layout) (i : Int) : Prop := -2 ^ L.intBits ≤ 2 * i ∧ 2 * i < 2 ^ L.intBits

/-- **Math:** word(i mod 2ᵇ)

**English:** the number in the word for a small `Int`. For Lean's own layout, 3 is 2 · 3 + 1, and −1 is 2 · (2³² − 1) + 1. -/
def intOf (L : Layout) (i : Int) : Nat := L.nat.of (BitVec.ofInt L.intBits i).toNat

/-- **Math:** bytes(a, c) has the tag of c at a + tagAt, and byte k of part i at a + partAt(i) + k. It has no other box.

**English:** the memory that a cell turns into, if it starts at `a`. A cell can have boxes that nothing is said about, like Lean's own count of how many hold it. Those aren't in here, so whoever
looks at a cell can't count on them. All of it lies in the `size` boxes from `a` on. -/
def bytes (L : Layout) (a : Address bits) (c : Cell) : Piece bits := fun x =>
  let d := (x - a).toNat
  if d = L.tagAt then some (BitVec.ofNat 8 c.tag)
  else c.parts.zipIdx.findSome? fun (p, i) =>
    let from_ := L.partAt (c.parts.map Part.kind) i
    if from_ ≤ d ∧ d < from_ + p.kind.size then some (BitVec.ofNat 8 (p.number / 2 ^ (8 * (d - from_)))) else none

end Layout

/-! ## Which word stands for which value -/

/-- Put words in the place of the links, and of the numbers that have a way of their own. -/
def linkedTo {α : Type} (words : Nat → Word) (parts : List (Part α)) : List (Part Word) :=
  parts.mapIdx fun j p => match p with
    | .inside s n => .inside s n
    | .special k _ => .special k (words j).toNat
    | .linked _ => .linked (words j)

/-- **Math:** Says(c, a, o, s, n) means that c has box a + o + k for every k < s, with ⌊n / 2⁸ᵏ⌋ mod 2⁸ in it

**English:** the `s` boxes that start `o` boxes after `a` say the number `n`. The lowest byte comes first. -/
def Says (c : Piece bits) (a : Address bits) (o s n : Nat) : Prop := ∀ k, k < s → c (a + BitVec.ofNat bits (o + k)) = some (BitVec.ofNat 8 (n / 2 ^ (8 * k)))

/-- **Math:** reads(q, wⱼ) = n for every part j that's special(q, n)

**English:** the word for each `USize` and each `Float` has bits that stand for that number. For a `Float` that isn't a number, there are many. -/
def Reads (words : Nat → Word) (parts : List (Part Made)) : Prop := ∀ (j : Nat) (k : Special) (n : Nat), parts[j]? = some (.special k n) → (k.reads ⟨words j⟩).toNat = n

/-- **What it means that a value is in memory.**

**Math:** write w ↦ m for "w stands for m in the piece c". It's the smallest relation with
- w ↦ number(s, n) if w = word(n), for a size s that goes into the link itself, or if bytes(w, cell(0, inside(s, n))) ⊆ c, for one that doesn't
- w ↦ nat(n) if w = word(n) < 2⁶⁴
- w ↦ int(i) if −2ᵇ ≤ 2i < 2ᵇ and w = word(i mod 2ᵇ), where b is how many bits a small `Int` has
- bare(i) ↦ cell(i)
- w ↦ cell(i, p₁ … pₖ) if there are words w₁ … wₖ with wⱼ ↦ m for each pⱼ = linked(m) and reads(q, wⱼ) = n for each pⱼ = special(q, n), and bytes(w, cell(i, p₁ … pₖ with these words)) ⊆ c
- w ↦ array(m₁ … mₖ) if the boxes for the size say k, and there are words w₁ … wₖ with wⱼ ↦ mⱼ, where the boxes for link j say wⱼ
- w ↦ bytes(b₁ … bₖ) if the boxes for the size say k, and the boxes after that have b₁ … bₖ in them
- w ↦ text(b₁ … bₖ, l) if it's the same with b₁ … bₖ and what comes at the end, and the boxes for the letters say l
- w ↦ other and w ↦ fn(P) for every w

**English:** a value is in memory if its cell is there, and everything that the cell links to. Two values can share a cell. `w ↦ other` says nothing, so nobody who gets such a value can do
anything with it. The same goes for a function here: whoever only looks at memory can't call one. And there's no word yet for a `Nat` or an `Int` that's too big to go into one. -/
inductive Stands (L : Layout) (c : Piece bits) : Word → Made → Prop where
  | number {w : Word} {s n : Nat} (i : InWord) (is : L.alone s = some i) (small : i.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (i.of n)) : Stands L c w (.number s n)
  | boxed {w : Word} {s n : Nat} (is : L.alone s = none) (real : L.real w) (room : L.size [.inside s] ≤ 2 ^ bits)
      (there : (L.bytes (w.setWidth bits) ⟨0, [.inside s n]⟩).PartOf c) : Stands L c w (.number s n)
  | nat {w : Word} {n : Nat} (small : L.nat.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (L.nat.of n)) : Stands L c w (.nat n)
  | int {w : Word} {i : Int} (small : L.Holds i) (word : w = BitVec.ofNat 64 (L.intOf i)) : Stands L c w (.int i)
  | bare {w : Word} (i : Nat) (small : i < 256) (word : w = L.bare i) : Stands L c w (.cell i [])
  | cell {w : Word} {i : Nat} {parts : List (Part Made)} (some_ : parts ≠ []) (small : i < 256) (real : L.real w) (room : L.size (parts.map Part.kind) ≤ 2 ^ bits)
      (words : Nat → Word) (links : ∀ (j : Nat) (m : Made), parts[j]? = some (.linked m) → Stands L c (words j) m)
      (reads : Reads words parts) (there : (L.bytes (w.setWidth bits) ⟨i, linkedTo words parts⟩).PartOf c) : Stands L c w (.cell i parts)
  | array {w : Word} {ms : List Made} (room : L.rows.linksAt + 8 * ms.length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 ms.length)
      (words : Nat → Word) (links : ∀ (j : Nat) (m : Made), ms[j]? = some m → Stands L c (words j) m)
      (there : ∀ j, j < ms.length → Says c (w.setWidth bits) (L.rows.linksAt + 8 * j) 8 (words j).toNat) : Stands L c w (.array ms)
  | bytes {w : Word} {bs : List UInt8} (room : L.rows.bytesAt + bs.length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 bs.length)
      (there : ∀ j b, bs[j]? = some b → Says c (w.setWidth bits) (L.rows.bytesAt + j) 1 b.toNat) : Stands L c w (.bytes bs)
  | text {w : Word} {bs : List UInt8} {l : Nat} (room : L.rows.textAt + (bs ++ L.rows.ends).length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 (bs ++ L.rows.ends).length)
      (letters : Says c (w.setWidth bits) L.rows.lettersAt 8 l) (small : l < 2 ^ bits)
      (there : ∀ j b, (bs ++ L.rows.ends)[j]? = some b → Says c (w.setWidth bits) (L.rows.textAt + j) 1 b.toNat) : Stands L c w (.text bs l)
  | fn {w : Word} {stands : List Obj → Word → Prop} : Stands L c w (.fn stands)
  | other {w : Word} : Stands L c w .other

/-- A place where the value `v` is, for the claims about functions that look at one.

**Math:** a piece c and a word w with w ↦ made(v) in c

**English:** somewhere in memory there's `v`, and this says where. The piece can be bigger than that: usually it's all the memory that a program has its values in. -/
structure At (L : Layout) {α : Type} [MadeOf α] (v : α) (bits : Nat := 64) where
  piece : Piece bits
  word  : Word
  is    : Stands L piece word (made v)

/-- **Math:** words(p) = (w), memory(p) = ∅ and lent(p) = [c]

**English:** a function gets the word that stands for the value, and may look at the memory. It isn't the function's own, so it can't change or keep anything there. -/
instance {L : Layout} {α : Type} [MadeOf α] {v : α} : Passed (At L v bits) bits where
  words p := [p.word]
  memory _ := .empty
  lent p := [p.piece]
  one := nofun

/-! ## The same for every layout

From here on it's proofs. They're what the compiler uses, and nobody has to read them. -/

attribute [local instance] lowestFirst

theorem linkedTo_kinds {α : Type} (words : Nat → Word) (parts : List (Part α)) : (linkedTo words parts).map Part.kind = parts.map Part.kind := by
  apply List.ext_getElem?; intro j
  simp only [linkedTo, List.getElem?_map, List.getElem?_mapIdx]
  cases parts[j]? with
  | none => rfl
  | some p => cases p <;> rfl

theorem linkedTo_at {α : Type} (words : Nat → Word) (parts : List (Part α)) (j : Nat) : (linkedTo words parts)[j]? = parts[j]?.map fun p => match p with
    | .inside s n => .inside s n
    | .special k _ => .special k (words j).toNat
    | .linked _ => .linked (words j) := by simp only [linkedTo, List.getElem?_mapIdx]

namespace Layout

/-- What's in the box for the tag. -/
theorem tag_there (L : Layout) (a : Address bits) (c : Cell) (room : L.size (c.parts.map Part.kind) ≤ 2 ^ bits) :
    L.bytes a c (a + BitVec.ofNat bits L.tagAt) = some (BitVec.ofNat 8 c.tag) := by
  have := L.tag_inside (c.parts.map Part.kind)
  simp only [bytes, Address.from_start a (show L.tagAt < 2 ^ bits by omega), ite_true]

private theorem find_one {α β : Type} (l : List α) (f : α × Nat → Option β) (i : Nat) (x : α) (y : β) (at_ : l[i]? = some x) (is : f (x, i) = some y)
    (only : ∀ j z, l[j]? = some z → j ≠ i → f (z, j) = none) : l.zipIdx.findSome? f = some y := by
  have mem : (x, i) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.2 at_
  cases h : l.zipIdx.findSome? f with
  | none => exact absurd (List.findSome?_eq_none_iff.1 h _ mem) (by rw [is]; nofun)
  | some b =>
    obtain ⟨⟨z, j⟩, m, e⟩ := List.exists_of_findSome?_eq_some h
    have m := List.mem_zipIdx_iff_getElem?.1 m
    by_cases ne : j = i
    · subst ne; have : z = x := Option.some.inj (m.symm.trans at_)
      subst this; exact e.symm.trans is
    · rw [only j z m ne] at e; cases e

/-- **Math:** the boxes from partAt(i) on have the bytes of part i, the lowest one first

**English:** a cell with several parts goes into a row of boxes. Look in the boxes for part `i`, and you find just the bytes of part `i`.

**Goal:** Lean puts a value with several parts in one cell. A proof about code that reads or changes one of them needs to know that it's there, and that the others aren't in the way.

**If:**
- `room`: the whole cell fits in memory.
- `hp`: `p` is part number `i`.
- `hk`: `k` is a byte of that part, and not one behind it.

**Proof:** a layout. It says where the tag goes and where each part goes. And it comes with proofs that each part is inside the cell, that no two parts share a box, and that no part is on top of the
tag.
- `Layout.bytes`: say what the cell has in each box.
  Why: take a box. If it's the one for the tag, the tag is in it. If not, go through the parts, and the first one that has this box says which byte is in it.
- `kind`, `ins`: the layout only needs to know what kind of part each one is.
  Why: the list of the kinds is as long as the list of the parts, and in the same order.
- `tag`: part `i` isn't on top of the tag.
  Why: the layout has a proof of that. So the box is one that a part has to answer for.
- `is`: part `i` does have this box.
  Why: it's one of the boxes from the start of the part to its end.
- `only`: no other part has it.
  Why: take another part `j`. The layout has a proof that the two share no box. So the search can't stop too early, at a part that isn't the right one.
- `Layout.parts_apart`: so it's the byte that part `i` says.
  Why: the first part that answers is part `i`, because it's the only one.

Nothing in here says how Lean lays out its values. It holds for any layout that comes with those proofs. Lean's own way is one of them, and that it's the way Lean's runtime does it is tested and not
proved. The small sums with places are done by `omega`. -/
theorem part_there (L : Layout) (a : Address bits) (c : Cell) (room : L.size (c.parts.map Part.kind) ≤ 2 ^ bits) {i : Nat} {p : Part Word} (hp : c.parts[i]? = some p) {k : Nat}
    (hk : k < p.kind.size) : L.bytes a c (a + BitVec.ofNat bits (L.partAt (c.parts.map Part.kind) i + k)) = some (BitVec.ofNat 8 (p.number / 2 ^ (8 * k))) := by
  have kind (j : Nat) (q : Part Word) (h : c.parts[j]? = some q) : (c.parts.map Part.kind)[j]? = some q.kind := by rw [List.getElem?_map, h]; rfl
  have ins := L.part_inside _ i _ (kind i p hp)
  have tag := L.tag_apart _ i _ (kind i p hp)
  simp only [bytes, Address.from_start a (show L.partAt (c.parts.map Part.kind) i + k < 2 ^ bits by omega)]
  rw [ite_eq_right (by omega)]
  apply find_one _ _ i p _ hp
  · simp only; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · intro j q hq ne
    have := L.parts_apart _ i j _ _ (Ne.symm ne) (kind i p hp) (kind j q hq)
    simp only; exact ite_eq_right (by omega)

/-- Every box of a cell is one of the `size` boxes from its start on. -/
theorem bytes_inside (L : Layout) (a : Address bits) (c : Cell) (x : Address bits) (h : (L.bytes a c).Has x) : row a (L.size (c.parts.map Part.kind)) x := by
  simp only [Piece.Has, bytes] at h
  have := L.tag_inside (c.parts.map Part.kind)
  split at h <;> rename_i e
  · show (x - a).toNat < _; omega
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨⟨p, i⟩, m, e⟩ := List.exists_of_findSome?_eq_some hb
    have m := List.mem_zipIdx_iff_getElem?.1 m
    have ins := L.part_inside (c.parts.map Part.kind) i p.kind (by rw [List.getElem?_map, m]; rfl)
    simp only at e; split at e
    · show (x - a).toNat < _; omega
    · cases e

private theorem byte_of (n k : Nat) (h : k < 8) : BitVec.ofNat 8 (n / 2 ^ (8 * k)) = (BitVec.ofNat 64 n).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  match k, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega

private theorem from_there (a x : Address bits) (o : Nat) :
    x = a + BitVec.ofNat bits (o + (x - (a + BitVec.ofNat bits o)).toNat) := by
  have e : x = (a + BitVec.ofNat bits o) + (x - (a + BitVec.ofNat bits o)) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  conv => lhs; rw [e]
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

/-- Eight boxes of a part, as one number. -/
theorem word_there (L : Layout) (a : Address bits) (c : Cell) (room : L.size (c.parts.map Part.kind) ≤ 2 ^ bits) {i : Nat} {p : Part Word} (hp : c.parts[i]? = some p) (eight : p.kind.size = 8) :
    ((⟨a + BitVec.ofNat bits (L.partAt (c.parts.map Part.kind) i)⟩ : Ptr UInt64 bits).holds ⟨BitVec.ofNat 64 p.number⟩).PartOf (L.bytes a c) := by
  intro x v hv
  have ins := L.part_inside _ i _ (show (c.parts.map Part.kind)[i]? = some p.kind by rw [List.getElem?_map, hp]; rfl)
  rw [Compile.Account.holds_word] at hv
  split at hv <;> rename_i hx
  · have e := from_there a x (L.partAt (c.parts.map Part.kind) i)
    rw [← Option.some.inj hv, e, ← e]
    generalize (x - (a + BitVec.ofNat bits (L.partAt (c.parts.map Part.kind) i))).toNat = k at *
    rw [e, part_there L a c room hp (by omega), byte_of _ _ hx]
  · cases hv

/-- The one box of a small part. -/
theorem byte_there (L : Layout) (a : Address bits) (c : Cell) (room : L.size (c.parts.map Part.kind) ≤ 2 ^ bits) {i : Nat} {p : Part Word} (hp : c.parts[i]? = some p) (one : p.kind.size = 1) :
    L.bytes a c (a + BitVec.ofNat bits (L.partAt (c.parts.map Part.kind) i)) = some (BitVec.ofNat 8 p.number) := by
  simpa using part_there L a c room hp (k := 0) (by omega)

end Layout

end LeanLean
