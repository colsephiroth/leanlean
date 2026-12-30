import LeanLean.Machine.Memory
import LeanLean.Lint.Once
import LeanLean.Lint.Show

/-!
# Layer 2, second half: pointers and permissions

A pointer is split in two. The **address** is a number that anyone may copy. The **permission** is the right to use what's
there.
-/

namespace LeanLean

variable {bits : Nat}

/-- How a value sits in memory: how many bytes it takes, which bytes they are, and how to get the value back from them. -/
class Stored (α : Type) where
  size : Nat
  toBytes : α → Fin size → Byte
  ofBytes : (Fin size → Byte) → α
  back : ∀ x, ofBytes (toBytes x) = x

instance : Stored UInt8 where
  size := 1
  toBytes x _ := x.toBitVec
  ofBytes f := ⟨f 0⟩
  back _ := rfl

/-- **Math:** byte k of x is ⌊x / 2⁸ᵏ⌋ mod 2⁸

**English:** a number as eight bytes, the lowest one first. Somebody else may want them the other way around, so Lean doesn't pick this by itself: whoever looks at the
bytes of a number has to say in which order. That way a function gives the same answers on every chip, whatever order that chip likes best. -/
@[instance_reducible] def lowestFirst : Stored UInt64 where
  size := 8
  toBytes x i := x.toBitVec.extractLsb' (8 * i) 8
  ofBytes f := ⟨f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0⟩
  back x := by
    cases x with | ofBitVec x => exact congrArg UInt64.ofBitVec (by simp only [Fin.isValue]; bv_decide)

instance {n : Nat} : Stored (Vector UInt8 n) where
  size := n
  toBytes xs i := xs[i].toBitVec
  ofBytes f := Vector.ofFn fun i => ⟨f i⟩
  back xs := by ext i hi; simp

theorem Piece.In.left {a b : Piece bits} {m : Mem bits} (h : (a.join b).In m) : a.In m := fun x v e => h x v (by simp [join, e])
theorem Piece.In.right {a b : Piece bits} {m : Mem bits} (apart : a.Apart b) (h : (a.join b).In m) : b.In m := fun x v e =>
  h x v (by rcases apart x with h | h <;> simp_all [join])

/-- What's left of a value when a program runs, and somebody hands it to a function or gets it back from one.

**Math:** three maps, words : α → Word*, memory : α → Piece and lent : α → Piece*, and a condition whole on α. All words(x) are equally long. And if x and y are whole, words(x) = words(y),
memory(x) ⊆ m and memory(y) ⊆ m for some m, and lent(x) = lent(y) = [], then x = y.

**English:** some 64-bit numbers, which go in the first registers, and the memory that comes along with them. A number has no
memory. A block that you own is two numbers, how long it is and where it is, and its bytes come along. `memory` comes along to keep and
to change. `lent` is only there to look at, one piece for each thing on loan, and nearly nothing has any of that: see `Lent`. `whole` says that nothing
gets lost when the value becomes 64-bit numbers. That can only happen to a `Nat`, or if two parts of one value had the same box.

`one` keeps `whole` honest. A state of the computer never stands for two values, so a claim that some code comes back with `y` can't be true of code that comes back with something else.
Without it, somebody could leave a part of a value out of `words`, and every claim about such a value would leave it out too, without a word about it.

`known` is for the one thing that's really left out: where a heap is. Whoever called knows that already, so no register says it. For all other types, there's nothing like that. -/
class Passed (α : Type) (bits : Nat := 64) where
  words : α → List Word
  memory : α → Piece bits
  lent : α → List (Piece bits) := fun _ => []
  whole : α → Prop := fun _ => True
  known : α → α → Prop := fun _ _ => True
  long : ∀ x y, (words x).length = (words y).length := by exact fun _ _ => rfl
  one : ∀ {x y : α} {m : Mem bits}, whole x → whole y → words x = words y → known x y → (memory x).In m → (memory y).In m → lent x = [] → lent y = [] → x = y

/-- **Math:** a ∈ lent₁(x) ∪ lent₂(x) ∪ …

**English:** this box is in something that's only lent. -/
def Passed.Lends {α : Type} [Passed α bits] (x : α) (a : Address bits) : Prop := ∃ c ∈ (Passed.lent x : List (Piece bits)), c.Has a

instance : Passed UInt64 bits where
  words x := [x.toBitVec]
  memory _ := .empty
  one _ _ h _ _ _ _ _ := UInt64.toBitVec_inj.1 (List.cons.inj h).1

/-- A number the way it is in a register. On a computer with 64-bit addresses, an address is one of those too. -/
instance : Passed Word bits where
  words x := [x]
  memory _ := .empty
  one _ _ h _ _ _ _ _ := (List.cons.inj h).1

theorem byte_once {x y : Byte} (h : x.setWidth 64 = y.setWidth 64) : x = y := by
  have := congrArg BitVec.toNat h
  have := x.isLt; have := y.isLt
  simp only [BitVec.toNat_setWidth] at *
  exact BitVec.eq_of_toNat_eq (by omega)

/-- A byte takes up a whole register, and the rest of that is 0. Not every C compiler makes sure of the zeros when it calls a function. -/
instance : Passed UInt8 bits where
  words x := [x.toBitVec.setWidth 64]
  memory _ := .empty
  one _ _ h _ _ _ _ _ := UInt8.toBitVec_inj.1 (byte_once (List.cons.inj h).1)

/-- A number of two or four bytes takes up a whole register too, with zeros in front. -/
instance : Passed UInt16 bits where
  words x := [BitVec.ofNat 64 x.toNat]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := UInt16.toNat_inj.1 (by
    have := congrArg BitVec.toNat (List.cons.inj h).1; have := x.toNat_lt; have := y.toNat_lt
    simp only [BitVec.toNat_ofNat] at *; omega)
instance : Passed UInt32 bits where
  words x := [BitVec.ofNat 64 x.toNat]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := UInt32.toNat_inj.1 (by
    have := congrArg BitVec.toNat (List.cons.inj h).1; have := x.toNat_lt; have := y.toNat_lt
    simp only [BitVec.toNat_ofNat] at *; omega)

/-- A letter is its number in Unicode, as in Lean's own programs. `'a'` is 97. -/
instance : Passed Char bits where
  words c := [BitVec.ofNat 64 c.toNat]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := Char.ext (UInt32.toNat_inj.1 (by
    have := congrArg BitVec.toNat (List.cons.inj h).1; have := x.val.toNat_lt; have := y.val.toNat_lt
    simp only [BitVec.toNat_ofNat, Char.toNat] at *; omega))

/-- Yes is 1 and no is 0, as in C and in Lean's own programs. -/
instance : Passed Bool bits where
  words x := [if x then 1 else 0]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- Nothing at all: no number and no memory. -/
instance : Passed Unit bits where
  words _ := []
  memory _ := .empty
  one _ _ _ _ _ _ _ _ := rfl

/-- A `Nat` can be as big as you like, and a register can't. So there's a condition: it has to be below 2⁶⁴. Every claim about a function on a `Nat`
says so in front, where everyone can see it. -/
instance : Passed Nat bits where
  words n := [BitVec.ofNat 64 n]
  memory _ := .empty
  whole n := n < 2 ^ 64
  one hx hy h _ _ _ _ _ := by
    have := congrArg BitVec.toNat (List.cons.inj h).1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- Two values, one after the other. That's how a function gets more than one argument: `f x y` gets `(x, y)`, and `f x y z` gets `(x, (y, z))`.

**Math:** words(x, y) = words(x) ++ words(y), memory(x, y) = memory(x) ∪ memory(y), lent(x, y) = lent(x) ++ lent(y), and whole(x, y) says whole(x), whole(y)
and dom(memory(x)) ∩ dom(memory(y)) = ∅

**English:** first the numbers of the first one, then those of the second. All the memory comes along, and each loan stays a loan of its own. So one block
can be lent twice in the same call. But nobody can own a block twice: if both have memory to keep, then those are different boxes. If one of them has none, that's always so. -/
instance {α β : Type} [Passed α bits] [Passed β bits] : Passed (α × β) bits where
  words x := Passed.words bits x.1 ++ Passed.words bits x.2
  memory x := (Passed.memory x.1).join (Passed.memory x.2)
  lent x := Passed.lent x.1 ++ Passed.lent x.2
  whole x := Passed.whole bits x.1 ∧ Passed.whole bits x.2 ∧ (Passed.memory x.1 : Piece bits).Apart (Passed.memory x.2)
  known x y := Passed.known bits x.1 y.1 ∧ Passed.known bits x.2 y.2
  long x y := by simp only [List.length_append, Passed.long x.1 y.1, Passed.long x.2 y.2]
  one hx hy h k mx my lx ly := by
    have ⟨h₁, h₂⟩ := List.append_inj h (Passed.long ..)
    have ⟨lx₁, lx₂⟩ := List.append_eq_nil_iff.1 lx
    have ⟨ly₁, ly₂⟩ := List.append_eq_nil_iff.1 ly
    exact Prod.ext (Passed.one hx.1 hy.1 h₁ k.1 mx.left my.left lx₁ ly₁) (Passed.one hx.2.1 hy.2.1 h₂ k.2 (mx.right hx.2.2) (my.right hy.2.2) lx₂ ly₂)

/-- An argument that's only lent to a function. This is what Lean's `@&` means once a program runs: `f (b : @& Buf)` gets `Lent.mk b`.

**Math:** words(lent b) = words(b), memory(lent b) = ∅ and lent(lent b) = [memory(b)]

**English:** you get the same numbers, and you may look at the memory, but it isn't yours. You can't change it, and you can't keep it: the loan
is over when the function comes back. You never write this yourself. Lean programs say `@&`, and `compile_def` turns that into `Lent`. -/
structure Lent (α : Type) where
  value : α

instance {α : Type} [Passed α bits] : Passed (Lent α) bits where
  words x := Passed.words bits x.value
  memory _ := .empty
  lent x := [Passed.memory x.value]
  whole x := Passed.whole bits x.value
  long x y := Passed.long x.value y.value
  one := nofun

/-- **English:** there's one thing on loan, and that's all of its memory. -/
theorem Lent.lends {α : Type} [Passed α bits] {x : α} {a : Address bits} : Passed.Lends (Lent.mk x) a ↔ (Passed.memory x).Has a :=
  ⟨fun ⟨_, h, h'⟩ => List.mem_singleton.1 h ▸ h', fun h => ⟨_, List.mem_singleton.2 rfl, h⟩⟩
theorem Lent.in_ {α : Type} [Passed α bits] {x : α} {m : Mem bits} : (∀ c ∈ Passed.lent (Lent.mk x), c.In m) ↔ (Passed.memory x).In m :=
  ⟨fun h => h _ (List.mem_singleton.2 rfl), fun h _ h' => List.mem_singleton.1 h' ▸ h⟩

/-- **Math:** {x ∈ α : p(x)} has the words and the memory of α

**English:** a proof about a value isn't there when a program runs, so nothing changes. -/
instance passedWithProof {α : Type} [Passed α bits] {p : α → Prop} : Passed {x : α // p x} bits where
  words x := Passed.words bits x.1
  memory x := Passed.memory x.1
  lent x := Passed.lent x.1
  whole x := Passed.whole bits x.1
  known x y := Passed.known bits x.1 y.1
  long x y := Passed.long x.1 y.1
  one hx hy h k mx my lx ly := Subtype.ext (Passed.one hx hy h k mx my lx ly)

/-- **English:** just a number. It lets you do nothing by itself. -/
structure Ptr (α : Type) (bits : Nat := 64) where
  addr : Address bits

attribute [app_delab Passed.memory, app_delab Passed.lent, app_delab Ptr.addr] withoutSize

variable {α : Type} [Stored α]

/-- **Math:** p ↦ x, as a piece: the box at p + i has byte i of x in it, for every i < size(α).

**English:** the boxes at `p`, with `x` in them. -/
def Ptr.holds (p : Ptr α bits) (x : α) : Piece bits := fun a =>
  if h : (a - p.addr).toNat < Stored.size α then some (Stored.toBytes x ⟨_, h⟩) else none

/-- The right to use the boxes of one piece of memory, and the knowledge of what's in them.

It has no content, because it's only there for the proof. So is the piece: `Erased` is Lean's own word for that, and Lean
refuses to run code that uses an erased value. The constructor is private, so other files get a permission only from somebody
who has one, and `NoCopy` tells the use-it-once check that nobody may use one twice. -/
structure Permission (c : Erased (Piece bits)) : Type where
  private mk ::

instance (c : Erased (Piece bits)) : NoCopy (Permission c) where

/-- **English:** one permission becomes two. `a` has to be a part of what you had. -/
def Permission.cut {c : Erased (Piece bits)} (_own : Permission c) (a : Erased (Piece bits)) (_h : a.out.PartOf c.out) :
    Permission a × Permission (.mk (c.out.without a.out)) := (⟨⟩, ⟨⟩)

/-- **English:** two permissions become one. You have to show that they share no box. -/
def Permission.join {a b : Erased (Piece bits)} (_own : Permission a) (_own' : Permission b) (_h : a.out.Apart b.out) :
    Permission (.mk (a.out.join b.out)) := ⟨⟩

/-- **English:** the same permission, with its piece written another way. -/
def Permission.as {c : Erased (Piece bits)} (_own : Permission c) (d : Erased (Piece bits)) (_h : c.out = d.out) : Permission d := ⟨⟩

/-- **Math:** p ↦ x

**English:** `p` holds `x`, and I own it. -/
abbrev Owns (p : Ptr α bits) (x : Erased α) : Type := Permission (.mk (p.holds x.out))

/-- **Lending, from the smallest part up.** `@&` is Lean's own mark for an argument that's only lent. You show a permission and keep it. So you
can show it again, to as many functions as you like, and once they're all back it's still yours to write with.

**Math:** if c is a permission's piece and (p ↦ x) ⊆ c, then readIn(p) = x

**English:** to read at `p`, show any permission that has `p` in it. It can be for a bigger piece, like a whole block when you want one byte.
There's no need to cut anything, which would use the permission up.

In a proof the answer comes from the permission. In a running program it has to come from memory. Lean's own compiler can't
do that, and `extern` tells it that the code comes from somewhere else. Our compiler loads it. -/
@[extern "leanlean_read"]
def Ptr.readIn (p : Ptr α bits) (x : Erased α) {c : Erased (Piece bits)} (_own : @& Permission c) (_h : (p.holds x.out).PartOf c.out) : α := x.out

/-- **Math:** if p ↦ x, then read(p) = x

**English:** the same, with a permission for just that. -/
def Ptr.read (p : Ptr α bits) {x : Erased α} (own : @& Owns p x) : α := p.readIn x own (by intro _ _ h; simpa using h)

/-- **Math:** p ↦ x becomes p ↦ y

**English:** to write, you hand your permission in and get back one that says what's there now.

Don't run this through Lean's own compiler. It sees that a permission has no content, and then it throws away the write that
made the permission. Our compiler starts from the definitions here, and not from what Lean's compiler makes of them. -/
@[extern "leanlean_write"]
def Ptr.write (p : Ptr α bits) {x : Erased α} (_own : Owns p x) (y : α) : Owns p (.mk y) := ⟨⟩

/-- **Math:** load(p, m) = the value whose byte i is m(p + i)

**English:** what a machine finds when it really looks at `p`. -/
def Ptr.load (p : Ptr α bits) (m : Mem bits) : α := Stored.ofBytes fun i => m (p.addr + BitVec.ofNat bits i)

/-- What's in memory, bigger piece or not, is in memory for every part of it. -/
theorem Piece.PartOf.in_ {a c : Piece bits} (part : a.PartOf c) {m : Mem bits} (h : c.In m) : a.In m := fun x v hv => h x v (part x v hv)

/-- Reading from the permission and reading from memory give the same answer, as long as the memory has in it what the
permission says. That's what our compiler has to keep true. -/
theorem Ptr.read_eq_load (p : Ptr α bits) (x : Erased α) {c : Erased (Piece bits)} (own : Permission c) (part : (p.holds x.out).PartOf c.out)
    (m : Mem bits) (fits : Stored.size α ≤ 2 ^ bits) (mem : c.out.In m) : p.readIn x own part = p.load m := by
  have h := part.in_ mem
  have : (fun i : Fin (Stored.size α) => m (p.addr + BitVec.ofNat bits i)) = Stored.toBytes x.out := by
    funext i
    apply h
    have e : (p.addr + BitVec.ofNat bits i - p.addr).toNat = i := Address.from_start _ (by omega)
    simp [holds, e]
  rw [load, this, Stored.back]; rfl

/-- What's in memory at `p` is one value and no other. -/
theorem Ptr.holds_once {p : Ptr α bits} {x y : α} {m : Mem bits} (fits : Stored.size α ≤ 2 ^ bits) (hx : (p.holds x).In m) (hy : (p.holds y).In m) : x = y := by
  have at_ (z : α) (h : (p.holds z).In m) : p.load m = z := by
    have : (fun i : Fin (Stored.size α) => m (p.addr + BitVec.ofNat bits i)) = Stored.toBytes z := by
      funext i
      apply h
      have e : (p.addr + BitVec.ofNat bits i - p.addr).toNat = i := Address.from_start _ (by omega)
      simp [holds, e]
    rw [load, this, Stored.back]
  exact (at_ x hx).symm.trans (at_ y hy)

/-- Writing keeps you in the same boxes: `y` takes up exactly the boxes that `x` did. -/
theorem Ptr.same_boxes (p : Ptr α bits) (x y : α) (a : Address bits) : p.holds x a = none ↔ p.holds y a = none := by
  simp only [holds]; split <;> simp

end LeanLean
