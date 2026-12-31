# Layer 2: memory and permissions

*A chapter of the design. [README.md](../README.md#the-layers) has the others.*

## Memory

```lean
abbrev Address (bits : Nat) := BitVec bits
abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev Mem (bits : Nat) := Address bits → Byte
```

- **Math:** Address(n) = {0, …, 2ⁿ − 1}, Word = {0, …, 2⁶⁴ − 1}, Byte = {0, …, 255}, and Mem(n) = the functions from Address(n) to Byte
- **English:** memory is a long row of numbered boxes with one byte in each. An address is the number of a box, and a word is what fits in a register.

`bits` is the size of an address, and the hardware says how big that is. The definitions here work for any size up to 64 bits. When you write Lean, `Buf`, `Heap`, `Ptr` and `New` alone mean 64-bit addresses.

## A piece of memory

```lean
abbrev Piece (bits : Nat := 64) := Address bits → Option Byte

def Piece.Apart (a b : Piece bits) : Prop := ∀ x, a x = none ∨ b x = none

def Piece.join (a b : Piece bits) : Piece bits := fun x => (a x).or (b x)
```

- **Math:** a piece is a partial function from Address(n) to Byte. Apart(a, b) means dom(a) ∩ dom(b) = ∅, and join(a, b) = a ∪ b.
- **English:** a piece is some of the boxes, and what's in them. Two pieces are apart if they share no box. Then you can join them into one, or cut one into two.

## Permissions

A pointer is split in two. The **address** is just a number, and anyone may copy it. The **permission** is the right to use what's there. That's the part you own, and it can be used only once.

```lean
structure Ptr (α : Type) (bits : Nat := 64) where
  addr : Address bits

structure Permission (c : Erased (Piece bits)) : Type where
  private mk ::

abbrev Owns (p : Ptr α bits) (x : Erased α) : Type := Permission (.mk (p.holds x.out))

@[extern "leanlean_read"]
def Ptr.readIn (p : Ptr α bits) (x : Erased α) {c : Erased (Piece bits)} (_own : @& Permission c)
    (_h : (p.holds x.out).PartOf c.out) : α := x.out

@[extern "leanlean_write"]
def Ptr.write (p : Ptr α bits) {x : Erased α} (_own : Owns p x) (y : α) : Owns p (.mk y) := ⟨⟩
```

- **Math:** write p ↦ x for "p holds x, and I own it". If c is a permission's piece and (p ↦ x) ⊆ c, then readIn(p) = x. After write(p, y), p ↦ x has become p ↦ y.
- **English:** to read, you show any permission that covers the place, and you keep it. So you can show it to as many functions as you like. To write, you hand it in and get back one that says what's there now.

That's all lending is: Lean's own `@&`, with no new kind of permission. A loan lasts for the whole call, and once every loan is back, the permission is yours to write with again. Reading a block is Lean's own `b[i]` or `b[i]?`.

A permission belongs to a piece of memory, and `Owns` is the permission for the piece at a pointer. The value inside it is there only for the proof, and `Erased` is Lean's own mark for that. What's left of the permission is empty, and our compiler has to drop it.

Lean's own compiler thinks nobody needs our writes, so it throws them away. That's why ours starts from the function itself, not from Lean's compiled version.

A number bigger than a byte has no order of bytes by itself, because chips don't agree on which one comes first. Whoever looks at a number's bytes in memory has to name an order:

```lean
@[instance_reducible] def lowestFirst : Stored UInt64

example (p : Ptr UInt64 bits) {x : Erased UInt64} (own : Owns p x) : UInt64 := p.read own
-- error: failed to synthesize instance of type class Stored UInt64
```

- **Math:** lowestFirst says that byte k of x is ⌊x / 2⁸ᵏ⌋ mod 2⁸. There can be other orders.
- **English:** that way a function gives the same answer on every chip. The heap's notes always use `lowestFirst`, and so does the compiler's account of eight bytes at once. A chip that does it the other way around has to turn the bytes.

## The four things you can do with one

| | What it means | Where it's used |
| --- | --- | --- |
| **Own** | One holder, who may read and write | Everywhere |
| **Lend** | Any number of readers, and no writer until they're done | Functions that only look. Lean's `@&` marks it |
| **Cut and join** | One permission becomes two, and back | Lists, and arrays shared out over a GPU |
| **Hand over** | You give it away, so you can't use it any more | Threads, devices and GPUs |

One rule covers all four: **a piece of memory has one writer or any number of readers, never both at once.**
