import LeanLean.Lint.Named
import LeanLean.Lint.PanicMath

/-!
# Layer 2, first half: memory

Math and English are given for every definition. The proofs are here to check that the definitions fit together.
-/

namespace LeanLean

/-- **Math:** Address(n) = {0, …, 2ⁿ − 1}

**English:** the number of a box in memory. `bits` says how long such a number can be. The description of the hardware decides that, and nothing else does: it's 64 for a PC. In this
file and in all the others that aren't about one kind of computer, it can be anything. -/
abbrev Address (bits : Nat) := BitVec bits

/-- **Math:** Word = {0, …, 2⁶⁴ − 1}

**English:** a number that a machine works with, as it is in a register. That isn't the same as an address, even if both have 64 bits on a PC. WebAssembly, for example, has addresses
of 32 bits and still works with numbers of 64. -/
abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- **Math:** Mem(n) = the functions from {0, …, 2ⁿ − 1} to {0, …, 255}

**English:** memory is a long row of numbered boxes with one byte in each. How many there are depends on how long an address is. -/
abbrev Mem (bits : Nat) := Address bits → Byte

variable {bits : Nat}

/-- **Math:** row(a, n) = {a, a + 1, …, a + n − 1}

**English:** the `n` boxes from `a` on. -/
def row (start : Address bits) (n : Nat) : Address bits → Prop := fun a => (a - start).toNat < n

/-- **Math:** a piece is a partial function from Address to Byte.

**English:** a piece is some of the boxes, and what's in them. -/
abbrev Piece (bits : Nat := 64) := Address bits → Option Byte

namespace Piece

/-- **Math:** ∅

**English:** no memory at all. -/
def empty : Piece bits := fun _ => none

/-- **Math:** a ∈ dom(c)

**English:** this box is one of the piece's. -/
def Has (c : Piece bits) (a : Address bits) : Prop := c a ≠ none

/-- **Math:** dom(a) ∩ dom(b) = ∅

**English:** the two pieces share no box. -/
def Apart (a b : Piece bits) : Prop := ∀ x, a x = none ∨ b x = none

/-- **Math:** a ∪ b

**English:** both pieces as one. -/
def join (a b : Piece bits) : Piece bits := fun x => (a x).or (b x)

/-- **Math:** a ⊆ b

**English:** every box of `a` is in `b` too, with the same byte in it. -/
def PartOf (a b : Piece bits) : Prop := ∀ x v, a x = some v → b x = some v

/-- **Math:** c restricted to dom(c) ∖ dom(a)

**English:** what's left of `c` once `a` is cut out. -/
def without (c a : Piece bits) : Piece bits := fun x => if (a x).isSome then none else c x

/-- **Math:** c ⊆ m

**English:** the memory has in it what the piece says. -/
def In (c : Piece bits) (m : Mem bits) : Prop := ∀ x v, c x = some v → m x = v

theorem Apart.symm {a b : Piece bits} (h : a.Apart b) : b.Apart a := fun x => (h x).symm

/-- The order doesn't matter when you join two pieces that are apart. -/
theorem join_comm {a b : Piece bits} (h : a.Apart b) : a.join b = b.join a := by
  funext x; rcases h x with h | h <;> simp [join, h]

theorem join_assoc (a b c : Piece bits) : (a.join b).join c = a.join (b.join c) := by
  funext x; simp [join, Option.or_assoc]

/-- What you cut out and what's left share no box. -/
theorem apart_without (c a : Piece bits) : a.Apart (c.without a) := by
  intro x; cases h : a x <;> simp [without, h]

/-- Cut a piece in two, join the two, and you have the piece you started with. -/
theorem join_without {c a : Piece bits} (h : a.PartOf c) : a.join (c.without a) = c := by
  funext x
  cases hx : a x with
  | none => simp [join, without, hx]
  | some v => simp [join, hx, h x v hx]

end Piece

/-! ## Counting boxes

Small facts for the proofs, for addresses of any length. An address starts at 0 again when it gets too big, and these say when that doesn't happen. -/

namespace Address

theorem ofNat_small {n : Nat} (h : n < 2 ^ bits) : (BitVec.ofNat bits n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Box `i` of a row is `i` boxes after the start. -/
theorem from_start (a : Address bits) {i : Nat} (h : i < 2 ^ bits) : (a + BitVec.ofNat bits i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, ofNat_small h]

theorem add_small {a b : Address bits} (h : a.toNat + b.toNat < 2 ^ bits) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem add_ofNat {a : Address bits} {n : Nat} (h : a.toNat + n < 2 ^ bits) : (a + BitVec.ofNat bits n).toNat = a.toNat + n := by
  rw [add_small (by rw [ofNat_small (by omega)]; exact h), ofNat_small (by omega)]

/-- Going back from `a` to `b`: either `b` comes first, or it goes around the end once. -/
theorem sub_either (a b : Address bits) :
    (b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat) ∨ (a.toNat < b.toNat ∧ (a - b).toNat = 2 ^ bits + a.toNat - b.toNat) := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub]
  rcases Nat.lt_or_ge a.toNat b.toNat with h | h
  · exact .inr ⟨h, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · exact .inl ⟨h, by rw [show 2 ^ bits - b.toNat + a.toNat = a.toNat - b.toNat + 2 ^ bits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩

end Address

/-! ## Eight bytes as one number

Not every chip agrees on which byte comes first. These two are for chips that put the lowest one first, like x86-64, Arm and RISC-V. -/

/-- **Math:** Σ m(a + k) · 2⁸ᵏ for k from 0 to 7

**English:** the eight bytes at an address, as one number, lowest first. -/
def wordAt (m : Mem bits) (a : Address bits) : Word :=
  m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- **Math:** m[a + k ↦ byte k of w] for k from 0 to 7

**English:** put a number in the eight boxes from an address on, lowest byte first. -/
def putWord (m : Mem bits) (a : Address bits) (w : Word) : Mem bits := fun b => if (b - a).toNat < 8 then w.extractLsb' (8 * (b - a).toNat) 8 else m b

end LeanLean
