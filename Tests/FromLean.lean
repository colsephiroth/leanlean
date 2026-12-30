import LeanLean.Lint.Named
import Std.Http.Internal.Char

/-! Functions that use small ones from Lean's own library, the kind that Lean itself is full of. The compiler has to look inside of those. `X86/FromLean.lean` and `Arm/FromLean.lean` compile them. -/

namespace Tests.FromLean

/-- Can this byte be in a web address as it is? Lean's own web server asks that. -/
def inAddress (c : UInt8) : Bool := Std.Http.Internal.Char.isPChar c
/-- `Nat.ble` and `Nat.beq` answer with a `Bool`. Lean writes them when it takes a number apart. -/
def atMostNine (n : Nat) : Bool := n.ble 9
def sameNumber (m n : Nat) : Bool := m.beq n
/-- `m < n`, said as `m + 1 ≤ n`. That still works if `m + 1` doesn't fit in a register. -/
def smaller (m n : Nat) : Bool := Nat.blt m n
def exclusive (x y : UInt64) : Bool := (x == 0) ^^ (y == 0)

/-- Which one is larger? The first two numbers decide, and if they're the same, the other two. -/
def order (x y a b : UInt64) : Ordering := (compare x y).then (compare a b)

/-- Places in a string are numbers with a name around them. These are two different ways to compare them. -/
def isBefore (i j : Nat) : Bool := (⟨i⟩ : String.Pos.Raw) < ⟨j⟩
def isSame (i j : Nat) : Bool := (⟨i⟩ : String.Pos.Raw) = ⟨j⟩
/-- It puts a number into something, and takes it out again. -/
def inAndOut (n : Nat) : Nat := (Subtype.mk (p := fun p : String.Pos.Raw => p = p) ⟨n⟩ rfl).val.byteIdx

/-- **Math:** 2ⁿ, or 0 if that doesn't fit -/
def powerOfTwo (n : UInt64) : UInt64 := if h : n.toNat < 64 then UInt64.ofNatLT (2 ^ n.toNat) (Nat.pow_lt_pow_right (by decide) h) else 0
/-- A number the way Lean's own code writes it where it picks a start for a hash. -/
def salted (x : UInt64) : UInt64 := x ^^^ ⟨⟨1723, by decide⟩⟩
def topBit (x : UInt64) : Bool := x.toBitVec.msb

end Tests.FromLean
