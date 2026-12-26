import LeanLean

/-! Functions that ask for more than a type can usually say: a price that's at most what was paid, or a number up to 100. Both ways to write such a rule are in here. The files for each
kind of computer compile them. `Known.lean` tests how Lean finds the proofs. -/

namespace Tests
open LeanLean

/-! ## Next to the value -/

/-- **Math:** exactChange(a, b) = a - b, given b ≤ a

**English:** what you get back if you paid more than the price. -/
def exactChange (paid price : Nat) (_ : price ≤ paid := by known) : Nat := paid - price

/-- **Math:** exactChange(a, b) + b = a, given b ≤ a

**English:** without the rule, this isn't true. `3 - 5` is 0 in Lean, and 0 + 5 isn't 3. -/
theorem exactChange_right (paid price : Nat) (h : price ≤ paid) : exactChange paid price + price = paid := by unfold exactChange; omega

/-- **Math:** refund(a, b) = a - b if b ≤ a, otherwise none

**English:** the `if` is all that the call needs. The `_ :` is how Lean keeps what an `if` found out. -/
def refund (paid price : Nat) : Option Nat := if _ : price ≤ paid then some (exactChange paid price) else none

/-- The same rule for the numbers that a chip has: this can't wrap around. -/
def twiceSmall (x : UInt64) (_ : 2 * x.toNat < 2 ^ 64 := by known) : UInt64 := x + x
theorem twiceSmall_right (x : UInt64) (h : 2 * x.toNat < 2 ^ 64) : (twiceSmall x).toNat = 2 * x.toNat := by unfold twiceSmall; grind

def twiceIfSmall (x : UInt64) : UInt64 := if _ : x < 1000 then twiceSmall x else x

/-- A list with something in it. -/
def firstItem (xs : @& List UInt64) (_ : xs ≠ [] := by known) : UInt64 := xs.head ‹_›

/-! ## In the type -/

/-- **Math:** Percent = {n ∈ ℕ | n ≤ 100}

**English:** a number from 0 to 100. -/
abbrev Percent := {n : Nat // n ≤ 100}

/-- **Math:** discount(a, p) = ⌊a · p / 100⌋, for a < 10000 and p ∈ Percent

**English:** both kinds of rule at once. The compiler uses them too: that's how it knows that `price * off` fits in a register. -/
def discount (price : Nat) (off : Percent) (_ : price < 10000 := by known) : Nat := price * off / 100

theorem discount_right (price : Nat) (off : Percent) (h : price < 10000) : discount price off ≤ price := by
  have : price * off ≤ price * 100 := Nat.mul_le_mul_left _ off.2
  unfold discount; omega

/-- An answer can have a rule too. -/
@[noinline] def halfOf (p : Percent) : Percent := ⟨p / 2, by known⟩
def quarterOf (p : Percent) : Percent := halfOf (halfOf p)

/-- **English:** the most that fits. The name says what happens to anything above it. -/
def percentAtMost (n : Nat) : Percent := if _ : n ≤ 100 then ⟨n, by known⟩ else ⟨100, by known⟩

/-- A place in a block. The rule says which block it belongs to. -/
def itemAt (b : @& Buf) (i : {i : Nat // i < b.size}) : UInt8 := b[i.1]

/-- It calls itself, and shows the rule each time. -/
def upTo (n : Percent) : Nat := if n.1 = 0 then 0 else upTo ⟨n.1 - 1, by known⟩ + 1
termination_by n.1

end Tests
