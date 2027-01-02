import Lean

/-! # Names that say what happens when an answer doesn't fit

On a `UInt8`, 200 + 100 is 44. On natural numbers, 3 - 5 is 0. `[1, 2].set 9 0` changes nothing. That's how Lean defines them, so a proof about a function that does this is true. But the
function gives an answer that nobody asked for, and nobody tells you.

Our rule is: no made-up answers unless the name says so. Here are names that say so. They're ordinary Lean functions, for any Lean program:

- **wrapping:** start again at the other end. The chip does that anyway, so it costs nothing extra. When you move bits, it's the number of places that starts again: after 63 comes 0.
- **saturating:** stop at the biggest number, or at the smallest one.
- **checked:** `none` if there's no right answer.
- **if in bounds:** change the list only if there is such a place.

Behind each one is a theorem that says exactly what it gives. In proofs, `simp` and `grind` turn a wrapping one back into a plain `+` or `>>>`, so everything that Lean knows about those works.

Lean's own library has some clear names already, and we use those. `UInt8.ofNatClamp` stops at the biggest number, `UInt8.ofNatLT` asks for a proof that it fits, and `Array.setIfInBounds`
changes something only if it's there. The names here go on from there. -/

/-! ## Numbers from 0 on

`UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize`. In the math, `size` is how many of them there are, like 256 for a `UInt8`, and `bits` is how many bits one has, like 8. -/

open Lean in
set_option hygiene false in
local macro "named_for_unsigned " T:ident bits:term:max : command => do
  let own (s : Name) := mkIdent (T.getId ++ s)
  `(
namespace $T

/-- **Math:** wrappingAdd(x, y) = (x + y) mod size

**English:** add, and start again at 0 after the biggest number. That's what a plain `+` does too, but this one says so. -/
@[inline] def wrappingAdd (x y : $T) : $T := x + y

/-- **Math:** wrappingSub(x, y) = (x - y) mod size

**English:** subtract, and go on with the biggest number below 0. -/
@[inline] def wrappingSub (x y : $T) : $T := x - y

/-- **Math:** wrappingMul(x, y) = x · y mod size

**English:** multiply, and start again at 0 after the biggest number, as often as it takes. -/
@[inline] def wrappingMul (x y : $T) : $T := x * y

/-- **Math:** wrappingNeg(x) = -x mod size

**English:** the number that brings `x` back to 0 if you add it. -/
@[inline] def wrappingNeg (x : $T) : $T := -x

/-- **Math:** saturatingAdd(x, y) = min(x + y, size - 1)

**English:** add, and stop at the biggest number. `~~~y` is how much room there is above `y`. -/
@[inline] def saturatingAdd (x y : $T) : $T := if x ≤ ~~~y then x + y else ~~~0

/-- **Math:** saturatingSub(x, y) = max(x - y, 0)

**English:** subtract, and stop at 0. -/
@[inline] def saturatingSub (x y : $T) : $T := if y ≤ x then x - y else 0

/-- **Math:** saturatingMul(x, y) = min(x · y, size - 1)

**English:** multiply, and stop at the biggest number. -/
@[inline] def saturatingMul (x y : $T) : $T := if y = 0 then 0 else if x ≤ ~~~0 / y then x * y else ~~~0

/-- **Math:** checkedAdd(x, y) = x + y if x + y < size, otherwise none

**English:** add, if the answer fits. -/
@[inline] def checkedAdd (x y : $T) : Option $T := if x ≤ ~~~y then some (x + y) else none

/-- **Math:** checkedSub(x, y) = x - y if y ≤ x, otherwise none

**English:** subtract, if that doesn't go below 0. -/
@[inline] def checkedSub (x y : $T) : Option $T := if y ≤ x then some (x - y) else none

/-- **Math:** checkedMul(x, y) = x · y if x · y < size, otherwise none

**English:** multiply, if the answer fits. -/
@[inline] def checkedMul (x y : $T) : Option $T := if y = 0 then some 0 else if x ≤ ~~~0 / y then some (x * y) else none

/-- **Math:** checkedDiv(x, y) = ⌊x / y⌋ if y ≠ 0, otherwise none

**English:** divide, unless it's by 0. -/
@[inline] def checkedDiv (x y : $T) : Option $T := if y = 0 then none else some (x / y)

/-- **Math:** checkedMod(x, y) = x mod y if y ≠ 0, otherwise none

**English:** what's left over after dividing, unless it's by 0. -/
@[inline] def checkedMod (x y : $T) : Option $T := if y = 0 then none else some (x % y)

/-- **Math:** wrappingShiftLeft(x, y) = x · 2^(y mod bits) mod size

**English:** move the bits up by `y` places. After the biggest number of places that there is, it starts again at 0. That's what `<<<` does too, but this one says so. -/
@[inline] def wrappingShiftLeft (x y : $T) : $T := x <<< y

/-- **Math:** wrappingShiftRight(x, y) = ⌊x / 2^(y mod bits)⌋

**English:** move the bits down by `y` places, and start again at 0 places like there. -/
@[inline] def wrappingShiftRight (x y : $T) : $T := x >>> y

/-- **Math:** checkedShiftLeft(x, y) = x · 2^y mod size if y < bits, otherwise none

**English:** move the bits up, if there are that many places. Bits that fall out at the top are gone, as always. -/
@[inline] def checkedShiftLeft (x y : $T) : Option $T := if y < .ofNat $bits then some (x <<< y) else none

/-- **Math:** checkedShiftRight(x, y) = ⌊x / 2^y⌋ if y < bits, otherwise none

**English:** move the bits down, if there are that many places. -/
@[inline] def checkedShiftRight (x y : $T) : Option $T := if y < .ofNat $bits then some (x >>> y) else none

/-- **Math:** ofNatWrapping(n) = n mod size

**English:** the same number if it fits. Otherwise start again at 0 after the biggest one. -/
@[inline] def ofNatWrapping (n : Nat) : $T := .ofNat n

/-- **Math:** ofNat?(n) = n if n < size, otherwise none

**English:** the same number, if it's still the same after going in. -/
@[inline] def ofNat? (n : Nat) : Option $T := if (ofNat n : $T).toNat = n then some (.ofNat n) else none

@[simp, grind =] theorem wrappingAdd_eq (x y : $T) : x.wrappingAdd y = x + y := rfl
@[simp, grind =] theorem wrappingSub_eq (x y : $T) : x.wrappingSub y = x - y := rfl
@[simp, grind =] theorem wrappingMul_eq (x y : $T) : x.wrappingMul y = x * y := rfl
@[simp, grind =] theorem wrappingNeg_eq (x : $T) : x.wrappingNeg = -x := rfl
@[simp, grind =] theorem wrappingShiftLeft_eq (x y : $T) : x.wrappingShiftLeft y = x <<< y := rfl
@[simp, grind =] theorem wrappingShiftRight_eq (x y : $T) : x.wrappingShiftRight y = x >>> y := rfl
@[simp, grind =] theorem ofNatWrapping_eq (n : Nat) : ofNatWrapping n = .ofNat n := rfl

/-- **English:** is there room for `x` above `y`? -/
theorem le_not_iff (x y : $T) : x ≤ ~~~y ↔ x.toNat + y.toNat < size := by
  have := x.toNat_lt_size; have := y.toNat_lt_size; rw [le_iff_toNat_le, toNat_not]; omega
theorem toNat_not_zero : (~~~0 : $T).toNat = size - 1 := by rw [toNat_not]; rfl
/-- **English:** is there room for `x` times `y`? -/
theorem le_div_iff (x y : $T) (h : y ≠ 0) : x ≤ ~~~0 / y ↔ x.toNat * y.toNat < size := by
  have pos : 0 < y.toNat := Nat.pos_of_ne_zero fun e => h ($(own `toNat_inj).mp e)
  have := y.toNat_lt_size
  rw [le_iff_toNat_le, $(own `toNat_div):ident, toNat_not_zero, Nat.le_div_iff_mul_le pos]; omega

/-! What each of them gives, as a number. For the ones that check, that's all there is to say: the answer is `z` exactly if `z` is right. If nothing is right, it's `none`. -/

theorem toNat_wrappingAdd (x y : $T) : (x.wrappingAdd y).toNat = (x.toNat + y.toNat) % size := x.toNat_add y
theorem toNat_wrappingSub (x y : $T) : ((x.wrappingSub y).toNat : Int) = (x.toNat - y.toNat : Int) % size := by
  have := x.toNat_lt_size; have := y.toNat_lt_size
  have e : (x.wrappingSub y).toNat = (size - y.toNat + x.toNat) % size := x.toNat_sub y
  rw [e, Int.natCast_emod, show ((size - y.toNat + x.toNat : Nat) : Int) = (x.toNat - y.toNat : Int) + size by omega, Int.add_emod_right]
theorem toNat_wrappingMul (x y : $T) : (x.wrappingMul y).toNat = x.toNat * y.toNat % size := x.toNat_mul y
theorem toNat_wrappingNeg (x : $T) : (x.wrappingNeg.toNat : Int) = (-x.toNat : Int) % size := by
  have := x.toNat_lt_size
  rw [wrappingNeg_eq, toNat_neg, Int.natCast_emod, show ((size - x.toNat : Nat) : Int) = (-x.toNat : Int) + size by omega, Int.add_emod_right]

/-- **Math:** saturatingAdd(x, y) = min(x + y, size - 1)

**English:** the sum if it fits, and otherwise the biggest number.

**Extra:** nothing in the library uses it. It's for people who write `saturatingAdd` in code of their own and want to prove something about it.

**Proof:** two numbers `x` and `y` that fit in a register.
- `this`: it asks the same question: is there enough space?
  Why: it's the same step as for the one that checks.
- `x ≤ ~~~y`: if there is, it gives the sum.
  Why: nothing falls off. And the sum is no more than the biggest number, so it's the smaller one of the two.
  - `this`: the sum fits.
    Why: that's what the question asks.
  - `end`: so it's the smaller one of the two.
    Why: a number that fits is no more than the biggest one.
- `¬x ≤ ~~~y`: if there isn't, it gives the biggest number.
  Why: all bits are 1 there. And the real sum is more than that, so the biggest number is the smaller one of the two.
  - `this`: the sum doesn't fit.
    Why: that's what the question asks, and the answer was no.
  - `end`: so the biggest number is the smaller one of the two.
    Why: the sum is more than that.

Both cases together say that it's always the smaller one: the sum, or the biggest number. -/
theorem toNat_saturatingAdd (x y : $T) : (x.saturatingAdd y).toNat = min (x.toNat + y.toNat) (size - 1) := by
  have := x.le_not_iff y
  unfold saturatingAdd; split
  · next h => rw [show (x + y).toNat = _ from x.toNat_add y, Nat.mod_eq_of_lt (this.mp h)]; have := this.mp h; omega
  · next h => rw [toNat_not_zero]; have := mt this.mpr h; omega
theorem toNat_saturatingSub (x y : $T) : (x.saturatingSub y).toNat = x.toNat - y.toNat := by
  unfold saturatingSub; split
  · next h => exact $(own `toNat_sub_of_le):ident _ _ h
  · next h => rw [le_iff_toNat_le] at h; rw [$(own `toNat_zero):ident]; omega
theorem toNat_saturatingMul (x y : $T) : (x.saturatingMul y).toNat = min (x.toNat * y.toNat) (size - 1) := by
  unfold saturatingMul; split
  · next h => simp [h]
  · next h =>
    have := x.le_div_iff y h
    split
    · next h => rw [show (x * y).toNat = _ from x.toNat_mul y, Nat.mod_eq_of_lt (this.mp h)]; have := this.mp h; omega
    · next h => rw [toNat_not_zero]; have := mt this.mpr h; omega

/-- **Math:** checkedAdd(x, y) = some z ⇔ x + y = z

**English:** if it gives an answer, that's the right one. If there is a right one, it gives it.

**Extra:** it's for proofs about code of your own. Nothing in the library uses it.

**Proof:** two numbers `x` and `y` that fit in a register, and a `z` that might be the sum.
- `this`, `this (again)`: the code asks if there's enough space above `y`.
  Why: turn all the bits of `y` around, and you get how far it is from the biggest number. If `x` is no more than that, the sum fits.
  Math: `x ≤ ~~~y ↔ x.toNat + y.toNat < size` is x ≤ size - 1 - y ⇔ x + y < size
- `x ≤ ~~~y`: if it fits, it gives the sum, and that's right.
  Why: adding in a register only goes wrong if something falls off at the top. Here, nothing does. So it gives `z` exactly if `z` is the sum.
- `¬x ≤ ~~~y`: if it doesn't fit, it gives `none`, and that's right too.
  Why: then the real sum is too big for a register. But `z` is in a register, so it can't be the sum.
  - `this`: the sum is too big.
    Why: the question that the code asks is just that, and the answer was no.
  - `end`: so it can't be `z`.
    Why: `z` is below the size of a register.

So you never have to wonder what the answer means. The same proof is there for each size of number. A small program writes them all, and Lean checks each one. `omega` does the sums. -/
theorem checkedAdd_iff (x y z : $T) : x.checkedAdd y = some z ↔ x.toNat + y.toNat = z.toNat := by
  have := z.toNat_lt_size; have := x.le_not_iff y
  unfold checkedAdd; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, show (x + y).toNat = _ from x.toNat_add y, Nat.mod_eq_of_lt (this.mp h)]
  · next h => have := mt this.mpr h; simp; omega
theorem checkedSub_iff (x y z : $T) : x.checkedSub y = some z ↔ (x.toNat - y.toNat : Int) = z.toNat := by
  unfold checkedSub; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, $(own `toNat_sub_of_le):ident _ _ h]; rw [le_iff_toNat_le] at h; omega
  · next h => rw [le_iff_toNat_le] at h; simp; omega
theorem checkedMul_iff (x y z : $T) : x.checkedMul y = some z ↔ x.toNat * y.toNat = z.toNat := by
  have := z.toNat_lt_size
  unfold checkedMul; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident]; simp [h]
  · next h =>
    have := x.le_div_iff y h
    split
    · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, show (x * y).toNat = _ from x.toNat_mul y, Nat.mod_eq_of_lt (this.mp h)]
    · next h => have := mt this.mpr h; simp; omega
theorem checkedDiv_iff (x y z : $T) : x.checkedDiv y = some z ↔ y.toNat ≠ 0 ∧ x.toNat / y.toNat = z.toNat := by
  unfold checkedDiv; split
  · next h => simp [h]
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, $(own `toNat_div):ident]; exact ⟨fun e => ⟨fun e => h ($(own `toNat_inj).mp e), e⟩, (·.2)⟩
theorem checkedMod_iff (x y z : $T) : x.checkedMod y = some z ↔ y.toNat ≠ 0 ∧ x.toNat % y.toNat = z.toNat := by
  unfold checkedMod; split
  · next h => simp [h]
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, $(own `toNat_mod):ident]; exact ⟨fun e => ⟨fun e => h ($(own `toNat_inj).mp e), e⟩, (·.2)⟩

theorem toNat_wrappingShiftLeft (x y : $T) : (x.wrappingShiftLeft y).toNat = x.toNat * 2 ^ (y.toNat % $bits) % size := by
  rw [wrappingShiftLeft_eq, $(own `toNat_shiftLeft):ident, Nat.shiftLeft_eq] <;> rfl
theorem toNat_wrappingShiftRight (x y : $T) : (x.wrappingShiftRight y).toNat = x.toNat / 2 ^ (y.toNat % $bits) := by
  rw [wrappingShiftRight_eq, $(own `toNat_shiftRight):ident, Nat.shiftRight_eq_div_pow]
/-- **English:** are there that many places? -/
theorem lt_bits_iff (y : $T) : y < .ofNat $bits ↔ y.toNat < $bits := by
  rw [lt_iff_toNat_lt, $(own `toNat_ofNat'):ident, Nat.mod_eq_of_lt (by first | decide | exact Nat.lt_two_pow_self)]
theorem checkedShiftLeft_iff (x y z : $T) : x.checkedShiftLeft y = some z ↔ y.toNat < $bits ∧ x.toNat * 2 ^ y.toNat % size = z.toNat := by
  have e := y.lt_bits_iff
  unfold checkedShiftLeft; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, ← wrappingShiftLeft_eq, toNat_wrappingShiftLeft, Nat.mod_eq_of_lt (e.mp h)]; exact ⟨(⟨e.mp h, ·⟩), (·.2)⟩
  · next h => exact ⟨nofun, fun o => absurd (e.mpr o.1) h⟩
theorem checkedShiftRight_iff (x y z : $T) : x.checkedShiftRight y = some z ↔ y.toNat < $bits ∧ x.toNat / 2 ^ y.toNat = z.toNat := by
  have e := y.lt_bits_iff
  unfold checkedShiftRight; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, ← wrappingShiftRight_eq, toNat_wrappingShiftRight, Nat.mod_eq_of_lt (e.mp h)]; exact ⟨(⟨e.mp h, ·⟩), (·.2)⟩
  · next h => exact ⟨nofun, fun o => absurd (e.mpr o.1) h⟩

theorem toNat_ofNatWrapping (n : Nat) : (ofNatWrapping n).toNat = n % size := toNat_ofNat
theorem ofNat?_iff (n : Nat) (z : $T) : ofNat? n = some z ↔ n = z.toNat := by
  unfold ofNat?; split
  · next h => rw [Option.some_inj, ← $(own `toNat_inj):ident, h]
  · next h => simp; rintro rfl; exact h (by simp)

end $T)

named_for_unsigned UInt8 8
named_for_unsigned UInt16 16
named_for_unsigned UInt32 32
named_for_unsigned UInt64 64
named_for_unsigned USize System.Platform.numBits

/-! ## Numbers on both sides of 0

`Int8`, `Int16`, `Int32`, `Int64` and `ISize`. In the math, they go from `min` to `max`, like -128 to 127 for an `Int8`. -/

/-- **English:** the remainder after dividing by a number above 0 is never below 0. -/
private theorem toNat_smod {w : Nat} (y : BitVec w) {b : BitVec w} {k : Nat} (hb : b.toInt = k) (pos : 0 < k) : ((y.smod b).toNat : Int) = y.toInt % k := by
  have e : (y.smod b).toInt = y.toInt % k := by rw [BitVec.toInt_smod, hb, Int.fmod_eq_emod_of_nonneg _ (by omega)]
  have := Int.emod_nonneg y.toInt (show (k : Int) ≠ 0 by omega)
  rw [← e] at this ⊢
  rw [BitVec.toInt_eq_toNat_cond] at this ⊢
  have small := (y.smod b).isLt
  split at this
  · next h => rw [ite_eq_left h]
  · omega

open Lean in
set_option hygiene false in
local macro "named_for_signed " T:ident bits:term:max : command => do
  let own (s : Name) := mkIdent (T.getId ++ s)
  `(
namespace $T

/-- **Math:** wrappingAdd(x, y) = the z with z ≡ x + y mod size and min ≤ z ≤ max

**English:** add, and start again at the smallest number after the biggest one. That's what a plain `+` does too, but this one says so. -/
@[inline] def wrappingAdd (x y : $T) : $T := x + y

/-- **Math:** wrappingSub(x, y) = the z with z ≡ x - y mod size and min ≤ z ≤ max

**English:** subtract, and go on at the other end if it doesn't fit. -/
@[inline] def wrappingSub (x y : $T) : $T := x - y

/-- **Math:** wrappingMul(x, y) = the z with z ≡ x · y mod size and min ≤ z ≤ max

**English:** multiply, and go on at the other end if it doesn't fit, as often as it takes. -/
@[inline] def wrappingMul (x y : $T) : $T := x * y

/-- **Math:** wrappingNeg(x) = -x, but wrappingNeg(min) = min

**English:** the same number on the other side of 0. The smallest one has nothing there, so it stays. -/
@[inline] def wrappingNeg (x : $T) : $T := -x

/-- **Math:** wrappingShiftLeft(x, y) = the z with z ≡ x · 2^(y mod bits) mod size and min ≤ z ≤ max

**English:** move the bits up by `y` places. After the biggest number of places that there is, it starts again at 0, and below 0 it goes on at the other end. That's what `<<<` does too, but this
one says so. -/
@[inline] def wrappingShiftLeft (x y : $T) : $T := x <<< y

/-- **Math:** wrappingShiftRight(x, y) = ⌊x / 2^(y mod bits)⌋

**English:** move the bits down by `y` places, counted like there. The sign stays. -/
@[inline] def wrappingShiftRight (x y : $T) : $T := x >>> y

/-- **Math:** checkedShiftLeft(x, y) = the z with z ≡ x · 2^y mod size and min ≤ z ≤ max if 0 ≤ y < bits, otherwise none

**English:** move the bits up, if there are that many places. Bits that fall out at the top are gone, as always. -/
@[inline] def checkedShiftLeft (x y : $T) : Option $T := if 0 ≤ y.toInt ∧ y.toInt < $bits then some (x <<< y) else none

/-- **Math:** checkedShiftRight(x, y) = ⌊x / 2^y⌋ if 0 ≤ y < bits, otherwise none

**English:** move the bits down, if there are that many places. -/
@[inline] def checkedShiftRight (x y : $T) : Option $T := if 0 ≤ y.toInt ∧ y.toInt < $bits then some (x >>> y) else none

/-- **Math:** ofInt?(i) = i if min ≤ i ≤ max, otherwise none

**English:** the same number, if it fits. -/
@[inline] def ofInt? (i : Int) : Option $T := if h : minValue.toInt ≤ i ∧ i ≤ maxValue.toInt then some (.ofIntLE i h.1 h.2) else none

/-- **Math:** ofIntWrapping(i) = the z with z ≡ i mod size and min ≤ z ≤ max

**English:** the same number if it fits. Otherwise go on at the other end. -/
@[inline] def ofIntWrapping (i : Int) : $T := .ofInt i

/-- **Math:** ofNatWrapping(n) = the z with z ≡ n mod size and min ≤ z ≤ max

**English:** the same number if it fits. Otherwise go on at the other end. -/
@[inline] def ofNatWrapping (n : Nat) : $T := .ofNat n

/-- **Math:** saturatingAdd(x, y) = max(min, min(x + y, max))

**English:** add, and stop at the biggest or the smallest number. -/
@[inline] def saturatingAdd (x y : $T) : $T := .ofIntClamp (x.toInt + y.toInt)

/-- **Math:** saturatingSub(x, y) = max(min, min(x - y, max))

**English:** subtract, and stop at the biggest or the smallest number. -/
@[inline] def saturatingSub (x y : $T) : $T := .ofIntClamp (x.toInt - y.toInt)

/-- **Math:** saturatingMul(x, y) = max(min, min(x · y, max))

**English:** multiply, and stop at the biggest or the smallest number. -/
@[inline] def saturatingMul (x y : $T) : $T := .ofIntClamp (x.toInt * y.toInt)

/-- **Math:** checkedAdd(x, y) = x + y if min ≤ x + y ≤ max, otherwise none

**English:** add, if the answer fits. -/
@[inline] def checkedAdd (x y : $T) : Option $T := ofInt? (x.toInt + y.toInt)

/-- **Math:** checkedSub(x, y) = x - y if min ≤ x - y ≤ max, otherwise none

**English:** subtract, if the answer fits. -/
@[inline] def checkedSub (x y : $T) : Option $T := ofInt? (x.toInt - y.toInt)

/-- **Math:** checkedMul(x, y) = x · y if min ≤ x · y ≤ max, otherwise none

**English:** multiply, if the answer fits. -/
@[inline] def checkedMul (x y : $T) : Option $T := ofInt? (x.toInt * y.toInt)

@[simp, grind =] theorem wrappingAdd_eq (x y : $T) : x.wrappingAdd y = x + y := rfl
@[simp, grind =] theorem wrappingSub_eq (x y : $T) : x.wrappingSub y = x - y := rfl
@[simp, grind =] theorem wrappingMul_eq (x y : $T) : x.wrappingMul y = x * y := rfl
@[simp, grind =] theorem wrappingNeg_eq (x : $T) : x.wrappingNeg = -x := rfl
@[simp, grind =] theorem wrappingShiftLeft_eq (x y : $T) : x.wrappingShiftLeft y = x <<< y := rfl
@[simp, grind =] theorem wrappingShiftRight_eq (x y : $T) : x.wrappingShiftRight y = x >>> y := rfl

@[simp, grind =] theorem ofIntWrapping_eq (i : Int) : (ofIntWrapping i : $T) = .ofInt i := rfl
@[simp, grind =] theorem ofNatWrapping_eq (n : Nat) : (ofNatWrapping n : $T) = .ofNat n := rfl

/-! What each of them gives, as a number. `bmod` is Lean's name for wrapping around like that. -/

theorem toInt_wrappingAdd (x y : $T) : (x.wrappingAdd y).toInt = (x.toInt + y.toInt).bmod size := x.toInt_add y
theorem toInt_wrappingSub (x y : $T) : (x.wrappingSub y).toInt = (x.toInt - y.toInt).bmod size := x.toInt_sub y
theorem toInt_wrappingMul (x y : $T) : (x.wrappingMul y).toInt = (x.toInt * y.toInt).bmod size := x.toInt_mul y
theorem toInt_wrappingNeg (x : $T) : x.wrappingNeg.toInt = (-x.toInt).bmod size := x.toInt_neg

/-- **English:** how many places an `y` is, counted from 0 again after the last one. -/
theorem places (y : $T) : (y.toBitVec.smod $bits).toNat = (y.toInt % $bits).toNat := by
  have := toNat_smod y.toBitVec (b := $bits) (k := $bits) (by first | decide | rcases System.Platform.numBits_eq with h | h <;> simp [BitVec.toInt_eq_toNat_cond, h]) (by first | decide | exact System.Platform.numBits_pos)
  rw [toInt_toBitVec] at this; omega
theorem toInt_wrappingShiftLeft (x y : $T) : (x.wrappingShiftLeft y).toInt = (x.toInt * 2 ^ (y.toInt % $bits).toNat).bmod size := by
  rw [wrappingShiftLeft_eq, ← toInt_toBitVec, $(own `toBitVec_shiftLeft):ident, BitVec.shiftLeft_eq', BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq, places]; rfl
theorem toInt_wrappingShiftRight (x y : $T) : (x.wrappingShiftRight y).toInt = x.toInt / 2 ^ (y.toInt % $bits).toNat := by
  rw [wrappingShiftRight_eq, ← toInt_toBitVec, $(own `toBitVec_shiftRight):ident, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, places]; norm_cast

theorem toInt_ofIntWrapping (i : Int) : (ofIntWrapping i : $T).toInt = i.bmod size := toInt_ofInt
theorem toInt_ofNatWrapping (n : Nat) : (ofNatWrapping n : $T).toInt = (n : Int).bmod size := toInt_ofNat

theorem toInt_ofIntClamp' (i : Int) : (ofIntClamp i : $T).toInt = max minValue.toInt (min i maxValue.toInt) := by
  have : (minValue : $T).toInt ≤ (maxValue : $T).toInt := minValue.toInt_le
  unfold ofIntClamp; split
  · split
    · rw [toInt_ofIntLE]; omega
    · omega
  · omega
theorem toInt_saturatingAdd (x y : $T) : (x.saturatingAdd y).toInt = max minValue.toInt (min (x.toInt + y.toInt) maxValue.toInt) := toInt_ofIntClamp' _
theorem toInt_saturatingSub (x y : $T) : (x.saturatingSub y).toInt = max minValue.toInt (min (x.toInt - y.toInt) maxValue.toInt) := toInt_ofIntClamp' _
theorem toInt_saturatingMul (x y : $T) : (x.saturatingMul y).toInt = max minValue.toInt (min (x.toInt * y.toInt) maxValue.toInt) := toInt_ofIntClamp' _

theorem ofInt?_iff (i : Int) (z : $T) : ofInt? i = some z ↔ i = z.toInt := by
  have := z.toInt_le; have := z.minValue_le_toInt
  unfold ofInt?; split
  · next h => rw [Option.some_inj, ← toInt_inj, toInt_ofIntLE]
  · simp; omega
theorem checkedAdd_iff (x y z : $T) : x.checkedAdd y = some z ↔ x.toInt + y.toInt = z.toInt := ofInt?_iff _ z
theorem checkedSub_iff (x y z : $T) : x.checkedSub y = some z ↔ x.toInt - y.toInt = z.toInt := ofInt?_iff _ z
theorem checkedMul_iff (x y z : $T) : x.checkedMul y = some z ↔ x.toInt * y.toInt = z.toInt := ofInt?_iff _ z

theorem checkedShiftLeft_iff (x y z : $T) : x.checkedShiftLeft y = some z ↔ (0 ≤ y.toInt ∧ y.toInt < $bits) ∧ (x.toInt * 2 ^ y.toInt.toNat).bmod size = z.toInt := by
  unfold checkedShiftLeft; split
  · next h => rw [Option.some_inj, ← toInt_inj, ← wrappingShiftLeft_eq, toInt_wrappingShiftLeft, Int.emod_eq_of_lt h.1 h.2]; exact ⟨(⟨h, ·⟩), (·.2)⟩
  · next h => exact ⟨nofun, fun o => absurd o.1 h⟩
theorem checkedShiftRight_iff (x y z : $T) : x.checkedShiftRight y = some z ↔ (0 ≤ y.toInt ∧ y.toInt < $bits) ∧ x.toInt / 2 ^ y.toInt.toNat = z.toInt := by
  unfold checkedShiftRight; split
  · next h => rw [Option.some_inj, ← toInt_inj, ← wrappingShiftRight_eq, toInt_wrappingShiftRight, Int.emod_eq_of_lt h.1 h.2]; exact ⟨(⟨h, ·⟩), (·.2)⟩
  · next h => exact ⟨nofun, fun o => absurd o.1 h⟩

end $T)

named_for_signed Int8 8
named_for_signed Int16 16
named_for_signed Int32 32
named_for_signed Int64 64
named_for_signed ISize System.Platform.numBits

/-! ## From one of those to a smaller one -/

open Lean in
/-- `named_for_smaller UInt64 UInt8` makes `UInt64.toUInt8Wrapping`. -/
local macro "named_for_smaller " from_:ident to:ident : command => do
  let isUnsigned := (`UInt).toString.isPrefixOf to.getId.toString || to.getId == `USize
  let own (s : String) := mkIdent (from_.getId ++ Name.mkSimple s)
  let to' := s!"to{to.getId}"
  let (number, wraps) := if isUnsigned then (mkIdent `toNat, mkIdent `HMod.hMod) else (mkIdent `toInt, mkIdent `Int.bmod)
  `(/-- **Math:** x mod size, or for numbers with a sign, the z with z ≡ x mod size and min ≤ z ≤ max

  **English:** the same number if it fits. Otherwise only its lowest bits. -/
  @[inline] def $(own s!"{to'}Wrapping") (x : $from_) : $to := $(own to') x
  @[simp, grind =] theorem $(own s!"{to'}Wrapping_eq") (x : $from_) : $(own s!"{to'}Wrapping") x = $(own to') x := rfl
  theorem $(own s!"{number.getId}_{to'}Wrapping") (x : $from_) : ($(own s!"{to'}Wrapping") x).$number = $wraps x.$number $(mkIdent (to.getId ++ `size)) := $(own s!"{number.getId}_{to'}") x)

named_for_smaller UInt16 UInt8
named_for_smaller UInt32 UInt8
named_for_smaller UInt64 UInt8
named_for_smaller USize UInt8
named_for_smaller UInt32 UInt16
named_for_smaller UInt64 UInt16
named_for_smaller USize UInt16
named_for_smaller UInt64 UInt32
named_for_smaller USize UInt32
named_for_smaller UInt64 USize
named_for_smaller Int16 Int8
named_for_smaller Int32 Int8
named_for_smaller Int64 Int8
named_for_smaller ISize Int8
named_for_smaller Int32 Int16
named_for_smaller Int64 Int16
named_for_smaller ISize Int16
named_for_smaller Int64 Int32
named_for_smaller ISize Int32
named_for_smaller Int64 ISize

/-! ## Natural numbers

A `Nat` can be as big as you like, so only two things can go wrong: going below 0, and dividing by 0. -/

namespace Nat

/-- **Math:** saturatingSub(a, b) = max(a - b, 0)

**English:** subtract, and stop at 0. That's what a plain `-` does too, but this one says so. -/
@[inline] def saturatingSub (a b : Nat) : Nat := a - b

/-- **Math:** checkedSub(a, b) = a - b if b ≤ a, otherwise none

**English:** subtract, if that doesn't go below 0. -/
@[inline] def checkedSub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none

/-- **Math:** checkedDiv(a, b) = ⌊a / b⌋ if b ≠ 0, otherwise none

**English:** divide, unless it's by 0. -/
@[inline] def checkedDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

/-- **Math:** checkedMod(a, b) = a mod b if b ≠ 0, otherwise none

**English:** what's left over after dividing, unless it's by 0. -/
@[inline] def checkedMod (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)

@[simp, grind =] theorem saturatingSub_eq (a b : Nat) : a.saturatingSub b = a - b := rfl

theorem toInt_saturatingSub (a b : Nat) : (a.saturatingSub b : Int) = max (a - b : Int) 0 := by rw [saturatingSub_eq]; omega
theorem checkedSub_iff (a b c : Nat) : a.checkedSub b = some c ↔ (a - b : Int) = c := by unfold checkedSub; split <;> simp <;> omega
theorem checkedDiv_iff (a b c : Nat) : a.checkedDiv b = some c ↔ b ≠ 0 ∧ a / b = c := by unfold checkedDiv; split <;> simp [*]
theorem checkedMod_iff (a b c : Nat) : a.checkedMod b = some c ↔ b ≠ 0 ∧ a % b = c := by unfold checkedMod; split <;> simp [*]

end Nat

/-! ## Lists

`Array` has `setIfInBounds`, `eraseIdxIfInBounds` and `insertIdxIfInBounds` already. These are the same for a `List`, and what both of them were missing. -/

namespace List
variable {α β γ : Type _}

/-- **Math:** setIfInBounds(xs, i, a) = xs with xᵢ := a if i < |xs|, otherwise xs

**English:** put `a` in place `i`, if there is such a place. -/
@[inline] def setIfInBounds (xs : List α) (i : Nat) (a : α) : List α := xs.set i a

/-- **Math:** modifyIfInBounds(xs, i, f) = xs with xᵢ := f(xᵢ) if i < |xs|, otherwise xs

**English:** change what's in place `i`, if there is such a place. -/
@[inline] def modifyIfInBounds (xs : List α) (i : Nat) (f : α → α) : List α := xs.modify i f

/-- **Math:** eraseIdxIfInBounds(xs, i) = xs without xᵢ if i < |xs|, otherwise xs

**English:** take out what's in place `i`, if there is such a place. -/
@[inline] def eraseIdxIfInBounds (xs : List α) (i : Nat) : List α := xs.eraseIdx i

/-- **Math:** insertIdxIfInBounds(xs, i, a) = xs with a put in before xᵢ if i ≤ |xs|, otherwise xs

**English:** put `a` in at place `i` and move the rest along, if the list goes that far. -/
@[inline] def insertIdxIfInBounds (xs : List α) (i : Nat) (a : α) : List α := xs.insertIdx i a

/-- **Math:** zipShortest(xs, ys) = [(x₀, y₀), (x₁, y₁), …], with min(|xs|, |ys|) pairs

**English:** pair them up until one of the lists ends, and leave out the rest of the other one. -/
@[inline] def zipShortest (xs : List α) (ys : List β) : List (α × β) := xs.zip ys

/-- **Math:** zipWithShortest(f, xs, ys) = [f(x₀, y₀), f(x₁, y₁), …], with min(|xs|, |ys|) items

**English:** the same, but do something with each pair. -/
@[inline] def zipWithShortest (f : α → β → γ) (xs : List α) (ys : List β) : List γ := xs.zipWith f ys

/-- **Math:** tailIfAny(xs) = [x₁, x₂, …], and [] if xs = []

**English:** all but the first one, if there is one. -/
@[inline] def tailIfAny (xs : List α) : List α := xs.tail

/-- **Math:** dropLastIfAny(xs) = [x₀, …, xₙ₋₂] with n = |xs|, and [] if xs = []

**English:** all but the last one, if there is one. -/
@[inline] def dropLastIfAny (xs : List α) : List α := xs.dropLast

/-- **Math:** takeAtMost(xs, n) = [x₀, …, xₖ₋₁] with k = min(n, |xs|)

**English:** the first `n`, or all of them if there aren't that many. -/
@[inline] def takeAtMost (xs : List α) (n : Nat) : List α := xs.take n

/-- **Math:** dropAtMost(xs, n) = [xₖ, …] with k = min(n, |xs|)

**English:** leave out the first `n`, or all of them if there aren't that many. -/
@[inline] def dropAtMost (xs : List α) (n : Nat) : List α := xs.drop n

@[simp, grind =] theorem setIfInBounds_eq (xs : List α) (i : Nat) (a : α) : xs.setIfInBounds i a = xs.set i a := rfl
@[simp, grind =] theorem modifyIfInBounds_eq (xs : List α) (i : Nat) (f : α → α) : xs.modifyIfInBounds i f = xs.modify i f := rfl
@[simp, grind =] theorem eraseIdxIfInBounds_eq (xs : List α) (i : Nat) : xs.eraseIdxIfInBounds i = xs.eraseIdx i := rfl
@[simp, grind =] theorem insertIdxIfInBounds_eq (xs : List α) (i : Nat) (a : α) : xs.insertIdxIfInBounds i a = xs.insertIdx i a := rfl
@[simp, grind =] theorem zipShortest_eq (xs : List α) (ys : List β) : xs.zipShortest ys = xs.zip ys := rfl
@[simp, grind =] theorem zipWithShortest_eq (f : α → β → γ) (xs : List α) (ys : List β) : zipWithShortest f xs ys = xs.zipWith f ys := rfl
@[simp, grind =] theorem tailIfAny_eq (xs : List α) : xs.tailIfAny = xs.tail := rfl
@[simp, grind =] theorem dropLastIfAny_eq (xs : List α) : xs.dropLastIfAny = xs.dropLast := rfl
@[simp, grind =] theorem takeAtMost_eq (xs : List α) (n : Nat) : xs.takeAtMost n = xs.take n := rfl
@[simp, grind =] theorem dropAtMost_eq (xs : List α) (n : Nat) : xs.dropAtMost n = xs.drop n := rfl

/-! What each of them gives, item by item. -/

theorem getElem?_setIfInBounds (xs : List α) (i j : Nat) (a : α) : (xs.setIfInBounds i a)[j]? = if i = j ∧ i < xs.length then some a else xs[j]? := by
  rw [setIfInBounds_eq, getElem?_set]; grind
theorem getElem?_modifyIfInBounds (xs : List α) (i j : Nat) (f : α → α) : (xs.modifyIfInBounds i f)[j]? = if i = j then xs[j]?.map f else xs[j]? := by
  rw [modifyIfInBounds_eq, getElem?_modify]; split <;> simp
theorem eraseIdxIfInBounds_is (xs : List α) (i : Nat) : xs.eraseIdxIfInBounds i = if i < xs.length then xs.take i ++ xs.drop (i + 1) else xs := by
  rw [eraseIdxIfInBounds_eq]; split
  · exact eraseIdx_eq_take_drop_succ ..
  · exact eraseIdx_of_length_le (by omega)
theorem insertIdxIfInBounds_is (xs : List α) (i : Nat) (a : α) : xs.insertIdxIfInBounds i a = if i ≤ xs.length then xs.take i ++ a :: xs.drop i else xs := by
  rw [insertIdxIfInBounds_eq]; split
  · next h =>
    induction xs generalizing i with
    | nil => obtain rfl : i = 0 := Nat.le_zero.mp h; rfl
    | cons x xs ih => cases i with
      | zero => rfl
      | succ i => simp [insertIdx_succ_cons, ih i (Nat.le_of_succ_le_succ h)]
  · next h => exact insertIdx_of_length_lt (by omega)
theorem length_zipShortest (xs : List α) (ys : List β) : (xs.zipShortest ys).length = min xs.length ys.length := length_zip
theorem getElem_zipShortest (xs : List α) (ys : List β) (i : Nat) (h : i < (xs.zipShortest ys).length) :
    (xs.zipShortest ys)[i] = (xs[i]'(by simp at h; omega), ys[i]'(by simp at h; omega)) := getElem_zip
theorem tailIfAny_is (xs : List α) : xs.tailIfAny = xs.dropAtMost 1 := by simp
theorem dropLastIfAny_is (xs : List α) : xs.dropLastIfAny = xs.takeAtMost (xs.length - 1) := by simp [dropLast_eq_take]
theorem length_takeAtMost (xs : List α) (n : Nat) : (xs.takeAtMost n).length = min n xs.length := length_take
theorem length_dropAtMost (xs : List α) (n : Nat) : (xs.dropAtMost n).length = xs.length - n := length_drop
theorem takeAtMost_append_dropAtMost (xs : List α) (n : Nat) : xs.takeAtMost n ++ xs.dropAtMost n = xs := take_append_drop ..

end List

namespace Array
variable {α β γ : Type _}

/-- **Math:** modifyIfInBounds(xs, i, f) = xs with xᵢ := f(xᵢ) if i < |xs|, otherwise xs

**English:** change what's in place `i`, if there is such a place. -/
@[inline] def modifyIfInBounds (xs : Array α) (i : Nat) (f : α → α) : Array α := xs.modify i f

/-- **Math:** popIfAny(xs) = [x₀, …, xₙ₋₂] with n = |xs|, and [] if xs = []

**English:** all but the last one, if there is one. -/
@[inline] def popIfAny (xs : Array α) : Array α := xs.pop

/-- **Math:** takeAtMost(xs, n) = [x₀, …, xₖ₋₁] with k = min(n, |xs|)

**English:** the first `n`, or all of them if there aren't that many. -/
@[inline] def takeAtMost (xs : Array α) (n : Nat) : Array α := xs.take n

/-- **Math:** dropAtMost(xs, n) = [xₖ, …] with k = min(n, |xs|)

**English:** leave out the first `n`, or all of them if there aren't that many. -/
@[inline] def dropAtMost (xs : Array α) (n : Nat) : Array α := xs.drop n

/-- **Math:** extractAtMost(xs, i, j) = [xᵢ, …, xₖ₋₁] with k = min(j, |xs|), and [] if k ≤ i

**English:** the ones from place `i` up to place `j`, as far as there are any. -/
@[inline] def extractAtMost (xs : Array α) (start stop : Nat) : Array α := xs.extract start stop

/-- **Math:** zipShortest(xs, ys) = [(x₀, y₀), (x₁, y₁), …], with min(|xs|, |ys|) pairs

**English:** pair them up until one of them ends, and leave out the rest of the other one. -/
@[inline] def zipShortest (xs : Array α) (ys : Array β) : Array (α × β) := xs.zip ys

/-- **Math:** zipWithShortest(f, xs, ys) = [f(x₀, y₀), f(x₁, y₁), …], with min(|xs|, |ys|) items

**English:** the same, but do something with each pair. -/
@[inline] def zipWithShortest (f : α → β → γ) (xs : Array α) (ys : Array β) : Array γ := xs.zipWith f ys

@[simp, grind =] theorem modifyIfInBounds_eq (xs : Array α) (i : Nat) (f : α → α) : xs.modifyIfInBounds i f = xs.modify i f := rfl
@[simp, grind =] theorem popIfAny_eq (xs : Array α) : xs.popIfAny = xs.pop := rfl
@[simp, grind =] theorem takeAtMost_eq (xs : Array α) (n : Nat) : xs.takeAtMost n = xs.take n := rfl
@[simp, grind =] theorem dropAtMost_eq (xs : Array α) (n : Nat) : xs.dropAtMost n = xs.drop n := rfl
@[simp, grind =] theorem extractAtMost_eq (xs : Array α) (start stop : Nat) : xs.extractAtMost start stop = xs.extract start stop := rfl
@[simp, grind =] theorem zipShortest_eq (xs : Array α) (ys : Array β) : xs.zipShortest ys = xs.zip ys := rfl
@[simp, grind =] theorem zipWithShortest_eq (f : α → β → γ) (xs : Array α) (ys : Array β) : zipWithShortest f xs ys = xs.zipWith f ys := rfl

/-! Each gives the same as the one for a `List`. -/

theorem toList_modifyIfInBounds (xs : Array α) (i : Nat) (f : α → α) : (xs.modifyIfInBounds i f).toList = xs.toList.modifyIfInBounds i f := by simp
theorem toList_popIfAny (xs : Array α) : xs.popIfAny.toList = xs.toList.dropLastIfAny := by simp
theorem toList_takeAtMost (xs : Array α) (n : Nat) : (xs.takeAtMost n).toList = xs.toList.takeAtMost n := by simp
theorem toList_dropAtMost (xs : Array α) (n : Nat) : (xs.dropAtMost n).toList = xs.toList.dropAtMost n := by simp [List.take_of_length_le]
theorem toList_extractAtMost (xs : Array α) (start stop : Nat) : (xs.extractAtMost start stop).toList = (xs.toList.takeAtMost stop).dropAtMost start := by simp [List.drop_take]
theorem toList_zipShortest (xs : Array α) (ys : Array β) : (xs.zipShortest ys).toList = xs.toList.zipShortest ys.toList := by simp
theorem toList_zipWithShortest (f : α → β → γ) (xs : Array α) (ys : Array β) : (zipWithShortest f xs ys).toList = xs.toList.zipWithShortest f ys.toList := by simp

end Array
