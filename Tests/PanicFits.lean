import LeanLean.Lint.Named
import Tests.Panic

/-! The warning for what doesn't fit: a plain `+` on numbers with a fixed size, a number that gets cut off, bits that move too far, a change to a list that does nothing, and a list that ends too early. It should be there if
Lean can't rule that out, and only then. `Panic.lean` says what `#underlines` does. -/

-- Our own code is in the strict mode, and here it's about the warnings.
set_option linter.panic.strict false

namespace Tests

/-! ## What it says

The first two are examples in `Snippets/Safe.md`. -/

/--
warning: If `price + tip` doesn't fit in a `UInt8`, it quietly goes on at the other end. Lean can't rule that out here.
If you want that, `UInt8.wrappingAdd` says so. `UInt8.checkedAdd` gives back an `Option`, and `UInt8.saturatingAdd` stops at the end. Or prove above it that it fits.
Or let whoever calls this show it: put `(_ : price.toNat + tip.toNat < 2 ^ 8 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def withTip (price tip : UInt8) : UInt8 := price + tip

#guard_msgs in
def withSmallTip (price tip : UInt8) (_ : price.toNat + tip.toNat < 2 ^ 8 := by known) : UInt8 := price + tip

namespace PanicFits

/--
warning: If `n` doesn't fit in a `UInt64`, `n.toUInt64` quietly starts again at the other end. Lean can't rule that out here.
If you want that, `UInt64.ofNatWrapping` says so. `UInt64.ofNat?` gives back an `Option`, and `UInt64.ofNatClamp` stops at the end. Or prove above it that it fits.
Or let whoever calls this show it: put `(_ : n < 2 ^ 64 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def fromNat (n : Nat) : UInt64 := n.toUInt64

/--
warning: If the number doesn't fit in a `UInt8`, `x.toUInt8` quietly keeps only a part of it. Lean can't rule that out here.
If you want that, `UInt64.toUInt8Wrapping` says so. Or check first with an `if`.
Or let whoever calls this show it: put `(_ : x.toNat < 2 ^ 8 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def lowest (x : UInt64) : UInt8 := x.toUInt8

/--
warning: If `-x` doesn't fit in an `Int8`, it quietly goes on at the other end. Lean can't rule that out here.
If you want that, `Int8.wrappingNeg` says so. Or prove above it that it fits.
Or let whoever calls this show it: put `(_ : -2 ^ 7 ≤ -x.toInt ∧ -x.toInt < 2 ^ 7 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def turned (x : Int8) : Int8 := -x

/-! Nobody has to prove anything about a number that's just too big. -/

/--
warning: `300` doesn't fit in a `UInt8`, so it's quietly another number.
If you want that, `UInt8.ofNatWrapping` says so.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def tooBig : UInt8 := 300

/--
warning: `x >>> 70` quietly moves the bits by 6, because a `UInt64` has only 64 of them.
If you want that, `UInt64.wrappingShiftRight` says so.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def tooFar (x : UInt64) : UInt64 := x >>> 70

/--
warning: If `n` is above 63, `x <<< n` quietly starts again at 0 and moves the bits by less. Lean can't rule that out here.
If you want that, `UInt64.wrappingShiftLeft` says so. `UInt64.checkedShiftLeft` gives back an `Option`. Or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : n.toNat < 64 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def moved (x n : UInt64) : UInt64 := x <<< n

/-! With a sign, it can go wrong on both sides. And how many bits a `USize` has is up to the computer. -/

/--
warning: If `n` is below 0 or above 7, `x >>> n` quietly moves the bits by another number of places. Lean can't rule that out here.
If you want that, `Int8.wrappingShiftRight` says so. `Int8.checkedShiftRight` gives back an `Option`. Or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : 0 ≤ n.toInt ∧ n.toInt < 8 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def movedDown (x n : Int8) : Int8 := x >>> n

/--
warning: If `n` is above 63 (on some computers, 31), `x <<< n` quietly starts again at 0 and moves the bits by less. Lean can't rule that out here.
If you want that, `USize.wrappingShiftLeft` says so. `USize.checkedShiftLeft` gives back an `Option`. Or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : n.toNat < 32 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def movedUp (x n : USize) : USize := x <<< n

/--
warning: If a `USize` has only 32 bits on this computer, `x >>> 40` quietly moves them by less. Lean can't rule that out here.
If you want that, `USize.wrappingShiftRight` says so. `USize.checkedShiftRight` gives back an `Option`. Or prove above it that it can't happen.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def far (x : USize) : USize := x >>> 40

/--
warning: `x <<< 64` quietly moves the bits by less than 64, because a `USize` has at most 64 of them.
If you want that, `USize.wrappingShiftLeft` says so.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def farther (x : USize) : USize := x <<< 64

/--
warning: If there's no place `i` in `xs`, `xs.set i 0` quietly changes nothing. Lean can't rule that out here.
If you want that, `List.setIfInBounds` says so. Or check first with an `if`.
Or let whoever calls this show it: put `(_ : i < xs.length := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def put (xs : List Nat) (i : Nat) : List Nat := xs.set i 0

/--
warning: If `xs` and `ys` aren't equally long, `xs.zip ys` quietly leaves out the rest of the longer one. Lean can't rule that out here.
If you want that, `List.zipShortest` says so. Or check first with an `if`.
Or let whoever calls this show it: put `(_ : xs.length = ys.length := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def pairs (xs ys : List Nat) : List (Nat × Nat) := xs.zip ys

/--
warning: If `xs` doesn't go that far, `xs.take 3` quietly stops at the end. Lean can't rule that out here.
If you want that, `List.takeAtMost` says so. Or check first with an `if`.
Or let whoever calls this show it: put `(_ : 3 ≤ xs.length := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def three (xs : List Nat) : List Nat := xs.take 3

/--
warning: If `xs` is empty, `xs.pop` quietly changes nothing. Lean can't rule that out here.
If you want that, `Array.popIfAny` says so. Or check first with an `if`.
Or let whoever calls this show it: put `(_ : 0 < xs.size := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def shorter (xs : Array Nat) : Array Nat := xs.pop

/-! ## The strict mode

Then each of them is an error. This is an example in `Snippets/Safe.md` too. -/

/--
error: If `x + x` doesn't fit in a `UInt64`, it quietly goes on at the other end. Lean can't rule that out here.
If you want that, `UInt64.wrappingAdd` says so. `UInt64.checkedAdd` gives back an `Option`, and `UInt64.saturatingAdd` stops at the end. Or prove above it that it fits.
Or let whoever calls this show it: put `(_ : x.toNat + x.toNat < 2 ^ 64 := by known)` behind the other arguments.

Note: `linter.panic.strict` is on, so code with a made-up answer doesn't build.
-/
#guard_msgs in
set_option linter.panic.strict true in
def plainDouble (x : UInt64) : UInt64 := x + x

/--
error: If there's nothing there, `xs[0]!` quietly carries on with a default value.
Use `xs[i]`, which asks for a proof that it's there, or `xs[i]?`, which gives back an `Option`.

Note: `linter.panic.strict` is on, so code with a made-up answer doesn't build.
-/
#guard_msgs in
set_option linter.panic.strict true in
def firstOne (xs : Array Nat) : Nat := xs[0]!

/-! With the warnings off, it changes nothing. -/

#guard_msgs in
set_option linter.panic.strict true in
set_option linter.panic false in
def notEven (x : UInt64) : UInt64 := x + x

/-! A name that says so is fine, also there. -/

#guard_msgs in
set_option linter.panic.strict true in
def named (x y : UInt64) (n : Nat) (i : Int) (xs : List Nat) (ys : Array Nat) :=
  (x.wrappingAdd y, x.saturatingAdd y, x.checkedAdd y, UInt8.ofNatWrapping n, Int8.ofIntWrapping i, x.toUInt8Wrapping, UInt8.ofNatClamp n, UInt8.ofNat? n, Nat.saturatingSub n 1, Nat.checkedDiv n 0,
    xs.setIfInBounds n 0, xs.zipShortest ys.toList, ys.popIfAny, ys.setIfInBounds n 0, ys.extractAtMost 1 n)

/-! What the messages say is what Lean does. -/

example : (200 + 100 : UInt8) = 44 ∧ (3 - 5 : UInt8) = 254 ∧ (100 * 3 : UInt8) = 44 ∧ -(1 : UInt8) = 255 ∧ (100 + 100 : Int8) = -56 ∧ -(-128 : Int8) = -128 ∧ (300 : UInt8) = 44 := by decide +kernel
example : Nat.toUInt8 300 = 44 ∧ Int8.ofInt 200 = -56 ∧ (300 : UInt64).toUInt8 = 44 ∧ (200 : Int64).toInt8 = -56 := by decide +kernel
example (x : UInt64) : x >>> 70 = x >>> 6 := rfl
example : (3 : UInt8) <<< (9 : UInt8) = 6 ∧ (200 : UInt8) >>> (8 : UInt8) = 200 ∧ (-100 : Int8) >>> (9 : Int8) = -50 ∧ (-100 : Int8) >>> (-1 : Int8) = -1 := by decide +kernel
example (x : USize) : x <<< 64 = x := by rcases System.Platform.numBits_eq with h | h <;> simp [← USize.toBitVec_inj, h]
example : [1, 2].set 9 0 = [1, 2] ∧ [1, 2].modify 9 (· + 1) = [1, 2] ∧ [1, 2].eraseIdx 9 = [1, 2] ∧ [1, 2].insertIdx 9 0 = [1, 2] ∧ [].tail = ([] : List Nat) ∧ [].dropLast = ([] : List Nat) := by decide +kernel
example : [1, 2].take 9 = [1, 2] ∧ [1, 2].drop 9 = [] ∧ [1, 2].zip [3] = [(1, 3)] ∧ [1, 2].zipWith (· + ·) [3] = [4] := by decide +kernel
example : #[1, 2].modify 9 (· + 1) = #[1, 2] ∧ #[].pop = (#[] : Array Nat) ∧ #[1, 2].take 9 = #[1, 2] ∧ #[1, 2].drop 9 = #[] ∧ #[1, 2].extract 1 9 = #[2] ∧ #[1, 2].zip #[3] = #[(1, 3)] ∧
    #[1, 2].zipWith (· + ·) #[3] = #[4] := by decide +kernel

/-! ## Where there's a warning -/

set_option linter.panic false

#underlines "a + b" "a - b" "a * b" "-a" in
def unsigned (a b : UInt32) := (a + b, a - b, a * b, -a)

#underlines "a + b" "a - b" "a * b" "-a" in
def signed (a b : ISize) := (a + b, a - b, a * b, -a)

#underlines "n.toUInt8" ".ofNat n" "i.toInt8" ".ofInt i" "Int16.ofNat n" in
def made (n : Nat) (i : Int) : UInt8 × USize × Int8 × Int64 × Int16 := (n.toUInt8, .ofNat n, i.toInt8, .ofInt i, Int16.ofNat n)

#underlines "x.toUInt32" "x.toUSize" "y.toInt8" in
def cut (x : UInt64) (y : Int64) := (x.toUInt32, x.toUSize, y.toInt8)

#underlines "x <<< y" "x >>> y" "x >>> 64" "a <<< b" "a >>> b" "a <<< 8" "a >>> (-1)" in
def shifts (x y : UInt64) (a b : Int8) := (x <<< y, x >>> y, x >>> 64, a <<< b, a >>> b, a <<< 8, a >>> (-1))

/-! Each size has its own number of places. -/

#underlines "a <<< 8" "b <<< 16" "c <<< 32" "d <<< 64" "e <<< 32" "f >>> 8" "g >>> 16" "h >>> 32" "i >>> 64" "j >>> 32" in
def sizes (a : UInt8) (b : UInt16) (c : UInt32) (d : UInt64) (e : USize) (f : Int8) (g : Int16) (h : Int32) (i : Int64) (j : ISize) :=
  (a <<< 7 <<< 0, b <<< 15, c <<< 31, d <<< 63, e <<< 31, f >>> 7, g >>> 15, h >>> 31, i >>> 63, j >>> 31,
    a <<< 8, b <<< 16, c <<< 32, d <<< 64, e <<< 32, f >>> 8, g >>> 16, h >>> 32, i >>> 64, j >>> 32)

#underlines "x.shiftLeft y" ".shiftRight x 70" in
def byName (x y : UInt64) : UInt64 × UInt64 := (x.shiftLeft y, .shiftRight x 70)

#underlines "xs.set i 0" "xs.modify i (· + 1)" "xs.eraseIdx i" "xs.insertIdx i 0" "xs.tail" "xs.dropLast" "ys.modify i (· + 1)" "ys.pop" in
def changes (xs : List Nat) (ys : Array Nat) (i : Nat) := (xs.set i 0, xs.modify i (· + 1), xs.eraseIdx i, xs.insertIdx i 0, xs.tail, xs.dropLast, ys.modify i (· + 1), ys.pop)

#underlines "xs.take i" "xs.drop i" "xs.zip xs'" "xs.zipWith (· + ·) xs'" "ys.take i" "ys.drop i" "ys.extract 1 i" "ys.zip ys'" "ys.zipWith (· + ·) ys'" in
def pieces (xs xs' : List Nat) (ys ys' : Array Nat) (i : Nat) :=
  (xs.take i, xs.drop i, xs.zip xs', xs.zipWith (· + ·) xs', ys.take i, ys.drop i, ys.extract 1 i, ys.zip ys', ys.zipWith (· + ·) ys')

/-! For a longer sum, one warning about all of it is enough. -/

#underlines "a + b + c - d" "a * b" in
def longer (a b c d : UInt64) := (a + b + c - d, a * b / 2)

/-! It's the same if the type has another name, or the math is in a type class. -/

abbrev Price := UInt16

#underlines "a + b" in
def prices (a b : Price) : Price := a + b

/-! ## What always fits -/

#underlines in
def bigger (x : UInt8) (y : Int8) (u : USize) := (x.toUInt64, y.toInt64, u.toUInt64)

#underlines in
def written : UInt8 × Int8 × Int8 × UInt64 × UInt8 := (255, -128, 127, 1000, .ofNat 200)

#underlines in
def halves (a b : UInt64) : UInt64 := a / 2 + b / 2

#underlines in
def lowBits (x : UInt64) : UInt64 := x % 100 * 100 + 5

/-! These are made for that, or nearly everybody means it. -/

#underlines in
def leftOut (a b : BitVec 8) (c d : Fin 7) (x : UInt64) (s : String) := (a + b, c + d, x <<< 3, x >>> 3, ~~~x, x ^ 2, s.drop 2, s.take 2)

#underlines in
def anySize (n : Nat) (i : Int) (q : Rat) (x : Float) := (n + n * n, i - i * i, q + q, x + x)

/-! A `Nat`, an `Int` and a `BitVec` move as far as you say. Nothing starts again, so what's left when it's too far is the right answer. -/

#underlines in
def asFar (n k : Nat) (i : Int) (b : BitVec 64) (c : BitVec 8) := (n <<< k, n >>> k, i >>> k, b <<< k, b >>> k, b >>> c, b >>> 70, b.sshiftRight k)

example (b : BitVec 64) (k : Nat) : (b <<< k).toNat = b.toNat * 2 ^ k % 2 ^ 64 ∧ (b >>> k).toNat = b.toNat / 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact ⟨rfl, rfl⟩
example (b : BitVec 64) : b >>> 70 = 0 := BitVec.ushiftRight_eq_zero (by decide)

/-! ## What Lean knows at a spot -/

#underlines in
def asked (x y : UInt64) (_h : x < 1000) (_h : y < 1000) : UInt64 := x * 9 + y - x

#underlines in
def byIf (x y : UInt64) : UInt64 := if x ≤ y then y - x else x - y

#underlines in
def byBig (x : UInt64) : UInt64 := if x < 1000 then x + 1 else x

#underlines in
def byCheck (n : Nat) : Option UInt8 := if n < 256 then some n.toUInt8 else none

#underlines in
def placeThere (xs : List Nat) (i : Nat) (_h : i < xs.length) : List Nat := xs.set i 0

#underlines in
def notEmpty (xs : List Nat) : List Nat := match xs with | [] => [] | x :: xs => (x :: xs).tail

#underlines in
def sameLength (xs : List Nat) := xs.zip (xs.map (· + 1))

#underlines in
def enough (xs : List Nat) : List Nat := if 3 ≤ xs.length then xs.take 3 else []

#underlines in
def places (x n : UInt64) (a k : UInt8) := (x >>> (n % 64), x <<< (n &&& 63), x >>> (n >>> 58), if n < 64 then x >>> n else 0, if n ≥ 64 then 0 else x <<< (63 - n), a <<< (k &&& 7))

#underlines in
def placesInLoop (x : UInt64) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  for i in [0:64] do out := out ^^^ x >>> .ofNat i
  return out

#underlines in
def placesAsked (x n : UInt64) (_ : n.toNat < 64 := by known) : UInt64 := x >>> n

/-! A type can say it too. Then nobody has to say it again in the function. -/

#underlines in
def byType (x : { x : UInt64 // x.toNat < 1000 }) (y : { y : UInt64 // x.1.toNat + y.toNat < 2 ^ 64 }) : UInt64 × UInt64 := (x.1 + y.1, x.1 * 2)

#underlines in
def byIndex (xs : Array UInt64) (i : Fin xs.size) : List UInt64 := xs.toList.set i 0

/-! But it has to be enough. -/

#underlines "x + y" in
def notEnough (x y : UInt64) (_h : x < 1000) : UInt64 := x + y

/-! With a sign, what's left after dividing can be below 0. -/

#underlines "x >>> (n % 8)" in
def signedPlaces (x n : Int8) : Int8 := x >>> (n % 8)

#underlines "x * y" in
def tooMuch (x y : UInt64) (_h : x < 2 ^ 40) (_h : y < 2 ^ 40) : UInt64 := x * y

/-! These do fit. But for two numbers that nobody knows, `*` is hard, and Lean only gets a little time. A `have` above it helps. -/

#underlines "x * y" in
def tooHard (x y : UInt64) (_h : x < 1000) (_h : y < 1000) : UInt64 := x * y

#underlines in
def withHelp (x y : UInt64) (hx : x.toNat < 1000) (hy : y.toNat < 1000) : UInt64 :=
  have : x.toNat * y.toNat < 1000 * 1000 := Nat.mul_lt_mul'' hx hy
  x * y

/-! ## What doesn't count: proofs and types -/

#underlines in
theorem claimed (a b : UInt64) : a + b = b + a := UInt64.add_comm a b

end PanicFits
end Tests
