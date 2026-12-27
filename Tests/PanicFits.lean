import LeanLean.Named
import Tests.Panic

/-! The warning for what doesn't fit: a plain `+` on numbers with a fixed size, a number that gets cut off, a change to a list that does nothing, and a list that ends too early. It should be there if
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

/-! A type can say it too. Then nobody has to say it again in the function. -/

#underlines in
def byType (x : { x : UInt64 // x.toNat < 1000 }) (y : { y : UInt64 // x.1.toNat + y.toNat < 2 ^ 64 }) : UInt64 × UInt64 := (x.1 + y.1, x.1 * 2)

#underlines in
def byIndex (xs : Array UInt64) (i : Fin xs.size) : List UInt64 := xs.toList.set i 0

/-! But it has to be enough. -/

#underlines "x + y" in
def notEnough (x y : UInt64) (_h : x < 1000) : UInt64 := x + y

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
