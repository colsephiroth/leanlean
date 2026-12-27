import Tests.Panic

/-! The warning for math that has no answer, like `3 - 5` and `7 / 0` on natural numbers, and for a search that gives a number even if it finds nothing. It should be there if Lean can't rule that out, and only then. `Panic.lean` has the same for `xs[i]!`,
and says what `#underlines` does. -/

-- Our own code is in the strict mode, and here it's about the warnings.
set_option linter.panic.strict false

namespace Tests

/-! ## What it says

These are examples in `Snippets/Safe.md`. -/

/--
warning: If `paid` is smaller than `price`, `paid - price` quietly gives 0. Lean can't rule that out here.
If you want that, `Nat.saturatingSub` says so. `Nat.checkedSub` gives back an `Option`, and an `Int` goes below 0. Or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : price ≤ paid := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def moneyBack (paid price : Nat) : Nat := paid - price

#guard_msgs in
def moneyBack? (paid price : Nat) : Option Nat := if price ≤ paid then some (paid - price) else none

namespace PanicMath

/--
warning: If `xs.length` is 0, `xs.sum / xs.length` quietly gives 0. Lean can't rule that out here.
Check for that first with an `if`, or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : xs.length ≠ 0 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def average (xs : List Nat) : Nat := xs.sum / xs.length

/--
warning: If `b` is 0, `a % b` quietly gives `a`. Lean can't rule that out here.
Check for that first with an `if`, or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : b ≠ 0 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def rest (a b : UInt64) : UInt64 := a % b

/--
warning: If `n` is 0, `n - 1` quietly gives 0. Lean can't rule that out here.
If you want that, `Nat.saturatingSub` says so. `Nat.checkedSub` gives back an `Option`, and an `Int` goes below 0. Or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : 1 ≤ n := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def before (n : Nat) : Nat := n - 1

/--
warning: If `x` is below 0, `x.toNat` quietly gives 0. Lean can't rule that out here.
Use `Int.toNat?`, which gives back an `Option`, or check it first with an `if`.
Or let whoever calls this show it: put `(_ : 0 ≤ x := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def natural (x : Int) : Nat := x.toNat

/--
error: If `b` is 0, `a / b` quietly gives 0. Lean can't rule that out here.
Check for that first with an `if`, or prove above it that it can't happen.
Or let whoever calls this show it: put `(_ : b ≠ 0 := by known)` behind the other arguments.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
set_option warningAsError true in
def strict (a b : Nat) : Nat := a / b

/--
warning: If `xs.idxOf x` finds nothing, it quietly gives the length of the list. Lean can't rule that out here.
Use `List.idxOf?`, which gives back an `Option`, or check the answer with an `if`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def place (xs : List Nat) (x : Nat) : Nat := xs.idxOf x

/--
warning: If `s.find ':'` finds nothing, it quietly gives the end of the text. Lean can't rule that out here.
Use `String.find?`, which gives back an `Option`, or check the answer with an `if`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def name (s : String) : String.Slice := s.sliceTo (s.find ':')

/-! What the messages say is what Lean does. -/

example : 3 - 5 = 0 ∧ 7 / 0 = 0 ∧ 7 % 0 = 7 ∧ Nat.pred 0 = 0 ∧ Int.toNat (-3) = 0 ∧ Nat.log2 0 = 0 ∧ Nat.powMod 3 4 0 = 3 ^ 4 := by decide +kernel
example : (7 / 0 : Int) = 0 ∧ (7 % 0 : Int) = 7 ∧ Int.tdiv 7 0 = 0 ∧ Int.tmod 7 0 = 7 ∧ Int.bdiv 7 0 = 0 ∧ Int.bmod 7 0 = 7 := by decide +kernel
example : (7 / 0 : UInt8) = 0 ∧ (7 % 0 : UInt8) = 7 ∧ (-7 / 0 : Int8) = 0 ∧ (-7 % 0 : Int8) = -7 ∧ (7 / 0 : Fin 9) = 0 ∧ (7 % 0 : Fin 9) = 7 := by decide +kernel
example : (7 / 0 : BitVec 8) = 0 ∧ (7 % 0 : BitVec 8) = 7 ∧ BitVec.smtUDiv 7#8 0 = 255 ∧ BitVec.smtSDiv 7#8 0 = -1 ∧ BitVec.smtSDiv (-7#8) 0 = 1 := by decide +kernel
example : (7 / 0 : Rat) = 0 ∧ (0 : Rat)⁻¹ = 0 ∧ mkRat 7 0 = 0 ∧ Rat.divInt 7 0 = 0 := by decide +kernel
example : UInt64.mulMod 3 4 0 = 12 ∧ UInt64.log2 0 = 0 ∧ Nat.trailingZeros 0 = 0 := by decide +kernel

example : [1, 2].idxOf 9 = 2 ∧ [1, 2].findIdx (· > 9) = 2 ∧ #[1, 2].idxOf 9 = 2 ∧ #[1, 2].findIdx (· > 9) = 2 := by decide +kernel
#guard "ab".find 'x' = "ab".endPos && "ab".startPos.find 'x' = "ab".endPos && "ab".toSlice.find 'x' = "ab".toSlice.endPos && "ab".toSlice.startPos.find 'x' = "ab".toSlice.endPos

/-! ## Where there's a warning -/

set_option linter.panic false

#underlines "a - b" "a / c" "a % c" "a.pred" "a.log2" "b - 1" in
def nats (a b c : Nat) : Nat := a - b + a / c + a % c + a.pred + a.log2 + (b - 1) + a / 2 + (a + 1 - 1)

#underlines "a / b" "a % b" "a.tdiv b" "b.toNat" in
def ints (a b : Int) : Int × Nat := (a / b + a % b + a.tdiv b + (a - b) + a / 2, b.toNat)

#underlines "a / b" "c / d" "e % f" "g / h" "q / r" "r⁻¹" in
def others (a b : UInt64) (c d : Int8) (e f : BitVec 8) (g h : Fin 7) (q r : Rat) := (a / b, c / d, e % f, g / h, q / r + r⁻¹ + q / 2)

/-! A `Float` has its own value for this. -/

#underlines in
def noWarning (a b : Float) (c : UInt8) := (a / b, c / 3)

/-! Dividing by a number that wraps around can be dividing by 0. -/

#underlines "a / (b + 1)" "b + 1" in
def wraps (a b : UInt8) : UInt8 := a / (b + 1)

#underlines "xs.size - 1" in
def last? (xs : Array Nat) : Option Nat := xs[xs.size - 1]?

/-! It asks about each spot, also if the same math is there twice. -/

#underlines "a - b" in
def oneSide (a b : Nat) : Nat := if b ≤ a then a - b else a - b

#underlines "b - 1" in
def inWhere (a : Nat) : Nat := go a where go (b : Nat) : Nat := b - 1

#underlines "n - 1" in
partial def tooFar (n : Nat) : Nat := if n = 1 then 1 else n * tooFar (n - 1)

#underlines "· - n" in
def inList (xs : List Nat) (n : Nat) : List Nat := xs.map (· - n)

#underlines "c - 1" in
def countDown (n : Nat) : Nat := Id.run do
  let mut n := n
  let mut c := 0
  while n > 0 do
    n := n - 1
    c := c + 1
  return c - 1

/-! Only the function that does the math gets the warning, and not the ones that call it. -/

#underlines in
def callsIt (a b : Nat) : Nat := moneyBack a b

/-! ## What Lean knows at a spot -/

#underlines in
def asked (a b : Nat) (_h : b ≤ a) (c : UInt64) (_h : c ≠ 0) : Nat × UInt64 := (a - b, 100 / c)

#underlines in
def byIf (a b : Nat) : Nat := if b ≤ a then a - b else b - a

#underlines in
def byBool (a b : UInt64) : UInt64 := if b == 0 then 0 else a / b

#underlines in
def byAnd (a b : Nat) : Bool × Nat := (b != 0 && a / b == 3 || a == 0, if b ≠ 0 ∧ a % b = 1 then a / b else 0)

#underlines in
def byMatch (n : Nat) (xs : List Nat) : Nat := (match n with | 0 => 1 | n => n - 1) + match xs with | [] => 0 | x :: xs => 10 / (x :: xs).length

#underlines in
def byBoth (a b : Nat) : Nat := match a, b with | 0, _ => 1 | _, 0 => 2 | a, b => a / b + b / a

#underlines in
def byProof (a b : Nat) (h : a = 2 * b + 3) : Nat := have : b ≤ a := (by omega); a - b

#underlines in
def byLet (a : Nat) : Nat := let b := a + 1; b - a

#underlines in
def fact (n : Nat) : Nat := if n = 0 then 1 else n * fact (n - 1)

#underlines in
def last (xs : Array Nat) (h : 0 < xs.size) : Nat := xs[xs.size - 1]

#underlines in
def byLoop (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for i in [1:xs.size] do s := s + (i - 1) + (xs.size - i)
  for i in 1...xs.size do s := s + (i - 1)
  if s = 0 then return 0
  return 100 / s

#underlines in
def byThrow (a b : Nat) : Except String Nat := do
  if b = 0 then throw "nothing to divide by"
  unless b ≤ a do throw "too much"
  return a / b + (a - b)

#underlines in
def byGuard (a b : Nat) : Option Nat := do
  guard (b ≤ a)
  return a - b

/-! A rule is as good as an `if`, next to the value or in its type. -/

#underlines in
def byRule (a b : Nat) (_ : b ≤ a := by known) : Nat := a - b

#underlines in
def byType (a : Nat) (p : {n : Nat // n ≤ 100}) (b : {b : Nat // b ≤ a ∧ 0 < b}) : Nat := 100 - p + (a - b) / b

#underlines "p - 5" in
def otherRule (p : {n : Nat // n ≤ 100}) : Nat := p - 5

/-! It only suggests a rule if that can be about what the function gets. Here it's about something inside. -/

/--
warning: If `m` is smaller than 3, `m - 3` quietly gives 0. Lean can't rule that out here.
If you want that, `Nat.saturatingSub` says so. `Nat.checkedSub` gives back an `Option`, and an `Int` goes below 0. Or prove above it that it can't happen.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
set_option linter.panic true in
def inside (n : Nat) : Nat := let m := n / 2; m - 3

/-! If the program goes on after the `if`, Lean doesn't know which way it went. -/

#underlines "a / b" in
def goesOn (a b : Nat) : IO Nat := do
  if b = 0 then IO.println "careful"
  return a / b

/-! ## Searches

They get a warning too if Lean can't rule out that they find nothing. -/

#underlines "xs.idxOf x" "xs.findIdx (· > x)" "ys.idxOf x" "ys.findIdx (· > x)" in
def inLists (xs : List Nat) (ys : Array Nat) (x : Nat) : Nat := xs.idxOf x + xs.findIdx (· > x) + ys.idxOf x + ys.findIdx (· > x)

#underlines "s.find 'a'" "p.find \"b\"" "t.find 'a'" "q.find Char.isAlpha" in
def inTexts (s : String) (p : s.Pos) (t : String.Slice) (q : t.Pos) := (s.find 'a', p.find "b", t.find 'a', q.find Char.isAlpha)

#underlines in
def itsThere (xs : List Nat) (x : Nat) (_h : x ∈ xs) : Nat := xs.idxOf x

/-! It's also fine if somebody asks about the answer later. -/

#underlines in
def checked (xs : Array Nat) (x : Nat) : Option Nat := let i := xs.idxOf x; if i < xs.size then some i else none

#underlines in
def checkedThere (xs : Array Nat) (x : Nat) : Bool × Bool := (xs.idxOf x < xs.size, xs.findIdx (· > x) != xs.size && x = 3)

#underlines in
def checkedEnd (s : String) : String.Slice :=
  let p := s.find ':'
  if h : p.IsAtEnd then s.toSlice else s.sliceFrom (p.next h)

#underlines in
def checkedInDo (s : String) : Except String String.Slice := do
  let p := s.find ':'
  if p == s.endPos then throw "there's no name"
  return s.sliceTo p

#underlines in
def asksIfThere (xs : List Nat) (x : Nat) : Option Nat := xs[xs.idxOf x]?

/-! But it has to be the right question. If nothing is found, `i < 3` can still be true, and so can `i < ys.size`. -/

#underlines "xs.idxOf x" in
def wrongNumber (xs : Array Nat) (x : Nat) : Option Nat := let i := xs.idxOf x; if i < 3 then some i else none

#underlines "xs.idxOf x" in
def wrongList (xs ys : Array Nat) (x : Nat) : Option Nat := ys[xs.idxOf x]?

/-! ## What doesn't count: proofs, types, and what nobody wrote -/

#underlines in
theorem claimed (a b : Nat) : a - b = a - b := rfl

#underlines in
def inType (n : Nat) : Fin (n - 1 + 1) := ⟨0, by omega⟩

/-! `qsort` stops at `as.size - 1` if nobody says where, and that's its own business. -/

#underlines in
def sorted (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

/-! ## The switches are the same ones -/

#underlines in
set_option linter.panic false in
def settled (a b : Nat) : Nat := a - b

#underlines "a - b" in
set_option linter.panic.everything true in
def everything (a b : Nat) : Nat := a - b

end PanicMath
end Tests
