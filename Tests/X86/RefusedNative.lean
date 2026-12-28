import LeanLean.X86.Native

/-! What `use_compiled` says no to, because the claim isn't about every value that a normal Lean program could hand over. `main` tries what would go wrong if it said yes. It's part of `lake exe native`. -/

namespace Tests.RefusedNative
open LeanLean Compile LeanLean.X86

/-! ## Numbers that are too big

A claim is only about values where each `Nat` fits in a word. Lean's own program can have a bigger one, wherever it sits in the type. So these are all refused. The first one says "even" about 2⁶⁴ + 1 if it's let
through, and `main` tries that. -/

/-- The proof about `small` comes before the `Nat`. -/
structure Sized where
  small : UInt64
  ok    : small < 10
  big   : Nat

def Sized.isEven (s : @& Sized) : Bool := s.big % 2 == 0
compile_def Sized.isEven
/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  Sized → Bool
-/
#guard_msgs in
use_compiled Sized.isEven

/-- Behind a proof, inside a `BitVec`, which is a `Fin`, which is a `Nat`. -/
structure Wide where
  a    : UInt64
  ok   : a < 10
  wide : BitVec 80
def Wide.small (w : @& Wide) : UInt64 := w.a
compile_def Wide.small
/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  Wide → UInt64
-/
#guard_msgs in
use_compiled Wide.small

def Sized.any (s : @& Option {xs : Array (UInt8 × Sized) // xs.size = 3}) : Bool := match s with | none => false | some _ => true
compile_def Sized.any
/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  Option { xs // xs.size = 3 } → Bool
-/
#guard_msgs in
use_compiled Sized.any

/-- Types with each other in them, and with a list of themselves. -/
inductive Knot where
  | tie (x : UInt64) (ok : x < 3) (n : Nat) (more : List Knot)
def Knot.x (k : @& Knot) : UInt64 := match k with | .tie x .. => x
compile_def Knot.x
/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  Knot → UInt64
-/
#guard_msgs in
use_compiled Knot.x

/-- An `Int` is only in a word if 32 bits are enough. -/
def anyInts (xs : @& List Int) : Bool := match xs with | [] => false | _ :: _ => true
compile_def anyInts
/--
error: An Int can be any size in a normal Lean program, and the code is only right if it fits in 32 bits. So there can't be one in
  List Int → Bool
-/
#guard_msgs in
use_compiled anyInts

/-! The claim says nothing about these parts, and it's true whatever is in them. So these go through, with any `Nat` in there. -/

inductive Row : Nat → Type where
  | done : Row 0
  | more {n : Nat} (x : Nat) (rest : Row n) : Row (n + 1)

structure Closed where
  x     : UInt64
  ok    : x < 10
  later : Thunk Nat
  task  : Task Nat
  f     : Nat → Nat
  row   : Row 3
def Closed.get (c : @& Closed) : UInt64 := c.x
compile_def Closed.get
use_compiled Closed.get

/-! ## Written by hand

Here somebody wrote down by hand what's in a value, and got it wrong. The proof is fine, because the claim is about what they wrote. But it says nothing about Lean's own values. `NativeValues.lean` has the simple
case. This one is a level down, where the claim itself doesn't name it. -/

structure Pair where
  a : UInt64
  b : UInt64

/-- In memory, the two are the other way around. -/
instance madeUp : MadeOf Pair where
  made x := .cell 0 [.inside 8 x.b.toNat, .inside 8 x.a.toNat]

structure Pairs where
  pair : Pair
  n    : UInt64
def Pairs.get (x : @& Pairs) : UInt64 := x.n
compile_def Pairs.get
/--
error: 'Tests.RefusedNative.madeUp' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that.
-/
#guard_msgs in
use_compiled Pairs.get

/-- And here it has another name for `MadeOf`. -/
structure Couple where
  a : UInt64
  b : UInt64
abbrev Hidden := MadeOf Couple
instance hidden : Hidden := ⟨fun x => .cell 0 [.inside 8 x.b.toNat, .inside 8 x.a.toNat]⟩
def coupleCount (xs : @& List Couple) : Bool := match xs with | [] => false | _ :: _ => true
compile_def coupleCount
/--
error: 'Tests.RefusedNative.hidden' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that.
-/
#guard_msgs in
use_compiled coupleCount

/-! An answer can be wrong in the same way. These two gave wrong ones: blue in place of red, and one too many. `main` tries both. -/

inductive Light where | red | yellow | green
  deriving DecidableEq

/-- Lean counts from the other end. -/
instance lights : Choice Light where
  which | .red => 2 | .yellow => 1 | .green => 0
  small x := by cases x <;> decide
  same x y h := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

def light (n : UInt64) : Light := if n < 5 then .red else .green
compile_def light
/--
error: 'Tests.RefusedNative.lights' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that.
-/
#guard_msgs in
use_compiled light

structure Count where
  n : UInt64

/-- In a register, it's one more. -/
instance oneMore : Passed Count 64 where
  words x := [(x.n.wrappingAdd 1).toBitVec]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := by cases x; cases y; simp [UInt64.toBitVec_inj] at h; congr

def counted (n : UInt64) : Count := ⟨n⟩
compile_def counted
/--
error: 'Tests.RefusedNative.oneMore' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that.
-/
#guard_msgs in
use_compiled counted

/-! ## Handed over in another way

Lean's compiler hands over a float in a register for floats, and the claim is about a word that says where something is. -/

def afterFloat (_x : @& Float) (y : UInt64) : UInt64 := y
compile_def afterFloat
/--
error: Lean's compiler hands over argument 1 of 'Tests.RefusedNative.afterFloat' as 'Float', and the code is for 'lean_object*'.
-/
#guard_msgs in
use_compiled afterFloat

/-! ## The program -/

private def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")

def main : IO Unit := do
  for _ in [0:2000] do
    let big ← IO.rand 0 (2 ^ 70)
    let x : UInt64 := .ofNatWrapping (← IO.rand 0 9)
    check "a number that's too big" (!(Sized.isEven ⟨3, by decide, 2 ^ 64 + 2 * big + 1⟩) && Sized.isEven ⟨3, by decide, 2 ^ 64 + 2 * big⟩)
    check "a light" (light x == if x < 5 then .red else .green)
    check "a count" ((counted x).n == x)
    check "a closed value" (Closed.get ⟨3, by decide, ⟨fun _ => 2 ^ 64 + big⟩, .pure (2 ^ 64 + big), (· + big), .more big (.more big (.more big .done))⟩ == 3)
  IO.println "Sized, Light, Count: Lean's own code still runs for these. Closed: right 2000 times, with big numbers in the parts that nobody looks at"

end Tests.RefusedNative
