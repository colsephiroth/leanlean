import LeanLean.Programs.X86.Native

/-! What `use_compiled` says no to: claims that aren't about every value that a normal Lean program could hand over, and tricks that would pass off the wrong bytes. `main` tries what would go wrong if it said yes.
It's part of `lake exe native`. -/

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

Lean's compiler hands over a `Float32` in a register for those, and the claim is about a word that says where something is. -/

def afterFloat (_x : @& Float32) (y : UInt64) : UInt64 := y
compile_def afterFloat
/--
error: Lean's compiler hands over argument 1 of 'Tests.RefusedNative.afterFloat' as 'Float32', and the code is for 'lean_object*'.
-/
#guard_msgs in
use_compiled afterFloat

/-! A `Float` is a `double` there. It goes in as its 64 bits, and comes out of them, like with Lean's own `Float.toBits` and `Float.ofBits`. -/

def halfOf (_x : UInt64) : Float := 0.5
compile_def halfOf
use_compiled halfOf

/-! ## The wrong bytes

Each of these is a few lines that somebody writes on purpose, to pass off the code of `six` as the code of another function. If one of them got through, a normal Lean program would print 6 where Lean proves 4, and
`main` tries that. -/

def six (_x : UInt64) : UInt64 := 6
compile_def six
def less (x : UInt64) : UInt64 := x.wrappingSub 1
compile_def less

/-- For the proofs, `honest` is the code of `less`. When it runs, it's the code of `six`. -/
def swapped : List Byte := six.code
@[implemented_by swapped] def honest : List Byte := less.code
def less₁ (x : UInt64) : UInt64 := less x
def less₁.code : List Byte := honest
theorem less₁.compiled (x : UInt64) : Returns linux less₁.code x (less₁ x) := less.compiled x
/--
error: When 'Tests.RefusedNative.less₁.code' runs, other bytes come out than the ones that the proofs are about. Something takes the place of a part of it without a proof, like @[implemented_by] does.
-/
#guard_msgs in
use_compiled less₁
/--
error: When 'Tests.RefusedNative.less₁.code' runs, other bytes come out than the ones that the proofs are about. Something takes the place of a part of it without a proof, like @[implemented_by] does.
-/
#guard_msgs in
run_code less₁.code in "uint64_t (*)(uint64_t)" "CODE(#1)" def runsLess₁ (x : UInt64) : UInt64 := less₁ x
/-- error: 'Tests.RefusedNative.six' isn't a list of bytes. -/
#guard_msgs in
run_code six in "uint64_t (*)(uint64_t)" "CODE(#1)" def runsSix (x : UInt64) : UInt64 := six x

/-- A condition that's never true. With that, there's nothing to prove. -/
def less₂ (x : UInt64) : UInt64 := less x
def less₂.code : List Byte := six.code
theorem less₂.compiled (x : UInt64) (room : 2 ^ 31 < 2 ^ 31) : Returns linux less₂.code x (less₂ x) (2 ^ 31) := absurd room (by decide)
/--
error: This claim says nothing about a call that needs 2 GB of stack or more:
  2 ^ 31 < 2147483648
That's fine if `compile_def` worked out how much it needs. Here somebody wrote it by hand, so I can't tell which calls it leaves out. If 'Tests.RefusedNative.less₂' is the same as a function 'g' that you compiled, prove that, and Lean runs the code of 'g' for it:
  @[csimp] theorem less₂_eq : @less₂ = @g.native := …
-/
#guard_msgs in
use_compiled less₂

/-- Never true for just one number, the one where the code is wrong. -/
def less₃ (x : UInt64) : UInt64 := if x = 7 then 5 else 6
def less₃.code : List Byte := six.code
theorem less₃.compiled (x : UInt64) (room : (if x = 7 then 2 ^ 31 else 0) < 2 ^ 31) : Returns linux less₃.code x (less₃ x) (if x = 7 then 2 ^ 31 else 0) := by
  by_cases h : x = 7
  · rw [ite_eq_left h] at room; exact absurd room (by decide)
  · rw [ite_eq_right h, less₃, ite_eq_right h]; exact six.compiled x
/--
error: This claim says nothing about a call that needs 2 GB of stack or more:
  (if x = 7 then 2 ^ 31 else 0) < 2147483648
That's fine if `compile_def` worked out how much it needs. Here somebody wrote it by hand, so I can't tell which calls it leaves out. If 'Tests.RefusedNative.less₃' is the same as a function 'g' that you compiled, prove that, and Lean runs the code of 'g' for it:
  @[csimp] theorem less₃_eq : @less₃ = @g.native := …
-/
#guard_msgs in
use_compiled less₃

/-- It looks like the usual condition, but here `<` is never true. -/
def less₄ (x : UInt64) : UInt64 := less x
def less₄.code : List Byte := six.code
section
local instance (priority := high) never : LT Nat := ⟨fun _ _ => False⟩
theorem less₄.compiled (x : UInt64) (room : 0 < 2 ^ 31) : Returns linux less₄.code x (less₄ x) := room.elim
/-- error: There's no proof that the code is right. -/
#guard_msgs in
use_compiled less₄
end

/-- A definition that's `unsafe` can rest on itself, so it proves nothing. -/
def less₅ (x : UInt64) : UInt64 := less x
def less₅.code : List Byte := six.code
set_option linter.defProp false in
unsafe def less₅.compiled (x : UInt64) : Returns linux less₅.code x (less₅ x) := less₅.compiled x
/-- error: There's no proof that the code is right. -/
#guard_msgs in
use_compiled less₅

open Lean Elab Command in
/-- Run these commands and forget what they made. No file of ours may keep an axiom, not even here. -/
elab "and_forget " cs:command+ " that's_all" : command => do
  let env ← getEnv
  try for c in cs do elabCommand c finally setEnv env

/-- An axiom is only a claim. Somebody who wants to believe it has to say so. -/
def less₇ (x : UInt64) : UInt64 := less x
def less₇.code : List Byte := six.code
/--
error: The proof that the code is right rests on 'Tests.RefusedNative.less₇.compiled', and nobody has proved that.
To use it anyway, say so: use_compiled Tests.RefusedNative.less₇ trusting Tests.RefusedNative.less₇.compiled.
-/
#guard_msgs in
and_forget
  axiom less₇.compiled (x : UInt64) : Returns linux less₇.code x (less₇ x)
  use_compiled less₇
  use_compiled less₇ trusting less₇.compiled
that's_all
/--
error: The proof that the code is right rests on 'sorryAx', and nobody has proved that.
To use it anyway, say so: use_compiled Tests.RefusedNative.less₇ trusting sorryAx.
-/
#guard_msgs (error, drop warning) in
and_forget
  theorem less₇.compiled (x : UInt64) : Returns linux less₇.code x (less₇ x) := sorry
  use_compiled less₇
that's_all

/-- C that's right, but what it should do is said with something that makes it wrong. Then the condition is never true, and whoever trusts the C gets a claim for nothing. -/
structure Tally where
  n : UInt64
instance oneLess : Passed Tally 64 where
  words x := [(x.n.wrappingSub 1).toBitVec]
  memory _ := .empty
  one {x y _} _ _ h _ _ _ _ _ := by cases x; cases y; simp [UInt64.toBitVec_inj] at h; congr
def Tally.get (t : Tally) : UInt64 := t.n
c_code Tally.get stack 0 := "uint64_t get(uint64_t n) { return n; }"
def less₆ (x : UInt64) : UInt64 := less x
def less₆.code : List Byte := less.code
theorem less₆.compiled (real : RealChip) (_ : ∀ t : Tally, Returns (linuxOn real) Tally.get.code t t.get) (x : UInt64) : Returns (linuxOn real) less₆.code x (less₆ x) := on_real real (less.compiled x)
/--
error: What 'Tests.RefusedNative.Tally.get' should do is said with 'Tests.RefusedNative.oneLess', and somebody wrote that by hand. So I can't tell if the C could ever do it.
-/
#guard_msgs in
use_compiled less₆ trusting Tally.get

/-! ## Something else in the place of a constructor, later on

When `compile_def` looked at these, their constructors were the ones that run. -/

structure Turned where
  x : UInt64
  y : UInt64
def Turned.getX (p : @& Turned) : UInt64 := p.x
compile_def Turned.getX
def firstX (ps : @& List Turned) : UInt64 := match ps with | [] => 0 | p :: _ => p.x
compile_def firstX

inductive Twig where
  | leaf (x y : UInt64)
  | more (twigs : List Twig)
def Twig.getX (t : @& Twig) : UInt64 := match t with | .leaf x _ => x | .more _ => 0
compile_def Twig.getX

unsafe def Turned.flipped (x y : UInt64) : Turned := ⟨y, x⟩
attribute [implemented_by Turned.flipped] Turned.mk
unsafe def Twig.flipped (x y : UInt64) : Twig := .leaf y x
attribute [implemented_by Twig.flipped] Twig.leaf

/--
error: So far I can't look into a value of type 'Tests.RefusedNative.Turned', or make one. When a program runs, 'Tests.RefusedNative.Turned.flipped' takes the place of 'Tests.RefusedNative.Turned.mk', so the type doesn't say what's in memory.
-/
#guard_msgs in
use_compiled Turned.getX
/--
error: So far I can't look into a value of type 'Tests.RefusedNative.Turned', or make one. When a program runs, 'Tests.RefusedNative.Turned.flipped' takes the place of 'Tests.RefusedNative.Turned.mk', so the type doesn't say what's in memory.
-/
#guard_msgs in
use_compiled firstX
/--
error: So far I can't look into a value of type 'Tests.RefusedNative.Twig', or make one. When a program runs, 'Tests.RefusedNative.Twig.flipped' takes the place of 'Tests.RefusedNative.Twig.leaf', so the type doesn't say what's in memory.
-/
#guard_msgs in
use_compiled Twig.getX

/-! Here somebody gives a type a computed field later on, with Lean's own function for that. If it had been there from the start, it would be fine. But `Late.getX` already goes by the cell without it. -/

inductive Late where
  | none
  | some (x y : UInt64)
def Late.getX (l : @& Late) : UInt64 := match l with | .some x _ => x | .none => 0
compile_def Late.getX

def Late.sum : Late → UInt64 | .some x y => x.wrappingAdd y | .none => 0
open Lean in
run_meta do
  modifyEnv (Elab.ComputedFields.computedFieldAttr.ext.addEntry · ``Late.sum)
  Elab.ComputedFields.setComputedFields #[(``Late, #[``Late.sum])]
/--
error: So far I can't look into a value of type 'Tests.RefusedNative.Late', or make one. Something else takes the place of its constructors than before, so the type doesn't say what's in memory.
-/
#guard_msgs in
use_compiled Late.getX

/-! ## Proved by hand, and fine

All of this is only about tricks. Whoever proves a claim of their own can use it, and it doesn't matter where the bytes come from. -/

def before (x : UInt64) : UInt64 := (0 : UInt64).wrappingSub ((1 : UInt64).wrappingSub x)
theorem before_eq (x : UInt64) : before x = less x := by unfold before less; grind
def before.code : List Byte := less.code
theorem before.compiled (x : UInt64) : Returns linux before.code x (before x) := before_eq x ▸ less.compiled x
use_compiled before

/-- The bytes can come out of anything that Lean's proof checker can work out. -/
def cut (x : UInt64) : UInt64 := less x
def cut.code : List Byte := (less.code ++ six.code).take less.code.length
theorem cut.compiled (x : UInt64) : Returns linux cut.code x (cut x) := by rw [show cut.code = less.code by decide]; exact less.compiled x
use_compiled cut

/-- For a function that calls itself, how much stack it needs depends on what it gets. Here it's enough to prove that it's the same as one that `compile_def` knows. -/
def sum (xs : @& List UInt64) : UInt64 := match xs with | [] => 0 | x :: xs => (sum xs).wrappingAdd x
compile_def sum
use_compiled sum
def sumToo (xs : @& List UInt64) : UInt64 := xs.foldr (fun x n => n.wrappingAdd x) 0
@[csimp] theorem sumToo_eq : @sumToo = @sum.native := by
  funext xs; show xs.foldr _ 0 = sum xs
  induction xs with
  | nil => rfl
  | cons x xs h => rw [List.foldr_cons, h, sum]

/-! ## For another chip or system

The bytes are only right on x86-64 Linux. Lean turns this file into C like any other, and somebody can build that C for anything. So this takes the C of everything above, the way Lean writes it, and gives it to the C
compiler that comes with Lean, once for each kind of computer. That one can read C for all of them. It only looks for errors: nothing gets linked, and nothing runs. -/

/-- The errors in some C if it's for this kind of computer. Files that belong to another system aren't here, and Lean's C only needs an empty `math.h`. -/
private def errorsFor (triple c : String) : IO (List String) := do
  let lean := (← IO.appDir) / ".."
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "math.h") ""
    IO.FS.writeFile (dir / "code.c") c
    let out ← IO.Process.output { cmd := (lean / "bin" / "clang").toString, args := #["-fsyntax-only", s!"--target={triple}", "-ffreestanding", "-nostdlibinc", "-I", dir.toString,
      "-I", (lean / "include" / "clang").toString, "-I", (lean / "include").toString, "-w", "-ferror-limit=0", "-fno-caret-diagnostics", (dir / "code.c").toString] }
    let errors := out.stderr.splitOn "\n" |>.filterMap fun line => match line.splitOn "error: " with
      | [] | [_] => none
      | _ :: rest => some ("error: ".intercalate rest)
    unless (out.exitCode = 0) = errors.isEmpty do throw (.userError s!"The C compiler itself went wrong: {out.stderr}")
    return errors

/--
info: Linux on x86-64: fine
---
info: Linux on Arm, Windows on x86-64 and on Arm, a Mac with Intel and with Arm, FreeBSD, Linux on x86-64 with short addresses, Linux on an old PC, and WebAssembly: it stops at every piece of code, and at nothing else. It says:
"'Tests.RefusedNative.before.code' is machine code for Linux on a 64-bit Intel or AMD chip (x86-64), and this build is for something else. There it would crash or give wrong answers. If it's in your program because of use_compiled, take that line out, and Lean's own code runs instead."
-/
#guard_msgs in
run_cmd do
  let c ← Lean.Elab.Command.liftCoreM <| Lean.Compiler.LCNF.emitC (← Lean.getMainModule)
  for triple in ["x86_64-unknown-linux-gnu", "x86_64-unknown-linux-musl"] do
    let errors ← errorsFor triple c
    unless errors.isEmpty do throwError "{triple}: {errors}"
  Lean.logInfo "Linux on x86-64: fine"
  let lines := c.splitOn "\n"
  let stops := lines.filterMap fun line => if line.startsWith "%:error " then some (line.drop 8).toString else none
  let some one := stops.find? (·.startsWith "\"'Tests.RefusedNative.before.code'") | throwError "There's no check in the C."
  unless stops.length + 1 = (c.splitOn "unsigned char code[]").length do throwError "Some code has no check."
  for triple in ["aarch64-unknown-linux-gnu", "x86_64-w64-windows-gnu", "x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc", "x86_64-apple-macos", "arm64-apple-macos", "x86_64-unknown-freebsd",
      "x86_64-unknown-linux-gnux32", "i686-unknown-linux-gnu", "wasm32-unknown-unknown"] do
    let errors ← errorsFor triple c
    unless errors = stops do throwError "{triple}: {errors}"
    -- Without the check, the C compiler would take all of it.
    let without ← errorsFor triple ("\n".intercalate (lines.filter (!·.startsWith "%:error ")))
    unless without.isEmpty do throwError "{triple}, without the check: {without}"
  Lean.logInfo s!"Linux on Arm, Windows on x86-64 and on Arm, a Mac with Intel and with Arm, FreeBSD, Linux on x86-64 with short addresses, Linux on an old PC, and WebAssembly: it stops at every piece of code, \
    and at nothing else. It says:\n{one}"

/-! ## The program -/

private def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")

def main : IO Unit := do
  for _ in [0:2000] do
    let big ← IO.rand 0 (2 ^ 70)
    let x : UInt64 := .ofNatWrapping (← IO.rand 0 9)
    check "a number that's too big" (!(Sized.isEven ⟨3, by decide, 2 ^ 64 + 2 * big + 1⟩) && Sized.isEven ⟨3, by decide, 2 ^ 64 + 2 * big⟩)
    check "a light" (light x == if x < 5 then .red else .green)
    check "a count" ((counted x).n == x)
    check "one less" ([less₁, less₂, less₄, less₅, less₆, less₇, before, cut].all fun f => f 5 == 4 && f x == x.wrappingSub 1)
    check "the number in the middle" (less₃ 7 == 5)
    let xs ← (List.range (← IO.rand 0 9)).mapM fun _ => return (.ofNatWrapping (← IO.rand 0 (2 ^ 64)) : UInt64)
    check "a sum" (sumToo xs == xs.foldl (·.wrappingAdd ·) 0)
    check "a closed value" (Closed.get ⟨3, by decide, ⟨fun _ => 2 ^ 64 + big⟩, .pure (2 ^ 64 + big), (· + big), .more big (.more big (.more big .done))⟩ == 3)
  IO.println "six: its code runs for nobody else. before, cut, sumToo, which somebody proved by hand: right 2000 times"
  IO.println "Sized, Light, Count: Lean's own code still runs for these. Closed: right 2000 times, with big numbers in the parts that nobody looks at"

end Tests.RefusedNative
