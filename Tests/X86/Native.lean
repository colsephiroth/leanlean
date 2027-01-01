import Tests.X86.Choices
import Tests.X86.Many
import Tests.X86.New
import Tests.X86.Numbers
import Tests.X86.NativeValues
import Tests.X86.NativeExprs
import Tests.X86.NativeRows
import Tests.X86.NativeStack
import Tests.X86.NativePoints
import Tests.X86.RefusedNative
import LeanLean.Programs.X86.Native

/-! A normal Lean program that calls the proved bytes, on the chip of the computer it runs on. Try it with `lake exe native`.

For functions on numbers there's nothing in between: `use_compiled` is enough. A block needs a bit of C in between, because Lean keeps an array of
bytes behind a header of its own, and `Buf` is only a length and an address. The C finds those two, and first makes a copy if somebody else has the
same array. It's below, and it's trusted. So every function on arrays here says in plain Lean what it means, and there's a proof that this is what the
function on blocks does. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-! ## Numbers -/

use_compiled double
use_compiled quadruple
use_compiled plusTen
use_compiled plusMany

use_compiled nineTimes
use_compiled thirteenTimes
use_compiled eightyOneTimes

use_compiled triple
use_compiled ones

/-! Lean's own compiler puts more than six arguments on the stack the way C does. So this also says that we look for them in the same places. -/

use_compiled Many.weighSeven
use_compiled Many.weighNine
use_compiled Many.weighMost
use_compiled Many.handsOn

/-! `polynomial` calls C. That has to be said here once more. -/

/--
error: This is right only if the C code of 'Tests.square' does what it should, and nobody has proved that.
To use it anyway, say so: use_compiled Tests.polynomial trusting Tests.square.
-/
#guard_msgs in
use_compiled polynomial
use_compiled polynomial trusting square

/-! It wants the proof first, and the proof has to be about this very function. Here somebody passes off the bytes of `plusTen`, with their proof. -/

/-- error: Compile it first, with compile_def. -/
#guard_msgs in
use_compiled cube

def trick (x : UInt64) : UInt64 := x + x
abbrev trick.code := plusTen.code
theorem trick.compiled (x : UInt64) : Returns linux trick.code x (plusTen x) := plusTen.compiled x
/-- error: There's no proof that the code is right. -/
#guard_msgs in
use_compiled trick

/-! ## Arrays of bytes

Three ways to call: look at an array, change one in place, and the same for a single byte. After a change, the C stops the program if the answer
isn't the block's length and address. -/

/-- A block and an array that have the same bytes in them. -/
def SameBytes (b : Buf) (a : ByteArray) : Prop := b.items.out.toArray = a.data

theorem SameBytes.size {b : Buf} {a : ByteArray} (same : SameBytes b a) : b.size = a.size := by
  have := congrArg Array.size same; simpa using this

theorem SameBytes.item {b : Buf} {a : ByteArray} (same : SameBytes b a) (i : Nat) (h : i < b.size) : b[i] = a[i]'(same.size ▸ h) := by
  have : b.items.out.toArray[i]'(by simpa using h) = a.data[i]'(by have := same.size; simpa using this ▸ h) := by simp only [show b.items.out.toArray = a.data from same]
  rw [Buf.getElem_eq]; exact (Vector.getElem_toArray _).symm.trans this

theorem SameBytes.set {b : Buf} {a : ByteArray} (same : SameBytes b a) (i : Nat) (v : UInt8) (h : i < b.size) :
    SameBytes (b.set i v) (a.set i v (same.size ▸ h)) := by
  show (b.set i v).items.out.toArray = a.data.set i v (show i < a.size from same.size ▸ h)
  rw [Buf.items_set, Vector.toArray_set]
  simp only [show b.items.out.toArray = a.data from same]

theorem size_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) : (a.set i v h).size = a.size := Array.size_set ..

/-! The C for each way to call. -/

/-- `f a` looks at the array. -/
macro "look " c:ident " def " id:ident sig:Lean.Parser.Command.optDeclSig " := " v:term : command =>
  `(run_code $c in "uint64_t (*)(struct block)"
    "({ struct block { uint64_t size; uint8_t* address; }; struct block in = { lean_sarray_size(#1), lean_sarray_cptr(#1) }; (CODE)(in); })"
    def $id $sig:optDeclSig := $v)

/-- `f a` changes the array. -/
macro "change " c:ident " def " id:ident sig:Lean.Parser.Command.optDeclSig " := " v:term : command =>
  `(run_code $c in "struct block (*)(struct block)"
    "({ struct block { uint64_t size; uint8_t* address; }; lean_object* array = lean_sarray_ensure_exclusive(#1); struct block in = { lean_sarray_size(array), lean_sarray_cptr(array) }; struct block out = (CODE)(in); if (out.size != in.size || out.address != in.address) lean_internal_panic(\"the code gave back another block\"); array; })"
    def $id $sig:optDeclSig := $v)

look first.code def firstOf (a : @& ByteArray) (h : 0 < a.size) : UInt8 := a[0]
theorem firstOf_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 0 < b.size) : first b h = firstOf a (same.size ▸ h) := same.item 0 h

look sumOfThree.code def sumOf (a : @& ByteArray) (h : 2 < a.size) : UInt64 := a[0].toUInt64 + a[1].toUInt64 + a[2].toUInt64
theorem sumOf_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 2 < b.size) : sumOfThree b h = sumOf a (same.size ▸ h) := by
  rw [sumOfThree, sumOf, same.item 0, same.item 1, same.item 2]

look lengthOf.code def sizeOf (a : @& ByteArray) : UInt64 := .ofNatWrapping a.size
theorem sizeOf_right {b : Buf} {a : ByteArray} (same : SameBytes b a) : lengthOf b = sizeOf a := by rw [lengthOf, sizeOf, same.size]

change good.code def goodOn (a : ByteArray) (h : 0 < a.size) : ByteArray := a.set 0 7
theorem goodOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 0 < b.size) : SameBytes (good b h) (goodOn a (same.size ▸ h)) :=
  same.set 0 7 h

change four.code def fourOn (a : ByteArray) (h : 5000 < a.size) : ByteArray :=
  (((a.set 0 7).set 1 8 (by simp [size_set]; omega)).set 4095 9 (by simp [size_set]; omega)).set 5000 10 (by simp [size_set]; omega)
theorem fourOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 5000 < b.size) : SameBytes (four b h) (fourOn a (same.size ▸ h)) :=
  (((same.set 0 7 _).set 1 8 _).set 4095 9 _).set 5000 10 _

change same.code def sameOn (a : ByteArray) : ByteArray := a

change lendsThenWrites.code def lendsThenWritesOn (a : ByteArray) (h : 2 < a.size) : ByteArray := a.set 0 (a[0] + a[2])
theorem lendsThenWritesOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 2 < b.size) :
    SameBytes (lendsThenWrites b h) (lendsThenWritesOn a (same.size ▸ h)) := by
  rw [lendsThenWrites, lendsThenWritesOn, first, same.item 0, same.item 2]; exact same.set 0 _ _

change swapTwo.code def swapTwoOn (a : ByteArray) (h : 1 < a.size) : ByteArray := (a.set 0 a[1]).set 1 a[0] (by simp [size_set]; omega)
theorem swapTwoOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 1 < b.size) :
    SameBytes (swapTwo b h) (swapTwoOn a (same.size ▸ h)) := by
  rw [swapTwo, swapTwoOn, same.item 0, same.item 1]; exact (same.set 0 _ _).set 1 _ _

change lendsInBetween.code def lendsInBetweenOn (a : ByteArray) (h : 1 < a.size) : ByteArray := (a.set 0 7).set 1 (a[0] + 7) (by simp [size_set]; omega)
theorem lendsInBetweenOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 1 < b.size) :
    SameBytes (lendsInBetween b h) (lendsInBetweenOn a (same.size ▸ h)) := by
  have e : lendsInBetween b h = (b.set 0 7).set 1 (b[0] + 7) h :=
    congrArg (fun v => (b.set 0 7).set 1 (b[0] + v) h) (Buf.getElem_set b 0 0 7 (Nat.lt_of_succ_lt h) (Nat.lt_of_succ_lt h))
  rw [e, lendsInBetweenOn, same.item 0]; exact (same.set 0 _ _).set 1 _ _

/- This one calls C, and lends it the array. What it means in plain Lean is left to the same C and the same trust: the program below compares it with a sum
that Lean's own compiler makes. -/
change stamp.code def stampOn (a : ByteArray) (h : 0 < a.size) : ByteArray := a.set 0 (a.data.foldl (· + ·) 0)

change countUp.code def countUpOn (a : ByteArray) (h : 0 < a.size) : ByteArray := a.set 0 (a[0] + 1)
theorem countUpOn_right {b : Buf} {a : ByteArray} (same : SameBytes b a) (h : 0 < b.size) :
    SameBytes (countUp b h) (countUpOn a (same.size ▸ h)) := by
  rw [countUp, countUpOn, same.item 0]; exact same.set 0 _ _

/-! A `Flag` is a single byte, and its address is all that the code gets. Here it's the first byte of an array. -/

run_code Flag.isRaised.code in "uint64_t (*)(uint8_t*)" "(CODE)(lean_sarray_cptr(#1))"
  def isRaisedOn (a : @& ByteArray) (h : 0 < a.size) : UInt8 := a[0]
theorem isRaisedOn_right {f : Flag} {a : ByteArray} (h : 0 < a.size) (same : f.value.out = a[0]) : f.isRaised = isRaisedOn a h := same

run_code Flag.raise.code in "uint8_t* (*)(uint8_t*)"
  "({ lean_object* array = lean_sarray_ensure_exclusive(#1); if ((CODE)(lean_sarray_cptr(array)) != lean_sarray_cptr(array)) lean_internal_panic(\"the code gave back another byte\"); array; })"
  def raiseOn (a : ByteArray) (h : 0 < a.size) : ByteArray := a.set 0 1
theorem raiseOn_right (f : Flag) : f.raise.place = f.place ∧ f.raise.value.out = 1 := ⟨rfl, Erased.out_mk _⟩

/-! ## Several arguments, choices and loops

`#2` is the second argument. The functions on `Nat` need numbers that fit, so here they get a `UInt64`. -/

run_code larger.code in "uint64_t (*)(uint64_t, uint64_t)" "CODE(#1, #2)" def largerOf (x y : UInt64) : UInt64 := larger x y
run_code turnsThemAround.code in "uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)" "CODE(#1, #2, #3, #4, #5, #6)"
  def turnsThemAroundOf (a b c d e f : UInt64) : UInt64 := turnsThemAround a b c d e f
run_code gcd.code in "uint64_t (*)(uint64_t, uint64_t)" "CODE(#1, #2)" def gcdOf (a b : UInt64) : UInt64 := .ofNat (Nat.gcd a.toNat b.toNat)
run_code sumTo.code in "uint64_t (*)(uint64_t)" "CODE(#1)" def sumToOf (n : UInt64) : UInt64 := sumTo n.toNat
/- A byte goes in as a `uint64_t`, because the claims want zeros in front of it, and the rules for calls don't promise those for a `uint8_t`. -/
run_code isLetter.code in "uint8_t (*)(uint64_t)" "CODE(#1)" def isLetterOf (c : UInt8) : Bool := isLetter c

/-- `f a x` looks at the array, and gets a number too. -/
macro "look2 " c:ident " def " id:ident sig:Lean.Parser.Command.optDeclSig " := " v:term : command =>
  `(run_code $c in "uint64_t (*)(struct block, uint64_t, uint64_t)"
    "({ struct block { uint64_t size; uint8_t* address; }; struct block in = { lean_sarray_size(#1), lean_sarray_cptr(#1) }; (CODE)(in, #2, #3); })"
    def $id $sig:optDeclSig := $v)

look totalFor.code def totalOf (a : @& ByteArray) : UInt64 := a.data.foldl (· + ·.toUInt64) 0
look2 total.code def totalFrom (a : @& ByteArray) (sum i : UInt64) : UInt64 := (a.data.extract i.toNat a.size).foldl (· + ·.toUInt64) sum
look checksumToo.code def checksumOf (a : @& ByteArray) : UInt8 := a.data.foldl (· + ·) 0

run_code equal.code in "uint8_t (*)(struct block, struct block)"
  "({ struct block { uint64_t size; uint8_t* address; }; struct block one = { lean_sarray_size(#1), lean_sarray_cptr(#1) }, two = { lean_sarray_size(#2), lean_sarray_cptr(#2) }; (CODE)(one, two); })"
  def equalOn (a b : @& ByteArray) : Bool := a.data == b.data

run_code fillFor.code in "struct block (*)(struct block, uint64_t)"
  "({ struct block { uint64_t size; uint8_t* address; }; lean_object* array = lean_sarray_ensure_exclusive(#1); struct block in = { lean_sarray_size(array), lean_sarray_cptr(array) }; struct block out = (CODE)(in, #2); if (out.size != in.size || out.address != in.address) lean_internal_panic(\"the code gave back another block\"); array; })"
  def fillOn (a : ByteArray) (v : UInt8) : ByteArray := ⟨a.data.map fun _ => v⟩

/-! ## New memory

The heap is a place in memory that Lean knows nothing about, and here it's only a number. So these have no meaning in Lean, and the program below checks what they do. Each answer comes
as an array: first the two registers, and then the bytes of the block, if there's one. -/

set_option linter.unusedVariables false

/-- `f heap n` -/
macro "asks " c:ident " opaque " id:ident : command =>
  `(run_code $c in "struct two (*)(uint64_t, uint64_t)"
    "({ struct two { uint64_t first, second; }; struct two out = (CODE)(#1, #2); lean_object* array = lean_alloc_sarray(1, 16, 16); __builtin_memcpy(lean_sarray_cptr(array), &out, 16); array; })"
    opaque $id (first second : UInt64) : BaseIO ByteArray)

run_code Heap.make.code in "uint64_t (*)(uint64_t, uint64_t)" "CODE(#1, #2)" opaque makeAt (size address : UInt64) : BaseIO UInt64
run_code Heap.back.code in "uint64_t (*)(uint64_t, uint64_t, uint64_t)" "CODE(#1, #2, #3)" opaque backTo (heap size address : UInt64) : BaseIO UInt64
asks Heap.new.code opaque newFrom
asks deep.code opaque deepOn
asks isThereRoom.code opaque roomFor
run_code many.code in "struct two (*)(uint64_t, uint64_t, uint64_t)"
  "({ struct two { uint64_t first, second; }; struct two out = (CODE)(#1, #2, #3); lean_object* array = lean_alloc_sarray(1, 16, 16); __builtin_memcpy(lean_sarray_cptr(array), &out, 16); array; })"
  opaque manyOn (n k heap : UInt64) : BaseIO ByteArray
run_code copy.code in "struct block (*)(struct block, uint64_t)"
  "({ struct block { uint64_t size; uint8_t* address; }; struct block in = { lean_sarray_size(#1), lean_sarray_cptr(#1) }; struct block out = (CODE)(in, #2); lean_object* array = lean_alloc_sarray(1, 16 + out.size, 16 + out.size); __builtin_memcpy(lean_sarray_cptr(array), &out, 16); __builtin_memcpy(lean_sarray_cptr(array) + 16, out.address, out.size); array; })"
  opaque copyOf (a : @& ByteArray) (heap : UInt64) : BaseIO ByteArray

/-- The two registers of an answer. -/
def answer (a : ByteArray) : Nat × Nat :=
  let word (i : Nat) := (List.range 8).foldr (fun k w => a.data[i + k]!.toNat + 256 * w) 0
  (word 0, word 8)

/-! ## The program -/

/- This one lies: it says that it doubles, and it runs the bytes of `plusTen`. Lean believes it. The program checks that the answers are wrong,
because that shows that it's really these bytes that run, and not something that a compiler made out of the Lean code. -/
run_code plusTen.code in "uint64_t (*)(uint64_t)" "CODE(#1)" def liar (x : UInt64) : UInt64 := x + x

/-- What the function means, worked out by Lean's own compiler. `noinline` keeps the two apart. -/
@[noinline] def twice (x : UInt64) : UInt64 := x + x

def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")

def number : IO UInt64 := return .ofNat (← IO.rand 0 (2 ^ 64 - 1))
def bytes (least : Nat) : IO ByteArray := do
  let n ← IO.rand least (least + 40)
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push (.ofNat (← IO.rand 0 255))
  return a

/-- Try a function that changes an array, on many of them. `want` says what each byte should be. The array that was there before is still in use, so
that one has to stay as it was. -/
def changes (name : String) (least : Nat) (f : (a : ByteArray) → least < a.size → ByteArray) (want : ByteArray → Nat → UInt8) (tries := 1000) :
    IO Unit := do
  for _ in [0:tries] do
    let a ← bytes (least + 1)
    let before := a.data.toList
    if h : least < a.size then
      let b := f a h
      check name (b.data.toList == (List.range a.size).map (want a))
      check s!"{name}, on an array that somebody else has too," (a.data.toList == before)
    else throw (.userError "too short")
  IO.println s!"{name}: right for {tries} arrays"

/-- What the functions with many arguments should give, from a list of them. -/
def weighed (xs : List UInt64) : UInt64 := (xs.zip [1, 3, 5, 7, 11, 13, 17, 19, 23]).foldl (fun s (x, k) => s + k * x) 0

def main : IO Unit := do
  IO.setRandSeed 1
  let mut lies := 0
  for i in [0:100000] do
    let x ← if i < 10 then pure (.ofNat i) else if i < 20 then pure (0 - .ofNat i) else number
    check "double" (double x == twice x)
    check "quadruple" (quadruple x == twice (twice x))
    check "plusTen" (plusTen x == x + 10)
    check "plusMany" (plusMany x == x + 4294967295)
    check "nineTimes" (nineTimes x == 9 * x)
    check "thirteenTimes" (thirteenTimes x == 13 * x)
    check "eightyOneTimes" (eightyOneTimes x == 81 * x)
    check "polynomial" (polynomial x == x * x + 5 * x + 1)
    check "triple" (triple x == x + x + x)
    check "ones" (ones x == .ofNat ((List.range 64).countP x.toNat.testBit))
    if liar x != twice x then lies := lies + 1
  IO.println "double, quadruple, plusTen, plusMany: right for 100000 numbers"
  IO.println "nineTimes, thirteenTimes, eightyOneTimes, which call other functions, and polynomial, which calls C: right for 100000 numbers"
  IO.println "triple and ones, which multiply and work with bits: right for 100000 numbers"
  Tests.Points.tryAll check
  check "the test itself: the wrong bytes" (lies > 99000)
  for _ in [0:20000] do
    let [a, b, c, d, e, f, g, h, i] ← (List.range 9).mapM fun _ => number | throw <| .userError "nine numbers"
    let nine := [a, b, c, d, e, f, g, h, i]
    let most (l : List UInt64) := weighed (l.take 7) + 29 * weighed ((l.drop 7).take 7) + 31 * weighed (l.drop 14)
    check "weighSeven" (Many.weighSeven a b c d e f g == weighed (nine.take 7))
    check "weighNine" (Many.weighNine a b c d e f g h i == weighed nine)
    check "weighMost" (Many.weighMost a b c d e f g h i a c e g i b d f h c b a == most [a, b, c, d, e, f, g, h, i, a, c, e, g, i, b, d, f, h, c, b, a])
    check "handsOn" (Many.handsOn a b c d e f g h i == weighed nine.reverse - most [a, a, b, a + b, c, 7, c ^^^ d, d, e, e, f, f >>> 3, g, g, h, h, i, i, 0, a * i, b])
  IO.println "weighSeven, weighNine, weighMost, handsOn, with up to 21 arguments: right for 20000 lots of numbers"
  for _ in [0:1000] do
    let a ← bytes 3
    if h : 2 < a.size then
      check "first" (firstOf a (by omega) == a.data[0]!)
      check "sumOfThree" (sumOf a h == a.data[0]!.toUInt64 + a.data[1]!.toUInt64 + a.data[2]!.toUInt64)
      check "lengthOf" (sizeOf a == .ofNat a.size)
      check "isRaised" (isRaisedOn a (by omega) == a.data[0]!)
  IO.println "first, sumOfThree, lengthOf, isRaised: right for 1000 arrays"
  for i in [0:100000] do
    let x ← number
    let y ← if i % 5 = 0 then pure x else number
    check "larger" (largerOf x y == if x.toNat < y.toNat then y else x)
    check "turnsThemAround" (turnsThemAroundOf x y 3 x 5 y == y - 5 + x - 3 + y)
    check "isLetter" (isLetterOf x.toUInt8 == (Char.ofNat x.toUInt8.toNat).isAlpha)
  for _ in [0:1000] do
    let a ← IO.rand 0 5000
    let b ← IO.rand 0 5000
    check "gcd" (gcdOf (.ofNat a) (.ofNat b) == .ofNat (Nat.gcd a b))
    check "sumTo" (sumToOf (.ofNat a) == .ofNat (a * (a + 1) / 2))
    let one ← bytes 0
    let other ← bytes 0
    let from_ ← IO.rand 0 50
    let sum := (one.data.toList.map (·.toNat)).sum
    check "totalFor" (totalOf one == .ofNat sum)
    check "total" (totalFrom one 9 (.ofNat from_) == .ofNat (9 + ((one.data.toList.drop from_).map (·.toNat)).sum))
    check "checksumToo" (checksumOf one == .ofNat sum)
    check "equal" (equalOn one other == (one.data.toList == other.data.toList) && equalOn one ⟨one.data.map id⟩)
  IO.println "larger, turnsThemAround, isLetter: right for 100000 numbers"
  IO.println "gcd, sumTo, totalFor, total, checksumToo, equal: right 1000 times"
  changes "good" 0 goodOn fun a i => if i = 0 then 7 else a.data[i]!
  changes "four" 5000 fourOn (tries := 100) fun a i => if i = 0 then 7 else if i = 1 then 8 else if i = 4095 then 9 else if i = 5000 then 10 else a.data[i]!
  changes "same" 0 (fun a _ => sameOn a) fun a i => a.data[i]!
  changes "lendsThenWrites" 2 lendsThenWritesOn fun a i => if i = 0 then a.data[0]! + a.data[2]! else a.data[i]!
  changes "swapTwo" 1 swapTwoOn fun a i => if i = 0 then a.data[1]! else if i = 1 then a.data[0]! else a.data[i]!
  changes "raise" 0 raiseOn fun a i => if i = 0 then 1 else a.data[i]!
  changes "lendsInBetween" 1 lendsInBetweenOn fun a i => if i = 0 then 7 else if i = 1 then a.data[0]! + 7 else a.data[i]!
  changes "stamp" 0 stampOn fun a i => if i = 0 then a.data.foldl (· + ·) 0 else a.data[i]!
  changes "countUp" 0 countUpOn fun a i => if i = 0 then a.data[0]! + 1 else a.data[i]!
  changes "fillFor" 0 (fun a _ => fillOn a 5) fun _ _ => 5
  Tests.Values.main
  Tests.Exprs.main
  Tests.Rows.main
  Tests.RefusedNative.main
  Tests.Stack.main
  memory

where
  /-- Get some memory from Linux, and use it up. -/
  memory : IO Unit := do
    let size : UInt64 := 1000000
    let place ← boxesFromLinux size
    if place = 0 then throw (.userError "Linux has no memory left")
    let heap ← makeAt size place
    check "make" (heap == place)
    -- Copies, all of them at once, until there's no room.
    let mut blocks := #[]
    let mut full := false
    for _ in [0:100000] do
      if full then break
      let a ← bytes 0
      let out ← copyOf a heap
      let (n, address) := answer out
      if address = 0 then
        full := true
        check "the error" (n == 0 && out.size == 16)
      else
        check "copy" (n == max a.size 16 && out.data.toList.drop 16 == a.data.toList ++ List.replicate (n - a.size) 0)
        blocks := blocks.push (n, address)
    check "running out" full
    let used := blocks.foldl (· + ·.1) 0
    check "running out too early" (used > 900000)
    let sorted := blocks.qsort (·.2 < ·.2)
    check "sharing a block" ((List.range (sorted.size - 1)).all fun i => sorted[i]!.2 + sorted[i]!.1 ≤ sorted[i + 1]!.2)
    IO.println s!"copy: right {blocks.size} times, and then 1000000 boxes were full, and it said so"
    check "isThereRoom, when there's none" (answer (← roomFor 1000 heap) == (0, 1))
    -- Everything goes back, and then it all fits in one block again.
    for (n, address) in blocks do check "back" ((← backTo heap (.ofNat n) (.ofNat address)) == heap)
    check "isThereRoom, when there is" (answer (← roomFor (size - 8) heap) == (1, 1))
    check "isThereRoom, for one box too many" (answer (← roomFor (size - 7) heap) == (0, 1))
    -- This would need a hundred times as much memory, if anything got lost.
    check "many" (answer (← manyOn 100000 1000 heap) == (1000, 1))
    IO.println "many: 100000 blocks of 1000 boxes, one after the other, out of 1000000 boxes"
    check "deep" (answer (← deepOn 30000 heap) == (960000, 1))
    check "deep, when it's too much" (answer (← deepOn 40000 heap) == (0, 0))
    check "new, after the error" ((answer (← newFrom heap (size - 8))).1 == size.toNat - 8)
    IO.println "deep: 30000 blocks at once fit, and 40000 don't. After the error everything is free again"
    -- And if Linux itself has none?
    check "asking Linux for too much" ((← boxesFromLinux (2 ^ 60)) == 0)
    IO.println "Linux: it has no block of 2^60 boxes, and says so"

end Tests.X86

def main : IO Unit := Tests.X86.main
