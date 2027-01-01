import Tests.X86.Values
import Tests.X86.Along
import Tests.X86.SmallWords
import LeanLean.Programs.X86.Native

/-! A normal Lean program that hands its own lists, trees and structures to the proved bytes. Lean's runtime made all of them, so this is where `leanLayout` meets the real thing: if a part was
somewhere else, or a constructor had another number, the answers would be wrong. It's part of `lake exe native`. -/

namespace Tests.Values
open LeanLean Compile LeanLean.X86

/-! ## What Lean's own compiler makes of the same functions

These are here before `use_compiled`, so they still run Lean's code. -/

namespace Plain
def total := Values.total
def addUp := Values.addUp
def count := Values.count
def member := Values.member
def everyOther := Values.everyOther
def longer := Values.longer
def bytes := Values.bytes
def allTrue := Values.allTrue
def both := Values.both
def withEmpty := Values.withEmpty
def pairs := Values.pairs
def pick := Pixel.pick
def sum := Pixel.sum
def area := Shape.area
def isRed := Shape.isRed
def treeSum := Tree.sum
def has := Tree.has
def eval := Term.eval
def even := Even.sum
def child := Rose.child
def mixedSum := Mixed.sum
def mixedBits := Mixed.bits
def mixedPick := Mixed.pick
def keySum := Key.sum
def keyIsStop := Key.isStop
def keyLess := Key.less
def marksWidth := Marks.width
def roomOr := Values.roomOr
def firstRoom := Values.firstRoom
def secondBits := Values.secondBits
end Plain

use_compiled total
use_compiled addUp
use_compiled count
use_compiled member
use_compiled everyOther
use_compiled longer
use_compiled bytes
use_compiled allTrue
use_compiled second
use_compiled first
use_compiled both
use_compiled withEmpty
use_compiled pairs
use_compiled orElse
use_compiled isThere
use_compiled Color.next
use_compiled Color.isLast
use_compiled Pixel.sum
use_compiled Pixel.pick
use_compiled Shape.area
use_compiled Shape.isRed
use_compiled Tree.sum
use_compiled Tree.has
use_compiled Term.eval
use_compiled Meters.add
use_compiled far
use_compiled Path.length
use_compiled Even.sum
use_compiled Rose.child
use_compiled Mixed.sum
use_compiled Mixed.bits
use_compiled Mixed.pick
use_compiled Key.sum
use_compiled Key.isStop
use_compiled Key.less
use_compiled Marks.width
use_compiled roomOr
use_compiled firstRoom
use_compiled secondBits

/-! Each `Hashed` has its number of nodes in the cell too, and `Hashed.size` loads that. -/

compile_def howManyHashed
compile_def Labeled.get
use_compiled Hashed.isDeep
use_compiled Hashed.size
use_compiled Coin.isHeads
use_compiled Coin.twice
use_compiled howManyHashed
use_compiled Labeled.get

/-! `Unhashed` has the same constructors, but nothing more in the cell. `wrongPlace` gives the code for that type a `Hashed`, and then it reads a piece of `nodes` instead of `deep`. So this is what would go wrong if
nobody knew about `nodes`. Without a proof, nobody but `run_code` lets you do this. -/

compile_def Unhashed.isDeep
use_compiled Unhashed.isDeep
run_code Unhashed.isDeep.code in "uint8_t (*)(lean_object*)" "CODE(#1)" def wrongPlace (h : @& Hashed) : UInt8 := if h.isDeep then 1 else 0

/-! ## What it says no to -/

/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  List Nat → Nat → Nat
-/
#guard_msgs in
use_compiled biggest

/-! Here somebody wrote down by hand what's in a value, and got it wrong. The proof is fine, because the claim is about what they wrote. But it says nothing about Lean's own values. -/

structure Pair where
  a : UInt64
  b : UInt64

/-- In memory, the two are the other way around. -/
instance madeUp : MadeOf Pair where
  made x := .cell 0 [.inside 8 x.b.toNat, .inside 8 x.a.toNat]

def pairCount (xs : @& List Pair) (n : UInt64) : UInt64 := match xs with | [] => n | _ :: xs => pairCount xs (n.wrappingAdd 1)
compile_def pairCount
/--
error: 'Tests.Values.madeUp' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that.
-/
#guard_msgs in
use_compiled pairCount

def Pair.first (x : @& Pair) : UInt64 := x.a
/--
error: I can't turn this into x86-64 code yet:
  x
'Tests.Values.madeUp' says what this is made of, and somebody wrote that by hand. I can only look into a value if I worked that out myself.
-/
#guard_msgs in
compile_def Pair.first

/-! ## The program -/

private def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")
private def number : IO UInt64 := return .ofNatWrapping (← IO.rand 0 (2 ^ 64 - 1))
private def few (n : Nat) : IO UInt64 := return .ofNatWrapping (← IO.rand 0 n)
private def coin : IO Bool := return (← IO.rand 0 1) == 1
private def list {α : Type} (most : Nat) (one : IO α) : IO (List α) := do
  let mut xs := []
  for _ in [0:← IO.rand 0 most] do xs := (← one) :: xs
  return xs
private def hashed : Nat → IO (Hashed × Unhashed × Bool)
  | 0 => return (.leaf, .leaf, false)
  | n + 1 => do
    let deep ← coin
    let (h, u, _) ← hashed n
    return (.one deep h, .one deep u, deep)
/-- Any 64 bits as a `Float`. Lean's own functions leave them as they are, also if it's not a number. And some that the chip itself worked out. -/
private def float : IO Float := do match ← IO.rand 0 5 with
  | 0 => return 0 / (← pure 0)
  | 1 => return -(0 / (← pure 0))
  | 2 => return Float.sqrt (-(← number).toFloat)
  | 3 => return Float.ofBits (.lor 0x7ff0000000000000 (← number))
  | _ => return Float.ofBits (← number)
/-- The bits that are really there. `Float.toBits` always gives the same ones for something that isn't a number. -/
@[extern c inline "((union { double there; uint64_t bits; }){ .there = #1 }).bits"] private opaque bitsThere (x : Float) : UInt64
private def color : IO Color := return match ← IO.rand 0 2 with | 0 => .red | 1 => .green | _ => .blue

private def shape : Nat → IO Shape
  | 0 => return if ← coin then .dot else .nothing
  | n + 1 => do match ← IO.rand 0 5 with
    | 0 => return .dot
    | 1 => return .circle (← number)
    | 2 => return .box (← number) (← number)
    | 3 => return .painted (← color) (← shape n)
    | 4 => return .nothing
    | _ => return .two (← shape n) (← shape n)
private def term : Nat → IO Term
  | 0 => do if ← coin then return .num (← number) else return .var (.ofNatWrapping (← IO.rand 0 3))
  | n + 1 => do match ← IO.rand 0 4 with
    | 0 => return .num (← number)
    | 1 => return .var (.ofNatWrapping (← IO.rand 0 3))
    | 2 => return .add (← term n) (← term n)
    | 3 => return .mul (← term n) (← term n)
    | _ => return .neg (← term n)
/-- A tree with everything in order. -/
private def insert (t : Tree UInt64) (y : UInt64) : Tree UInt64 := match t with
  | .leaf => .node .leaf y .leaf
  | .node l x r => if y < x then .node (insert l y) x r else if x < y then .node l x (insert r y) else t
private def even : Nat → IO Even
  | 0 => return .zero
  | n + 1 => return .next (← number) (.next (← number) (← even n))

/-- This list is there before the program starts. Lean puts it in the program's file, and that has to look the same. -/
private def fixed : List UInt64 := [3, 1, 4, 1, 5, 9, 2, 6]

/-! ## Numbers that are too big for a word

Compiled functions can't get one of Lean's own yet. But `leanCounts` says what such a block looks like, and that comes from reading the source of Lean's runtime. So this looks at real ones, for a `Nat` from 2⁶³ on
and an `Int` that's as large, on both sides of 0. -/

/-- Eight boxes of the block of a number, as one word. 0 is for the first eight. It has to be one with a block. -/
@[extern c inline "((uint64_t*)#1)[#2]"] private opaque blockAt (i : @& Int) (k : UInt64) : UInt64
/-- One of its digits, at the address that the block has for them. -/
@[extern c inline "((uint64_t**)#1)[2][#2]"] private opaque digitAt (i : @& Int) (k : UInt64) : UInt64
@[extern c inline "lean_is_scalar(#1)"] private opaque isWord (i : @& Int) : Bool

/-- What our own say in front: the count is 1, and there's a 0 where Lean writes a size of 24. Nobody needs that to look at a number, but whoever gives one back does. -/
example : leanCounts.bigHead = 0xfa00000000000001 := by decide +kernel

private def bigNumbers : IO Unit := do
  for i in [0:4000] do
    let digits ← (List.range (i % 5)).mapM fun _ => number
    let top ← number
    let n := wordsNat ((digits ++ [if digits.isEmpty then top ||| 0x8000000000000000 else max 1 top]).map (·.toBitVec))
    let below := i % 2 = 1
    let v : Int := if below then -n else n
    let words := digits.length + 1
    check "a number with a block" (!isWord v)
    -- Which kind of block, no links, and the size. The count is in the lower half.
    check "the head of a big number" ((blockAt v 0).toBitVec >>> 32 == leanCounts.head leanCounts.bigTag 0 24 0 >>> 32)
    let info := (blockAt v 1).toBitVec
    let room := (leanCounts.bigRoom.get info).toNat
    check "the room, the size and the sign of a big number" (words ≤ room && info == leanCounts.bigWord room words below)
    check "the digits of a big number" (wordsNat ((List.range words).map fun k => (digitAt v (.ofNatWrapping k)).toBitVec) == n)
  IO.println "what a big number looks like: 4000 of Lean's own are the way leanCounts says, and have a size of 24 in front"

def main : IO Unit := do
  bigNumbers
  for i in [0:2000] do
    let xs ← list 40 (if i % 2 = 0 then number else few 30)
    let ys ← list 40 (few 30)
    let x ← few 30
    check "total" (total xs == Plain.total xs)
    check "addUp" (addUp xs x == Plain.addUp xs x)
    check "count" (count (xs.map toString) x == Plain.count (xs.map toString) x)
    check "member" (member x xs == Plain.member x xs && member x ys == Plain.member x ys)
    check "everyOther" (everyOther xs x == Plain.everyOther xs x)
    check "longer" (longer xs ys == Plain.longer xs ys && !longer xs xs)
    check "both" (both xs ys == Plain.both xs ys)
    check "withEmpty" (withEmpty xs true == Plain.withEmpty xs true && withEmpty xs false == 1)
    check "second" (second xs x == (xs[1]?).getD x)
    if h : xs ≠ [] then check "first" (first xs h == xs.head h)
    check "pairs" (pairs (xs.zipShortest ys) x == Plain.pairs (xs.zipShortest ys) x)
    check "far" ((far (xs.map (⟨·⟩)) ⟨x⟩).meters == Plain.addUp xs x && (Path.length ⟨ys.map (⟨·⟩)⟩).meters == Plain.addUp ys 0)
    let bs ← list 40 (return UInt8.ofNatWrapping (← IO.rand 0 255))
    check "bytes" (bytes bs x == Plain.bytes bs x)
    let bs ← list 5 (return (← IO.rand 0 9) != 0)
    check "allTrue" (allTrue bs == Plain.allTrue bs)
    -- Nothing that a function looked at has changed.
    check "what the lists have in them now" (xs == xs.map id && Plain.total xs == total xs)
  IO.println "total, addUp, count, member, everyOther, longer, both, withEmpty, second, first, pairs, far, bytes, allTrue: right for 2000 lists that Lean made"
  check "a list from the program's file" (total fixed == 31 && member 9 fixed && !member 8 fixed)
  -- A value that two threads have looks a bit different: its count is another kind of number.
  let task := Task.spawn fun _ => (total fixed).wrappingAdd (total [1, 2, 3])
  let shared := (List.range 1000).map UInt64.ofNat
  let tasks := (List.range 8).map fun i => Task.spawn fun _ => (total shared).wrappingAdd (.ofNatWrapping i)
  check "several threads" (task.get == 37 && tasks.map (·.get) == (List.range 8).map fun i => .wrappingAdd 499500 (.ofNatWrapping i))
  -- 48 bytes of stack each.
  let long := (List.range 100000).map UInt64.ofNat
  check "a long list" (total long == 4999950000 && addUp long 1 == 4999950001)
  IO.println "total: right for a list from the program's file, for one that 8 threads look at, and for 100000 numbers"
  let mut others := 0
  for _ in [0:2000] do
    let x ← number
    let y ← number
    check "orElse" (orElse none x == x && orElse (some y) x == y)
    check "isThere" (isThere none == 0 && isThere (some none) == 1 && isThere (some (some x)) == x)
    let c ← color
    check "next" (c.next == (match c with | .red => Color.green | .green => .blue | .blue => .red) && c.isLast == (c == .blue))
    let p : Pixel := {
      bright := ← coin, x, name := toString y, half := x.toUInt32Wrapping, color := c, next := if ← coin then some y else none, y, quarter := y.toUInt16Wrapping, byte := (x.wrappingAdd y).toUInt8Wrapping }
    check "Pixel" (p.sum == Plain.sum p && p.pick == Plain.pick p)
    check "Meters" (((⟨x⟩ : Meters).add ⟨y⟩).meters == x.wrappingAdd y)
    let m : Mixed := { bright := ← coin, x, weight := ← float, name := toString x, room := x.toUSizeWrapping ^^^ y.toUSizeWrapping, half := y.toUInt32Wrapping, y, more := (← number).toUSizeWrapping }
    check "Mixed" (m.sum == Plain.mixedSum m && m.bits == Plain.mixedBits m && m.pick == Plain.mixedPick m)
    if bitsThere m.weight != m.weight.toBits then others := others + 1
    let key : IO Key := return {
      on := ← coin, few := (← number).toUInt16Wrapping, letter := if ← coin then '…' else '🎉', name := toString x, half := (← number).toUInt32Wrapping, big := ← number }
    let (k, l) := (← key, ← key)
    let l := if ← coin then { l with few := k.few } else l
    check "Key" (k.sum == Plain.keySum k && k.isStop == Plain.keyIsStop k && k.less l == Plain.keyLess k l)
    let marks := (← list 9 key).foldr (fun k ms => if k.on then .letter k.letter k.half ms else .gap k.few ms) Marks.done
    check "Marks" (marks.width y == Plain.marksWidth y marks)
    let ms ← list 3 (return { m with room := (← number).toUSizeWrapping })
    check "roomOr" (roomOr ms m.bright == Plain.roomOr ms m.bright)
    let rooms ← list 3 (return (← number).toUSizeWrapping)
    check "firstRoom" (firstRoom rooms m.more == Plain.firstRoom rooms m.more)
    let floats ← list 4 float
    check "secondBits" (secondBits floats == Plain.secondBits floats)
    let s ← shape 6
    check "Shape" (s.area == Plain.area s && s.isRed == Plain.isRed s)
    let t ← term 6
    check "Term" (t.eval x y == Plain.eval x y t)
    let t := (← list 60 (few 100)).foldl insert .leaf
    let z ← few 100
    check "Tree" (t.sum == Plain.treeSum t && t.has z == Plain.has t z)
    let n ← even (← IO.rand 0 20)
    check "Even" (n.sum == Plain.even n)
    let depth ← IO.rand 0 100
    let (h, u, deep) ← hashed depth
    check "Unhashed" (u.isDeep == deep)
    check "Hashed" (h.isDeep == deep && h.size == .ofNatWrapping (depth + 1))
    let c : Coin := if ← coin then .heads else .tails
    check "Coin" (c.twice == if c.isHeads then 10 else 12)
    check "a list with some Hashed in it, and a structure with one" (howManyHashed (List.replicate depth h) x == x.wrappingAdd (.ofNatWrapping depth) && (Labeled.mk x h).get == x)
    -- Here it gets the number of nodes.
    unless depth = 0 do check "the wrong place" ((wrongPlace h).toNat == depth + 1)
    let r : Rose := .node x (← list 3 (return .node (← number) []))
    check "Rose" (r.child == Plain.child r)
  IO.println "Option, Color, Pixel, Mixed, Key, Marks, Meters, Shape, Term, Tree, Even, Rose, Hashed, Coin, Unhashed: right for 2000 values of each that Lean made"
  check "floats that aren't a number" (others > 200)
  IO.println s!"Mixed: in {others} of them there was a float that isn't a number, with other bits than Lean says, and the answer was the one that Lean says"
  IO.println "Hashed: the code for the same type without a computed field was wrong each time, so it matters that the compiler knows about that field"

end Tests.Values
