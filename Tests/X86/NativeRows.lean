import Tests.X86.Rows
import LeanLean.Programs.X86.Native

/-! A normal Lean program that hands its own arrays, bytes and strings to the proved bytes. Lean's runtime made all of them, so this is where `leanLayout` meets the real thing. It's part of `lake exe native`. -/

namespace Tests.Rows
open LeanLean Compile LeanLean.X86

/-! ## What Lean's own compiler makes of the same functions

These are here before `use_compiled`, so they still run Lean's code. -/

namespace Plain
def get := Rows.get
def maybe := Rows.maybe
def getD := Rows.getD
def lastOr := Rows.lastOr
def sum := Rows.sum
def poly := Rows.poly
def dot := Rows.dot
def has := Rows.has
def allBelow := Rows.allBelow
def anyTrue := Rows.anyTrue
def sumAll := Rows.sumAll
def cell := Rows.cell
def deep := Rows.deep
def ages := Rows.ages
def letters := Person.letters
def kid := Bush.kid
def near := Bush.near
def byteAt := Rows.byteAt
def byteOr := Rows.byteOr
def hash := Rows.hash
def often := Rows.often
end Plain

use_compiled first
use_compiled last
use_compiled get
use_compiled maybe
use_compiled getD
use_compiled lastOr
use_compiled size
use_compiled none?
use_compiled sum
use_compiled sumByPlace
use_compiled poly
use_compiled dot
use_compiled has
use_compiled allBelow
use_compiled anyTrue
use_compiled sumAll
use_compiled cell
use_compiled deep
use_compiled ages
use_compiled Person.letters
use_compiled Bush.kid
use_compiled Bush.near
use_compiled byteAt
use_compiled byteOr
use_compiled bytes
use_compiled hash
use_compiled sameBytes
use_compiled letters
use_compiled length
use_compiled isEmpty
use_compiled firstByte
use_compiled often
use_compiled same
use_compiled differ
use_compiled known

/--
error: A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in
  Array Nat → Nat
-/
#guard_msgs in
use_compiled biggest

/-! ## The program -/

private def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")
private def number : IO UInt64 := return .ofNatWrapping (← IO.rand 0 (2 ^ 64 - 1))
private def few (n : Nat) : IO UInt64 := return .ofNatWrapping (← IO.rand 0 n)
/-- Half of them have more room than they use, the way `push` leaves it. -/
private def array {α : Type} (most : Nat) (one : IO α) : IO (Array α) := do
  let mut xs := Array.emptyWithCapacity ((← IO.rand 0 1) * most)
  for _ in [0:← IO.rand 0 most] do xs := xs.push (← one)
  return xs
private def text (most : Nat) : IO String := do
  let letters ← array most do return "abz\x00é≤𝔸".toList.getD (← IO.rand 0 6) 'a'
  return .ofList letters.toList
private def bush : Nat → IO Bush
  | 0 => return .bush (← number) #[]
  | n + 1 => return .bush (← number) (← array 4 (bush n))

/-- This one is there before the program starts. -/
private def fixed : Array UInt64 := #[3, 1, 4, 1, 5, 9, 2, 6]

def main : IO Unit := do
  for i in [0:2000] do
    let xs ← array 30 (if i % 2 = 0 then number else few 30)
    let ys ← array 30 (few 30)
    let x ← few 32
    let far ← number
    check "size" (size (xs.map toString) == .ofNatWrapping xs.size && none? xs == xs.isEmpty)
    check "get" (get xs x 7 == Plain.get xs x 7 && get xs far 7 == 7 && maybe xs x == Plain.maybe xs x && getD xs x == Plain.getD xs x && lastOr xs x == Plain.lastOr xs x)
    if h : 0 < xs.size then check "first and last" (first xs h == xs[0] && last xs h == Plain.lastOr xs 0)
    check "sum" (sum xs == Plain.sum xs && sumByPlace xs == Plain.sum xs && poly xs x == Plain.poly xs x && dot xs ys == Plain.dot xs ys)
    check "has" (has ys x == Plain.has ys x && allBelow ys x == Plain.allBelow ys x)
    let bs ← array 9 (return (← IO.rand 0 9) == 0)
    check "anyTrue" (anyTrue bs == Plain.anyTrue bs)
    let rows ← array 5 (array 5 number)
    check "sumAll" (sumAll rows == Plain.sumAll rows)
    let small ← array 5 (array 5 (return UInt8.ofNatWrapping (← IO.rand 0 255)))
    check "cell" (cell small (x % 6) (x / 6) == Plain.cell small (x % 6) (x / 6))
    let lists := rows.map fun r => if r.size % 2 = 0 then [r, r] else []
    check "deep" (deep lists == Plain.deep lists)
    let people ← array 5 (do return ({ name := ← text 9, age := ← number, friends := ← array 3 (text 9) } : Person))
    check "ages" (ages people == Plain.ages people && people.all fun p => p.letters == Plain.letters p)
    let t ← bush 2
    check "Bush" (t.kid (x % 6) == Plain.kid t (x % 6) && t.near == Plain.near t)
    -- Nothing that a function looked at has changed.
    check "what the arrays have in them now" (xs == xs.map id && Plain.sum xs == sum xs)
  IO.println "first, last, get, maybe, getD, lastOr, size, sum, poly, dot, has, allBelow, anyTrue, sumAll, cell, deep, ages, Bush: right for 2000 arrays of each that Lean made"
  for _ in [0:2000] do
    let b := ByteArray.mk (← array 40 (return UInt8.ofNatWrapping (← IO.rand 0 255)))
    let c := ByteArray.mk (← array 40 (return UInt8.ofNatWrapping (← IO.rand 0 255)))
    let i ← few 42
    check "bytes" (byteAt b i == Plain.byteAt b i && byteOr b i == Plain.byteOr b i && bytes b == .ofNatWrapping b.size && hash b i == Plain.hash b i)
    check "sameBytes" (sameBytes b (b ++ .empty) && sameBytes b c == (b.data == c.data))
    let s ← text 12
    let t ← text 2
    let s' := String.ofList s.toList
    check "letters" (letters s == .ofNatWrapping s.toList.length && length s == .ofNatWrapping s.utf8ByteSize && isEmpty t == (t == ""))
    check "often" (often s 97 == Plain.often s 97 && firstByte s == (s.toUTF8.data[0]?).getD 0)
    check "same" (same s s' && same s (s ++ t) == t.isEmpty && !same (s ++ "a") s && differ s s' == 2 && differ s (s ++ "!") == 1)
    let names ← array 6 (text 2)
    check "known" (known names t == names.toList.any (·.toList == t.toList) && !known names "somebody else")
  IO.println "bytes, hash, sameBytes, letters, often, same, differ, known: right for 2000 of each that Lean made"
  check "an array from the program's file" (sum fixed == 31 && has fixed 9 && !has fixed 8 && letters "≤ é" == 3)
  let shared := (Array.range 1000).map UInt64.ofNatWrapping
  let tasks := (List.range 8).map fun i => Task.spawn fun _ => (sum shared).wrappingAdd (.ofNatWrapping i)
  check "several threads" (tasks.map (·.get) == (List.range 8).map fun i => .wrappingAdd 499500 (.ofNatWrapping i))
  check "a long array" (sum ((Array.range 1000000).map UInt64.ofNatWrapping) == 499999500000)
  IO.println "sum: right for an array from the program's file, for one that 8 threads look at, and for a million numbers"

end Tests.Rows
