import LeanLean.Runtime.Core.Same
import LeanLean.Lint.Named
import LeanLean.Lint.PanicMath
import LeanLean.Lint.PanicFits

/-! Functions that look at arrays, bytes and strings, in ordinary Lean. What their machine code does is in `X86/Rows.lean` and `Arm/Rows.lean`, and `Layouts.lean` has it for a made-up layout too. -/

namespace Tests.Rows
open LeanLean

/-! ## Arrays -/

/-- The proof says that there's a first one. It's gone when the program runs, and nothing asks. -/
def first (xs : @& Array UInt64) (h : 0 < xs.size) : UInt64 := xs[0]

def last (xs : @& Array UInt64) (h : 0 < xs.size) : UInt64 := xs[xs.size - 1]

/-- Without a proof there's a question, and `if h : …` gives Lean the proof. -/
def get (xs : @& Array UInt64) (i : UInt64) (other : UInt64) : UInt64 := if h : i.toNat < xs.size then xs[i.toNat] else other

/-- `xs[i]?` asks by itself. -/
def maybe (xs : @& Array UInt64) (i : UInt64) : UInt64 := match xs[i.toNat]? with
  | some x => x.wrappingAdd 1
  | none => 0

def getD (xs : @& Array UInt64) (i : UInt64) : UInt64 := xs.getD i.toNat 5
def lastOr (xs : @& Array UInt64) (other : UInt64) : UInt64 := xs.back?.getD other
def size (xs : @& Array String) : UInt64 := .ofNatWrapping xs.size
def none? (xs : @& Array UInt64) : Bool := xs.isEmpty
def noItems (xs : @& Array UInt64) : Bool := xs = #[]
/-- The answer to the question is the proof that there is a first one. -/
def firstOr (xs : @& Array UInt64) (other : UInt64) : UInt64 := if h : #[] ≠ xs then xs[0]'(Array.size_pos_iff.2 h.symm) else other

/-- **Math:** Σ xs[i] -/
def sum (xs : @& Array UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for x in xs do sum := sum.wrappingAdd x
  return sum

/-- The same, counting. -/
def sumByPlace (xs : @& Array UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for h : i in [0:xs.size] do sum := sum.wrappingAdd xs[i]
  return sum

/-- The same, as a function that calls itself. -/
def sumFrom (xs : @& Array UInt64) (i : Nat) (sum : UInt64) : UInt64 := if h : i < xs.size then sumFrom xs (i + 1) (sum.wrappingAdd xs[i]) else sum

/-- **Math:** Σ xs[i] · kⁿ⁻¹⁻ⁱ -/
def poly (xs : @& Array UInt64) (k : UInt64) : UInt64 := xs.foldl (fun sum x => (sum.wrappingMul k).wrappingAdd x) 0

/-- **Math:** Σ xs[i] · ys[i], as far as both go -/
def dot (xs ys : @& Array UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for h : i in [0:min xs.size ys.size] do sum := sum.wrappingAdd (xs[i]'(Nat.lt_min.1 h.2.1).1 |>.wrappingMul (ys[i]'(Nat.lt_min.1 h.2.1).2))
  return sum

def has (xs : @& Array UInt64) (x : UInt64) : Bool := xs.contains x
def allBelow (xs : @& Array UInt64) (x : UInt64) : Bool := xs.all (· < x)
def anyTrue (xs : @& Array Bool) : Bool := xs.any id

/-- Halving what's left. `lo` and `hi` stay in the array, and the proofs of that go along.

**Math:** the first i in [lo, hi) with x ≤ xs[i], or hi, if xs is in order -/
def search (xs : @& Array UInt64) (x : UInt64) (lo hi : Nat) (h : hi ≤ xs.size) : Nat :=
  if there : lo < hi then
    let mid := lo + (hi - lo) / 2
    if xs[mid] < x then search xs x (mid + 1) hi h else search xs x lo mid (by omega)
  else lo
termination_by hi - lo

/-- The numbers in here can be any size to Lean. The claim is for an array where each one fits. -/
def biggest (xs : @& Array Nat) : Nat := xs.foldl max 0

/-- An array of arrays. -/
def sumAll (xs : @& Array (Array UInt64)) : UInt64 := Id.run do
  let mut sum := 0
  for row in xs do
    for x in row do sum := sum.wrappingAdd x
  return sum

/-- Here the place of the row is known, and so is the place in the row. -/
def cell (xs : @& Array (Array UInt8)) (i j : UInt64) : UInt8 :=
  if h : i.toNat < xs.size then
    let row := xs[i.toNat]
    if h : j.toNat < row.size then row[j.toNat] else 1
  else 2

/-- Arrays in lists in arrays. -/
def deep (xs : @& Array (List (Array UInt64))) : UInt64 := match xs[0]? with
  | some (ys :: _) => .ofNatWrapping ys.size
  | some [] => 1
  | none => 2

/-! ## Arrays in a type of our own -/

structure Person where
  name : String
  age : UInt64
  friends : Array String

/-- **Math:** Σ ageᵢ -/
def ages (xs : @& Array Person) : UInt64 := xs.foldl (fun sum p => sum.wrappingAdd p.age) 0
def Person.letters (p : @& Person) : UInt64 := (.ofNatWrapping p.name.length : UInt64).wrappingAdd (p.friends.foldl (fun n f => n.wrappingAdd (.ofNatWrapping f.length)) 0)

/-- A tree where every place has an array of trees. -/
inductive Bush where
  | bush (x : UInt64) (kids : Array Bush)

def Bush.kid (t : @& Bush) (i : UInt64) : UInt64 := match t with
  | .bush x kids => match kids[i.toNat]? with
    | some (.bush y more) => y.wrappingAdd (.ofNatWrapping more.size)
    | none => x
def Bush.near (t : @& Bush) : UInt64 := match t with | .bush x kids => kids.foldl (fun sum k => match k with | .bush y _ => sum.wrappingAdd y) x

/-! ## Bytes -/

def byteAt (b : @& ByteArray) (i : UInt64) : UInt8 := if h : i.toNat < b.size then b[i.toNat] else 0
def byteOr (b : @& ByteArray) (i : UInt64) : UInt8 := match b[i.toNat]? with | some b => b | none => 7
def bytes (b : @& ByteArray) : UInt64 := .ofNatWrapping b.size

/-- **Math:** h₀ = 14695981039346656037, hᵢ₊₁ = (hᵢ xor bᵢ) · 1099511628211

**English:** a well-known way to make one number out of many bytes, called FNV-1a. -/
def hash (b : @& ByteArray) (start : UInt64) : UInt64 := Id.run do
  let mut h := start
  for b in b do h := (h ^^^ b.toUInt64).wrappingMul 435
  return h

def sameBytes (a b : @& ByteArray) : Bool := a = b

/-! ## Strings -/

def letters (s : @& String) : UInt64 := .ofNatWrapping s.length
def length (s : @& String) : UInt64 := .ofNatWrapping s.utf8ByteSize
def isEmpty (s : @& String) : Bool := s.isEmpty
def firstByte (s : @& String) : UInt8 := if h : 0 < s.utf8ByteSize then s.getUTF8Byte ⟨0⟩ h else 0

/-- How often is this byte in there? -/
def often (s : @& String) (b : UInt8) : UInt64 := Id.run do
  let mut n := 0
  for x in s.toUTF8 do if x = b then n := n.wrappingAdd 1
  return n

def same (s t : @& String) : Bool := s == t
def differ (s t : @& String) : UInt64 := if s ≠ t then 1 else 2
def known (xs : @& Array String) (s : @& String) : Bool := xs.contains s

/-- Where is it? -/
def find (xs : @& Array String) (s : @& String) (i : Nat) : Nat := if h : i < xs.size then if xs[i] = s then i else find xs s (i + 1) else i

end Tests.Rows
