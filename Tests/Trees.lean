import Std.Data.TreeMap
import Std.Data.TreeSet
import LeanLean.Compiler.Making

/-! Functions on Lean's own tree maps, `Std.TreeMap` and `Std.TreeSet`. `Tests/X86/Trees.lean` and `Tests/Arm/Trees.lean` compile them.

What's under a tree map in Lean's library works for any type of key, with any order on the keys, and most of it calls itself. In each of these functions it's clear which type and which order it is. So the compiler makes a function for only those. -/

namespace Tests.Trees
open Std

/-! ## Functions that only look -/

def has (m : @& TreeMap Nat Nat) (k : Nat) : Bool := m.contains k
def hasWord (m : @& TreeMap UInt64 Bool) (k : UInt64) : Bool := m.contains k
def hasKey (s : @& TreeSet Nat) (k : Nat) : Bool := s.contains k
def howMany (m : @& TreeMap Nat Nat) : Nat := m.size
/-- Keys and values in order. Each one gets another factor, so two of them in each other's place give another answer. -/
def mixed (m : @& TreeMap UInt64 UInt64) : UInt64 := m.foldl (fun s k v => ((s.wrappingMul 3).wrappingAdd k).wrappingMul 5 |>.wrappingAdd v) 7

/-- The same with lists. Lean's functions for those work for any type too. -/
def isIn (xs : @& List UInt64) (x : UInt64) : Bool := xs.contains x
def sameLists (xs ys : @& List UInt64) : Bool := xs == ys
def mixedList (xs : @& List UInt64) : UInt64 := xs.foldl (fun s x => (s.wrappingMul 3).wrappingAdd x) 7

/-! ## Functions that make values -/

def look (m : TreeMap Nat Nat) (k : Nat) : Option Nat := m.get? k
def put (m : TreeMap Nat Nat) (k v : Nat) : TreeMap Nat Nat := m.insert k v
def drop (m : TreeMap Nat Nat) (k : Nat) : TreeMap Nat Nat := m.erase k
def total (m : TreeMap Nat Nat) : Nat := Id.run do
  let mut s := 0
  for (k, v) in m do s := s + k * v
  return s
def inOrder (m : TreeMap Nat Nat) : List (Nat × Nat) := m.toList
/-- With the largest key first. That's another function in `Ord`, so it's another copy of `get?`. -/
def lookDown (m : TreeMap Nat Nat fun a b => compare b a) (k : Nat) : Option Nat := m.get? k
def single (k v : Nat) : TreeMap Nat Nat := (∅ : TreeMap Nat Nat).insert k v
/-- How many times does each number come up? -/
def counted (xs : List Nat) : TreeMap Nat Nat := xs.foldl (init := ∅) fun m x => m.alter x fun n? => some (n?.getD 0 + 1)

/-! ## What comes out

The claims say that the code gives the same answer as the function here. And Lean's library has proofs about those. Together that's what a caller wants to know. -/

/-- **Math:** put(m, k, v)[i] = v if i = k, and m[i] if not

**English:** after `put.code`, the new value is there, and everything else is as it was. -/
theorem look_put (m : TreeMap Nat Nat) (k v i : Nat) : look (put m k v) i = if k = i then some v else look m i := by
  simp only [look, put, TreeMap.get?_eq_getElem?, TreeMap.getElem?_insert, Nat.compare_eq_eq]
/-- **Math:** drop(m, k)[i] = nothing if i = k, and m[i] if not -/
theorem look_drop (m : TreeMap Nat Nat) (k i : Nat) : look (drop m k) i = if k = i then none else look m i := by
  simp only [look, drop, TreeMap.get?_eq_getElem?, TreeMap.getElem?_erase, Nat.compare_eq_eq]
/-- `has.code` and `look.code` agree about what's in there. -/
theorem has_look (m : TreeMap Nat Nat) (k : Nat) : has m k = (look m k).isSome := by
  simp only [look, has, TreeMap.get?_eq_getElem?, TreeMap.contains_eq_isSome_getElem?]
/-- **English:** in the list, each key is larger than all the ones before. -/
theorem inOrder_goes_up (m : TreeMap Nat Nat) : (inOrder m).Pairwise (·.1 < ·.1) := by
  have := m.ordered_keys_toList
  simpa [inOrder, Nat.compare_eq_lt] using this

end Tests.Trees
