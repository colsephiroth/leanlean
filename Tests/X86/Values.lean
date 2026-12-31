import Tests.Values
import Tests.X86.New

/-! The functions from `Tests/Values.lean`, as machine code. Each claim is about any value, wherever it is in memory, as long as it's there in Lean's own layout. -/

namespace Tests.Values
open LeanLean Compile LeanLean.X86

compile_def total
compile_def addUp
compile_def count
compile_def member
compile_def nth
compile_def everyOther
compile_def longer.sameLength
compile_def longer
compile_def bytes
compile_def allTrue
compile_def biggest
compile_def second
compile_def first
compile_def both
compile_def triple
compile_def firstOfEight
compile_def dot
compile_def withEmpty
compile_def often
compile_def times
compile_def pairs
compile_def fill
compile_def block
compile_def orElse
compile_def isThere
compile_def Color.next
compile_def Color.isLast
compile_def Point.sum
compile_def Point.pick
compile_def Pixel.sum
compile_def Pixel.pick
compile_def Shape.area
compile_def Shape.isRed
compile_def Tree.sum
compile_def Tree.has
compile_def Term.eval
compile_def Meters.add
compile_def far
compile_def Path.length
compile_def Even.sum
compile_def Rose.child
compile_def Hashed.isDeep
compile_def Hashed.size
compile_def Coin.isHeads
compile_def Coin.twice

/-! This is what the claims look like. `At leanLayout xs` is a place where `xs` is. How much stack a function needs can depend on the value: on the length of a list, or on how deep a tree is. -/

theorem total_compiled (xs : List UInt64) (xs_at : At leanLayout xs) (room : 48 * xs.length < 2 ^ 31) : Returns linux total.code xs_at (total xs) (48 * xs.length) :=
  total.compiled xs xs_at room
example (xs : List UInt64) (sum : UInt64) (xs_at : At leanLayout xs) : Returns linux addUp.code (xs_at, sum) (addUp xs sum) := addUp.compiled xs sum xs_at
example (t : Tree UInt64) (y : UInt64) (t_at : At leanLayout t) : Returns linux Tree.has.code (t_at, y) (t.has y) := Tree.has.compiled t y t_at
example (s : Shape) (s_at : At leanLayout s) (room : 64 * LeanLean.deep s < 2 ^ 31) : Returns linux Shape.area.code s_at s.area (64 * LeanLean.deep s) := Shape.area.compiled s s_at room
example (c : Color) : Returns linux Color.next.code c c.next := Color.next.compiled c
example (xs : List UInt8) (n : Nat) (xs_at : At leanLayout xs) (h : Heap) (hn : n < 2 ^ 64) : Runs linux block.code (xs_at, n) (block xs n) h 120 := block.compiled xs n xs_at h hn

end Tests.Values
