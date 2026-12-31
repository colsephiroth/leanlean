import Tests.Values
import Tests.Arm.New

/-! The functions from `Tests/Values.lean`, as Arm code. Each claim is about any value, wherever it is in memory, as long as it's there in Lean's own layout. -/

namespace Tests.Values
open LeanLean Compile LeanLean.Arm

compile_def total for arm
compile_def addUp for arm
compile_def count for arm
compile_def member for arm
compile_def nth for arm
compile_def everyOther for arm
compile_def longer.sameLength for arm
compile_def longer for arm
compile_def bytes for arm
compile_def allTrue for arm
compile_def biggest for arm
compile_def second for arm
compile_def first for arm
compile_def both for arm
compile_def triple for arm
compile_def firstOfEight for arm
compile_def dot for arm
compile_def withEmpty for arm
compile_def often for arm
compile_def times for arm
compile_def pairs for arm
compile_def fill for arm
compile_def block for arm
compile_def orElse for arm
compile_def isThere for arm
compile_def Color.next for arm
compile_def Color.isLast for arm
compile_def Point.sum for arm
compile_def Point.pick for arm
compile_def Pixel.sum for arm
compile_def Pixel.pick for arm
compile_def Shape.area for arm
compile_def Shape.isRed for arm
compile_def Tree.sum for arm
compile_def Tree.has for arm
compile_def Term.eval for arm
compile_def Meters.add for arm
compile_def far for arm
compile_def Path.length for arm
compile_def Even.sum for arm
compile_def Rose.child for arm
compile_def Hashed.isDeep for arm
compile_def Hashed.size for arm
compile_def Coin.isHeads for arm
compile_def Coin.twice for arm

/-! This is what the claims look like. `At leanLayout xs` is a place where `xs` is. How much stack a function needs can depend on the value: on the length of a list, or on how deep a tree is. -/

example (xs : List UInt64) (xs_at : At leanLayout xs) (room : 48 * xs.length < 2 ^ 31) : Returns bare total.arm.code xs_at (total xs) (48 * xs.length) :=
  total.arm.compiled xs xs_at room
example (xs : List UInt64) (sum : UInt64) (xs_at : At leanLayout xs) : Returns bare addUp.arm.code (xs_at, sum) (addUp xs sum) := addUp.arm.compiled xs sum xs_at
example (t : Tree UInt64) (y : UInt64) (t_at : At leanLayout t) : Returns bare Tree.has.arm.code (t_at, y) (t.has y) := Tree.has.arm.compiled t y t_at
example (s : Shape) (s_at : At leanLayout s) (room : 48 * LeanLean.deep s < 2 ^ 31) : Returns bare Shape.area.arm.code s_at s.area (48 * LeanLean.deep s) := Shape.area.arm.compiled s s_at room
example (c : Color) : Returns bare Color.next.arm.code c c.next := Color.next.arm.compiled c
example (xs : List UInt8) (n : Nat) (xs_at : At leanLayout xs) (h : Heap) (hn : n < 2 ^ 64) : Runs bare block.arm.code (xs_at, n) (block xs n) h 128 := block.arm.compiled xs n xs_at h hn

end Tests.Values
