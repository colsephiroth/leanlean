import LeanLean.Compiler.Compile
import LeanLean.Runtime.Alloc.PointText
import LeanLean.Runtime.Alloc.PointWave
import LeanLean.Runtime.Core.PointRound

/-! # Layer 5: what Lean leaves to C for a `Float`

`x.floor`, `x.sin` and `toString x` are C in Lean. Lean says nothing about what comes out of those: they're `opaque`. So nobody can prove anything about them, and the code for them can't come with a proof either.
Here each of them gets a function in Lean that does the same. Its code has a proof like any other, and all that a claim takes for granted is that the two are the same. For `x.floor`, that's `∀ x, x.floor = Point.floor x`.

- **`floor`, `ceil` and `round`** are in `PointRound.lean`, and they're proved right: `Point.floor x` is the largest whole number that isn't above x.
- **`sin` and `cos`** are in `PointWave.lean`. They give the `Float` that's nearest to the right answer, for every x that anybody has tried. C libraries promise less, and they don't all agree: the one on most Linux computers gives the
  one next to it for about 1 number in 1,000. So `x.sin` in an ordinary Lean program can end in another last bit than it does here.
- **`toString`** is in `PointText.lean`. Six digits after the point, like Lean's own, and it's proved that they're the nearest ones.

To see what else is C in Lean and has nothing here, like `exp` and `log`, look at `notYetPoints` in `Read.lean`. Write one in Lean, and say so with `lean_code`. -/

namespace LeanLean
open Compile

lean_code Float.floor := Point.floor
lean_code Float.ceil := Point.ceil
lean_code Float.round := Point.round
lean_code Float.sin := Point.sin
lean_code Float.cos := Point.cos
lean_code Float.toString := Point.text

end LeanLean
