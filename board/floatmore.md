`Float.floor`, `sin`, `cos` and `toString` compile. `exp`, `log`, `tan`, `x ^ y` and the other functions that Lean leaves to C stop with an error, until somebody writes them in Lean. Lean's own source uses one of these: `Float.log2`, where it picks theorems that could help with a proof.

There's no C of our own for these, and we don't want any. A function in Lean gets code with a proof. All that's left to trust then is that it gives the same as Lean's own.

## Where to start

- **See it fail:** compile `def grown (x : Float) : Float := x.exp`. The list of what's missing is `notYetPoints` in `LeanLean/Compiler/Read.lean`.
- **What it should look like:** `LeanLean/Runtime/Alloc/PointWave.lean` has the sine in Lean. It works with whole numbers of 192 bits and rounds once, at the end. So it gives the nearest `Float`, and it's the same on every chip. `exp` and `log` can use the same steps.
- **How it gets its place:** one line in `LeanLean/Compiler/LeansPoints.lean`, like `lean_code Float.sin := Point.sin`. Its code is made once, in `LeanLean/Programs/Pool/PointText.lean` and in `PointTextArm.lean` next to it.
- **How to check it:** `turned` in `scripts/chips/functions.py` is a second way to get a sine, with far more bits. The comparison with a chip runs both.
- **Keep each function small.** One that does several steps with such long numbers can take the compiler minutes. Cut into parts that are `@[noinline]`, it's seconds for each.

## Done when

- `Float.exp` and `Float.log` compile for both chips, and each claim says that it goes by the one in Lean. Each other one is a pull request of its own.
- The answer is the `Float` that's nearest to the real one, for 20,000 random numbers and for the ones where something special happens: 0, ∞, the smallest and the largest.
