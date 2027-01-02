`Float.floor`, `sin`, `cos` and `toString` compile. `exp`, `log`, `tan`, `x ^ y` and the other functions that Lean leaves to C stop with an error, unless whoever compiles brings some C for them. Lean's own source uses one of these: `Float.log2`, where it picks theorems that could help with a proof.

## Where to start

- **See it fail:** compile `def grown (x : Float) : Float := x.exp`. The list of what's missing is `notYetPoints` in `LeanLean/Compiler/Read.lean`.
- **What it should look like:** `LeanLean/Compiler/LeansPoints.lean` has the C for the sine. It works with whole numbers of 192 bits and rounds once, at the end. So it gives the closest `Float`, and it's the same on every chip. `exp` and `log` can use the same steps.
- **How to check it:** `turned` in `scripts/chips/functions.py` is a second way to get a sine, with far more bits. The comparison with a chip runs both.

## Done when

- `Float.exp` and `Float.log` compile for both chips, and each claim names its C. Each other one is a pull request of its own.
- The answer is the `Float` that's closest to the real one, for 20,000 random numbers and for the ones where something special happens: 0, ∞, the smallest and the largest.
