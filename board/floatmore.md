`Float.floor`, `sin`, `cos`, `exp`, `log` and `toString` compile. `tan`, `x ^ y`, `atan`, `sinh` and the other functions that Lean leaves to C stop with an error, unless whoever compiles brings some C for them. Lean's own source doesn't use any of these.

## Where to start

- **See it fail:** compile `def slope (x : Float) : Float := x.tan`. The list of what's missing is `notYetPoints` in `LeanLean/Compiler/Read.lean`.
- **What it should look like:** `LeanLean/Compiler/LeansPoints.lean` has the C for the sine, for `exp` and for `log`. It works with whole numbers of 192 bits and rounds once, at the end. So it gives the closest `Float`, and it's the same on every chip. `tan` is a sine divided by a cosine, and `x ^ y` is 2 ^ (y · log₂ x).
- **What to look out for with `x ^ y`:** the answer can be exactly in the middle between two numbers, like for 3 ^ 34, so cutting off digits isn't enough there. And the logarithm needs more digits than the answer has, because y can make a small mistake 1,000 times as large.
- **How to check it:** `turned` and `growing` in `scripts/chips/functions.py` are a second way to get these, with more digits. The comparison with a chip runs both.

## Done when

- `Float.tan` and `Float.pow` compile for both chips, and each claim names its C. Each other one is a pull request of its own.
- The answer is the `Float` that's closest to the real one, for 20,000 random numbers and for the ones where something special happens: 0, ∞, the smallest and the largest.
