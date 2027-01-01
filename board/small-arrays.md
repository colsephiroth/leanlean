Most of Lean's array functions compile by now. `qsort` still doesn't.

## Where to start

- **See it fail:** compile this. It was tried on December 31, 2026:

  ```lean
  def sorted (a : Array Nat) : Array Nat := a.qsort (· < ·)
  ```

- **What it says:** "I didn't expect this question", about `x < 2 ^ 63`.
- **The pattern:** `LeanLean/Runtime/Core/RowWays.lean` and `LeanLean/Runtime/Alloc/RowFill.lean` have Lean's own loops over arrays as plain ones, with proofs that they're the same. Look for `forIn_way` in `LeanLean/Compiler` to see how the compiler finds them. `sinkTo` and `insertIdx_way` are the newest ones, and with them `insertIdx` and `insertIdxIfInBounds` compile.

## Done when

- `qsort` compiles for both chips, with a claim that names Lean's own function.
- It's gone from the list "What doesn't work yet" under "Making and changing arrays" in `Snippets/Compiler.md`.
- `mapFinIdx` is in that list too. There the function also gets the proof that the place is in range. It's welcome here, and the piece is done without it.
