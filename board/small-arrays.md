A few of Lean's array functions still don't compile, and each one stops for a reason of its own.

## Where to start

- **See it fail:** compile these two. They were tried on December 31, 2026:

  ```lean
  def put (a : Array Nat) : Array Nat := a.insertIdxIfInBounds 1 5
  def sorted (a : Array Nat) : Array Nat := a.qsort (· < ·)
  ```

- **What they say:** `insertIdx` goes through `Array.insertIdx.loop`, and there it's "I can't put something else in the place of this". For `qsort` it's "I didn't expect this question", about `x < 2 ^ 63`.
- **The pattern:** `LeanLean/Runtime/Core/RowWays.lean` and `LeanLean/Runtime/Alloc/RowFill.lean` have Lean's own loops over arrays as plain ones, with proofs that they're the same. Look for `forIn_way` in `LeanLean/Compiler` to see how the compiler finds them. `mapIdxOver` and `mapIdx_way` are the newest ones, and with them `zipIdx` and `mapIdx` compile.

## Done when

- `insertIdx` and `qsort` compile for both chips, each with a claim that names Lean's own function. One function for each pull request is fine.
- They're gone from the list "What doesn't work yet" under "Making and changing arrays" in `Snippets/Compiler.md`.
- `mapFinIdx` is in that list too. There the function also gets the proof that the place is in range. It's welcome here, and the piece is done without it.
