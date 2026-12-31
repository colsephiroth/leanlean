A few of Lean's array functions still don't compile, and each one stops for a reason of its own.

## Where to start

- **See it fail:** compile these three. They were tried on December 31, 2026:

  ```lean
  def numbered (a : Array Nat) : Array (Nat × Nat) := a.zipIdx
  def put (a : Array Nat) : Array Nat := a.insertIdxIfInBounds 1 5
  def sorted (a : Array Nat) : Array Nat := a.qsort (· < ·)
  ```

- **What they say:** `zipIdx` goes through `Array.mapFinIdxM.map` and `insertIdx` through `Array.insertIdx.loop`. For both it's "I can't put something else in the place of this". For `qsort` it's "I didn't expect this question", about `x < 2 ^ 63`.
- **The pattern:** `LeanLean/Runtime/RowWays.lean` has Lean's own loops over arrays as plain ones, with proofs that they're the same. Look for `forIn_way` in `LeanLean/Compiler` to see how the compiler finds them.

## Done when

- `zipIdx`, `insertIdx` and `qsort` compile for both chips, each with a claim that names Lean's own function. One function for each pull request is fine.
- The list "What doesn't work yet" under "Making and changing arrays" in `Snippets/Compiler.md` is right again. It still names `zip` and taking one out of the middle, and those compile now.
