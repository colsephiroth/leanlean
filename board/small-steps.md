`for i in [0:n:2]` counts in steps of two, and the compiler only knows loops that go up by one.

## Where to start

- **See it fail:** compile this:

  ```lean
  def evens (n : Nat) : List Nat := Id.run do
    let mut out := []
    for i in [0:n:2] do out := i :: out
    return out
  ```

- **How a loop by one works:** `count_way` and `number_way` in `LeanLean/Runtime/RowWays.lean` prove that Lean's own loop is the same as a plain one. `turns` in `LeanLean/Runtime/Loop.lean` is that plain one.
- **Where it stops for functions with references:** `LeanLean/Compiler/Does.lean`: "So far a loop can only count up by one."

## Done when

- `evens` compiles for both chips, with a claim for every n that fits, and a step that's an argument does too.
- A step of 0 can't happen: Lean asks for a proof of that, and the proof here uses it.
- The same loop works in a function on numbers, in one that makes values, and in one with references.
