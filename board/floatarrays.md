A `Float` can be in a list, in an array or in a type of your own. Lean has two more things like it. A `FloatArray` keeps its numbers next to each other, without a cell for each. And a `Float32` has half as many bits.

## Where to start

- **See it fail:** compile `def first (xs : FloatArray) : Float := xs[0]!` or `def more (x : Float32) : Float32 := x + 1`.
- **`FloatArray`:** in memory it's like a `ByteArray`, but each place takes 8 boxes. `LeanLean/Machine/LeanLayout.lean` says what the other one looks like. Wait for #262 (making a ByteArray), because this needs the same steps.
- **`Float32`:** Lean has a model for it too, `Float32.Model`, with the same functions and another `Format`. x86-64 has an instruction like `addss` for each one like `addsd`. In a cell it takes 4 boxes.

## Done when

- A function that adds up a `FloatArray`, and one that changes a number in it, compile for x86-64. A change doesn't copy the array if nobody else has it.
- `+`, `-`, `*`, `/` and comparing compile for a `Float32`, and so do `toFloat` and `toFloat32`. Each of the two is a pull request of its own.
