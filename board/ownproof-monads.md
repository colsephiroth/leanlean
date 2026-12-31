People write small monads of their own, and so does Lean. Their `bind` is a function that gets two functions, and there the compiler writes a proof that Lean turns down.

## Where to start

- **See it fail:** `MyStateT.bind` and `MyStateT.run` in `Corpus/programs/compile/arity_bug1.lean.txt`, and `ExceptT'.bind` and `StateT'.bind` in `Corpus/programs/compile_bench/unionfind.lean.txt`.
- **The error:** "(kernel) application type mismatch", with a `Fine` that has the holder `made x.out` in it, where something else was expected. So the word for the function is right, and the type that it's said to have isn't the one that Lean finds.
- **In the compiler:** the calls of a function that somebody handed over, in `LeanLean/Compiler/Making.lean`, and `Lib.Stands` in `LeanLean/Compiler/Functions.lean`.

Make the smallest function that still fails, before you change anything. It becomes the test.

## Done when

- Those four functions compile, and one of your own, smaller, stands in `Tests/Handed.lean` and compiles for both chips.
- `count.jsonl` has the new lines, and nothing that compiled before got lost.
