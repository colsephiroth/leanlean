A program that sorts first and then looks at places in the sorted array is very ordinary, and it stops here.

## Where to start

- **See it fail:** `hasCloseElements` in `Corpus/programs/HumanEval/HumanEval0.lean.txt`, `strangeSortArray` in `HumanEval70` and `willItFly` in `HumanEval72`.
- **The error:** "(kernel) application type mismatch". A proof inside of the function is about `xs.mergeSort …`, and the compiler has put a name like `sorted` in its place, so the two don't fit any more. In `HumanEval72` it's the same with a `Decidable`.
- **In the compiler:** the places in `LeanLean/Compiler/Making.lean` that give a value a name, and then put that name everywhere else.

`List.mergeSort` itself compiles, but that takes more than a minute. So make a small function of your own that has the same trouble without it.

## Done when

- A function that calls another one, names the answer, and uses a proof about it compiles, for both chips. It stands in `Tests/Proofs.lean`.
- At least one of the three programs gets past this error.
- `count.jsonl` has the new lines, and nothing that compiled before got lost.
