Each function that makes values has a second one next to it that says how much room it needs. For some, the compiler works that out in two ways that don't match, and then it stops.

## Where to start

- **See it fail:** `bad` in `Corpus/programs/compile/vector_mark_linear_copy.lean.txt` is the smallest. `containsInOrderLower` in `Corpus/programs/compile_bench/workspaceSymbolsNewRanges.lean.txt` is a loop, and four more functions there wait for it.
- **The error:** "I counted this another way before", with both ways. In `bad`, one side is `24` and the other one an `if` that comes to 24 + 24 on each way.
- **In the compiler:** look for that sentence in `LeanLean/Compiler/Making.lean`. The room is worked out once for the function next to it, and once more on the way through the proof.

## Done when

- `bad` and `containsInOrderLower` compile, with a room that's still enough. The proof makes sure of that.
- A small one of your own stands in `Tests/`, for both chips.
- `count.jsonl` has the new lines, and nothing that compiled before got lost.
