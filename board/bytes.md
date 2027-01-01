In Lean 4.37 a string is a `ByteArray` with a proof that it's valid text. So everything that cuts up or compares pieces of text ends up here.

## Where to start

- **See it fail:** compile `def three (x : UInt8) : ByteArray := (ByteArray.empty.push x).push x`.
- **The pattern:** arrays and strings can be made already. `LeanLean/Runtime/Alloc/RowOps.lean` has the steps for an array (push, set, pop) and `LeanLean/Compiler/RowMade.lean` says them about a Lean array. `Text.lean` and `TextMade.lean` do it for strings, and those are bytes in a block, too.
- **What a `ByteArray` looks like in memory:** `LeanLean/Machine/LeanLayout.lean`. Looking at one works.
- **Then the bytes of a string:** `LeanLean/Compiler/Making.lean` says "So far I can't look at the bytes of a string one by one, only at its letters".

## Done when

- `ByteArray.empty`, `push`, `set`, `size`, `get`, `append` and `extract` compile in a function that makes values, for both chips.
- `s.toUTF8` and a loop over the bytes of a string compile.
- `Corpus/Count.md` has 6 programs under "Making a `ByteArray`" and 16 under "Pieces of strings, and their bytes". Some of them get further, and none gets lost.

It can go in two pull requests: making a `ByteArray` first, then the bytes of a string.
