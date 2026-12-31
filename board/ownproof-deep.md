The compiler gives up on long but simple functions, because Lean stops at a certain depth.

## Where to start

- **See it fail:** in `Corpus/programs/compile`, the programs `append`, `overflow1`, `overflow2`, `string_push` and `map_big`. The last part of `Corpus/README.md` says how to try just one of them, with `--only compile/append`.
- **The error:** "maximum recursion depth has been reached", or "(kernel) deep recursion detected". The first question is who goes that deep: our own code in `LeanLean/Compiler/Making.lean`, one of Lean's tactics that it calls, or the proof checker on what we hand it.
- **What helped before:** giving parts of a proof a name, so that nobody has to go through all of it at once. `LeanLean/Compiler/Speaks.lean` does that.

A larger `maxRecDepth` only moves the limit. It's fine as a way to find out more, and it isn't the fix.

## Done when

- At least three of those programs get past this error, and you can say in a sentence why the depth no longer grows with the function.
- `count.jsonl` has the new lines, and nothing that compiled before got lost or slower.
