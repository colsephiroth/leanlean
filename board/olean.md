Lean loads what it built before by putting the file straight into memory. So our values have to lie there exactly the way Lean's do.

## Where to start

- **What Lean does:** `readModuleDataParts` and `saveModuleDataParts` in `Lean/Environment.lean`, and `Lean/CompactedRegion.lean`.
- **How our values lie there:** `LeanLean/Machine/LeanLayout.lean`. Ordinary ones are the same as Lean's. A large number isn't: "Numbers of any size" in `Snippets/Compiler.md` says how it differs.

## Done when

- A program of ours reads an `.olean` file that Lean wrote and counts the definitions in it.
- Lean reads one that ours wrote.
