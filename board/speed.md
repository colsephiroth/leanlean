For ordinary programs, time is what's missing most.

## Where to start

- **What was done already:** pull request #165 (compile faster) says what helped. `LeanLean/Compiler/Ledger.lean` and `Quick.lean` came from there.
- **Long functions come in parts now**, see "A long function" in `Snippets/Compiler.md`. What's slow after that is mostly one long way without a question, like putting a tree back in balance: Lean's proof checker takes more than half of that time, and about half of its work is a small proof for each step.
- **Measure first:** find out where the time goes for one slow function, like `balance1` in `Corpus/programs/compile_bench/rbmap.lean.txt`: in our own code, in Lean's tactics, or in the proof checker.

## Done when

- The functions that got faster are named with their times before and after, on the same computer, four at a time.
- The machine code is the same as before, byte for byte, and `costs.txt` doesn't change.
