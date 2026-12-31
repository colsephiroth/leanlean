For ordinary programs, time is what's missing most.

## Where to start

- **What was done already:** pull request #165 (compile faster) says what helped. `LeanLean/Compiler/Ledger.lean` and `Quick.lean` came from there.
- **Measure first:** find out where the time goes for one slow function, like `balance1` in `Corpus/programs/compile_bench/rbmap.lean.txt`: in our own code, in Lean's tactics, or in the proof checker.

## Done when

- The functions that got faster are named with their times before and after, on the same computer, four at a time.
- The machine code is the same as before, byte for byte, and `costs.txt` doesn't change.
