Most of this is written already, on a branch that isn't public yet. So ask before you start.

## Where to start

- **What's in main:** pull request #169 (decimal numbers on the chip) has fourteen instructions, compared with real chips. `LeanLean/Machine/Point.lean` says what comes out, with Lean's own `Float.Model`.
- **What's missing:** the compiler has to use them.

## Done when

- `+`, `-`, `*`, `/`, `sqrt` and comparing two `Float`s compile, with claims about what Lean's `Float.Model` says.
