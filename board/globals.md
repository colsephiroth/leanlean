Lean keeps its tactics, commands and options in tables that get filled before `main` begins.

## Where to start

- **How Lean does it:** `initialize` and `builtin_initialize`, in `Lean/Compiler/InitAttr.lean`. What they make is `opaque` for Lean's logic.
- **What our programs do before `main`:** `Starts` in `LeanLean/Machine/X86/Program.lean`, and the code in front in `LeanLean/Programs/X86/Start.lean`.

## Done when

- A program with two `initialize` lines, where the second one uses the first, compiles and runs them in Lean's order.
- Constants are worked out once and kept.
- The claim says what's in those references when `main` begins.
