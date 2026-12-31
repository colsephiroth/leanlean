When you write a tactic, Lean runs it right away. A part in C++ does that, step by step.

## Where to start

- **What Lean does:** `lean_eval_const` and `lean_run_init` in `Lean/Environment.lean` and `Lean/Compiler/InitAttr.lean`, and `ir_interpreter.cpp` in the C++ source of leanprover/lean4.

## Done when

- A version in Lean goes through the same code step by step, gives the same answers as the C++ on Lean's own tests, and compiles.
