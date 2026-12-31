`inferType`, `whnf`, `isDefEq` and `simp` are only declared in one file of Lean's and written in another. Everything else uses them.

## Where to start

- **How Lean does it:** `@[extern "lean_infer_type"] opaque inferType` in `Lean/Meta/Basic.lean`, and `@[export lean_infer_type] def inferTypeImp` in `Lean/Meta/InferType.lean`.
- **How a group of functions compiles:** "Functions that call each other" in `Snippets/Compiler.md`. The largest group here has 194 functions.

## What to settle first

Who says that the two are the same. Nothing in Lean's logic does, so the claim needs a condition for each pair, or one for all of them. It has to show up in `#trusts`.

## Done when

- A small pair of your own compiles as one, with that condition in its claim.
- One of Lean's own pairs does.
