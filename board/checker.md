The part of Lean that decides if a proof counts is C++ today.

## Where to start

- **Who could take its place:** `con-leche` and `lean4lean`. Both are written in Lean, and both are in the `bin` folder of Lean 4.37.
- **How Lean calls it:** `@[extern "lean_add_decl"]` in `Lean/Environment.lean`, and `lean_kernel_is_def_eq` and `lean_kernel_whnf` there.

## Done when

- A Lean that checks with `con-leche` builds its own library, and accepts and refuses the same as before.
- What's between the two kinds of expressions is written down, with what has to be trusted about it.
