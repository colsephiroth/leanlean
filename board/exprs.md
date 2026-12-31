Lean does its most frequent work on expressions in C++.

## Where to start

- **What it is:** `instantiate`, `instantiate1`, `instantiateRev`, `abstractRange`, `Expr.eqv` and `instantiateMVars`, all `@[extern …] opaque` in `Lean/Expr.lean` and near it.
- **What our compiler can do with expressions:** `Tests/NewExprs.lean`.

## Done when

- Each has a version in Lean with the same answer as the C++, compared on many expressions, and that version compiles.
- It's fast enough on large expressions that share parts. A plain version visits the same part again and again.
