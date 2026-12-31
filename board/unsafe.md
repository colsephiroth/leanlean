Lean's own code uses a few tricks that its logic knows nothing about, mostly to save time.

## Where to start

- **What they are:** `ptrEq` and `ptrAddrUnsafe` (are these two at the same address?), `unsafeCast`, and functions with `@[implemented_by …]`, where Lean proves things about one version and runs another one.
- **How the compiler goes about it:** it follows what Lean's logic says, so it takes the plain version. `Lean.Meta.Sym.isSameExpr` is one that it says no to today.
- **What makes this large:** for comparing addresses, "the same address" has to mean "the same value" in the claim. That's true in our pool, and somebody has to prove it.

## Done when

- Comparing two values by address first compiles, with a claim that says the same as comparing them the plain way.
- For each of the other tricks, the claim either follows from Lean's logic, or names what it trusts, so that `#trusts` shows it.

It can go in parts, and comparing addresses is the first one.
