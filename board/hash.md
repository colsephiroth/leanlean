A claim about any function that makes a name or an expression names Lean's C as something to trust. With a definition in Lean, that would go away.

## Where to start

- **The C that's trusted today:** `LeanLean/Compiler/LeansC.lean` has a copy of it, seven small functions.
- **What a claim says about it:** "Lean's own names and expressions" in `Snippets/Compiler.md`, and `#trusts Lean.mkApp`.
- **Two ways to go:** write the hash as a Lean function of our own, and prove that the bytes of the C do the same. Then the claim needs just one sentence on trust: that Lean's `mixHash` is that function. Or propose to Lean itself that `mixHash` and `String.hash` get a definition.
- **Start with `mixHash`.** It's nine lines of C on two numbers, and everything in it compiles today.

## Done when

- `mixHash` is an ordinary Lean function here with a proved compiled version, and the claims that needed `trust_mixHash` rest on one plain statement about Lean's own.
- The same for `String.hash`, which goes through the bytes of a string.
- The comparison in `scripts/` still finds the same numbers as Lean's own code.

A change in Lean itself is up to the people who make Lean. So don't open anything there without asking @colsephiroth.
