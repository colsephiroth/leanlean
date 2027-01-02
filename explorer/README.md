# LeanLean in the proof explorer

The [proof explorer](https://github.com/colsephiroth/explorer) makes a page for each function, claim and definition, with what Lean says on the left and what somebody wrote about it on the right, step by step. It works for any Lean project and has a repository of its own. [Its
README](https://github.com/colsephiroth/explorer#how-the-words-look) says how to write the words, and [what gets checked](https://github.com/colsephiroth/explorer#what-gets-checked-and-what-doesnt).

Here is what only LeanLean adds: the definitions and proofs that `compile_def` makes, and the machine code on the page of each function.

```sh
lake build                                          # LeanLean itself
cd explorer
lake exe explorer --project .. --out /tmp/explorer  # then open /tmp/explorer/index.html
lake exe explorer --project .. --only Tests.gcd     # one function, in a few seconds
lake exe explorer --project .. --check              # everything that still needs words
lake exe explorer --project .. --keep               # bring explained.txt up to date
lake exe explorer --project .. --only Tests.gcd --words /tmp/words   # try new words before they go into the code
```

- **`MachineCode.lean`** reads the machine code with its claims and costs out of the build, and `page/` shows it.
- **`../explorer.json`** has our goal and what nobody can prove. **`../explained.txt`** has every function and claim with all its words, as Lean writes it. If one of them says something else and its words don't, the full check stops.
- **The words about machine code** go in the comment of the function, under **Proof**. A command made that proof, so they go by the theorems behind it.

Each change to LeanLean's proofs goes through this [before it's merged](../CONTRIBUTING.md#before-and-after-a-merge).

**A newer explorer:** `lakefile.toml` names the version that we use, so nothing changes here until somebody puts the next one in. Put the new commit there, run `lake update explorer` in this folder, and look at what it says about our words. Both use the same version of Lean.
