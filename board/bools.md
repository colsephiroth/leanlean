Code that gets handed over with `{ c with a := 5 }` copies everything else from one cell to the next. For a number, that's a load and a store. For a `Bool`, the compiler asks if it's true, and writes the code after it once for each answer. So each `Bool` doubles the code, the proof and the time.

This is how long `def g (k : Big → Nat) (c : Big) : Nat := k { c with a := 5 }` took on 4 cores on December 31, 2026:

| What's in `Big` | Time |
| --- | --- |
| 2 `Nat`, 1 `Bool` | 9 seconds |
| 2 `Nat`, 2 `Bool` | 16 seconds |
| 2 `Nat`, 3 `Bool` | 34 seconds |

`Meta.withReducible k` didn't finish in 15 minutes. It isn't about references: a function without any has the same.

## Where to start

- **Where it happens:** `loading` in `LeanLean/Compiler/Making.lean`, in the branch for `Bool`. The byte gets a name, `b`, and from there on the `Bool` is `b != 0`. Whoever stores that has to work it out first, and that's a question.
- **What goes well already:** a type that's only a choice between names, like `TransparencyMode`. `Choice.named` in `LeanLean/Machine/Layout.lean` says that a byte is the number of a name, and then the value has a name of its own without any question. And if another function answers with a `Bool`, that one gets a name too.
- **Three ways to go, and nobody has tried them:** something like `Choice.named` for `Bool`. Or a `Bool` that `Ptr.readIn` loads by itself, next to `UInt8`. Or a rule that `(b != 0).toNat` is `b.toNat`, if `b` came from a `Bool`.
- **Look at the others too:** a `Bool` that has a word to itself, as in `List Bool`, is loaded somewhere else. And maybe other kinds of values double the same way.

## Done when

- The time grows evenly with the number of `Bool`s. Say how long 1, 2, 3, 8 and 17 of them take, before and after.
- `Meta.withReducible k` compiles for both chips, for a `k` that was handed over.
- No function in `costs.txt` costs more than before.
