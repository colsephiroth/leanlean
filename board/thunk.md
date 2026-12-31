Lean uses `Thunk` for messages and other things that hardly anybody asks for.

## Where to start

- **See it fail:** compile `def lazy (x : Nat) : Thunk Nat := Thunk.mk fun _ => x + 1`.
- **How it is today:** a `Thunk` can come along in a value, and nobody looks into it: `MadeOf (Thunk α)` in `LeanLean/Machine/Layout.lean` says `.other`.
- **In a file of its own:** `ownWay` in `LeanLean/Compiler/Describe.lean` lists the types that don't go the ordinary way.
- **The simple version:** a `Thunk` is a function that gets called each time. The answer is the same, and it takes longer. Keeping the answer means writing into a cell that others may hold too, as with references.

## Done when

- Making one, `get` and `map` compile, and the answer is kept.
- `Corpus/programs/compile/lazylist.lean.txt` and `thunk.lean.txt` get past their errors about `Thunk`.
