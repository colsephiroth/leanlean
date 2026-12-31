Lean's code is full of tasks for other threads. Without threads, each one can be worked out right where it starts, and the answers are the same.

## Where to start

- **How it is today:** a `Task` can come along in a value, and nobody looks into it: `MadeOf (Task α)` in `LeanLean/Machine/Layout.lean` says `.other`.
- **What Lean asks for:** `Task.spawn`, `Task.get`, `Task.map` and `Task.bind`, and in `IO` `asTask`, `mapTask`, `wait` and promises, in `Init/System/IO.lean`. For Lean's logic, `Task.spawn f` is just `f ()` in a box.

## Done when

- The four without `IO` compile, and then the ones in `IO`.
- What to do about a promise that nobody keeps is written down. Without threads, waiting for it would take forever.
