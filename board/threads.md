Only for speed: Lean gives the same answers without it.

## Where to start

- **What values look like when threads share them:** Lean writes a count below 0 in those. Today such a cell isn't `Fine`, so no claim is about it: `LeanLean/Runtime/Alloc/Books.lean` and `LeanLean/Machine/Counts.lean`.
- **What a reference does then:** "The four rules" in `LeanLean/Machine/Doing.lean` leave out references that another thread can get to.

## Done when

- Two tasks run at the same time on two cores and share a list, and nothing gets lost or given back twice. That's proved.
