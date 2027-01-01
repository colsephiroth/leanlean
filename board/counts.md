Today a claim says how much stack and new memory a function needs at most. It doesn't say how long it runs.

## Where to start

- **What a cost is today:** the top of `LeanLean/Compiler/Cost.lean`, and "What a function costs" in `Snippets/Compiler.md`. `#cost` says it, and `costs.txt` has it for every function in the tests.
- **Where the steps are:** `Returns` in `LeanLean/Machine/Call.lean` says that the code comes back, and not after how many steps. Its proof goes along a `Path`, in `LeanLean/Machine/Run.lean`, one instruction at a time. A count can go along with it.
- **Reading and writing:** `reads` and `writes` in `LeanLean/Machine/Hardware.lean` say which boxes a step touches.
- **How a formula gets written:** `half.room` is the example for new memory. `compile_def` goes through `half` once more and counts each new cell, turn by turn.
- **The first ones to try:** `gcd` and `total` in `Tests/Functions.lean`, and then `half`, which makes a list.

## What to settle first

Write the claim about `gcd` down, in Lean and in math, and show it in a draft pull request. These are the hard parts:

- **Letting go of a big value takes time for each piece of it.** It happens in one step of the Lean function, and only if nobody else has the value (`LeanLean/Runtime/Alloc/LetGo.lean`). So the limit has to count the pieces of everything that the function might be the last one to have.
- **Finding a free block takes time too.** `Heap` looks through a list of free ones, and how long that is doesn't depend on the input.
- **C that gets called has to state its own limit,** like the number after `stack` in `c_code`. That's somebody's word, and `#cost` has to say so.
- **A function that nobody proved to end has no limit.** Its claim is about the calls that end within `k` turns, so a limit can only go by `k`.
- **A function that gets another function** can't know how long that one takes. For the stack, the claim has a number for that already, `spare`.

A claim that doesn't mention time should say what it says today. `Tests/Before.lean` proves that for the stack.

## Done when

- `gcd`, a loop over an array and a function that makes a list have a proved limit on both chips. `#cost` says it, and `costs.txt` has it.
- Where there's no limit, `#cost` says that, and why.
- A theorem in the tests uses one, like "the time grows no faster than the length of the list".
- The runs in `scripts/` count the instructions too, and none takes more than its limit. A limit that's too small has a proof that it's wrong.
