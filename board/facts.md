A compiler can leave out work when it knows more about a program. Most of them have to guess that from the code. Here somebody can prove it, and then the compiler can go by it.

## Where to start

These are the questions, and what the compiler does with the answers today:

- **What can this value be?** Within some limits, never 0, or always the same. `isBelow` in `LeanLean/Compiler/Making.lean` finds out if a `Nat` is small enough for a register, from what the function has asked before and from the length of arrays. A number that's written in the code goes inside of the instruction. But on x86-64, `x / y` only goes without its check for 0 if `y` is written there (`Num.sure` in `LeanLean/Compiler/Middle.lean`), and a proof of `y ≠ 0` doesn't help: `part` above has 42 bytes with it and without it.
- **Who else has it?** If nobody does, it can be changed in place, without looking at the count. And if it never leaves the function, it needs no place in the heap. Today the code looks at the count while it runs, and changes the value in place if that's 1.
- **What does the code do besides answering?** If nothing, it can be moved, done once for two places, or skipped. Today an item of an array that's been loaded once isn't loaded again.
- **Which laws hold?** If the order of a sum doesn't matter, several parts of it can be worked out at the same time, with threads or SIMD. Today the compiler swaps some of Lean's own functions for loops that are proved to be the same, like `map_way` in `LeanLean/Runtime/Alloc/RowFill.lean`. That list is ours, and it doesn't follow anybody else's `@[csimp]`.
- **How often does it run?** Nobody can prove that. It's measured, and it only says where the work is worth it. Nothing uses it today.

Swapping in a faster version belongs to this too. You write the clear one, prove that a fast one is equal, and swap it in with Lean's own `@[csimp]`. The same could go for machine code: anyone or anything may suggest faster bytes, and they only get in with a proof. That proof is about what the code does and not how fast it is, so speed still has to be measured.

## What to settle first

- **How somebody hands over a fact.** It should be an ordinary theorem, so that a wrong one can't get in. If it has a condition, the compiler has to prove that at each place where it uses it.
- **Which one comes first.** The counts of instructions can say what a fact saves, so it's better to have "How many instructions run" before this.
- **How to split it.** This is one text for a lot of work. The first fact shows how it goes, and then each question becomes a piece of its own.

## Done when

- Somebody proves a fact in a file of their own, and `compile_def` leaves out work because of it, like the check for 0.
- The claim says the same as before, there's nothing new to trust, and `costs.txt` shows what got smaller.
- A theorem that doesn't fit changes nothing, and nobody gets wrong code from it.
