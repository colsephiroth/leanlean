How many instructions run isn't how long it takes. This gives an estimate that's good enough to compare two versions of the same function.

## Where to start

- **The plan:** the README's order of work, number 11. Its steps 3 and 4 are both in here: the caches first, with their sizes as settings, and then the cycles.
- **What a cycle count is made of:** the number of instructions, the longest chain of them where each one waits for the one before, and how many the chip can start at once.
- **Which addresses get read and written:** `loads` and `stores` in `LeanLean/Compiler/Chip.lean`. The caches need them in the order in which they come.
- **What's missing for the chain:** nothing says yet which registers an instruction reads and which ones it sets.
- **Running code step by step:** `CasesLinux.lean`, in `scripts/`, does that with whole programs, in Lean.

## What to settle first

- **The name.** It has to say that it's an estimate, and it never becomes a part of `Cost`, because everything in there is proved. The top of `LeanLean/Compiler/Cost.lean` says so.
- **The simple chip.** Write it down on one page: how many cycles each kind of instruction takes, how many start at once, and the caches. Say for each number where it's from. It gets no secrets from Intel, AMD or Apple, because they don't publish enough for that.
- **What it's an estimate of.** One run with one input is enough to start with.

## Done when

- The model is a file of its own that no claim rests on, and the build checks that.
- It tells apart two versions of a function that run about the same number of instructions, like adding up a table by rows and by columns.
- With other cache sizes in the settings, the estimate changes the way it should.
- `#cost` can show the estimate next to the proved numbers, and nobody can take one for the other.

The README's first test is a plain sum of an array next to one with SIMD. That one needs SIMD instructions in our descriptions first, so it isn't part of this piece.
