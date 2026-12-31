Today a claim about `IO` says what a function answers and not what it did. Code that prints once has the claim about printing twice.

## Where to start

- **The gap, proved:** `Tests/X86/HowOften.lean`. `once_passes_for_twice` is a true theorem, and it shouldn't be one any more when this is done.
- **What's there for references:** `Doing` in `LeanLean/Machine/Doing.lean` is a list of steps, and the claim goes by it. Printing needs the same: a step that says what gets done.
- **What's there for whole programs:** `Act`, `Plays` and `film` in `LeanLean/Machine/X86/Program.lean` already say what a program shows, and in which order.
- **What Linux does:** `Event` and `process` in `LeanLean/Machine/X86/Linux.lean`.
- **The plan so far:** before a function can get something to do that prints or writes, its claim has to say which things got done, how often and in which order.

## What to settle first

How the claim says it. That's a decision about the design and not only about the code: what a step is, what an error leaves done, and how this fits with the four rules for references. Write it down in Lean and in math, and show it in a draft pull request before you build on it.

Leave Linux out of these steps. "Print this text" is a step, and "`rax` is 1 and `rsi` is the address" is how Linux gets asked for it. `Act` says it the first way already, and `Wish` and `Event` the second. "Any main: read, print, and say what went wrong" has the reason: Linux should be only one of the systems that can do the steps.

## Done when

- A function that prints two lines has a claim that says both, in this order.
- `once_passes_for_twice` and `skip_passes_for_again` can't be proved any more, and wrong code of that kind stands in the tests, with a proof that it has no claim.
- `TRUST.md` and `Snippets/Compiler.md` no longer say that this is missing.
