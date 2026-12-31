## What the promise says

Take two calls that are the same in everything but the secret: the other arguments, and where the code, the stack and the memory are. Then somebody who watches sees the same in both. At each step, that's:

- **Which instruction runs.** So nothing may jump one way or the other because of the secret.
- **Which addresses it reads and writes,** and not what's in there. So the secret can't be the place in a table.
- **What goes into an instruction whose time can depend on that,** like a division.

The first two are what cryptographers mean by constant time, and [this paper](https://members.loria.fr/VLaporte/files/CSF2018_ConstantTimePreservation.pdf) has it as a definition. The third one is there because chips don't promise the same for every instruction.

How long a key is usually isn't a secret. The claim says what is.

A limit for how many instructions run isn't enough. A function can stay below it and still be quicker for some keys.

## What's proved, and what's believed

- **Proved:** that all of this is true in our description of the chip.
- **New to trust:** for which instructions the time doesn't depend on the numbers in them. A claim rests on that, so it can't come from the hardware database, which no claim may rest on. It goes in the descriptions in `LeanLean/Machine`, and on the list of what you have to trust, `TRUST.md`. Measuring can show that it's wrong, and never that it's right.
- **Not in there at all:** what a chip does early because it guesses what comes next, and how much power it takes. In Apple's M1 and M2, the part that loads things early also follows numbers that look like addresses, and [GoFetch](https://gofetch.fail/) got keys out of constant-time code that way.

## What chips promise

This is what was there on December 31, 2026:

- **Intel** has [a list of instructions](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html). Adding, multiplying, shifting and `cmovne` are on it. Division isn't, and neither is calculating with a decimal point. On newer chips, the list only counts while a mode is on, and the operating system has to switch it on. For chips that don't have the mode, Intel says that we may assume it. A [plan from November 2026](https://cdrdv2-public.intel.com/932747/spec-user-doitm-sup-doitm-x86-intel1-932747-0001-20261112.pdf) lets programs do that by themselves, on chips that will have it, if the operating system allows it. It also says that a shift by 0 may take another time than other shifts. So the list can change.
- **Arm** has a mode for it, [DIT](https://support.arm.com/documentation/ddi0601/2026-09/AArch64-Registers/DIT--Data-Independent-Timing), and a program can switch it on by itself, if the chip has it. While it's on, the time of a load or a store doesn't depend on the value, and the same goes for each instruction where the manual says so. While it's off, Arm promises nothing. We haven't looked up every instruction that we use, so begin with `udiv`.
- **AMD** has [a guide about this](https://docs.amd.com/api/khub/documents/tWeDJc6ue~luJn6X3fJktA/content) from February 2026. It names no instructions and no mode, and we found no other list.
- **WebAssembly** promises nothing about time. A [proposal](https://github.com/WebAssembly/constant-time) for that is inactive, and the engine makes code of its own out of ours. So for WebAssembly, the build has to say no.

## Where to start

- **A proof about two runs:** `never_tells` in `LeanLean/Machine/Safe.lean` says that a program does the same if you change memory that nobody handed it. This one is also about two runs, and `Returns` in `LeanLean/Machine/Call.lean` is only about one. So it's a claim of its own next to that.
- **What a step reads and writes:** `reads` and `writes` in `LeanLean/Machine/Hardware.lean`, and `loads` and `stores` in `LeanLean/Compiler/Chip.lean`.
- **The classic mistake:** `equal` in `Tests/Functions.lean` compares two blocks and stops at the first byte that's different. So the time says how much of a guess was right.
- **Choosing without a jump:** `movne` in `LeanLean/Machine/X86.lean` does that. Today an `if` becomes a jump, and our description of Arm has no instruction like `movne` yet.

## What to settle first

- **What the claim says.** Write it down for `same` above, in Lean and in math, and show it in a draft pull request.
- **Where the proof is made.** We'd do it on the finished machine code: go along the instructions, keep track of what could hold something secret, and stop at a jump, an address or a division that uses it. Then the compiler itself needs no proof about time. The other way is to prove for each step of the compiler that it keeps the promise, as [somebody did for CompCert](https://eprint.iacr.org/2019/926).
- **What can be a secret.** Numbers of a fixed size are the easy part. A `Nat` takes another way once it's too big for a register, and more time the longer it is. Values in the pool are hard too: a function first looks if somebody else has them, and how long it takes to find a free block or to let go of a value depends on what's there. So at first the compiler should say no to those.
- **Where the secret ends.** Whether a guess was right gets told in the end. So somebody has to be able to say that an answer isn't a secret any more, and the claim has to show it.
- **Who switches the mode on,** and who switches it off again. The claim needs it as a condition, like the usual setting for numbers with a decimal point.
- **What about C?** Nobody can prove it there. So either it's somebody's word, and `#trusts` says so, or the compiler says no.

## Done when

- `same` has the promise on x86-64 and on Arm, with a proof.
- `equal` doesn't get it, and neither does a function that looks up a secret place in a table, or one that divides by a secret. The build stops and says which step it is. A theorem shows that the claim about `equal` would be false.
- `#trusts` says what the promise rests on, and `TRUST.md` has what's new to trust.
- A claim without the promise says the same as before.
- If the compiler can pick between versions by then, it never picks one that breaks a promise.
