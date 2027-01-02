Functions that calculate with a `Float` compile on x86-64. The claim has a condition then: the chip has its usual setting. Functions that get handed to another one, and whole programs, have claims of their own, and those have no place for that condition yet.

## Where to start

- **See it fail:** compile a function that makes another one, like `def adder (k : Float) : Float → Float := fun x => x + k`, or a `main` that calculates with a `Float`. The errors say "can't calculate with numbers with a decimal point". They're in `Compile.lean` and `Making.lean`, in `LeanLean/Compiler`.
- **Functions that get handed over:** what such a function promises has to hold on a chip with the usual setting, and whoever calls it has to have that setting. `RealChip.Points` in `LeanLean/Machine/X86/Target.lean` is the condition.
- **Whole programs:** there nobody has to promise anything, because Linux starts each program with the usual setting. So that's one more thing in our description of Linux, and the claim about a program can stay as it is.

## Done when

- `xs.forM` with a step that calculates compiles, and a program that reads numbers, calculates and prints them.
- `TRUST.md` says that Linux starts a program with the usual setting.
