On x86-64, `+`, `-`, `*`, `/`, `sqrt` and comparing compile for a `Float`. On Arm only what looks at the bits does, like `-x` and `x.isNaN`, and what leaves the work to C, like `sin`.

## Where to start

- **See it fail:** `compile_def sum for arm` in `Tests/Arm/Points.lean` stops with an error.
- **The chip:** our description of Arm has no instructions for these yet. It needs ten or so: to copy bits between the two kinds of registers, `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fcmp`, and the ones that turn a whole number into one with a decimal point. `LeanLean/Machine/X86.lean` shows how that looks for x86-64, and `calculated` in there says what comes out. Arm makes other bits for "not a number" than x86-64 does, so it needs one of its own.
- **The setting:** Arm has one too. `RealChip.Points` is the condition on x86-64, and Arm needs the same one.
- **The code:** `LeanLean/Programs/Points.lean` has the little functions for x86-64, with their proofs.

## Done when

- Everything in `Tests/X86/Points.lean` compiles for Arm too.
- The comparison in the emulator agrees on single instructions and on the functions, and so does a real Arm chip.
- `TRUST.md` says what's new to trust: the new instructions, and the condition about the setting.
