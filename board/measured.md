A model is only worth something if real chips agree with it about which version is faster.

## Where to start

- **How compiled functions run on a real chip today:** `Tests/X86/Called.lean` and `Tests/Arm/Called.lean` say which ones, and the programs in `scripts/` that compare them with Lean call each one at full speed.
- **What was measured before:** "How fast it is", under "Making values and cleaning up" in `Snippets/Compiler.md`. That's by the clock, on one server.
- **How to count cycles:** Linux has `perf` for it. Many computers in the cloud don't let a program count them, so try `perf stat -e cycles,instructions true` first.

## What to settle first

- **What counts as good.** Decide that before you measure anything: for how many pairs of versions the model has to pick the faster one. It doesn't have to get the cycles themselves right.
- **How to measure:** the same input many times on one core, once with everything in the cache and once with nothing there. The answer is the one in the middle, together with how far the others are from it.
- **Which chips:** at least one from Intel or AMD, and an Arm chip, both from the hardware database. An emulator says nothing about this.

## Done when

- One command shows for each function what's proved, what the model says and what the chip took, with the name of the chip.
- The number of instructions that the chip counted is never above the proved limit.
- The pairs where the model picked the wrong one are written down, with why if somebody knows.
- No build stops because of a measurement. They change from run to run.
