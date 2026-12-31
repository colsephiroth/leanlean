Lean looks at the clock to say how long something took, and starts other programs to build things.

## Where to start

- **What Lean asks for:** `Init/System/IO.lean`: `monoMsNow`, `monoNanosNow`, `getRandomBytes`, `getEnv`, `appPath`, and `Process.spawn` with what belongs to it.
- **What Linux does:** `LeanLean/Machine/X86/Linux.lean`. Each of these needs a line there. The clock and random numbers can be answers that nobody knows beforehand, like the `replies` there.
- **What's there without Linux:** nearly every computer has a clock, and not every one can start another program. So keep what a program asks for apart from how Linux does it, as "Any main: read, print, and say what went wrong" says.

## Done when

- `monoNanosNow` compiles first, with a claim that holds for whatever the clock says, as long as it never goes back.
- Then the others, one pull request for each kind.
- Each new line about Linux is compared with a real one by `compare_linux.py`, and stands in `TRUST.md`, the list of what you have to trust.
