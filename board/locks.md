Without this, no value can be shared between threads.

## Where to start

- **What the chip's description knows:** `LeanLean/Machine/X86.lean`, one core that nobody interrupts. It has no instruction that changes a box in one go.
- **What's proved about several programs:** `LeanLean/Machine/Together.lean`: one writer or any number of readers, one step at a time.
- **What makes this large:** real cores don't agree on the order of each other's writes. "Still open" in `Snippets/Safe.md` says what's known about that here, under "Lending to another program that's running".

## What to settle first

Which picture of several cores we go by, like x86-TSO for x86-64. That's something new to trust, so it needs @colsephiroth's word. Bring the choices and what each costs.

## Done when

- `lock cmpxchg` or `xchg` is in the description of x86-64, with a way to compare it with a real chip.
- A small lock, written by hand, has a proof that only one thread is inside at a time.
