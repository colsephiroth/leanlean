# leanlean

A proved way to get from Lean to machine code. It isn't a new language: you write real Lean functions, prove things about them
the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. leanlean goes straight to
machine code. It's a normal Lean library, so Lean itself hasn't had to change.

**That's the goal. So far, the compiler only knows addition, and loading and storing single bytes at known places**, for functions with one
argument. The machine code is for 64-bit Arm, and nothing here has run on a real machine.

Everything here has one of three jobs:

- **State the proof:** describe memory and the chip, and say what Safe means.
- **Do the compiling:** the compiler and its proof, and later Lean's runtime.
- **Control memory yourself:** `Buf`, permissions and the use-it-once check. This is the one real addition to Lean. Ordinary
  programs don't need it, but a runtime or a driver written in Lean does.

Something belongs here if the compiler needs it to be correct, or if we need it to write low-level code in Lean.

## What it looks like

```lean
def double (x : UInt64) : UInt64 := x + x

compile_def double

#check double.compiled   -- (x : UInt64) : Returns double.code x (double x)
```

`double.code` is 8 bytes of Arm machine code. `double.compiled` is the proof that calling them with `x` always comes back with
`double x`, and is Safe. To read what that promises, read `Leanlean/Call.lean`.

The same goes for a function that changes memory:

```lean
def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

compile_def good

#check good.compiled   -- (b : Buf) (h : 0 < b.size) : Returns good.code b (good b h)
```

That's 12 bytes: put 7 in a register, store it where the block starts, and go back. The proof says that they always come back with
`good b`, and that no byte outside the block changes.

A function that only looks doesn't need to own the memory. Lean's own `@&` marks an argument that's only lent:

```lean
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

compile_def first

#check first.compiled   -- (b : Buf) (h : 0 < b.size) : Returns first.code (Lent.mk b) (first b h)
```

`Lent.mk b` is what `@&` means once a program runs. The proof says that nothing in memory changes, and that the code never writes to the
block, not even the byte that's there already. Any number of readers may share a block, and nobody writes there until they're done.
`side_by_side` in `Together.lean` proves what that's worth: programs that keep to it can run at once, in any order, and each does just what it
would do alone.

Memory that you own can be used only once, and Lean finds a second use by itself:

```lean
def bad (b : Buf) (h : 0 < b.size) : Buf × Buf := (b.set 0 7, b)
-- error: `b` is used twice.
-- It was already used up on this line. There's only one: a `Buf` may not be copied.
```

It also works out what a function needs of the things it's given. Nobody has to write that down, so Lean's own functions work on
memory you own, wherever they can:

```lean
#needs List.reverse     -- works for anything.
#needs List.head?       -- works if α may be forgotten.
#needs List.replicate   -- works if α may be copied and forgotten.
```

## What's here

The files follow the layers of the design. Every definition has its meaning in math and in plain English above it.

| Layer | File | What it says |
| ----- | ---- | ------------ |
| 2 | `Leanlean/Memory.lean` | memory, and pieces of it that you can cut and join |
| 2 | `Leanlean/Permission.lean` | pointers, and the right to use what they point at |
| 3 | `Leanlean/Hardware.lean` | what a machine is, and what it says about its own steps |
| 3 | `Leanlean/Arm.lean` | an Arm core, with the five instructions needed so far |
| 4 | `Leanlean/Safe.lean` | what Safe means, and three proofs of what it's worth |
| 4 | `Leanlean/Together.lean` | many programs at once: one writer or any number of readers |
| 4 | `Leanlean/Buf.lean` | a block of memory that you own |
| 4 | `Leanlean/Uses.lean` | how often something may be used |
| 4 | `Leanlean/Once.lean` | the use-it-once check |
| 5 | `Leanlean/Call.lean` | what it means that machine code computes a function |
| 5 | `Leanlean/Account.lean` | part of the compiler's proof: what permissions say about memory |
| 5 | `Leanlean/Straight.lean` | part of the compiler's proof: running code that goes straight on |
| 5 | `Leanlean/Compile.lean` | the compiler and the rest of its proof |

Nobody has to read the last three to know what the compiler promises.

`Arm.lean`, `Call.lean` and `Straight.lean` are about Arm only. So is the middle of `Compile.lean`: which registers and instructions it picks, and
the proof about them. The other files work for any chip.

`Tests/` tries the definitions out:

- `Functions.lean`: `good`, `bad` and `double`, as normal Lean functions with normal proofs.
- `Compiled.lean`: `double`, `good` and a few others as machine code, and what the compiler says no to.
- `Lending.lean`: functions that look at memory they were lent, many readers at once, and every way we found to misuse a loan.
- `Cheats.lean`: wrong and harmful machine code that can't pass for `good`, and functions that cheat with their memory.
- `Once.lean`: what the use-it-once check lets through, what it refuses, and every way we found to try to get around it.
- `Permissions.lean`: what goes wrong if permissions are defined another way.
- `Toy.lean` and `Safety.lean`: a tiny made-up machine, a few programs that are safe, and eleven that aren't.
- `Gaps.lean`: harmful programs that the first sketch of Safe let through, and what today's version still lets through.
- `Axioms.lean`: stops the build if any proof is unfinished or rests on more than Lean's own three axioms.

## What Safe is worth

Three theorems in `Safe.lean` hold for every safe program, whatever its proof claims that it owns:

- `never_damages`: memory that nobody handed it stays as it was, however long it runs. That goes for memory that it was only lent, its own
  code included.
- `never_writes`: it never writes there either, not even the same byte again.
- `never_tells`: change the memory that nobody handed or lent it, and it still does the same. So it can't give away what was in there.
  This one is for programs that aren't handed more while they run.

## What to know before relying on it

- Safe believes the description of the hardware. That says which boxes a step reads and writes to. Safe checks by itself that nothing else
  changes and that nothing else matters. But a step that reads something and ignores it, or stores the byte that was there already, is
  something that it knows only from the description.
- Safe takes `done`, what counts as finished, from whoever makes the claim. With "everything is finished", never getting stuck
  means nothing. For compiled code it's fixed: the core is back at whoever called.
- The description of Arm is trusted too. It covers one core that nobody interrupts, and it doesn't say how long anything takes. It
  takes every address for plain memory.
- What a `Buf` is in a running program (its length in one register, its address in the next, and its bytes in memory) is part of the
  claim. That's `Passed Buf` in `Buf.lean`.
- Nothing makes a `Buf` yet. Whoever calls the code has to bring one.
- A program that may be handed memory again later can say by itself that it got it back. `Gaps.lean` shows it. Closing this
  takes a rule about two programs together.
- A loan lasts for as long as the function runs. There's no way yet to say that a program is lent something halfway, or lends something to
  another program that's running.
- `side_by_side` lets the programs take turns, one step at a time. Real cores are looser than that about the order in which others see their
  writes. That can't matter while nobody looks at what somebody else writes, but the last step of that argument isn't proved here.
- A `UInt8` takes up a whole register, with zeros in front. Not every C compiler makes sure of the zeros when it passes one.
- The use-it-once check isn't proved. It's there for early, readable errors. The compiler doesn't rely on it: it keeps its
  own account of every permission, and that account is proved right.
- The check sees functions that are written in a file. A program that adds functions to Lean behind its back gets past it.
- It sometimes says no when nothing is wrong, like for a `for` loop over a list of blocks, or one that only looks at a block that's lent. The
  ends of `Tests/Once.lean` and `Tests/Lending.lean` have those.
- Lean's own compiler throws away writes through a pointer. Only `compile_def` turns those into code that writes.

## Check it

```sh
lake build
```

This needs [Lean](https://lean-lang.org/install/) and nothing else. If it finishes, every proof was checked.

To compare the description of Arm with programs that other people wrote, and to run the compiled code in an emulator:

```sh
sudo apt install qemu-user llvm     # the emulator, and llvm-mc
lake env lean --run scripts/Cases.lean | scripts/compare.py
```
