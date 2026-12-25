# leanlean

A proved way to get from Lean to machine code. It isn't a new language: you write real Lean functions, prove things about them
the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. leanlean goes straight to
machine code. It's a normal Lean library, so Lean itself hasn't had to change.

**That's the goal. So far, the compiler only knows addition**, and nothing here has run on a real machine.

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
| 3 | `Leanlean/Arm.lean` | an Arm core, with the two instructions needed so far |
| 4 | `Leanlean/Safe.lean` | what Safe means, and two proofs of what it's worth |
| 4 | `Leanlean/Buf.lean` | a block of memory that you own |
| 4 | `Leanlean/Uses.lean` | how often something may be used |
| 4 | `Leanlean/Once.lean` | the use-it-once check |
| 5 | `Leanlean/Call.lean` | what it means that machine code computes a function |
| 5 | `Leanlean/Compile.lean` | the compiler and its proof, which nobody has to read |

`Tests/` tries the definitions out:

- `Functions.lean`: `good`, `bad` and `double`, as normal Lean functions with normal proofs.
- `Compiled.lean`: `double` as machine code, and code that can't pass: garbage, and a wrong answer.
- `Once.lean`: what the use-it-once check lets through, what it refuses, and every way we found to try to get around it.
- `Permissions.lean`: what goes wrong if permissions are defined another way.
- `Toy.lean` and `Safety.lean`: a tiny made-up machine, one program that is safe, and seven that aren't.
- `Gaps.lean`: harmful programs that the first sketch of Safe let through, and what today's version still lets through.
- `Axioms.lean`: stops the build if any proof is unfinished or rests on more than Lean's own three axioms.

## What Safe is worth

Two theorems in `Safe.lean` hold for every safe program, whatever its proof claims that it owns:

- `never_damages`: memory that nobody handed it stays as it was, however long it runs.
- `never_tells`: change the memory that nobody handed it, and it still does the same. So it can't give away what was in there.
  This one is for programs that aren't handed more while they run.

## What to know before relying on it

- Safe believes the description of the hardware. If that says that a step used no memory, Safe can't know better.
- Safe takes `done`, what counts as finished, from whoever makes the claim. With "everything is finished", never getting stuck
  means nothing. For compiled code it's fixed: the core is back at whoever called.
- The description of Arm is trusted too. It covers one core that nobody interrupts, and it doesn't say how long anything takes.
- A program that may be handed memory again later can say by itself that it got it back. `Gaps.lean` shows it. Closing this
  takes a rule about two programs together.
- There's no way yet to be handed memory only for reading.
- The use-it-once check isn't proved. It's there for early, readable errors. The compiler's own proof has to catch whatever it
  misses, and the compiler doesn't know about memory yet.
- The check sees functions that are written in a file. A program that adds functions to Lean behind its back gets past it.
- It sometimes says no when nothing is wrong, like for a `for` loop over a list of blocks. The end of `Tests/Once.lean` has those.
- Lean's own compiler throws away writes through a pointer. These functions are for proofs until there's a compiler for them.

## Check it

```sh
lake build
```

This needs [Lean](https://lean-lang.org/install/) and nothing else. If it finishes, every proof was checked.

To compare the description of Arm with programs that other people wrote, and to run `double` in an emulator:

```sh
pip install unicorn     # the emulator. LLVM's llvm-mc is needed as well
lake env lean --run scripts/Cases.lean | scripts/compare.py
```
