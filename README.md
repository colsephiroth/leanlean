# leanlean

Lean 4 with new abilities. You write real Lean functions, prove things about them the normal way, and those same functions
become machine code that is proved to do exactly what they say.

**That's the goal. So far, the compiler only knows addition.** There is no use-it-once check yet, and nothing here has run on
a real machine.

```lean
def double (x : UInt64) : UInt64 := x + x

compile_def double

#check double.compiled   -- (x : UInt64) : Returns double.code x (double x)
```

`double.code` is 8 bytes of Arm machine code. `double.compiled` is the proof that calling them with `x` always comes back with
`double x`, and is Safe. To read what that promises, read `Leanlean/Call.lean`.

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
| 5 | `Leanlean/Call.lean` | what it means that machine code computes a function |
| 5 | `Leanlean/Compile.lean` | the compiler and its proof, which nobody has to read |

`Tests/` tries the definitions out:

- `Functions.lean`: `good`, `bad` and `double`, as normal Lean functions with normal proofs.
- `Compiled.lean`: `double` as machine code, and code that can't pass: garbage, and a wrong answer.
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
- `bad` in `Tests/Functions.lean` should be refused, and isn't yet.
- Somebody who wants to can make up a permission. `Tests/Permissions.lean` shows how.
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
