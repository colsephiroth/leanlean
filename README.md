# leanlean

Lean 4 with new abilities. You write real Lean functions, prove things about them the normal way, and those same functions
become machine code that is proved to do exactly what they say.

**That's the goal. So far there are only definitions.** There is no compiler and no use-it-once check yet, and nothing here
runs on a real machine.

## What's here

The files follow the layers of the design. Every definition has its meaning in math and in plain English above it.

| Layer | File | What it says |
| ----- | ---- | ------------ |
| 2 | `Leanlean/Memory.lean` | memory, and pieces of it that you can cut and join |
| 2 | `Leanlean/Permission.lean` | pointers, and the right to use what they point at |
| 3 | `Leanlean/Hardware.lean` | what a machine is, and what it says about its own steps |
| 4 | `Leanlean/Safe.lean` | what Safe means, and two proofs of what it's worth |
| 4 | `Leanlean/Buf.lean` | a block of memory that you own |
| 4 | `Leanlean/Uses.lean` | how often something may be used |
| 5 | `Leanlean/Compiler.lean` | what the compiler will have to prove for each function |

`Tests/` tries the definitions out:

- `Functions.lean`: `good`, `bad` and `double`, as normal Lean functions with normal proofs.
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
