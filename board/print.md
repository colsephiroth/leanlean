Most of the ordinary programs that we try miss nothing big but this.

## Where to start

- **How far it is:** `LeanLean/Programs/X86/MakeProgram.lean` makes two kinds of programs. Everything else gets "So far I can only make a program that prints one number".
- **What a whole program promises:** `Snippets/Programs.md`, "How it grows into any `main : IO Unit`".
- **What Linux does:** `LeanLean/Machine/X86/Linux.lean` knows how to write, wait and quit. Reading needs a line about what Linux does, and `Starts` has to say where the words of the command are.

## What a program asks of any system

Today a whole program relies on Linux for five things: getting started, memory, printing, waiting and quitting, and being left alone. `Snippets/Programs.md` has them under "With no operating system", with what takes their place there. `Plays` has Linux in it from the first line, because `loads`, `Starts` and `process` are all about Linux. If it goes on like that, the next system needs claims of its own for everything.

So write down what a program asks for by itself, and make Linux one answer to that:

- **What a program does** is said without any system: print this text, wait so long, read a line, stop with this number. `Act` in `Program.lean` is like that already, for printing and waiting.
- **How a system does it** is one file for each: which registers, which numbers, what can go wrong. For Linux that's `Linux.lean` and `File.lean`, with `Wish`, `Reply` and `Event`. That's the part to trust, and it stands in `TRUST.md`.
- **The claim about a program** uses only words of the first kind, and names the system. Then it says the same on a Raspberry Pi without an operating system, and only the system's name is different.

Build only the one for Linux here. The Raspberry Pi comes much later, and it needs whole programs on Arm first.

Rust shows what to avoid. Its std also builds for [WebAssembly without any system](https://doc.rust-lang.org/stable/rustc/platform-support/wasm32-unknown-unknown.html), and there `println!` does nothing and files always give an error. Nobody hears of that before the program runs.

## What to settle first

- **What if a system can't do something?** A computer without an operating system may have no keyboard and no words of a command. We'd have `compile_program` stop, and say what's missing. A program shouldn't find out only when it runs.
- **What if nobody reads any more?** Linux stops a program that writes to another one that's gone, unless the program asks for an error first. Lean's runtime does that. Ours has to do it too, because a failure that can be noticed is an ordinary error here.
- **Is that a list of what each system can do?** For chips we turned such a list down, because one core that can call functions doesn't need it. Systems really do differ in this. So it may be right here, but only with what a program asks for today.
- **Where it goes.** What a claim means is in `LeanLean/Machine`, so that's the place for all of this. The functions that print and read, written in Lean, are the first ones in System: the folder `LeanLean/Runtime/System`, next to `Core` and `Alloc`.

## The library System

It has no files yet, because it starts with the functions that print and read. To begin it:

- **The build:** it gets a library of its own in `lakefile.toml`, after Alloc, and a place in `libraries` in `Checks.lean`, after `LeanLean.Runtime.Alloc`. `LeanLean/Runtime.lean` imports it, so that `import LeanLean.Runtime` still gives everything.
- **Its name in the code:** don't make a `namespace LeanLean.System`. Inside of `namespace LeanLean`, `open System` then opens that one and not Lean's own.
- **What goes in it** goes by what something needs, and not by what it's about. An error, or cutting what was read into lines, needs no system. So that's in Core or Alloc, or in Basics if it's only there to make things easier.
- **One small need holds back everything that's built on it.** Rust's `HashMap` [had to stay in std](https://rust-lang.github.io/rfcs/2480-liballoc.html), because its usual hash starts with random numbers, and those come from the system. If a function needs a system for one step only, that step should be something that it's handed.

## Done when

- `lake exe leanlean` makes a program out of a `main` that prints in a loop, reads a line, looks at its arguments, and ends with an exit code.
- Its claim says what comes out for each input.
- Each new line about Linux is compared with a real one by `compare_linux.py`, with wrong versions that it has to notice, and stands in `TRUST.md`, the list of what you have to trust.
- An import from Core or Alloc to System stops the build. Try it once, and say so in the pull request.
- The words of the claim that say what a program does have nothing of Linux in them. A made-up system in the tests shows it, the way `Tests/OtherCounts.lean` does for a made-up layout: the same `main` gets the same promise there.
