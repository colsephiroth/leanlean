Rust's standard library is three libraries, and here's what that would mean for us:

- **Core** needs only registers, the stack, and memory that somebody lends it. [Rust's](https://doc.rust-lang.org/core/) knows nothing about a heap, threads or files.
- **Alloc** needs somebody who hands out memory. [Rust's](https://doc.rust-lang.org/alloc/) has lists, strings and shared values. For us that's the heap and the pool, with everything that's in there, also a `Nat` that gets too big for a register.
- **Std** needs a system underneath, for files, printing and the clock. Rust's also hands on what's in the other two, so most programs name only that one. For us, `import LeanLean.Runtime` does this already.

A fourth one, Kit, can come on top of these later, and none of the three depends on it: "Kit: a fourth library, for useful things that Lean doesn't have".

Lean has a library called `Std` too. That's something else: its hash maps need memory, and no system.

## When to do it

Right before "Any main: read, print, and say what went wrong", or together with the first part of it. Most of std gets written there and in "Files and folders", and then it's in its place from the start. Printing doesn't have to wait for this, though. If that can start first, it should.

Files move, and that gets in the way of everybody who has changed one of them. So look at the open pull requests first, and wait for a day without a large one.

## What belongs where today

This is how it was on December 31, 2026. It goes by what the definitions and proofs in `LeanLean/Runtime` really use, and not only by the imports. There are 39 files.

- **Core:** `Loop`, `Same`, `Letters`, `IterWays`, `MoreIters`, and `BigMath` with the steps on a few words at a time. None of them uses anything about a heap or a pool. `BigMath` imports `RowRoom` and needs nothing from it: with `LeanLean.Machine.Layout` in its place, it still builds.
- **Nearly core:** `RowRoom` works on one register, and needs a few small facts like `IsSize` from files that are about the pool. Those facts can move down.
- **Some of each:** in `RowWays`, `goOver` goes through an array and makes nothing, and `mapOver` pushes into a new one. It's the same in `TextWays` and `PieceWays`: `nextFit` only looks, and `pushLetters` makes an array. In `Whole`, `signedDiv` works on registers, and the answer of `intAdd` can be of any size.
- **Alloc:** the rest, from `Heap` and `Pool` to `BigDivide` and `Refs`. `BigText` belongs here too. It uses nothing about a pool, but it makes strings.
- **Std:** nothing yet. `Linux.lean`, `File.lean` and `Program.lean` in `LeanLean/Machine/X86` say what Linux does and what a program promises. That's what a claim means, so they stay in `Machine`.
- **Maybe in none of the three:** `Ends`, `RowMade` and `Doings` are about the compiler's claims and proofs. No other file in `Runtime` uses anything from them.

The finished machine code in `LeanLean/Programs`, like `Rows.lean`, `Heap/` and `Pool/`, stays where it is. `compile_def` makes it, so it has to come after the compiler.

## What an import can't say

`mapOver` imports nothing about a pool, and still it needs one once it's compiled, because it makes an array. Arrays and lists are Lean's own, so no import shows this. The order of the libraries says what the proofs in a file rest on. What the code of a function needs is its level, and "Core, alloc or std: the level of each function, with a proof" is about that. The two belong together: without the levels, the build can't find a function in Core that makes a value.

## What Rust shows

- **Go by what something needs, and not by what it's about.** Rust's `Error` needs no system, and it was in std only [until version 1.81](https://doc.rust-lang.org/core/error/trait.Error.html), from September 2024. The traits for reading and writing are only on their way out of std now. On December 31, 2026, they were [in alloc](https://doc.rust-lang.org/alloc/io/index.html) too, but as an experiment that the stable version of Rust can't use. So for us, what an error is, or cutting what was read into lines, goes in Core or Alloc, also if only files use it at first.
- **One small need holds back everything that's built on it.** Rust's `HashMap` [had to stay in std](https://rust-lang.github.io/rfcs/2480-liballoc.html), because its usual hash starts with random numbers, and those come from the system. If a function needs a system for one step only, that step should be something that it's handed.

## Where to start

- **The order that the build checks:** `libraries` and `fromBelow` in `Checks.lean`. The list goes by the beginning of a name, so `LeanLean.Runtime.Core` works there as it is. `LeanLean.Runtime` itself then belongs to no library on the list, and counts as further up than all of them. Today only `LeanLean.lean` imports it, and that's fine.
- **What gets built:** `lakefile.toml`. `LeanLean.Runtime.*` takes in the folders below it too, so that line has to change.
- **`BigMath` first.** Only its import has to change.
- **What names these files:** the README under "Where everything is", `site/ideas.json`, the chapters in `Snippets`, the texts in `board/`, and comments in the code. `python3 -I site/make.py /tmp/site` finds the ones that the map needs.

It won't make the build any quicker. Nearly all of that time goes into the test files, whichever way the libraries are cut.

## What to settle first

- **Three folders in `LeanLean/Runtime`, or three next to `Machine` and `Compiler`?** We'd take the folders. Then `import LeanLean.Runtime` stays, and gives you all three.
- **Where do the files go that are only for the compiler's proofs?** We'd put them in `LeanLean/Compiler`.
- **May Core have a function that makes a value?** We'd say no, and then the files with some of each get cut in two.
- **When does Std begin?** With the first thing that's in it, going by rule 8 in the README. Before that, a line in the README says what it's for.
- **Names in the code.** Don't make a `namespace LeanLean.Std`: inside of `namespace LeanLean`, `open Std` then opens that one and not Lean's own. And each chip has a `Core` already.

## Done when

- `lakefile.toml` and `libraries` in `Checks.lean` have Core and Alloc in the place of `Runtime`, and Std as soon as there's something in it.
- An import from Core to Alloc stops the build, with the same sentence as today for the other libraries. Try it once, and say so in the pull request.
- No claim says anything else than before, and `costs.txt` is the same.
- `import LeanLean` and `import LeanLean.Runtime` still give you everything.
- The README has a table for each library, and `site/make.py` says that everything fits.
