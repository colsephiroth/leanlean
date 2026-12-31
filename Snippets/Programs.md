# Layer 6: programs, and what they may reach

*A chapter of the design. [README.md](../README.md#the-layers) has the others.*

## A whole program

You write a normal Lean program, and it runs as one. This one plays Conway's Game of Life on the screen:

```lean
def main : IO Unit := do
  let mut board := gun
  for _ in [0:840] do
    IO.print board.show
    IO.sleep 50
    board := board.next

compile_program main with 256 MB
```

- **Math:** let b₀ = gun and bₖ₊₁ = next(bₖ). For k = 0, …, 839, in this order, the program prints show(bₖ) and waits 0.05 seconds.
- **English:** `gun` is a pattern that sends out a new glider every 30 steps. `main.file` is a program file of about 20 kB that does the same as this `main`. There's nothing in it from Lean's runtime or from C: it makes its own boards and strings, and cleans up behind itself. It asks for 256 MB of memory, and uses very little of that. The proof counts every new block as if nobody ever used it again.

The rules are written down the way anybody would tell them:

```lean
abbrev World := Int → Int → Bool

def neighbors (w : World) (r c : Int) : Nat :=
  [w (r - 1) (c - 1), w (r - 1) c, w (r - 1) (c + 1),
   w r       (c - 1),              w r       (c + 1),
   w (r + 1) (c - 1), w (r + 1) c, w (r + 1) (c + 1)].count true

def life (w : World) : World := fun r c =>
  match neighbors w r c with
  | 2 => w r c
  | 3 => true
  | _ => false
```

- **Math:** neighbors(w, r, c) = |{(i, j) ∈ {−1, 0, 1}² ∖ {(0, 0)} : w(r + i, c + j)}|. Then life(w)(r, c) is true if that's 3, it's w(r, c) if that's 2, and else it's false.
- **English:** the world is a plane without an end, and each cell is alive or not. With three neighbors a cell is alive next, with two it stays as it is, and with any other number it's dead.

The program doesn't do it like that, because it would take too long. A row of its board is 64 cells in one number, and `board.next` adds up the neighbors of all 64 at once. `board.show` makes the letters right out of those bits. Both are proved to be the same as the plain way, for every board:

```lean
theorem next_right (b : Board) : b.next.world = life b.world
theorem show_right (b : Board) : b.show = picture (b.rows.length / 2) b.world
```

- **Math:** world(next(b)) = life(world(b)), and show(b) = picture(⌊n / 2⌋, world(b)) for a board b with n rows
- **English:** `b.world` is the whole plane, covered with copies of the board. So whoever leaves on the right comes back in on the left. `picture` says which letter goes where: each letter shows two cells, one above the other.

With that, the promise of the whole file says nothing about how it's done. It's only about the rules and the pictures:

```lean
def film (n : Nat) (w : World) : List Act := (List.range n).flatMap fun k => [.print (picture 22 (Nat.repeat life k w)), .wait 50000000]

theorem main_plays : Plays main.file (film 840 gun.world)
```

- **Math:** film(n, w) = picture(22, w), wait, picture(22, life(w)), wait, …, picture(22, lifeⁿ⁻¹(w)), wait. The theorem says Plays(main.file, film(840, world(gun))).
- **English:** start the file, and it shows the gun, then what the rules make of it, and so on, 840 pictures in all, and waits for at least 50 million nanoseconds after each. Then it quits. The proof covers everything from the first instruction to the last. Only Linux and the chip are left to trust, and that the window on the screen shows a text the way it should.

A program has nobody to go back to, so it needs another promise than a function:

```lean
structure Plays (file : List Byte) (acts : List Act) : Prop where
  starts : ∃ i, loads file = some i
  ends : ∀ i s, loads file = some i → Starts i s → ∃ es code t, process.Shows s (es ++ [.quit code]) t ∧ t.1.over = true ∧
    (code = 0 ∧ seen es = acts.flatMap Act.marks ∧ .refused ∉ es ∨ code = 1 ∧ seen es <+: acts.flatMap Act.marks ∧ .refused ∈ es)
  safe : ∀ i s, loads file = some i → Starts i s → ∃ own, Safe process i.owns i.lent nothing (fun t => t.1.over = true) s own
  stays : ∀ i s, loads file = some i → Starts i s → ∀ u, process.Reaches s u → u.1.over = true ∨ i.lent u.1.core.pc
```

- **Math:** let i = loads(file), and let w be the bytes and the waits of acts, one after the other. For every start s of i and all replies, the program shows some events es, then quit(e), and that's the end. Either e = 0, seen(es) = w and refused ∉ es, or e = 1, seen(es) is the beginning of w and refused ∈ es. The run is Safe, with the memory from the file handed over and the file itself lent, and pc is in the file until the end.
- **English:** it does all of that in this order and leaves 0 behind. If Linux says no on the way, it stops right there and leaves 1. So a 0 means that everything came out, and a program can't make up an error either. That's more than a normal Lean program does: if the disk is full, a program that prints one number leaves 0, and nothing came out. At the start, the registers can have anything in them.

If Linux does stop it in the middle, what came out so far is still right:

```lean
theorem Plays.so_far {file : List Byte} {acts : List Act} (p : Plays file acts) {i : Image} {s u : process.S} (is : loads file = some i) (start : Starts i s) {es : List Event}
    (run : process.Shows s es u) : seen es <+: acts.flatMap Act.marks
```

- **Math:** if start →\* u shows es, then seen(es) is the beginning of the bytes and waits of acts
- **English:** at any moment, what came out is the first part of all that and nothing else.

**What it can do so far:** two kinds of programs. One kind prints a single `Nat` or `UInt64` with `IO.println`, like the one in `Tests/X86/Program.lean` that works out a `gcd`. Its promise is called `Prints`, and that file has 759 bytes. The other kind looks like the one above, with any `first`, `look` and `next` that `compile_def` can make values with, any number of pictures and any time to wait. `main.plays` has a condition then: all the new values have to fit in the memory that the program brings along. What's after `with` says how much that is.

**How it works:** some bytes come first, 126 for a number and 293 for pictures. They set up the stack and the memory for values, call the compiled functions, ask Linux to write until it's all gone, and to wait. These bytes are written by hand, and proved once for all functions. So `compile_program` only has to put the pieces together. The two functions that make text out of a number are in `Decimal.lean`, with a proof that they do what Lean's own `toString` does.

**From a Lean file to the program:** `lake exe leanlean FILE.lean` does all of this from outside of Lean, and writes the file to the disk. Before that, con-leche has to accept everything that the claim rests on. [Further down](#make-a-program-of-your-own) is how.

**How it grows into any `main : IO Unit`:** Lean itself doesn't say what `IO.print` and `IO.sleep` do. Those are pieces of C with no meaning in Lean. So the claim is about what comes out, and says nothing about `main`. The command puts in what everybody knows about them. A bigger program does more such things, with something to work out in between, and what it does next can depend on what Linux said. That's a list of wishes, just like `Asks` for memory. `process`, `loads` and the loop that writes stay as they are, and each new wish needs a line about what Linux does. The words of the command come from the stack that Linux makes, and `Starts` doesn't say so yet.

## Make a program of your own

The compiler is also a program of its own. A Lean file goes in, and a program comes out, with what's proved about it. Say this is `Gcd.lean`:

```lean
import LeanLean.Programs.X86.MakeProgram

def gcd (a b : Nat) : Nat :=
  if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b

compile_def gcd
def main : IO Unit := IO.println (gcd 1071 462)
compile_program main
```

- **Math:** gcd(0, b) = b, gcd(a, 0) = a, gcd(a, b) = gcd(a, b − a) if 0 < a < b, and gcd(a − b, b) if 0 < b ≤ a. The program prints gcd(1071, 462).
- **English:** an ordinary function and an ordinary program, and two lines that say what to compile.

```sh
lake exe leanlean Gcd.lean
./gcd
```

It says that this program prints `toString (gcd 1071 462) ++ "\n"` and quits, if that number fits in a register. If the file has a theorem that says the same without the "if", it goes by that one. The program has 759 bytes. So far it can make [two kinds of programs](#a-whole-program), for x86-64 Linux.

- **Nobody has to trust the Lean file.** It can switch Lean's check off. So con-leche has to accept everything that the claim rests on, with nothing from the file running, and the bytes come out of the proof. The file can also change things on the disk. So the command looks again if con-leche, LeanLean and Lean's library are still the same afterwards. If anything doesn't fit, no program gets written.
- **It says what the claim is really about.** A file can bring its own `toString` or its own `+`, and Lean doesn't show that. So the command has Lean read each text again, with nothing from the file that changes how Lean reads, and Lean has to come back to the same claim. Otherwise it writes out more: `@toString Nat mine (gcd 1071 462)` means that the file has its own way to write a number, called `mine`. If no text works, no program gets written.
- **What a name means that comes from your file is up to the file.** `gcd` could be anything, so the command says which names those are. Look them up there, and look at what they're made of too, because the file can also have its own `+` in there. If a theorem in the file says it without any of these names, like `Prints main.file "21\n"`, there's nothing to look up.
- **But the file runs code.** Lean reads it first, and a Lean file can do anything on your computer while that happens. It can also have Lean say anything, so what comes from there has a `|` in front. So only use files that you would run.
- **It's quicker after `lake build`.** That has con-leche go over LeanLean and Lean's library. As long as those stay the same, only your own proofs are left to check, and the program above takes about 5 seconds. Without it, con-leche goes over everything that the claim rests on, each time, down to Lean's first definitions. That takes half a minute, and 5 to 7 GB of memory. To have it do that anyway, delete `.lake/build/accepted.txt`.
- **The first time takes a few minutes more,** because the compiler has to become a program first, like for Game of Life. That one has about 300 MB.

Game of Life goes the same way: `lake exe leanlean Demo/Program.lean --out life`. The normal build leaves the demo out. The command writes it only once con-leche has accepted everything that its claim rests on. `lake build DemoChecks` has con-leche go over all of its proofs, and everything else with them.

## What a program may reach

This part is a sketch. Nothing in it is built yet, so there's no such command so far:

```
run oldProgram (only := [folder "photos"])
```

- **Math:** reach(oldProgram) ⊆ {photos} ⊆ reach(whoever runs it)
- **English:** it can reach at most what you gave it, and you can't give more than you have.

A function's first line says what it **needs**. The caller decides what it **gets**. So `IO` no longer means the whole computer. It means whatever was handed over.

- **New code:** Lean refuses to build a program that reaches past its limits.
- **Old `IO` code:** our runtime refuses while it runs, and the program gets an error, which `IO` already allows for.
- **Code with no proof at all:** a kernel keeps the permission itself and gives out a capability, a ticket that it checks on every use and can stop honoring.

Memory, devices, files, the network and processor time all work the same way: things you hold, lend, split or hand over.

## With no operating system

Running with no operating system is in scope too, on a Raspberry Pi 4 for example. The first goal there is a small operating system that's made for one thing: compiling Lean. When that comes isn't settled. A Raspberry Pi needs whole programs on Arm first, and compiling Lean there needs a compiler that can do all of Lean. Today a whole program of ours relies on Linux for five things, and each of them needs something else in its place:

- **Getting started:** Linux reads the file, puts the bytes where they belong, and jumps to the first instruction. Without it, that's up to whatever the computer runs first. On a Raspberry Pi 4 that's the maker's own firmware. `loads` and `Starts` would get a version for that.
- **Memory:** Linux hands over a block of zeros, and has set it up as ordinary memory. Without it, the program has to be told which addresses have memory behind them, clear it, and [set it up](Hardware.md#our-arm) by itself.
- **Printing:** Linux takes the bytes. Without it, they go to a device, like a serial port. For that, our chips need [devices](Hardware.md#still-open), and those take the place of `process`.
- **Waiting and quitting:** Linux wakes a program up and ends it. Without it, waiting means looking at the chip's own clock, and quitting means switching the computer off or standing still.
- **Being left alone:** Linux takes the core away now and then, and gives it back with everything as it was. It also stops a program that does something it can't. Without it, nobody interrupts the program as long as it leaves interrupts off, but nobody catches it either. If it needs interrupts, they can do [what a signal does](../TRUST.md#what-a-signal-can-change), and then no box below the stack pointer is safe on any chip. Our own code is ready for that.

Then Linux comes off the list of what you have to trust. The firmware and our description of the devices go on it.

## Still open

Any `main : IO Unit`, files, and memory that grows are on [the board](https://github.com/colsephiroth/leanlean/issues?q=is%3Aissue+is%3Aopen+label%3Apiece). These aren't:

- **Whole programs for Arm Linux.** Today only a program for x86-64 Linux can start, print and wait by itself.
- **Programs for a Mac with one of Apple's own chips,** so that Game of Life runs there too. The code is Arm code again, but macOS differs from Linux in two ways:
  - **A signature:** on those chips, macOS only starts a file that's signed. The signature doesn't need anybody's name in it, so whoever makes the file can add it.
  - **Apple's loader and library:** on those chips, macOS refuses a program that doesn't start through Apple's loader. The loader brings in Apple's library, and only a program that asks the system through that library is promised to keep working. So both join the list of what you have to trust, next to macOS itself.

## Ideas for later

Nothing here is decided or started.

- **A box for code without a proof,** like compiled Rust or C. We'd prove the box once, and whatever runs in it touches only what it was handed. There could be two kinds with the same promise: checks in the code itself, put there by a proved compiler for WebAssembly, and the chip's own virtualization, for finished machine code. The code should run just as it would on a plain computer that has only what it was handed, so it can't tell that there's a box. Time is the hard part, so a clock is one more thing you hand over. And safety must never depend on the code not knowing.
- **Changing a program while it runs, with a live view into it.** Each call to a function that you mark would go through a pointer to its newest version. A patch gets in with a proof that it keeps the promise, and one that really changes the promise waits for a quiet moment. Looking in and patching would each take a permission. This needs [code that was just written](Hardware.md#still-open) to run. The project before this one had a trial of it.
- **One file for every chip.** A program file would hold the code for every chip that we have a target for, and several versions of a function where that pays. When it starts, it picks the versions that should be fastest on the computer it's on. The files would get large, and [what code costs](Compiler.md#what-a-function-costs) could say which versions are worth their place. This is for the far future.
  - **What it needs:** whole programs on more than one kind of chip, to begin with. Then something in front that picks the chip, because a Linux program names one kind of chip in its file, and Linux doesn't start it on another. [Cosmopolitan](https://jart.dev/cosmo3/) puts a small shell script there, so it can be done, but then the shell is one more thing to trust. To pick between versions on one kind of chip, our descriptions have to say which instructions a chip may lack, and how a program finds out.
  - **What could be proved:** every version is proved against the same Lean function, so the answer is the same whatever gets picked. The stack and the new memory can differ, so the claim would give the most that any version takes. It would also say that no version runs on a chip that lacks one of its instructions. We'd still have to trust what the chip says about itself. And which version is fastest has to be measured.
- **A program that compiles itself.** Once everything it takes to compile Lean is written in Lean, and LeanLean can compile all of that, a program file could hold its own source and the compiler. It gets compiled on the computer where it runs, for exactly that chip. That's also a smaller way to have one file for every chip: the compiler is in there once for each kind of chip, and the program only once, as source. This is for the far future too.
  - **What it needs:** LeanLean has to compile Lean and itself first, because the compiler in the file has to be machine code already. What the source uses from Lean's library has to come along. The new code has to get started: the program can write it to a new file and ask Linux to run that, or run it right where it is, and that needs [code that was just written](Hardware.md#still-open). Compiling takes time, so it should keep the result for the next start.
  - **What could be proved:** the compiler makes a proof along with the code, so the program can check that proof and refuse to run anything without one. The checker is in the file as machine code too, with a proof that it does what the checker in Lean does. Going from "the checker said yes" to "so it's true" is the one step that Lean can't prove about itself. There we trust Lean's rules, as we do today. And there's a good test: given its own source, the compiler has to make the very same bytes again.
