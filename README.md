# LeanLean

**LeanLean is a proved way to get from Lean to machine code.** It isn't a new language. You write real Lean functions, prove things about them the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. LeanLean goes straight to machine code. It's a normal Lean library, so Lean itself hasn't had to change. The first big test is compiling Lean itself, for ordinary 64-bit Linux PCs and servers.

Everything made with Claude Duet.

Everything here has one of three jobs:

- **State the proof:** describe memory and the chip, and say what Safe means.
- **Do the compiling:** the compiler and its proof, then Lean's runtime.
- **Control memory yourself:** `Buf`, permissions and the use-it-once check. This is the one real addition to Lean. Ordinary programs don't need it, but a runtime or a driver written in Lean does.

Something belongs here if the compiler needs it to be correct, or if we need it to write low-level code in Lean.

**What "proved" means here:** each compiled function comes with a theorem about its exact bytes. Lean's own checker has accepted the proof, and for everything in here con-leche has too. The theorem says that a call always comes back with the answer that the Lean function gives, and that it changes no memory that isn't its own. Three things to know about that:

- **The command isn't proved.** `compile_def` makes the bytes and the proof together. If it gets something wrong, the proof doesn't check, and you get an error and no code. So nobody has to trust the command.
- **Memory can run out.** A function that needs new memory, like one that makes a list, can also answer that there wasn't enough. Its theorem says when that can happen, and how much stack a call needs.
- **It's about a description.** The theorem is about the chip as we wrote it down. [What you have to trust](#what-you-have-to-trust) has the whole list.

**How far it is:** Lean has checked everything in layers 2 to 5.

- **Functions:** they can choose, loop, take several arguments, call each other back and forth, call small C functions, ask for new memory, calculate, and work with bits, lists, arrays, strings, functions and types of your own. [What it can compile](Snippets/Compiler.md#what-it-can-compile) has the limits. Much of ordinary Lean still gets an error.
- **Programs that other people wrote:** [Count.md](Corpus/Count.md) says how many of 181 compile whole, and what stops the others.
- **Lean itself:** [one whole part of it](Snippets/Compiler.md#a-whole-part-of-lean) compiles as it is, with a proof: the algebra behind `grind`, which is 36 functions.
- **Where they run:** normal Lean programs on x86-64 Linux can call the ones that work with plain numbers, and many that only look at lists, arrays and strings. For blocks of memory they need a bit of C in between. The ones that make lists and other values run only inside our own whole programs so far. Everything compiles for 64-bit Arm too, each function with its proof. That code has run on a real Arm chip, but normal Lean programs can't call it yet.
- **Whole programs:** two kinds work, on x86-64 Linux, with nothing in them from Lean's runtime or from C. One prints a number, and the other shows one picture after the other. That one [plays Game of Life](Snippets/Programs.md#a-whole-program). The rest of layer 6 is still a sketch.

![Game of Life: a pattern in the top left corner sends out gliders, one after the other](site/life.gif)

*That's the program. It's an ordinary Lean `main`, compiled to a file of about 20 kB, with a proof that every cell in every picture is the way the rules say. The video is drawn from what it printed.*

This file is the design, together with the chapters in `Snippets/`, one for [each layer](#the-layers). They show the Lean with its math and its plain English. Apart from the sketch in layer 6, every piece of Lean in them also stands in the code. A check on GitHub compares them once a day, and opens an issue if something doesn't match.

## What it looks like

```lean
import LeanLean
import LeanLean.Programs.X86.Native
open LeanLean

@[grind] def double (x : UInt64) : UInt64 := x.wrappingAdd x
theorem double_eq (x : UInt64) : double x = 2 * x := by grind

compile_def double
use_compiled double
```

- **Math:** double(x) = (x + x) mod 2⁶⁴, and for every x that's 2x mod 2⁶⁴. Then double.native = double, and double.native runs double.code.
- **English:** the first two lines are a normal function and a normal proof. `x.wrappingAdd x` is the same as `x + x`, but it [says](Snippets/Safe.md#no-made-up-answers) that a number that gets too big starts again at 0. `compile_def` makes the machine code and its proof. After `use_compiled`, every compiled Lean program that says `double` runs the proved bytes.

`double.code` is 7 bytes of x86-64 machine code, and `double.compiled` is the proof about them:

```lean
#check double.compiled   -- (x : UInt64) : Returns linux double.code x (double x)
```

- **Math:** for every x, calling double.code with x always comes back, with double(x)
- **English:** the bytes do what the Lean function does, and they're Safe. [Layer 5](Snippets/Compiler.md) says what `Returns` promises, word for word.

The chapter about [layer 5](Snippets/Compiler.md) calls such a theorem `f_compiled`. Those stand in `Tests/`, and each one is `f.compiled` under another name.

`use_compiled` only works if the proof is there, and Lean's proof checker has to agree that it's about the very bytes that will run. The proof can also be one of your own. It uses Lean's own `@[extern]` and `@[csimp]`, and so far it's for functions on `UInt64`, `UInt8`, `Bool`, and [lists and types of your own](Snippets/Compiler.md#lists-and-types-of-your-own) that are marked `@&`. It works in programs that are compiled: `#eval` can't run a function after that. The program has to be for x86-64 Linux. If somebody builds it for Windows, a Mac or an Arm chip, the C compiler stops and says why. For Arm, `compile_def double for arm` makes `double.arm.code` and `double.arm.compiled`. There's no `use_compiled` for Arm yet.

## Help build it

The [board](https://github.com/colsephiroth/leanlean/issues?q=is%3Aissue+is%3Aopen+label%3Apiece) has what's still to build, one issue for each piece, and some are good ones to start with. [CONTRIBUTING.md](CONTRIBUTING.md) says how to claim one and what a pull request needs. It's written so that your Claude can go by it.

## Build it

```sh
lake build
```

This needs [Lean](https://lean-lang.org/install/), and the first time `curl` and `gzip`, to download [con-leche](https://github.com/leanprover/con-leche), the proof checker that the build ends with (9 MB). It also needs `sha256sum` or `shasum`, to see that it's the right one. The C compiler for `c_code` comes with Lean. If it finishes, con-leche has accepted every proof in every file, and none of them is unfinished or rests on more than Lean's own three axioms. We do that on a computer of our own before a change goes into `main`, and run the compiled code there too, with the commands below.

**What it takes:** `main` gets built on Linux, on Intel and AMD chips and on 64-bit Arm. We haven't tried a Mac or Windows yet. If you only want to see something run, [the demo](#play-the-demo) is the quick way. Measured on December 31, 2026, and the demo on December 30, on a cloud computer with 4 cores (an Intel Xeon at 2.1 GHz), starting from nothing. With 8 threads, everything takes about 20 minutes. It grows with the code:

| | Time | Most memory at once | On the disk |
| --- | --- | --- | --- |
| the demo, with the compiler and what else it needs | 7 minutes | 3 GB | 1.1 GB |
| `lake build`, everything, with con-leche going over every proof at the end | 40 to 50 minutes | 9 to 11 GB | 6 GB |

Lean itself comes on top: 660 MB to download, and 3.4 GB on the disk. After the first time, a build only does again what has changed. If the memory is too small, `LEAN_NUM_THREADS=2 lake build` can help. It works on fewer files at the same time, and takes longer.

GitHub could check all of it again, but since December 31, 2026 that's switched off, and our own checks are the ones that count. It goes for the daily checks too: of the demo, of the Lean in this file and the chapters, and of the ordinary programs. Only the small job that answers people on the [board](CONTRIBUTING.md#claim-a-piece) runs there. The files for the others are still in `.github/workflows`. Somebody can switch one on again under Actions, and then:

- **`main`:** Actions > Check the proofs and run the code > Run workflow, and the same for Run the code on Arm. That builds everything from nothing, runs the compiled code on a real chip of each kind, and then another computer goes over every proof, one where none of our files has ever run. If `main` doesn't pass, an issue called "Main doesn't pass its check" opens by itself, and closes once it passes again.
- **A pull request:** give it a label, like `check on GitHub`.

So for most versions of `main`, it's our word that `lake build` passed. The [site](https://leanlean.fillinger.xyz) shows only proofs from a version of `main` that passed, on GitHub or on a computer of our own, and says which version that is. On your own computer, `lake build` tells you for the version you have.

### Before and after a merge

Whoever merges a pull request does both parts, on a computer of our own. The checks on GitHub are switched off, so don't start them, and don't wait for them.

**Before:** put the newest `main` into the pull request. Then these have to pass:

- **Always:** `lake build`. It goes over every proof.
- **If the compiler, a description of a chip or a compiled function changes:** [the comparisons](#run-and-compare-the-compiled-code) for x86-64 and Arm, and `python3 -I scripts/corpus/corpus.py check` for the ordinary programs.
- **If the compiler as a program changes, or what makes whole programs:** `lake exe leanlean Demo/Program.lean --out /tmp/life`, then `/tmp/life > /tmp/film.txt`, and `gunzip -c site/film.txt.gz | cmp - /tmp/film.txt`. It has to show the same as the recording on the site.
- **If this file, a chapter in `Snippets` or Lean that they show changes:** the snippets check, at the top of `scripts/Snippets.lean`.
- **If a proof, a function or the words next to them change:** `lake exe explorer --project ..` in the folder `explorer`. It stops if the words [no longer fit](explorer/README.md#what-gets-checked-and-what-doesnt).
- **If the site or its map changes:** `python3 -I site/make.py /tmp/site`.

**After:** if any Lean or anything on the site has changed, put the new version online. The site doesn't change by itself after a merge, because GitHub's job for that is off too. This does it, from a clean copy of the newest `main`:

```sh
python3 -I site/put.py
```

It runs `lake build` first, and nothing goes online if that doesn't pass. When several merges come close together, once after the last one is enough.

### Play the demo

To make [a program that's all ours](Snippets/Programs.md#a-whole-program), and run it, on Linux with an Intel or AMD chip. This doesn't need `lake build` first:

```sh
lake exe leanlean Demo/Program.lean --out life
./life
```

That's Game of Life, in the folder `Demo`. The normal build leaves it out. GitHub builds it, checks its proofs and runs it when one of its own files changes, and once a day if anything else has. So a change to the compiler can break it, and then this badge turns red and an issue says so, usually within a day:

[![Check the demo](https://github.com/colsephiroth/leanlean/actions/workflows/demo.yml/badge.svg?branch=main)](https://github.com/colsephiroth/leanlean/actions/workflows/demo.yml)

The command doesn't write the program before con-leche has accepted everything that the demo's claim rests on. `lake build DemoChecks` has con-leche go over all of the demo's proofs, and everything else with them.

It plays for 42 seconds, in a window with at least 64 letters in a line and 23 lines. That's for Linux itself. On Windows, WSL has a real Linux in it, so it should work there. Nobody has tried that yet.

### Make a program of your own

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

It says that this program prints `toString (gcd 1071 462) ++ "\n"` and quits, if that number fits in a register. If the file has a theorem that says the same without the "if", it goes by that one. The program has 759 bytes. So far it can make [two kinds of programs](Snippets/Programs.md#a-whole-program), for x86-64 Linux.

- **Nobody has to trust the Lean file.** It can switch Lean's check off, and it can change how Lean shows things. So con-leche has to accept everything that the claim rests on, with nothing from the file running, and the bytes come out of the proof. The file can also change things on the disk. So the command looks again if con-leche, LeanLean and Lean's library are still the same afterwards. If anything doesn't fit, no program gets written.
- **But the file runs code.** Lean reads it first, and a Lean file can do anything on your computer while that happens. So only use files that you would run.
- **It's quicker after `lake build`.** That has con-leche go over LeanLean and Lean's library, and as long as those stay the same, only your own proofs are left to check. The program above takes 4 seconds then. Without it, con-leche goes over everything that the claim rests on, each time, down to Lean's first definitions. That takes half a minute, and 5 GB of memory. To have it do that anyway, delete `.lake/build/accepted.txt`.
- **The first time takes a few minutes more,** because the compiler has to become a program first, like for the demo above. That one has about 300 MB.

### Run and compare the compiled code

To run the compiled code on your own computer, from a normal Lean program (Linux, on an Intel or AMD chip):

```sh
lake exe native
```

To compare the description of x86-64 with the chip of your own computer, one instruction at a time, and to try the compiled code with everything around it checked. Every function in `Tests/` that has code for x86-64 runs, except for the ones that `Tests/Claims.lean` gives a reason for:

```sh
sudo apt install llvm python3       # llvm-mc reads the same bytes, to see if it agrees
lake env lean --run scripts/chips/CasesX86.lean | scripts/chips/compare_x86.py
```

To compare the description of Linux with the Linux of your own computer, and to run the whole programs one instruction at a time next to what Lean says:

```sh
sudo apt install binutils python3   # readelf reads the same files, to see if it agrees
lake env lean --run scripts/chips/CasesLinux.lean | scripts/chips/compare_linux.py
```

And the same for the Arm chip. On an Arm computer with Linux, this uses its own chip, and anywhere else an emulator:

```sh
sudo apt install llvm python3       # and qemu-user for the emulator
lake env lean --run scripts/chips/CasesArm.lean | scripts/chips/compare_arm.py
```

And the same for WebAssembly, which has no chip of its own. This asks every engine that your computer has: Chrome's, also the one in Node, Firefox's, and Safari's, which Linux has as `jsc`:

```sh
sudo apt install llvm python3 nodejs libjavascriptcoregtk-bin
lake env lean --run scripts/chips/CasesWasm.lean | scripts/chips/compare_wasm.py
```

To try ordinary Lean programs that other people wrote, and to compare their answers with the ones from Lean's own compiler. [Corpus](Corpus/README.md) says how that works, and [Count.md](Corpus/Count.md) how many of them compile today:

```sh
python3 -I scripts/corpus/corpus.py build
python3 -I scripts/corpus/corpus.py check
```

To read the claims and their proofs step by step, each next to its explanation and its machine code. [explorer](explorer/README.md) says how that works:

```sh
cd explorer
lake exe explorer --project .. --out /tmp/explorer   # then open /tmp/explorer/index.html
```

## The rules

1. **Every Lean program is a LeanLean program.** If Lean already has a way to do something, we use Lean's way. We only add what Lean can't do.
2. **A LeanLean function is a real Lean function.** It is not a separate language that looks like Lean.
3. **Lean itself stays as it is.** We add pieces that are hard to use wrongly and make proofs easier: commands, tactics, proofs and warnings. Nothing changes what Lean's own code means. If something matters for correctness and would need that, it becomes a lint where that's possible. Otherwise it waits for a stricter subset of Lean, or for a language of its own.
4. **Safe is the floor.** If it builds, it's safe. Nobody has to remember to ask for it.
5. **A program reaches only what it's handed.** The default is nothing. Whoever starts it decides, and can't hand over more than they have.
6. **What a function needs and promises is in its first line.** A person or an agent can read one line and know.
7. **Build up from the smallest parts.** Prove the smallest things, build the next layer from them, and repeat. A layer never looks past the one below it.
8. **Add things when a real program needs them.** We don't collect properties.
9. **A failure that can be noticed is an ordinary error.** Running out of memory, a disk that can't read and a device that's gone all give an error that the program can handle, and then it carries on.
10. **No made-up answers unless the name says so.** `wrappingAdd` may start again at 0, because it says that it does. A plain `+` means that the answer fits. The lint watches over this, and each project decides if it warns or stops the build. The compiler does [what Lean does](Snippets/Compiler.md#when-something-is-missing).

## The layers

| Layer | What it is | Built on |
| --- | --- | --- |
| 1. Lean | Lean's own logic, and con-leche, which checks the proofs | nothing |
| 2. [Memory and permissions](Snippets/Memory.md) | Bytes, and who may use which of them | 1 |
| 3. [Hardware](Snippets/Hardware.md) | Each kind describes itself: a core, a GPU, an AI chip | 2 |
| 4. [Safe](Snippets/Safe.md) | Pieces that can't be used wrongly, such as `Buf` | 2 and 3 |
| 5. [The compiler](Snippets/Compiler.md) | Turns a Lean function into machine code, with a proof | 3 and 4 |
| 6. [Programs](Snippets/Programs.md) | Lean's runtime first, then Lean itself, then anything | 4 and 5 |

Lean isn't told about computers anywhere. Layers 2 and 3 are where we describe them. Each of the layers from 2 to 6 has a chapter with its definitions, their math and what they mean.

## What you have to trust

1. **Lean's logic and con-leche.** The build stops if any proof rests on more than Lean's own three axioms. It ends with [con-leche](https://github.com/leanprover/con-leche), a proof checker from the people who make Lean, and only its yes counts. Lean's own checker looks at each proof too, while Lean builds the file, so a wrong one shows at its line. But a file can switch that off, and then only con-leche looks at it.
   - **What's proved about con-leche:** if it says yes to a file and to every file under it, then for each of those files there's a world of sets in which every theorem in it is true. So none of them proves `False`. That's [`main_modular`](https://github.com/leanprover/con-leche/blob/61dd3abd7ed891256ca75f5033a3653f2f3d0179/ConLeche/MainTheorem.lean#L119), and it needs a yes to every file of Lean's own library too, so the build asks for those as well.
   - **What that takes for granted:** a set theory that's stronger than Lean, because Lean can't prove that about itself. And it was Lean's own checker that said yes to the proof about con-leche, so that one still has to be right about this. We haven't checked that proof ourselves.
   - **What it leaves out:** con-leche is a Lean program, so Lean's compiler and runtime have to run it as it's written, with its big numbers too. Nobody has proved that it reads Lean's files the way Lean does. They've only compared the two. The files also mustn't change while it goes through them.
   - **What's ours:** `Checks.lean` starts con-leche on each file and keeps a list of the ones that it accepted. `ConLeche.lean` says which con-leche that is. It comes from the release of Lean 4.38.0-rc2, and the build takes it only if its SHA-256 is the right one. The con-leche that comes with Lean 4.37 can't read what Lean 4.37 builds.
2. **Our description of the chip.** No proof can show that it matches the metal, and Intel and AMD publish no precise model to check against.
   - It covers one core that nobody interrupts, says nothing about time, and takes every address for plain memory. So whoever calls the code has to hand over only addresses where there's really memory. Safe code never touches any others.
   - It says which boxes a step reads and writes. Safe checks by itself that nothing else changes and that nothing else matters. A step that reads something and ignores it, or stores the byte that was there already, is something that Safe knows only from the description.
   - We compare it with real chips. So far 131,088 single instructions matched an Intel Xeon, with every choice of registers, and LLVM reads the same bytes the same way. Where the manual says that a flag could be anything, the description has to say so too, and no chip can tell. On Arm, 11,200 single instructions matched a Neoverse N2, and nearly the same ones a Neoverse V3, and LLVM agrees there too. Both also refused every load and store with a stack pointer that wasn't a multiple of 16, and a division that has no answer gets refused on x86-64. GitHub decides which chip a run gets, and the run names it.
   - What comes out of a calculation with a decimal point is what Lean's own `Float.Model` says, and the comparison is with that. It depends on a setting of the chip, so those instructions have a meaning only with the usual one. We try five other settings too, and with each of them the chip does something else. The chip also writes down in the same register what happened in a calculation, and our description leaves that out, because none of our instructions looks at it.
   - The comparison gets tested too, with descriptions that are wrong on purpose: 1,111 for x86-64, 460 for Arm and 53 for Linux. Each one has a mistake that somebody could make, and the real thing has to disagree with it. That still says nothing about a mistake that only shows for a few numbers that nobody tried. And on x86-64, an address from 2⁴⁷ on is one that the description takes and the chip refuses, also for a jump or a `ret`.
3. **Linux.** It starts the program, gives it memory and files, and has to keep a program's registers and memory as they were whenever it takes over for a moment, with [one exception](#what-a-signal-can-change). For a whole program of our own, there's a description of what it does: `loads` and `Starts` for the start, and `process` for a write, for a wait and for quitting. We compare that with a real Linux: 2,068 single questions, 60 program files and 55,853 steps of whole programs matched, and `readelf` sees the same in the files. Linux also refuses a file with too many entries in front, and so does `loads`. A normal Lean program needs more of Linux than that, and nobody describes it. It often promises more memory than the computer has. If it can't deliver later, it stops the program, and no program can see that coming.
4. **That a whole program gets to the disk as it is.** The proof is about a list of bytes in Lean. `writeProgram` writes that list to a file, and an ordinary Lean program runs it, so Lean's own compiler and runtime have a hand in it. The compiler as a program, [`lake exe leanlean`](#make-a-program-of-your-own), is such a program too. If all you have is the file that it made, you also take its word that con-leche accepted the proof first. If you have the Lean file, you can let it do that again. It writes down for con-leche what the claim rests on, and shows you the same terms that it wrote down, so that part of it has to be right too. The Lean file itself doesn't have to be trusted, with one thing left: it runs code while Lean reads it, and a program that it leaves running could change LeanLean or Lean at a later moment. So could a file that you used before. Nothing on that same computer can rule that out. What you can do is to run the command on another one, with a new copy of both. Lean has no proofs about what's on a disk. A check on GitHub writes Game of Life to the disk this way, starts it, and compares all that it shows with a recording. It does that when the demo changes, and once a day if anything else has.
5. **What's around our bytes when normal Lean calls them.** Once it's on the disk, a whole program from `compile_program` has nothing around it, so this and the next two are only about bytes in a normal Lean program. That's Lean's own compiler, the C compiler and the linker. They have to put the bytes in the program as they are, and call them by the rules. The rules are the ones of Linux on x86-64, and the C compiler stops if it builds for anything else. They put the first six numbers of an argument in registers and the others on the stack, and the function that gets called may write over those. Nothing checks how much stack is left when normal Lean calls in. If there's too little, Linux stops the program. It does that when somebody touches the page below the stack, and a page is at least 4,096 boxes. So a function mustn't step over it. Our own code goes down in steps that are much smaller, and the C from `c_code` touches the stack every 2,048 boxes on its way down. We've read the one in the compiler and tried the other, and nobody has proved either. Every thread gets such a page, unless somebody switches it off, and then nothing stops the program. `use_compiled` refuses bytes that aren't the ones in the proof, a proof that isn't finished, and one with a condition that could leave out calls. What it can't see is somebody who changes Lean itself on the way: with code of their own that runs while Lean builds, or with `debug.skipKernelTC`, which lets a proof through that nobody checked. `lake build` finds the second one here, but not in a project of your own. Lean arrays also need a bit of C, because Lean keeps an array behind a header of its own, and so does asking Linux for the first big block.
6. **C that a compiled function calls.** Its claim names what that C is trusted to do. A claim about `linux` with nothing in front of it trusts no other code. The condition is about whole registers, and the rules for C aren't, so `c_code` has the C compiler clear what a small answer leaves over, and put structures together from whole registers. It also refuses C that takes or gives another number of registers than the Lean function. How much stack the C needs is somebody's word too, and `#cost` says so. `c_code` only refuses a number that's less than what one function in there takes by itself, going by what the C compiler writes down. All of the C's own data counts, also what it never uses. Assembly inside the C can move the stack pointer without anybody noticing. Lean's own C is on this list too. A function that makes a new name, level or expression needs the hash in it, and Lean works that out in C. So [`LeansC.lean`](LeanLean/Compiler/LeansC.lean) has a copy of that C, and each claim names the functions in it that it trusts, like `mixHash` and `exprData`. The scripts compare the numbers that come out with the ones from Lean's own code. Each piece of C that gets replaced or proved comes off this list.
7. **That Lean puts its values in memory the way `leanLayout` says.** This only matters where our code and Lean's hand each other values. It's what `lean.h` says for the version in `lean-toolchain`, and nobody has proved it. For each type that gets described, `compile_def` asks Lean's own compiler where it puts every part, and stops if that's not the same. That's about the constructors that really run. For a type with a `@[computed_field]`, like Lean's own `Expr`, Lean runs others that keep the field in the cell too, and `compile_def` finds out which by reading what they say. If Lean runs anything else in the place of a constructor, `compile_def` doesn't look into such a value, and `use_compiled` looks again, in case somebody changed that in between. What's left to trust there is that every value comes from the constructors that Lean runs for its type, and that a computed field in a cell is what its function in Lean gives. Lean's own `Expr` keeps a hash that way, from a function in C that Lean can't look into, and a claim about a function that only looks says nothing about how it's worked out. C code or an `unsafeCast` could hand over something else, and nobody checks that. `lake exe native` tries it on many thousands of lists, trees and structures that Lean's runtime made, some of them shared by several threads, and on expressions that come from Lean's C++ code. A claim that isn't about every value of a type, or that rests on a description somebody wrote by hand, doesn't get that far: `use_compiled` says no to it. A `Float` that isn't a number can have many different bits in a cell, and Lean's logic knows only one of those, so the layout says that any of them can be there. Lean's own `Float.toBits` gives the same answer for all of them too, and `lake exe native` tries that. Lean keeps its own count in the first boxes of a cell. The layout says nothing about those, so no function that only looks at a value uses them. One that makes values does, and `leanCounts` says where the count is, how it goes up and down, and when a cell stays for good. That's also what `lean.h` says, except for a cell that gets more than 2³¹ − 1 holders. Ours says 0 then, and Lean's says −2³¹. Both stay for good. How a `Nat` from 2⁶³ on looks, and an `Int` that needs more than 32 bits, comes from the source of Lean's runtime and of GMP, because `lean.h` leaves it out. `lake exe native` looks at a few thousand of Lean's own, and they have the same things in the same places. Two things are different: Lean writes a size of 24 in front and we write 0, and Lean has the digits in a block of their own. So nobody may give one of ours back to Lean, or one of Lean's to our pool. So far all of this only matters for values in our own pool, because normal Lean can't call those functions yet.
8. **What references do.** Lean says nothing about `IO.mkRef`, `get` and `set`, so [four rules](Snippets/Compiler.md#functions-that-work-with-references) of ours do: `Doing.on` in `Doing.lean`. This only matters for functions that work with references. The rules are only for references that no other thread can get to, and each claim has that as a condition: they have to be in memory that belongs to this function alone. They're a definition, so they can't make anything false provable. But if Lean's own references did something else, the claim would be about other ones than yours. Whoever wants to say what a new reference does also assumes that Lean never runs out of them (`EnoughRefs`).
9. **That the claims say what we mean.** They're short and written in Lean, so a person can read them. [`#trusts f`](Snippets/Compiler.md#what-a-claim-leaves-to-you) says in words what the claim about `f` takes for granted, like that a number fits in a register. A condition that can never hold makes a claim worth nothing, and no program can always find that out. So if `#trusts` can't tell, it shows you the condition. What to read includes what each claim counts as finished, where the numbers of an argument are if there are too many for the registers (`Target.number` in `Call.lean`, and `more` in `X86/Target.lean` and `Arm/Target.lean`), what a program has to print (`Prints` and `Plays` in `X86/Program.lean`), the rules of a game that it plays (`life` and `picture` in `Demo/Life.lean`), what a block is in a running program (`Passed (Buf bits)` in `Buf.lean`), and what a list is there (`Stands` in `Layout.lean`). It also goes for what a claim leaves out. If nobody proved that a function ends, like one with a `while`, the claim says [what comes of the calls that do](Snippets/Compiler.md#functions-that-nobody-proved-to-end), and nothing about a call that goes on forever. For a `partial` function, Lean itself doesn't know what it does, so the claim is about [what comes of its text](Snippets/Compiler.md#partial-functions). If a function gets something to do in `IO`, its claim says what it answers, and not [how often it did that thing](Snippets/Compiler.md#making-values-and-cleaning-up).
10. **WebAssembly, for code that runs in a browser.** The compiler doesn't make any yet, so this is only about a few small modules in `Tests/Wasm.lean`. For code like that, all of this takes the place of the chip and of Linux:
    - **Our description of it:** what each instruction does, which bytes it has, how a file is put together, and which files a browser takes. We compare it with real engines, and `scripts/chips/compare_wasm.py` says which. So far 2,957 runs, 13,872 whole files and a loop with 100 million rounds went the same way in Chrome 158, in Firefox 161, in Node 22 (V8 12.4) and in Safari's engine (JavaScriptCore from WebKitGTK 2.52.6). The last two also ran with each of their ways to run code by itself. Safari itself and phones haven't been tried. LLVM reads the same bytes the same way. We also put a mistake in our description on purpose, 56 times, and the comparison found each of them. That was once, by hand. GitHub doesn't do it again, as it does for the chips.
    - **The engine:** it makes code for the real chip out of the file, and nobody has proved that it does that right.
    - **Room for calls:** an engine keeps track of calls where no program can see it, and a claim says how much of that it needs. No engine promises how much it takes for one call. So we count more than we've seen in any of them. If there's less left than the claim says, the engine may stop the program.
    - **The JavaScript around it:** it has to hand the engine the right bytes and the right memory, pass numbers as `BigInt`, hand over only blocks that are really in that memory, and leave the memory alone during a call.

### What a signal can change

A signal is how Linux tells a program that something happened, like a timer that ran out. If the program has a function for it, Linux calls that right in the middle of whatever is running. Afterwards all the registers are as they were, and so is the memory, except for the stack below the stack pointer. On x86-64, Linux keeps the first 128 boxes there as well, and on Arm not even one.

- **The claims don't say anything about this.** Code that keeps something below the stack pointer can have a claim, and a signal still makes it go wrong. The same goes for code that takes something off the stack, goes down again and counts on it to be there still. `Tests/Signals.lean` has the proof of a claim for one of each, and on a real chip both gave wrong answers.
- **Our compiler makes no such code, and the build checks that.** `Tests/AllSignals.lean` goes through every instruction of all the code that the normal build makes, for both chips. It's a check and not a proof, and it doesn't look at the demo or at code that you compile yourself.
- **C from `c_code`** may keep data in those 128 boxes, so the number after `stack` has to count them.
- **A signal needs room of its own,** and that comes on top of the number in a claim. On an Intel server it was about 3,600 boxes, and Linux says there that it can take almost 12,000.
- **What the function for the signal does** is up to whoever wrote it. It mustn't touch memory that was handed to the code that it interrupts, like our heap or pool.

A whole program from `compile_program` has no function for any signal. So a signal can stop it or make it wait, and never changes its memory.

## The order of work

1. Finish lending on Arm. This is done.
2. Move `double`, `good` and the reading functions to x86-64 Linux, and call them from normal Lean. This is done.
3. Teach the compiler to call functions, C included. This is done.
4. Teach the compiler choices, loops and more than one argument. This is done.
5. Let compiled functions get new memory and give it back. This is done.
6. Let each kind of hardware say how big an address is. This is done.
7. Bring Arm level with x86-64: calls, choices, loops and new memory. This is done.
8. Teach the compiler to multiply, divide and work with bits. This is done.
9. Teach the compiler ordinary Lean values, in five pieces:
   1. Look at lists, `Option` and types of your own. This is done.
   2. Make new ones, and clean up those that nobody needs any more. This is done.
   3. Arrays and strings. This is done, but for making a `ByteArray`.
   4. [Numbers of any size](Snippets/Compiler.md#numbers-of-any-size). Working out, comparing, bits and text are done, and so is [`Int`](Snippets/Compiler.md#numbers-below-0), except for powers, bits and text.
   5. Functions as values. [Calling one](Snippets/Compiler.md#functions-that-get-a-function) that somebody hands over is done, and [making new ones](Snippets/Compiler.md#functions-that-make-a-function) while the program runs is too.

   Then the compiled code and Lean's own can hand each other values both ways. For that, both have to take their memory from the same place.

10. Make a whole program that's all ours, in steps:
   1. One that prints a number. This is done.
   2. One that shows a picture, waits, and goes on to the next one. This is done.
   3. Any `main : IO Unit`. Strings and new lists are there now, so this can start.
   4. Whole programs for Arm Linux, once larger `Int`s are in. Today only a program for x86-64 Linux can start, print and wait by itself.
   5. Programs for a Mac with one of Apple's own chips, so that Game of Life runs there too. The code is Arm code again, but macOS differs from Linux in two ways:
      - **A signature:** on those chips, macOS only starts a file that's signed. The signature doesn't need anybody's name in it, so whoever makes the file can add it.
      - **Apple's loader and library:** on those chips, macOS refuses a program that doesn't start through Apple's loader. The loader brings in Apple's library, and only a program that asks the system through that library is promised to keep working. So both join the list of what you have to trust, next to macOS itself.

11. Keep track of [what code costs](Snippets/Compiler.md#what-a-function-costs), in steps:
   1. The bytes, the stack and the new memory. This is done.
   2. After arrays and strings: a proved limit for how many instructions run, and for how often they read and write memory.
   3. A simple model of each chip's caches, with their sizes as settings. No proof about being right depends on it.
   4. Cycles in a model of the chip that's written down for everyone to see: from the number of instructions, the longest chain of them where each one waits for the one before, and how many the chip can start at once. That's no promise about seconds, so it gets compared with real chips. The first test is a plain sum of an array next to one with SIMD, and our descriptions don't have any SIMD instructions yet.

   Steps 2 to 4 are for when it's time to make the code faster. Compiling Lean doesn't need them, so the board has them [under "For later"](site/README.md#the-board-on-the-first-page).

New features are settled on x86-64 first. Arm catches up once they're merged and stable, before much gets built on top of them. That shows early if a habit of one chip has slipped into the parts that are meant for every chip.

The next kind of hardware to add is WebAssembly. It's [described](Snippets/Hardware.md#our-webassembly) and compared with real engines, and next the compiler has to make code for it. After that come RISC-V and graphics chips. Anything else is far in the future.

Running with no operating system is in scope too, on a Raspberry Pi 4 for example. The goal is a small operating system that's made for one thing: compiling Lean. When that comes isn't settled. A Raspberry Pi needs whole programs on Arm first, and compiling Lean there needs a compiler that can do all of Lean. Today a whole program of ours relies on Linux for five things, and each of them needs something else in its place:

- **Getting started:** Linux reads the file, puts the bytes where they belong, and jumps to the first instruction. Without it, that's up to whatever the computer runs first. On a Raspberry Pi 4 that's the maker's own firmware. `loads` and `Starts` would get a version for that.
- **Memory:** Linux hands over a block of zeros, and has set it up as ordinary memory. Without it, the program has to be told which addresses have memory behind them, clear it, and [set it up](Snippets/Hardware.md#our-arm) by itself.
- **Printing:** Linux takes the bytes. Without it, they go to a device, like a serial port. That's number 6 of the open list, and it takes the place of `process`.
- **Waiting and quitting:** Linux wakes a program up and ends it. Without it, waiting means looking at the chip's own clock, and quitting means switching the computer off or standing still.
- **Being left alone:** Linux takes the core away now and then, and gives it back with everything as it was. It also stops a program that does something it can't. Without it, nobody interrupts the program as long as it leaves interrupts off, but nobody catches it either. If it needs interrupts, they can do [what a signal does](#what-a-signal-can-change), and then no box below the stack pointer is safe on any chip. Our own code is ready for that.

Then Linux comes off the list of what you have to trust. The firmware and our description of the devices go on it.

## Still open

1. **Where the use-it-once check is too strict.** It refuses Lean's own `for` over a list of blocks, taking one item out of an array with `xs[i]`, and code that works for any monad. Lending doesn't settle these, because it only covers a function's arguments. It also refuses something that you must use in both halves of a `try … catch`, where only one of them gets to use it.
2. **Memory that goes back and forth.** A program that may be handed memory while it runs can claim it got some back when it didn't. `Tests/Gaps.lean` shows it. Closing that takes a rule about two programs together.
3. **Lending to another program that's running.** A function can lend a block for a call, but lending between programs that run at the same time still needs rules. The sharing proof is about programs that take turns one step at a time, and real cores are looser about the order in which others see their writes. That can't matter while nobody looks at what somebody else writes, but the last step of that argument isn't proved.
4. **Running code that was just written.** Real cores read instructions ahead, so after a store nobody knows whether the old or the new bytes run. Our description gives that no meaning yet, and a program that loads another program will need it.
5. **Locks.** How several threads take turns with one permission. That needs atomics, the instructions that change a box in one go that nobody can get in between.
6. **Devices.** Our chips take every address for plain memory, so there's no way yet to use a device by its address, which is what C has `volatile` for. `Returns` covers the answer, the memory at the end and which boxes the code may read and write. It doesn't say which reads and writes happen on the way, or in what order, and with a device that's what counts. The plan is that a device is something you own, and that its reads and writes show in the function's type, as asking for memory does now.
7. **Calling Lean's own C runtime.** That takes conditions about memory that C keeps between calls, code that sits elsewhere in the program, C that calls other C, Lean's objects and their reference counts, and answers in new memory. Boxing C in, so that the chip blocks what it wasn't handed, needs a system layer of our own. Lean programs marked `unsafe` or `partial` have to run too, and we still have to say what we can promise about them.
8. **Running out of memory in ordinary Lean code.** Code that asks for memory itself gets an error it can handle. A function like `List.map` can run out too, and its type doesn't say so. Its compiled version gives the error to its caller, and the claim says so. But the claim only counts memory that nobody has ever used, not what came back. So once that's gone, it allows the error whenever a function needs a cell, even where the code would still find a free one. A function that says `New` can catch the error, with [`make`](Snippets/Compiler.md#making-values-and-cleaning-up). What's still missing is one that does that and also calls itself.
9. **What the heap can't do yet.** It can't ask Linux for more while the program runs. When it's full, that's the error, even if Linux still has memory.
10. **What's still tied to 64 bits.** Registers hold 64 bits, so a chip with smaller ones doesn't fit yet. The compiler also works out addresses only where they're as wide as a register. WebAssembly has addresses of 32 bits in numbers of 64, code outside of memory, and a pile in place of registers. [The promise](Snippets/Compiler.md#how-a-call-goes-from-javascript) works for all of that, and the compiler doesn't yet.
11. **Arm code in normal Lean programs.** It has run on a real Arm chip, but only in our tests. A normal Lean program can't call it yet.
12. **C's own layout.** `Layout` is meant for that too, once something needs it, like passing a structure to C or talking to Linux. Three things have to change then. In C, a structure with only one constructor has no box for its number, `none` is address 0 whatever its number is, and a list of numbers can have the numbers right in its cells. So a layout has to see the whole type, and not only one constructor.
13. **Hardware that breaks without saying so.** A bit in memory can flip, or a chip can add wrong. No proof rules that out, because the check runs on the same chip. What can be proved is something like "if at most one bit flips, the answer is still right", for a described computer whose memory sometimes flips a bit. That costs speed and memory, and `Safe` would have to change, because today it assumes that memory only changes when a step writes to it.

14. **The rest of `IO`.** Reading, files, the words of the command, and saying what went wrong: ours only leaves a 1. A program that writes to another one that's gone gets stopped by Linux, unless it asks for an error first. Lean's runtime does that, and ours has to do it too, going by rule 9. And before a function can get something to do that prints or writes, its claim has to say which things got done, how often and in which order. Today it only says what the function answers, and code that does something once passes for code that does it twice: `Tests/X86/HowOften.lean` shows it.
15. **Claims that count with signals and interrupts.** Today a check shows that [nothing below the stack pointer](#what-a-signal-can-change) matters to our code, and a claim doesn't say it. For that, others would get to change those boxes between any two steps in our description of the computer. The claims would keep their words. It isn't enough to ask that every read is at or above the stack pointer: `readsAgain` in `Tests/Signals.lean` does that, and still goes wrong. This matters once a program runs with no operating system and uses interrupts, so it comes before that.

## Ideas for later

Nothing here is decided or started.

1. **A box for code without a proof,** like compiled Rust or C. We'd prove the box once, and whatever runs in it touches only what it was handed. There could be two kinds with the same promise: checks in the code itself, put there by a proved compiler for WebAssembly, and the chip's own virtualization, for finished machine code. The code should run just as it would on a plain computer that has only what it was handed, so it can't tell that there's a box. Time is the hard part, so a clock is one more thing you hand over. And safety must never depend on the code not knowing.
2. **Faster code with a proof.** You write the clear version, prove that a fast one is equal, and swap it in with Lean's own `@[csimp]`. Our compiler doesn't follow those swaps yet. The same could go for machine code: anyone or anything may suggest faster bytes, and they only get in with a proof. That proof is about what the code does and not how fast it is, so speed still has to be measured.
3. **Changing a program while it runs, with a live view into it.** Each call to a function that you mark would go through a pointer to its newest version. A patch gets in with a proof that it keeps the promise, and one that really changes the promise waits for a quiet moment. Looking in and patching would each take a permission. This needs number 4 of the open list first, running code that was just written. The old repo had a trial of it.
4. **One file for every chip.** A program file would hold the code for every chip that we have a target for, and several versions of a function where that pays. When it starts, it picks the versions that should be fastest on the computer it's on. The files would get large, and [what code costs](Snippets/Compiler.md#what-a-function-costs) could say which versions are worth their place. This is for the far future.
   - **What it needs:** whole programs on more than one kind of chip, to begin with. Then something in front that picks the chip, because a Linux program names one kind of chip in its file, and Linux doesn't start it on another. [Cosmopolitan](https://jart.dev/cosmo3/) puts a small shell script there, so it can be done, but then the shell is one more thing to trust. To pick between versions on one kind of chip, our descriptions have to say which instructions a chip may lack, and how a program finds out.
   - **What could be proved:** every version is proved against the same Lean function, so the answer is the same whatever gets picked. The stack and the new memory can differ, so the claim would give the most that any version takes. It would also say that no version runs on a chip that lacks one of its instructions. We'd still have to trust what the chip says about itself. And which version is fastest has to be measured.
5. **A program that compiles itself.** Once everything it takes to compile Lean is written in Lean, and LeanLean can compile all of that, a program file could hold its own source and the compiler. It gets compiled on the computer where it runs, for exactly that chip. That's also a smaller way to have one file for every chip: the compiler is in there once for each kind of chip, and the program only once, as source. This is for the far future too.
   - **What it needs:** LeanLean has to compile Lean and itself first, because the compiler in the file has to be machine code already. What the source uses from Lean's library has to come along. The new code has to get started: the program can write it to a new file and ask Linux to run that, or run it right where it is, and that needs number 4 of the open list. Compiling takes time, so it should keep the result for the next start.
   - **What could be proved:** the compiler makes a proof along with the code, so the program can check that proof and refuse to run anything without one. The checker is in the file as machine code too, with a proof that it does what the checker in Lean does. Going from "the checker said yes" to "so it's true" is the one step that Lean can't prove about itself. There we trust Lean's rules, as we do today. And there's a good test: given its own source, the compiler has to make the very same bytes again.
6. **A processor with a proved design.** Nothing proves today that a chip does what our description of it says. We only compare the two on real chips. If the chip's design is proved too, what's left to trust is how that design becomes a real chip. This has been done once for a whole compiler: [CakeML's proved compiler ran on Silver](https://trustworthy.systems/publications/full_text/Loow_KTMNAF_19.pdf), a small proved processor, on a board with a programmable chip. There it took around four hours to compile a program that prints one line. People at Google [work on such a proof](https://talks.cam.ac.uk/talk/index/240673/) for a CHERIoT processor, a small kind of RISC-V that checks every pointer. Neither proof is in Lean, so joining one to ours would be real work.

## Where everything is

LeanLean is five libraries. Each one only uses the ones above it here, and the build stops if a file does it the other way around. `import LeanLean` gets all five, and `import LeanLean.Machine` gets that one with what it needs. Every definition has its meaning in math and in plain English above it. The first column says which of the [layers](#the-layers) a file belongs to.

### `LeanLean/Lint`

Checks on Lean code, for anybody's Lean. They say when something is used twice, or when a function would quietly make up an answer.

| Layer | File | What it says |
| --- | --- | --- |
| | `Show.lean` | how Lean prints a few of these things |
| 4 | `Uses.lean` | how often something may be used |
| 4 | `Once.lean` | the use-it-once check |
| | `Named.lean` | names that say what happens when an answer doesn't fit |
| | `Known.lean` | rules for values: the tactic `known`, which looks for the proof |
| | `Rules.lean` | which rules a value has in its type |
| | `Panic.lean` | the warning for functions that quietly use a default |
| | `PanicMath.lean` | the same warning for math that has no answer, and for searches that find nothing |
| | `PanicFits.lean` | the same for what doesn't fit: a plain `+`, and changes to a list that do nothing |

### `LeanLean/Machine`

What a chip and its memory do, and what a claim about machine code means. If you want to know what a claim says, everything is in here.

| Layer | File | What it says |
| --- | --- | --- |
| 2 | `Memory.lean` | memory, and pieces of it that you can cut and join |
| 2 | `Permission.lean` | pointers, and the right to use what they point at |
| 3 | `Hardware.lean` | what a machine is, how big its addresses are, and what it says about its own steps |
| 3 | `Point.lean` | numbers with a decimal point as 64 bits, and what Lean says about calculating with them |
| 4 | `Safe.lean` | what Safe means, and three proofs of what it's worth |
| 4 | `Together.lean` | many programs at once: one writer or any number of readers |
| 4 | `Buf.lean` | a block of memory that you own |
| 5 | `Call.lean` | what it means that machine code computes a function |
| 5 | `Account.lean` | part of the compiler's proof: what permissions say about memory |
| 5 | `Run.lean` | part of the compiler's proof: a run whose steps are all known |
| 5 | `Along.lean` | a `USize` and a `Float` in a value: which bits stand for which number |
| 5 | `Layout.lean` | what it means that a list or a type of your own is in memory, for any layout |
| 5 | `LeanLayout.lean` | Lean's own layout |
| 5 | `Counts.lean` | how a layout counts who has a cell, and how Lean's own does it |
| 5 | `Doing.lean` | what a function does with references, as a list of steps, and the four rules that say what comes of each |
| 6 | `Decimal.lean` | a number as text, in memory that a function has already |

### `LeanLean/Runtime`

What a program needs while it runs: memory from a heap or a pool, counts, arrays, strings, large numbers and references. Each part comes with its proofs.

| Layer | File | What it says |
| --- | --- | --- |
| 5 | `Loop.lean` | what a `for` loop is, as a function that calls itself |
| 5 | `Heap.lean` | the memory that nobody uses: handing it out and taking it back |
| 5 | `New.lean` | functions that ask for memory, and what their machine code promises |
| 5 | `Same.lean` | finding out if two strings are the same, with the proof |
| 5 | `Books.lean` | what it means that every count is right, and that no memory is lost |
| 5 | `Pool.lean` | the memory with all the cells in it, and taking one or giving it back |
| 5 | `LetGo.lean` | cleaning up a value that nobody needs, with no extra memory |
| 5 | `Cells.lean` | filling a new cell, and what's true for whoever has it |
| 5 | `Steps.lean` | what a function that makes values promises, and the small steps that it's made of |
| 5 | `RowRoom.lean` | how big an array's block gets, and working that out in registers |
| 5 | `RowCopy.lean` | what an array looks like in memory, and copying one |
| 5 | `RowOwn.lean` | getting an array to yourself: the same one if nobody else has it, and a copy if somebody does |
| 5 | `RowOps.lean` | the steps: push, pop, set, swap, and getting one thing out |
| 5 | `RowMade.lean` | the same steps, said about a Lean array |
| 5 | `RowWays.lean` | Lean's own loops over arrays as plain ones, with the proofs that they're the same |
| 5 | `IterWays.lean` | iterators that say how many steps are left, and that a plain loop over one of those does the same as Lean's |
| 5 | `MoreIters.lean` | the first few, the rest, two side by side, a string from the back, and the pieces between two letters |
| 5 | `TextWays.lean` | loops over the letters of a string and over ranges, as loops over a number |
| 5 | `PieceWays.lean` | looking for a letter, cutting a string in pieces, and one loop in place of two for `map` and `filter` |
| 5 | `Text.lean` | what a string looks like while it's being written, and putting one behind another |
| 5 | `TextMore.lean` | text from the program, numbers as text, and comparing two strings |
| 5 | `TextMade.lean` | the same steps, said about a Lean string |
| 5 | `Letters.lean` | how one to four bytes make a letter, and that Lean's functions find the same one |
| 5 | `LetterMade.lean` | the letter at a place in a string that's in a pool, and where the next one starts |
| 5 | `LetterText.lean` | a letter as one byte to four, in a string of its own |
| 5 | `BigMath.lean` | the math of numbers in several words: adding and multiplying with what's carried over |
| 5 | `Big.lean` | what a large number looks like, making one, and throwing away the words that it doesn't need |
| 5 | `BigSum.lean` | adding, subtracting and comparing, word by word |
| 5 | `BigTimes.lean` | multiplying, word by word |
| 5 | `BigMade.lean` | the same steps, said about a `Nat` |
| 5 | `BigDivide.lean` | dividing, bit by bit, and what's left over |
| 5 | `BigBits.lean` | `&&&`, `\|\|\|` and `^^^`, word by word |
| 5 | `BigSteps.lean` | asking about a `Nat`, on the word alone if one side is small for sure |
| 5 | `Whole.lean` | `Int`: what its word says if it's small, and working with ones of any size, by way of natural numbers |
| 5 | `BigInt.lean` | the pool's functions for an `Int`: its sign, comparing, its size, and going from a `Nat` to an `Int` and back |
| 5 | `BigText.lean` | a number of any size as text, 18 digits at a time, and its lowest word |
| 5 | `Refs.lean` | what a reference looks like in memory, and reading, writing and making one |
| 5 | `Doings.lean` | what a function with references promises, and the same rules one step at a time |
| 5 | `Ends.lean` | what a function comes to if its calls end, and what follows from that |

### `LeanLean/Compiler`

From a Lean function to its machine code, with the proof.

| Layer | File | What it says |
| --- | --- | --- |
| 5 | `Ledger.lean` | the same account with only what's still there, so that checking it takes much less time |
| 5 | `Middle.lean` | the small language between Lean and machine code, and what it means |
| 5 | `Glue.lean` | part of the compiler's proof: small facts that the command puts together |
| 5 | `Chip.lean` | part of the compiler's proof: what it has to know about a chip with registers |
| 5 | `Code.lean` | part of the compiler's proof: from the middle to bytes, for every such chip |
| 5 | `Quick.lean` | working out the same bytes in fewer steps, for Lean's proof checker |
| 5 | `Real.lean` | what's proved for our description of a chip holds on every real one |
| 5 | `C.lean` | getting the bytes of a C function |
| 5 | `Speaks.lean` | giving a long part of a proof a name, with only what it really needs |
| 5 | `Read.lean` | going through a Lean function, once for every way through it |
| 5 | `Defaults.lean` | what `xs[i]!`, `panic!` and the like come to when something is missing |
| 5 | `ReadNew.lean` | going through such a function |
| 5 | `Describe.lean` | working out what a type is made of, and asking Lean's compiler if it sees that the same way |
| 5 | `Look.lean` | part of the compiler's proof: small facts about looking at a value |
| 5 | `Functions.lean` | what it means that a word stands for a function, and calling one that somebody hands over |
| 5 | `Cost.lean` | what a compiled function costs, and the command `#cost` |
| 5 | `Compile.lean` | the command `compile_def` |
| 5 | `PoolCode.lean` | the command that compiles the pool's own functions for a layout |
| 5 | `Trusts.lean` | what a claim leaves to you, and the command `#trusts` |
| 5 | `Listing.lean` | the code of a compiled function as a list, with the step that each instruction was made for |
| 5 | `Does.lean` | writing down that list for a function, with the proof that it's the same function |
| 5 | `LeansData.lean` | the number with a hash in it that Lean keeps in its own values, said without anything that Lean's C would stop at |
| 5 | `LeansC.lean` | the C that Lean works that number out with |
| 5 | `Making.lean` | writing the second function for one that makes values, step by step |
| 5 | `Within.lean` | writing that down for a function that nobody proved to end, with `while` for example, and the claim about it |

### `LeanLean/Programs`

Whole programs, and the parts of the runtime as finished machine code.

All of its files are about one kind of computer, so they're in the next table.

### For each kind of computer

What's above works for any chip. These are about one kind of computer:

| Layer | x86-64 with Linux | Arm | What it says |
| --- | --- | --- | --- |
| 3 | `Machine/X86.lean` | `Machine/Arm.lean` | the chip, with forty-nine and twenty-eight instructions |
| 3 | `Compiler/X86/Spelled.lean` | `Compiler/Arm/Spelled.lean` | how an instruction is written, for people who read the code |
| 5 | `Machine/X86/Target.lean` | `Machine/Arm/Target.lean` | how programs there call each other |
| 3 | `Machine/X86/Linux.lean` | | a program with only Linux under it: writing, waiting and quitting |
| 3 | `Machine/X86/File.lean` | | what Linux makes of a program file, and a file of our own |
| 5 | `Compiler/X86/Straight.lean` | `Compiler/Arm/Straight.lean` | part of the proof: running a few instructions |
| 5 | `Compiler/X86/Numbers.lean` | | which instructions work out a number, and the proof that they do |
| 5 | `Compiler/X86/Code.lean` | `Compiler/Arm/Code.lean` | which instructions do each of the other small steps, and the proof that they do |
| 5 | `Compiler/X86/Functions.lean` | `Compiler/Arm/Functions.lean` | the few instructions that call a function that somebody handed over |
| 5 | `Compiler/X86/Real.lean` | `Compiler/Arm/Real.lean` | what `Compiler/Real.lean` says, for this chip |
| 5 | `Programs/Heap/Code.lean` | `Programs/Heap/Arm.lean` | the heap as machine code |
| 5 | `Programs/Rows.lean` | `Programs/Rows.lean` | comparing strings as machine code, for both chips |
| 5 | `Programs/Pool/Code.lean` | `Programs/Pool/Arm.lean` | making and cleaning up as machine code, for Lean's own layout. `Programs/Pool/Ready.lean` has the same functions in Lean. `Programs/Pool/Digits.lean` and `Programs/Pool/DigitsArm.lean` are for numbers of any size as text |
| 5 | `Programs/Pool/Ints.lean` | `Programs/Pool/IntsArm.lean` | the pool's functions for an `Int` as machine code |
| 5 | `Programs/Pool/Whole.lean` | `Programs/Pool/WholeArm.lean` | adding, multiplying and dividing `Int`s as machine code |
| 6 | `Machine/X86/Program.lean` | | what a whole program promises |
| 6 | `Programs/X86/Start.lean` | | part of the proof: the code in front, and that it does what `Program.lean` says |
| 6 | `Programs/X86/Pictures.lean` | | the same for a program that shows one picture after the other |
| 6 | `Programs/X86/MakeProgram.lean` | | the command `compile_program` |
| 6 | `Programs/App.lean` | | from a Lean file to a program on the disk, with every proof checked again |
| | `Programs/X86/Native.lean` | | calling the bytes from a normal Lean program |

WebAssembly has two so far, because the compiler doesn't make any yet: `LeanLean/Machine/Wasm.lean` says what its instructions do, how a file is put together and which files an engine takes, and `LeanLean/Machine/Wasm/Target.lean` how JavaScript calls a function in there.

`Tests/` tries the definitions out:

- `Functions.lean`: the functions that get compiled, as normal Lean functions with normal proofs.
- `Numbers.lean`: the ones that multiply, divide and work with bits.
- `FromLean.lean`, `X86/FromLean.lean` and `Arm/FromLean.lean`: functions that use small ones from Lean's own library.
- `Named.lean`, `X86/Named.lean` and `Arm/Named.lean`: the names that say what happens when an answer doesn't fit, what they give, and functions with them as machine code.
- `Refused.lean`: functions that cheat with their memory, and others that the compiler says no to.
- `X86/Compiled.lean` and `Arm/Compiled.lean`: `double`, `good` and a few others as machine code.
- `X86/Lending.lean` and `Arm/Lending.lean`: functions that look at memory they were lent, many readers at once, and code that misuses a loan.
- `X86/Calls.lean` and `Arm/Calls.lean`: functions that call other functions, loans that end in the middle, and code that cheats with the stack.
- `X86/Choices.lean` and `Arm/Choices.lean`: functions with several arguments, choices and loops.
- `X86/PassedCheats.lean`: a value with a part that nobody mentions, and a block that's too big for its length to fit in a register. There's also the proof that no code has a claim for two answers.
- `X86/LoopCheats.lean`: wrong and harmful code for those, like a loop that goes one byte too far.
- `X86/Numbers.lean`, `X86/NumberCheats.lean`, `Arm/Numbers.lean` and `Arm/NumberCheats.lean`: the functions with bits and divisions as machine code, and wrong code for them that's right nearly always, like dividing without asking about zero.
- `Arm/StackCheats.lean`: the same for Arm, and code that loses the return address or leaves the stack pointer wrong.
- `New.lean`, `X86/New.lean` and `Arm/New.lean`: functions that ask for memory, proofs about them, and their machine code.
- `X86/NewCheats.lean`: giving a block back twice, using it afterwards, losing it, handing it out twice, and saying that memory ran out when it didn't.
- `Values.lean`, `X86/Values.lean` and `Arm/Values.lean`: functions that look at lists, `Option` and types of their own, and their machine code.
- `Exprs.lean`, `X86/Exprs.lean` and `Arm/Exprs.lean`: functions that look at Lean's own names, levels and expressions, and their machine code. Most of them are from Lean itself.
- `NewExprs.lean`, `X86/NewExprs.lean` and `Arm/NewExprs.lean`: the same for functions that make new ones, like Lean's own `mkApp` and `mkConst`.
- `X86/ValueCheats.lean`: a value that's really there, box by box, and code that cheats when it looks at one, like using the link without asking if there is one.
- `X86/NativeValues.lean`: a normal Lean program that hands its own lists, trees and structures to the bytes.
- `Rows.lean`, `X86/Rows.lean` and `Arm/Rows.lean`: functions that look at arrays, bytes and strings, and their machine code.
- `X86/RowCheats.lean`: an array and a string that are really there, box by box, and what those boxes can't stand for.
- `X86/NativeRows.lean`: a normal Lean program that hands its own arrays and strings to the bytes.
- `X86/NativeStack.lean`: C that wants more stack than there is, and gets stopped.
- `X86/RefusedNative.lean`: what `use_compiled` says no to: claims that aren't about every value that normal Lean could hand over, and tricks that pass off the wrong bytes. And proofs written by hand that are fine. It also gives its own C to the C compiler as if it were for other computers, and each time that has to stop with the right sentence.
- `Arrays.lean`, `X86/Arrays.lean`, `X86/ArrayLoops.lean`, `Arm/Arrays.lean` and `Arm/ArrayLoops.lean`: functions that make and change arrays, and their machine code.
- `X86/MakingCalls.lean` and `Arm/MakingCalls.lean`: functions that call other ones on the way, as machine code.
- `X86/ArrayClaims.lean`: what those claims look like, how much memory a push can take, that the sort doesn't lose anything, and what's refused.
- `Texts.lean`, `X86/Texts.lean` and `Arm/Texts.lean`: functions that make strings, and their machine code.
- `X86/TextClaims.lean`: what those claims look like, how much memory they need, and what's refused.
- `AnySize.lean`, `X86/AnySize.lean`, `X86/AnySizeMore.lean`, `Arm/AnySize.lean` and `Arm/AnySizeMore.lean`: functions on numbers of any size, and their machine code.
- `WhichWay.lean`, `X86/WhichWay.lean` and `Arm/WhichWay.lean`: functions that use registers, a pool, or either one, and their machine code.
- `Answers.lean`, `X86/Answers.lean` and `Arm/Answers.lean`: functions that answer with a number of any size, and their machine code.
- `Dividing.lean`, `X86/Dividing.lean` and `Arm/Dividing.lean`: functions that divide them and make powers of them, and their machine code.
- `X86/AnySizeClaims.lean`: what such a claim looks like, and that small numbers need no more memory than before.
- `Many.lean`, `X86/Many.lean` and `Arm/Many.lean`: functions with up to 128 numbers, and ones that have to remember more than there are registers for, and their machine code.
- `Widths.lean`, `X86/Widths.lean` and `Arm/Widths.lean`: functions on numbers whose width is an argument, like `BitVec w` and `Fin n`, and their machine code.
- `X86/WidthsClaims.lean`: what such a claim looks like, and that such a number is a plain one in memory.
- `Whole.lean`, `X86/Whole.lean`, `X86/WholeMore.lean`, `Arm/Whole.lean` and `Arm/WholeMore.lean`: functions on numbers that can be below 0, and their machine code.
- `X86/WholeClaims.lean`: what such a claim looks like, and how much memory it takes.
- `Handed.lean`, `X86/Handed.lean` and `Arm/Handed.lean`: functions that get another function, a few to hand over, and their machine code.
- `X86/HandedClaims.lean`: what those claims look like, and a function that's really there, as a cell and some code, and gets handed over.
- `Single.lean`, `X86/Single.lean` and `Arm/Single.lean`: functions on structures with one number in them, and on things that come with a proof, and their machine code.
- `Days.lean`, `X86/Days.lean` and `Arm/Days.lean`: functions that work with names and with a `Bool` in a structure, and their machine code.
- `WithIO.lean`, `X86/WithIO.lean`, `X86/WithIOLoops.lean`, `Arm/WithIO.lean` and `Arm/WithIOLoops.lean`: functions in `IO` that work something out, and their machine code.
- `X86/WithIOClaims.lean`: what such a claim looks like, and what comes of one of the functions.
- `Along.lean`, `X86/Along.lean` and `Arm/Along.lean`: functions on values with a `USize` or a `Float` in them, and their machine code.
- `Unknown.lean`, `X86/Unknown.lean` and `Arm/Unknown.lean`: functions that hand on values that nobody here can describe, and their machine code.
- `X86/UnknownClaims.lean`: what such a claim looks like.
- `FreshIO.lean`, `X86/FreshIO.lean` and `Arm/FreshIO.lean`: functions in `IO` as values, and their machine code.
- `Ending.lean`, `X86/Ending.lean`, `X86/EndingMore.lean`, `Arm/Ending.lean` and `Arm/EndingMore.lean`: functions that nobody proved to end, and their machine code.
- `Partly.lean`, `X86/Partly.lean` and `Arm/Partly.lean`: `partial` functions, and their machine code.
- `X86/PartlyClaims.lean`: what the claims about those look like.
- `Mutual.lean`, `X86/Mutual.lean`, `X86/MutualMore.lean`, `Arm/Mutual.lean` and `Arm/MutualMore.lean`: functions that call each other, and their machine code.
- `X86/MutualClaims.lean`: what the claims about those look like, and what the compiler says no to.
- `X86/EndingClaims.lean`: what the claims about those look like, what comes of one, and what the compiler says no to.
- `X86/HowOften.lean`: what the claim about a function that gets something to do doesn't say.
- `Ways.lean`, `X86/Ways.lean` and `Arm/Ways.lean`: functions that answer with a way to do something, like a default value or a place in a list, and their machine code.
- `Places.lean`, `X86/Places.lean` and `Arm/Places.lean`: functions on pieces of a text and other structures with a proof in them about one of their own fields, and their machine code.
- `Iters.lean`, `X86/Iters.lean` and `Arm/Iters.lean`: Lean's own loops over ranges, lists and the letters of a string, and their machine code.
- `Circles.lean`, `X86/Circles.lean` and `Arm/Circles.lean`: functions that the compiler once went round in a circle for, and their machine code.
- `X86/WaysClaims.lean`: what such a claim looks like, and that somebody's own `+` changes nothing in it.
- `Algebra.lean`, `X86/Algebra.lean` and `Arm/Algebra.lean`: the algebra behind `grind`, a whole part of Lean itself, as machine code, and formulas to try it on.
- `Bang.lean`, `X86/Bang.lean` and `Arm/Bang.lean`: functions where Lean carries on with a default when something is missing, what its own code answers there, and their machine code.
- `Refs.lean`, `X86/Refs.lean` and `Arm/Refs.lean`: functions that work with references, and their machine code. `X86/RefCheats.lean`: code that gives up for no reason, and code that leaves the wrong thing in a reference.
- `X86/RefsClaims.lean`: what such a claim looks like, and what the four rules make of a function.
- `Inside.lean`, `X86/Inside.lean` and `Arm/Inside.lean`: functions that do a step of one kind inside of another, like a step of `IO` in `CoreM` or `MetaM`, their machine code, and what Lean's own code does there. `X86/InsideClaims.lean`: what such a claim looks like.
- `Letters.lean`, `X86/Letters.lean` and `Arm/Letters.lean`: functions that take strings apart into letters and put letters together, and their machine code.
- `Proofs.lean`, `X86/Proofs.lean` and `Arm/Proofs.lean`: functions that ask for a proof, and ones that call those, and their machine code.
- `Decided.lean`, `X86/Decided.lean` and `Arm/Decided.lean`: functions that answer `Decidable p`, and ones that ask those, and their machine code.
- `LettersLook.lean`, `X86/LettersLook.lean` and `Arm/LettersLook.lean`: functions that answer with a letter or a number of two or four bytes, and ones that look at the letters of a string.
- `Matches.lean`, `X86/Matches.lean` and `Arm/Matches.lean`: functions with a `match` on something written out, like a letter or a number below 0, on a number inside of something else, or with a proof in it, and their machine code.
- `Fresh.lean`, `X86/Fresh.lean`, `X86/FreshMore.lean`, `Arm/Fresh.lean` and `Arm/FreshMore.lean`: functions that make new ones, and their machine code.
- `X86/FreshClaims.lean`: what those claims look like, one with nothing left open, and what's refused.
- `RefusedValues.lean`: functions on values that the compiler says no to, and what it says.
- `Layouts.lean`: a tiny made-up layout, and the same functions compiled with it.
- `X86/CallsC.lean`: functions that call C, what gets refused, and what a condition is worth if it's false.
- `Trusts.lean`: what `#trusts` says about every kind of claim, and about claims that are worth nothing.
- `Before.lean`: the promise as it was before calls and several arguments, as it was when every address had 64 bits, and as it was when all the numbers of an argument had to be in registers, word for word, and the proof that none of it got lost.
- `X86/Cheats.lean` and `Arm/Cheats.lean`: wrong and harmful machine code that can't pass for `good`.
- `X86/Program.lean`: small whole programs, and what they print.
- `X86/ProgramCheats.lean`: programs that go wrong, most of them only when something else does: one that ignores a full disk, one that prints a byte too many, one that runs past its end. And one whose file would be another one than the one in the proof.
- `X86/Native.lean`: a normal Lean program that calls the bytes.
- `Once.lean`: what the use-it-once check lets through, what it refuses, and every way we found to try to get around it.
- `Rules.lean`: functions that ask for a rule. `X86/Rules.lean` and `Arm/Rules.lean` compile them.
- `Known.lean`: where Lean finds the proof for a rule, and where it doesn't.
- `Plain.lean`: nothing in LeanLean changes how Lean itself works.
- `Panic.lean` and `PanicElsewhere.lean`: which functions get the warning about a default, which don't, and what it says.
- `PanicMath.lean`: the same for math that has no answer and for searches that find nothing, and what Lean can rule out.
- `PanicFits.lean`: the same for what doesn't fit, what the strict mode does, and what Lean can rule out.
- `PanicClaims.lean`: no claim is built on a made-up answer, unless a line says why that's fine.
- `Permissions.lean`: what goes wrong if permissions are defined another way.
- `Signals.lean`: code that has a claim and that a signal can still break, and a check that finds such code. `AllSignals.lean` does that check for all the code that the normal build makes.
- `Toy.lean` and `Safety.lean`: a tiny made-up machine, a few programs that are safe, and eleven that aren't.
- `Gaps.lean`: harmful programs that the first sketch of Safe let through, and what today's version still lets through.
- `Sizes.lean`: a tiny made-up machine with addresses of any size, the promise for a piece of its code, and a check that the shared files never say how big an address is.
- `Wasm.lean`: four WebAssembly modules by hand with their claims, and what nobody can claim there.
- `Tools.lean`: what the tests for each chip share.
- `Claims.lean`: what the two programs in `scripts/chips/` share. It finds every function that has machine code, and it says which ones never run on a real chip, and why.
- `X86/Called.lean` and `Arm/Called.lean`: the functions that those programs call on a real chip.
- `OnChips.lean`: stops the build if there's a function that nobody calls and that isn't on the list.
- `Random.lean`: the numbers that the programs in `scripts/chips/` try, at random, with the difficult ones coming up often.
- `App.lean`: the compiler as a program makes the right file, and says no to Lean files that claim something false, or that change what it goes by.

`App/Main.lean` is the compiler as a program. It only reads the command, and `LeanLean/Programs/App.lean` does the rest.

`Demo/` isn't part of the normal build:

- `Life.lean`: Game of Life, with the plain rules, a quick way to do it, and the proof that they're the same.
- `Program.lean`, `Step.lean`, `Picture.lean` and `Memory.lean`: the whole program that plays it, its machine code, and how much memory it can need.
- `Write.lean`: writes it to the disk.

`ConLeche.lean` says which con-leche we use, how to get it, and how to see what it has accepted before. `Checks.lean` and the compiler as a program both go by it, and it imports nothing from the project.

`Checks.lean` runs at the end of the build, and stops it if a Lean file isn't part of it, if anything rests on more than Lean's own three axioms (an unfinished proof does), or if con-leche doesn't say yes to every file. If con-leche gets stuck, the build stops too, and says that nobody knows if the proof holds, and not that it's wrong. That catches a file that switched Lean's own check off. `DemoChecks.lean` does the same for the demo, and the build stops if anything outside of the demo uses it. con-leche also goes through Lean's own library, down to the first file. On Linux, all the con-leches that run at the same time may have 8 GB of memory together. If they need more, the biggest one is stopped and goes again at the end, by itself. con-leche leaves out a file that it accepted before, but only if nothing it looks at has changed since: the file itself, everything that the file imports, `Checks.lean`, `ConLeche.lean` and Lean. That gives nothing away of what's proved about con-leche, as long as the list of those files is right.

While Lean builds a file, that file can do anything on your computer, so a file made for it could also trick this check, for example by writing to the list of files that were accepted before. A build of our own before a merge counts on it all the same. The check of `main` on GitHub doesn't, when somebody starts that: `.github/again` takes only what was built to a new computer with a new Lean, builds none of our files there, and goes over every proof, with a con-leche that's just been downloaded. `python3 -I .github/again/fooled.py` tries to get a false proof past that. One thing is left: a file could also change what gets built from another file. The proofs would still have to hold, but maybe not of the claim that you read in that other file.

`scripts/` has a folder for each of its jobs: `chips/` compares our descriptions and the compiled code with real chips, with Linux and with browsers, `corpus/` tries ordinary Lean programs, and `site/` reads the proofs for the map. `Snippets.lean` next to them checks the Lean in this file and the chapters.

`Corpus/` has 181 ordinary Lean programs, from Lean's own tests and from a collection of small tasks. `scripts/corpus/Corpus.lean` tries one of them, `scripts/corpus/Said.lean` stands in for `IO` in it, `scripts/corpus/corpus.c` calls the code, and `scripts/corpus/corpus.py` goes through all of them. A function that compiled before has to compile again, with the same answers as from Lean's own compiler. We try that before a change to the compiler goes in, and GitHub does it once a day on main. No claim rests on any of it.

`Costs.lean` stops the build if a compiled function doesn't cost what `costs.txt` says, and says how to put in the new numbers.

`Snippets/` has the chapters of the design, one for each layer from 2 to 6. New Lean that the design should show goes into one of them, with its math and its English under it. `scripts/Snippets.lean` finds out if this file or a chapter shows Lean that isn't in the code. It looks at every block marked `lean`: a definition or a theorem has to stand in the code word for word, and what Lean says in a comment behind a command has to be what Lean really says. It also wants the math and the English under each block. The rest of the text, numbers included, is up to whoever writes it. No merge waits for this. GitHub does it once a day if something has changed, and opens an issue if something doesn't match.

`explorer/` is a package of its own that uses LeanLean as a library. It makes a page for each function, claim and definition out of the finished build and the comments above the Lean, and says where a step of a proof has no explanation. `explorer.json` tells it what to read. No claim rests on it.

`site/` makes [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz), the page with a map of all this, again after every merge. `log/` says where the talks behind the design are.

`.memory-graph/` has what we learned on the way: patterns that work, traps, what was tried and didn't help, and decisions with their reasons. Each is one line in a file, and [CONTRIBUTING.md](CONTRIBUTING.md#whats-known-already) says how to look something up. No claim rests on it.

## From the old repo

This is a first guess, to be checked piece by piece before anything is copied. So far twenty-eight Arm instructions were needed, written new from Arm's manual, and the old compiler proof wasn't:

| Likely to carry over | Likely to be replaced | Waiting for a place |
| --- | --- | --- |
| The description of Arm and the tests against Arm's official model | The Lean-like syntax | The proofs about secrets |
| The compiler proof, as the middle step | How programs and their promises were written | RISC-V and CHERIoT |
| The rules for who holds which byte | | Arrays, text and big numbers, which may work as ready-made parts |

## License

LeanLean is under the [Apache License 2.0](LICENSE), like Lean itself.
