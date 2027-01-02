# LeanLean

**LeanLean is a proved way to get from Lean to machine code.** It isn't a new language. You write real Lean functions, prove things about them the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. LeanLean goes straight to machine code. It's a normal Lean library, so Lean itself hasn't had to change.

The goal is to write any kind of software in Lean, and have all of it formally verified. The end goal is to look at the [LeanLean website](https://leanlean.fillinger.xyz), rewritten in Lean, in a Lean web browser, served by a Lean web server, on a Lean operating system, with all of it compiled by LeanLean. The big first step is compiling Lean itself, for ordinary 64-bit Linux PCs and servers.

Everything made with Claude Duet.

![Game of Life: a pattern in the top left corner sends out gliders, one after the other](Demo/life.gif)

*This is an ordinary Lean `main`, compiled to a file of about 20 kB, with a proof that every cell in every picture is the way the rules say. The video is drawn from what it printed.*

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
- **English:** the first two lines are a normal function and a normal proof. `x.wrappingAdd x` is the same as `x + x`, but it [says](Snippets/Safe.md#no-made-up-answers) that a number that gets too big starts again at 0. `compile_def` makes the machine code and its proof. After [`use_compiled`](Snippets/Compiler.md#calling-it-from-normal-lean), every compiled Lean program that says `double` runs the proved bytes.

`double.code` is 7 bytes of x86-64 machine code, and `double.compiled` is the proof about them:

```lean
#check double.compiled   -- (x : UInt64) : Returns linux double.code x (double x)
```

- **Math:** for every x, calling double.code with x always comes back, with double(x)
- **English:** the bytes do what the Lean function does, and they change no memory that isn't their own. [Here](Snippets/Compiler.md#the-promise) is what `Returns` promises, word for word.

Nobody has to trust `compile_def`. It makes the bytes and the proof together, and if it gets something wrong, the proof doesn't check. Then you get an error and no code.

## What works today

- **Functions:** they can choose, loop, call each other, ask for new memory, and work with bits, numbers of any size, lists, arrays, strings, functions, [hash maps](Snippets/Compiler.md#hash-maps) and types of your own. Much of ordinary Lean still gets an error. [What it can compile](Snippets/Compiler.md#what-it-can-compile) has the limits.
- **Programs that other people wrote:** [Count.md](Corpus/Count.md) says how many of 181 compile whole, and what stops the others.
- **Lean itself:** [one whole part of it](Snippets/Compiler.md#a-whole-part-of-lean) compiles as it is, with a proof: the algebra behind `grind`, which is 36 functions.
- **Whole programs:** [two kinds](Snippets/Programs.md#a-whole-program) work, on x86-64 Linux, with nothing in them from Lean's runtime or from C. One prints a number, and the other shows one picture after the other, like Game of Life.
- **In normal Lean programs:** on x86-64 Linux, they can call the functions that work with plain numbers, and many that only look at lists, arrays and strings. Functions that make lists and other values run only inside our own whole programs so far.
- **Arm:** everything but whole programs compiles for 64-bit Arm too, each function with its proof. That code has run on a real Arm chip, and normal Lean programs can't call it yet.

## Try it

You need Linux on an Intel or AMD chip, and [Lean](https://lean-lang.org/install/). This makes Game of Life and plays it for 42 seconds, in a window with at least 64 letters in a line and 23 lines:

```sh
lake exe leanlean Demo/Program.lean --out life
./life
```

The first time, that takes about 7 minutes and 7 GB of memory. On Windows, WSL has a real Linux in it, so it should work there, but nobody has tried that yet. [A program of your own](Snippets/Programs.md#make-a-program-of-your-own) goes the same way.

To check every proof in here:

```sh
lake build
```

That takes 40 to 50 minutes on 4 cores, and 9 to 11 GB of memory. [Build it](CONTRIBUTING.md#build-it) says more.

## Help build it

The [board](https://github.com/colsephiroth/leanlean/issues?q=is%3Aissue+is%3Aopen+label%3Apiece) has what's still to build, one issue for each piece, and some are good ones to start with. [CONTRIBUTING.md](CONTRIBUTING.md) says how to claim one, which [rules](CONTRIBUTING.md#the-rules) we go by, and what a pull request needs. It's written so that your Claude can go by it.

## What you have to trust

A proof is about a description, and these are the places where the description meets the world. [TRUST.md](TRUST.md) has the whole list, with what each one means and how we test it.

1. **Lean's logic and con-leche,** the proof checker that has the last word.
2. **Our description of the chip.** We compare it with real chips, and no proof can show that it matches.
3. **Linux.** It starts the program, gives it memory, and mustn't change its registers or its memory.
4. **That a whole program gets to the disk as it is.** The proof is about a list of bytes in Lean.
5. **What's around our bytes when normal Lean calls them:** Lean's own compiler, the C compiler and the linker.
6. **C that a compiled function calls.** The claim names it.
7. **That Lean puts its values in memory the way we say,** where our code and Lean's hand each other values.
8. **What references do.** Lean doesn't say, so four rules of ours do.
9. **That the claims say what we mean.** They're short, so a person can read them.
10. **WebAssembly,** for code that runs in a browser: our description of it, the engine, and the JavaScript around it.
11. **That a `USize` has 64 bits,** where a claim says so, like the ones about hash maps. Lean's logic leaves it open.

A claim also says how much stack and memory the code needs. If there's less, a function can answer that memory ran out, and Linux can stop the program.

## The layers

The design is in chapters. They show the Lean with its math and its plain English.

| Layer | What it is | Built on |
| --- | --- | --- |
| 1. Lean | Lean's own logic, and con-leche, which checks the proofs | nothing |
| 2. [Memory and permissions](Snippets/Memory.md) | Bytes, and who may use which of them | 1 |
| 3. [Hardware](Snippets/Hardware.md) | Each kind describes itself: a core, a GPU, an AI chip | 2 |
| 4. [Safe](Snippets/Safe.md) | Pieces that can't be used wrongly, such as `Buf` | 2 and 3 |
| 5. [The compiler](Snippets/Compiler.md) | Turns a Lean function into machine code, with a proof | 3 and 4 |
| 6. [Programs](Snippets/Programs.md) | Lean's runtime first, then Lean itself, then anything | 4 and 5 |

Lean isn't told about computers anywhere. Layers 2 and 3 are where we describe them. Layer 4 is also for controlling memory yourself. That's the one real addition to Lean, for a runtime or a driver, and ordinary programs don't need it.

## Where everything is

LeanLean is six libraries. Each one only uses the ones above it here, and the build stops if a file does it the other way around. `import LeanLean` gets all six.

| Folder | What's in it |
| --- | --- |
| `LeanLean/Lint` | checks on Lean code, for anybody's Lean: something used twice, or an answer that's quietly made up |
| `LeanLean/Machine` | what a chip and its memory do, and what a claim about machine code means. To know what a claim says, read this one |
| `LeanLean/Runtime/Core` | what a program needs while it runs, and what works anywhere: loops, looking at arrays and letters, and arithmetic in registers. No function in here makes a new array, list or string |
| `LeanLean/Runtime/Alloc` | the rest of that, which needs memory handed to it: the heap, the pool, and making arrays, strings, large numbers and references |
| `LeanLean/Compiler` | from a Lean function to its machine code, with the proof |
| `LeanLean/Programs` | whole programs, and the parts of the runtime as finished machine code |
| `Tests` | the functions that get compiled, their machine code, and wrong code that mustn't get through |
| `Demo` | Game of Life. The normal build leaves it out |
| [`Corpus`](Corpus/README.md) | ordinary Lean programs that other people wrote, to see how much compiles |
| [`scripts`](scripts/README.md) | comparing all of this with real chips, with Linux and with browsers |
| `Snippets` | the chapters of the design |
| [`board`](board/README.md) | what's still to build, a text for each piece, and what's built |
| [`explorer`](explorer/README.md) | what LeanLean adds to the [proof explorer](https://github.com/colsephiroth/explorer), which makes a page for each function and claim, with its proof step by step |
| `.memory-graph` | [what we learned](CONTRIBUTING.md#whats-known-already) on the way |

`import LeanLean.Runtime` gets Core and Alloc together. Which of the two something belongs in goes by what it needs, and not by what it's about: going through an array is in Core, and making one is in Alloc. Three more libraries come once there's something to put in them:

- **System:** what needs a system underneath, like Linux. It starts with printing and files, and goes on top of Alloc.
- **Basics:** what most programs want and Lean doesn't have, so that nobody has to care about the details.
- **Extras:** bigger jobs, like reading a web page. Extras may use Basics, and never the other way around.

In the libraries and in `Tests`, folders called `X86`, `Arm` and `Wasm` are about one kind of computer. Each Lean file says at its top what it's for, and this lists the first line of each:

```sh
grep -rm1 '^/-! ' LeanLean Tests --include='*.lean'
```

## License

LeanLean is under the [Apache License 2.0](LICENSE), like Lean itself.
