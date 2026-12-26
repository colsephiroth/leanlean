# leanlean

A proved way to get from Lean to machine code. It isn't a new language: you write real Lean functions, prove things about them
the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. leanlean goes straight to
machine code. It's a normal Lean library, so Lean itself hasn't had to change.

**That's the goal. So far, the compiler knows functions with up to six numbers for arguments, `if` and `match`, loops, functions that call themselves or others, addition and
subtraction, loading and storing bytes, and asking for new memory.** It can't multiply yet. The machine code is for x86_64-unknown-linux-gnu: a normal 64-bit PC or server with Linux. It runs there, called from normal Lean
programs. It also still makes code for a 64-bit Arm without an operating system, but that has only run in an emulator.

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

#check double.compiled   -- (x : UInt64) : Returns linux double.code x (double x)
```

`double.code` is 7 bytes of x86-64 machine code. `double.compiled` is the proof that calling them with `x` always comes back with
`double x`, and is Safe. To read what that promises, read `Leanlean/Call.lean`, and `Leanlean/X86/Target.lean` for how a call goes on Linux.

From here on, normal Lean programs can use those bytes:

```lean
use_compiled double
```

After this, wherever a program says `double`, Lean's own compiler puts in a call to the proved bytes.

The same goes for a function that changes memory:

```lean
def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

compile_def good

#check good.compiled   -- (b : Buf) (h : 0 < b.size) : Returns linux good.code b (good b h)
```

That's 20 bytes: put 7 in a register, store it where the block starts, put the block's length and address where an answer goes, and go back. The proof says that they always come back with
`good b`, and that no byte outside the block changes.

A function that only looks doesn't need to own the memory. Lean's own `@&` marks an argument that's only lent:

```lean
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

compile_def first

#check first.compiled   -- (b : Buf) (h : 0 < b.size) : Returns linux first.code (Lent.mk b) (first b h)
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

### Choices

```lean
def larger (x y : UInt64) : UInt64 := if x < y then y else x

compile_def larger

#check larger.compiled   -- (x y : UInt64) : Returns linux larger.code (x, y) (larger x y)
```

There are two ways through the 17 bytes, and one claim that covers both. It's the same with more questions, with `match`, `&&`, `||` and `b[i]?`.

### Loops

A loop in Lean is a `for`, or a function that calls itself. Both work:

```lean
def gcd (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b

compile_def gcd

#check gcd.compiled
-- (a b : Nat) (a_fits : a < 2 ^ 64) (b_fits : b < 2 ^ 64) : Returns linux gcd.code (a, b) (gcd a b)
```

The claim says that the code always comes back, so a loop has to end. Lean asks for a proof of that when you write the function, and the compiler uses that same proof. A function that Lean
can't see the end of, like a `partial` one, gets no machine code.

The two conditions are there because a Lean `Nat` can be as big as you like, and a register can't.

`gcd` calls itself as the last thing it does, so the machine code jumps back to the start, and it needs no stack. If there's something left to do after the call, each one that isn't done yet
takes a bit of the stack. How many there are depends on the argument, so the claim says that too:

```lean
def sumTo (n : Nat) : UInt64 := match n with | 0 => 0 | n + 1 => sumTo n + .ofNat (n + 1)

compile_def sumTo

#check sumTo.compiled
-- (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns linux sumTo.code n (sumTo n) (32 * n)
```

That's 32 boxes of stack for each step down. The `n` in there is what gets smaller each time, and it can't get smaller more than `n` times. `room` says that it has to be less than 2 GB in all.

### Calling another function

The compiler puts what a function does right where it's used. Lean's own `@[noinline]` asks for a call instead:

```lean
@[noinline] def tripled (x : UInt64) : UInt64 := x + x + x
def nineTimes (x : UInt64) : UInt64 := tripled (tripled x)

compile_def tripled
compile_def nineTimes

#check nineTimes.compiled   -- (x : UInt64) : Returns linux nineTimes.code x (nineTimes x) 32
```

That's one proof for both, about all 54 bytes. The 32 is how much of the stack they need together. Where a claim has no such number, it's 0.

A function that owns a block can lend it to another one in the middle, get it back, and write to it again.

On Arm there are no calls, no choices and no loops yet. There, the compiler opens those functions up where it can.

### New memory

`Buf.new n` asks for a block of `n` boxes, in a `do` block:

```lean
def copy (b : @& Buf) : New Buf := do
  let ⟨c, _⟩ ← Buf.new b.size
  return copyInto b c 0

compile_def copy

#check copy.compiled
-- (b : Buf) (heap : Heap) (b_size_fits : b.size < 2 ^ 64) : Runs linux copy.code (Lent.mk b) (copy b) heap 120
```

If there's no room, that's an ordinary error. Lean's `try … catch` handles it, `throw` makes one, and an error that you don't catch goes to whoever called you:

```lean
def orSmaller (n : Nat) : New Buf := do
  try
    let ⟨b, _⟩ ← Buf.new n
    return b
  catch _ =>
    let ⟨b, _⟩ ← Buf.new 16
    return b
```

You never have to give a block back. When nobody uses it any more, the compiler puts that in, also when there's an error. `b.free` does it at a moment that you choose, and after that Lean
doesn't let you use `b`.

The type is `New Buf` and not `Buf`, because in Lean the same question always has the same answer. If `Buf.new 16` were simply a block, then asking twice would give the same block twice. A
function that asks for no memory stays as it is.

`Runs` says that the code always comes back, with an answer or with the error. The heap decides which one, so the code can't say that memory ran out when there's enough. And no box gets lost:
each one that the function was given or took is in its answer or back in the heap.

The heap is a Lean function too, in `Leanlean/Heap.lean`, and it's compiled and proved like everything else. It keeps its notes inside the free memory, and it puts blocks that touch back
together. A program asks Linux for one big block when it starts, and `Heap.make` makes a heap of that.

### Calling C

Nobody has proved what a C function does, so the compiler says no, unless you ask for it by name:

```lean
@[noinline] def square (x : UInt64) : UInt64 := x * x
def polynomial (x : UInt64) : UInt64 := square (x + 1) + tripled x

c_code square stack 0 := "uint64_t square(uint64_t x) { return x * x; }"
compile_def polynomial trusting square

#check polynomial.compiled
-- (real : RealChip) (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x)) (x : UInt64) :
--   Returns (linuxOn real) polynomial.code x (polynomial x) 32

#trusts polynomial   -- 'polynomial' trusts this code to do what it should, without a proof: square
#trusts nineTimes    -- 'nineTimes' trusts no other code. It's proved all the way down.
```

`trust_square` is a condition of the claim: *if* these bytes square a number, *then* the whole program is right. Everything that calls `polynomial` gets the same
condition. If the C is wrong, the condition is false, and then the claim says nothing.

`linuxOn real` stands for a real chip: it does what our description says, and more. C needs that, because it uses instructions that we haven't described. What's proved for `linux` holds
there too, with no condition: that's `on_real`.

### Working out what a function needs

The use-it-once check also works out what a function needs of the things it's given. Nobody has to write that down, so Lean's own functions work on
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
| | `Leanlean/Show.lean` | how Lean prints a few of these things |
| 3 | `Leanlean/Hardware.lean` | what a machine is, how big its addresses are, and what it says about its own steps |
| 4 | `Leanlean/Safe.lean` | what Safe means, and three proofs of what it's worth |
| 4 | `Leanlean/Together.lean` | many programs at once: one writer or any number of readers |
| 4 | `Leanlean/Buf.lean` | a block of memory that you own |
| 4 | `Leanlean/Uses.lean` | how often something may be used |
| 4 | `Leanlean/Once.lean` | the use-it-once check |
| 5 | `Leanlean/Call.lean` | what it means that machine code computes a function |
| 5 | `Leanlean/Account.lean` | part of the compiler's proof: what permissions say about memory |
| 5 | `Leanlean/Run.lean` | part of the compiler's proof: a run whose steps are all known |
| 5 | `Leanlean/Middle.lean` | the small language between Lean and machine code, and what it means |
| 5 | `Leanlean/Loop.lean` | what a `for` loop is, as a function that calls itself |
| 5 | `Leanlean/Glue.lean` | part of the compiler's proof: small facts that the command puts together |
| 5 | `Leanlean/Read.lean` | going through a Lean function, once for every way through it |
| 5 | `Leanlean/Heap.lean` | the memory that nobody uses: handing it out and taking it back |
| 5 | `Leanlean/New.lean` | functions that ask for memory, and what their machine code promises |
| 5 | `Leanlean/ReadNew.lean` | going through such a function |
| 5 | `Leanlean/Compile.lean` | the command `compile_def` |

Those work for any chip, and for any size of address up to 64 bits: the description of the hardware says how big one is. Then there's a set of files for each kind of computer:

| Layer | x86-64 with Linux | Arm | What it says |
| ----- | ----------------- | --- | ------------ |
| 3 | `X86.lean` | `Arm.lean` | the chip: seventeen instructions, or five on Arm |
| 5 | `X86/Target.lean` | `Arm/Target.lean` | how programs there call each other |
| 5 | `X86/Straight.lean` | `Arm/Straight.lean` | part of the proof: running a few instructions |
| 5 | `X86/Code.lean` | `Arm/Code.lean` | from the middle to bytes, and the rest of the proof |
| 5 | `Heap/Code.lean` | | the heap as machine code |
| 5 | `X86/Real.lean` | | what's proved for our description holds on every real chip |
| | `X86/C.lean` | | getting the bytes of a C function, and seeing what a claim trusts |
| | `X86/Native.lean` | | calling the bytes from a normal Lean program |

To know what the compiler promises, read the chip, the target and `Call.lean`, and for functions that ask for memory also `Goes` and `Runs` in `New.lean`. Nobody has to read the rest of layer 5.

`compile_def f for arm` makes `f.arm.code` and `f.arm.compiled`.

`Tests/` tries the definitions out:

- `Functions.lean`: all the functions that get compiled, as normal Lean functions with normal proofs.
- `Refused.lean`: functions that cheat with their memory, and others that the compiler says no to.
- `X86/Compiled.lean` and `Arm/Compiled.lean`: `double`, `good` and a few others as machine code.
- `X86/Lending.lean` and `Arm/Lending.lean`: functions that look at memory they were lent, many readers at once, and code that misuses a loan.
- `X86/Calls.lean`: functions that call other functions, loans that end in the middle, and code that cheats with the stack.
- `X86/Choices.lean`: functions with several arguments, choices and loops.
- `X86/LoopCheats.lean`: wrong and harmful code for those, like a loop that goes one byte too far.
- `New.lean` and `X86/New.lean`: functions that ask for memory, proofs about them, and their machine code.
- `X86/NewCheats.lean`: giving a block back twice, using it afterwards, losing it, handing it out twice, and saying that memory ran out when it didn't.
- `X86/CallsC.lean`: functions that call C, what gets refused, and what a condition is worth if it's false.
- `Before.lean`: the promise as it was before calls and several arguments, and as it was when every address had 64 bits, word for word, and the proof that none of it got lost.
- `X86/Cheats.lean` and `Arm/Cheats.lean`: wrong and harmful machine code that can't pass for `good`.
- `X86/Native.lean`: a normal Lean program that calls the bytes.
- `Once.lean`: what the use-it-once check lets through, what it refuses, and every way we found to try to get around it.
- `Permissions.lean`: what goes wrong if permissions are defined another way.
- `Toy.lean` and `Safety.lean`: a tiny made-up machine, a few programs that are safe, and eleven that aren't.
- `Gaps.lean`: harmful programs that the first sketch of Safe let through, and what today's version still lets through.
- `Sizes.lean`: a tiny made-up machine with addresses of any size, the promise for a piece of its code, and a check that the shared files never say how big an address is.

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
- A claim about `linux` with nothing in front of it trusts no other code. If there's a `trust_…` in front, it's only as good as that. `#trusts f` reads the claim
  and says which. It doesn't tell you if the condition is true.
- A condition about C is about its bytes and nothing else. So it's honest only for C that stands on its own: no variables that outlive the call, no `malloc`, no
  calls to other code. `c_code` says no if it sees one of those in the compiled file. That only catches mistakes. C that writes to an address that it made up still gets through. What counts
  is the condition in the claim.
- `stack 0` after `c_code` is part of that condition: that the C needs no more than that. Nobody checks the number.
- A claim about a function on a `Nat` is only about numbers that fit in 64 bits. The condition is in the claim, so whoever calls the function has to know that they do. The same goes for the
  length of a block, if the function compares it with something.
- Nobody checks while a program runs that there's as much stack left as the claim says. If there isn't, the program runs into a page that it may not touch, and Linux stops it.
- Safe takes `done`, what counts as finished, from whoever makes the claim. With "everything is finished", never getting stuck
  means nothing. For compiled code it's fixed: the core is back at whoever called.
- The description of the chip is trusted too. It covers one core that nobody interrupts, and it doesn't say how long anything takes. It
  takes every address for plain memory. On Linux that means: whoever calls the code hands over only addresses where there's really memory. Safe
  code never touches any others.
- On Linux you also trust Linux: that it keeps a program's registers and memory as they were whenever it takes over for a moment.
- Calling the bytes from a normal Lean program adds Lean's own compiler, the C compiler behind it and the linker to what you trust. They have to
  put the bytes in the program as they are, and call them by the rules. For a function on numbers that's all. For one on a block there's also a
  bit of C that finds the bytes of a Lean array. It's in `Tests/X86/Native.lean`.
- `use_compiled` works in programs that are compiled. `#eval` can't run a function after that.
- The size of an address comes from the hardware, but the numbers in registers have 64 bits everywhere. That fits x86-64, 64-bit Arm, 64-bit RISC-V and WebAssembly, where addresses have
  32 bits and numbers can still have 64. A chip whose registers are smaller than that doesn't fit yet. `Buf`, `Heap` and `New` alone mean 64-bit addresses, and `Buf bits` means any size.
- `compile_def` can so far only work out addresses that are as wide as a register. Both kinds of computer that it makes code for are like that. It says no to anything else.
- A number in memory has its lowest byte first, `lowestFirst`. Lean doesn't pick that by itself: a function that looks at the bytes of a number has to name the order. The heap's own notes
  and `compile_def`'s account of eight bytes at once use that order on every computer, so a chip that does it the other way around has to turn them, and the answers stay the same.
- What a `Buf` is in a running program (its length in one register, its address in the next, and its bytes in memory) is part of the
  claim. That's `Passed Buf` in `Buf.lean`.
- All new memory comes from one heap, and that comes from a block that somebody brings when the program starts. In `Tests/X86/Native.lean` that's a bit of C that asks Linux, `boxesFromLinux`
  in `X86/Native.lean`. You trust that C, and Linux: if it answers with an address, those boxes are there, and nobody else in the program has them. Linux often promises more memory than the
  computer has. If it can't keep that promise later, it stops a program, and no program can see that coming.
- The heap doesn't grow while a program runs. When it's full, that's the error, even if Linux still has memory.
- Memory can be there, but in pieces that are too small. Then `Buf.new` says no too. The claim says when it works: if there are `n + 16` free boxes in a row, with `n` at least 16.
- Nobody promises how many blocks a function holds on to at the same time. `Goes` leaves it open when exactly a block that nobody uses any more goes back.
- A forgotten block can go back only if the function answers in `New`. Any other function has to give back what it owns, or gets no code.
- A program that may be handed memory again later can say by itself that it got it back. `Gaps.lean` shows it. Closing this
  takes a rule about two programs together.
- A loan can start and end in the middle of a function, with a call. There's no way yet to lend something to another program that runs at the same time.
- `side_by_side` lets the programs take turns, one step at a time. Real cores are looser than that about the order in which others see their
  writes. That can't matter while nobody looks at what somebody else writes, but the last step of that argument isn't proved here.
- A `UInt8` or a `Bool` takes up a whole register, with zeros in front. Not every C compiler makes sure of the zeros when it passes one.
- The use-it-once check isn't proved. It's there for early, readable errors. The compiler doesn't rely on it: it keeps its
  own account of every permission, and that account is proved right.
- The check sees functions that are written in a file. A program that adds functions to Lean behind its back gets past it.
- It sometimes says no when nothing is wrong, like for a `for` loop over a list of blocks. `Tests/Once.lean` has those.
- Lean's own compiler throws away writes through a pointer. Only `compile_def` turns those into code that writes.

## Check it

```sh
lake build
```

This needs [Lean](https://lean-lang.org/install/) and nothing else. The C compiler for `c_code` comes with it. If it finishes, every proof in every file was checked: `Checks.lean` runs last, and it fails if a
file isn't part of the build, if anything rests on more than Lean's own three axioms (an unfinished proof does), or if Lean's separate checker doesn't accept a proof. GitHub runs the same on
every pull request, and on `main` after a merge.

To run the compiled code on your own computer, from a normal Lean program (Linux, on an Intel or AMD chip):

```sh
lake exe native
```

To compare the description of x86-64 with the chip of your own computer, one instruction at a time, and to try the compiled code with everything
around it checked:

```sh
sudo apt install llvm python3       # llvm-mc reads the same bytes, to see if it agrees
lake env lean --run scripts/CasesX86.lean | scripts/compare_x86.py
```

And the same for Arm, with an emulator:

```sh
sudo apt install qemu-user llvm
lake env lean --run scripts/CasesArm.lean | scripts/compare_arm.py
```
