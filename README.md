# LeanLean

**LeanLean is a proved way to get from Lean to machine code.** It isn't a new language. You write real Lean functions, prove things about them the normal way, and those same functions become machine code that is proved to do exactly what they say.

Today Lean turns a function into C, and a C compiler does the rest, with no proof of the whole path. LeanLean goes straight to machine code. It's a normal Lean library, so Lean itself hasn't had to change. The first big test is compiling Lean itself, for ordinary 64-bit Linux PCs and servers.

Everything made with Claude Duet.

Everything here has one of three jobs:

- **State the proof:** describe memory and the chip, and say what Safe means.
- **Do the compiling:** the compiler and its proof, then Lean's runtime.
- **Control memory yourself:** `Buf`, permissions and the use-it-once check. This is the one real addition to Lean. Ordinary programs don't need it, but a runtime or a driver written in Lean does.

Something belongs here if the compiler needs it to be correct, or if we need it to write low-level code in Lean.

**What "proved" means here:** each compiled function comes with a theorem about its exact bytes, and Lean's own checker has accepted the proof. The theorem says that a call always comes back with the answer that the Lean function gives, and that it changes no memory that isn't its own. Three things to know about that:

- **The command isn't proved.** `compile_def` makes the bytes and the proof together. If it gets something wrong, the proof doesn't check, and you get an error and no code. So nobody has to trust the command.
- **Memory can run out.** A function that needs new memory, like one that makes a list, can also answer that there wasn't enough. Its theorem says when that can happen, and how much stack a call needs.
- **It's about a description.** The theorem is about the chip as we wrote it down. [What you have to trust](#what-you-have-to-trust) has the whole list.

**How far it is:** Lean has checked everything in layers 2 to 5 below.

- **Functions:** they can choose, loop, take several arguments, call each other and small C functions, ask for new memory, calculate, and work with bits, lists, arrays, strings, functions and types of your own. [What it can compile](#what-it-can-compile) has the limits. Much of ordinary Lean still gets an error.
- **Where they run:** normal Lean programs on x86-64 Linux can call the ones that work with plain numbers, and many that only look at lists, arrays and strings. For blocks of memory they need a bit of C in between. The ones that make lists and other values run only inside our own whole programs so far. Everything compiles for 64-bit Arm too, each function with its proof. That code has run on a real Arm chip, but normal Lean programs can't call it yet.
- **Whole programs:** two kinds work, on x86-64 Linux, with nothing in them from Lean's runtime or from C. One prints a number, and the other shows one picture after the other. That one [plays Game of Life](#a-whole-program). The rest of layer 6 is still a sketch.

![Game of Life: a pattern in the top left corner sends out gliders, one after the other](site/life.gif)

*That's the program. It's an ordinary Lean `main`, compiled to a file of 60,840 bytes, with a proof that every cell in every picture is the way the rules say. The video is drawn from what it printed.*

This file is the design. Apart from the sketch in layer 6, every piece of Lean in it also stands in the code, and the build stops if the two don't match.

## What it looks like

```lean
import LeanLean
import LeanLean.X86.Native
open LeanLean

@[grind] def double (x : UInt64) : UInt64 := x.wrappingAdd x
theorem double_eq (x : UInt64) : double x = 2 * x := by grind

compile_def double
use_compiled double
```

- **Math:** double(x) = (x + x) mod 2⁶⁴, and for every x that's 2x mod 2⁶⁴. Then double.native = double, and double.native runs double.code.
- **English:** the first two lines are a normal function and a normal proof. `x.wrappingAdd x` is the same as `x + x`, but it [says](#no-made-up-answers) that a number that gets too big starts again at 0. `compile_def` makes the machine code and its proof. After `use_compiled`, every compiled Lean program that says `double` runs the proved bytes.

`double.code` is 7 bytes of x86-64 machine code, and `double.compiled` is the proof about them:

```lean
#check double.compiled   -- (x : UInt64) : Returns linux double.code x (double x)
```

- **Math:** for every x, calling double.code with x always comes back, with double(x)
- **English:** the bytes do what the Lean function does, and they're Safe. [Layer 5](#layer-5-the-compiler) says what `Returns` promises, word for word.

The rest of this file calls such a theorem `f_compiled`. Those stand in `Tests/`, and each one is `f.compiled` under another name.

`use_compiled` only works if the proof is there. It uses Lean's own `@[extern]` and `@[csimp]`, and so far it's for functions on `UInt64`, `UInt8`, `Bool`, and [lists and types of your own](#lists-and-types-of-your-own) that are marked `@&`. It works in programs that are compiled: `#eval` can't run a function after that. For Arm, `compile_def double for arm` makes `double.arm.code` and `double.arm.compiled`. There's no `use_compiled` for Arm yet.

## Build it

```sh
lake build
```

This needs [Lean](https://lean-lang.org/install/) and nothing else. The C compiler for `c_code` comes with it. If it finishes, every proof in every file was checked, and none of them is unfinished or rests on more than Lean's own three axioms. The same happens on `main` after a merge, always from nothing: on our own server when it's free, and otherwise on GitHub's computers. On a pull request it starts from what `main` has built, and builds and checks what changed and everything that uses it. It also runs the compiled code on an x86-64 and on an Arm computer, with the commands below.

**What it takes:** `main` gets built on Linux, on Intel and AMD chips and on 64-bit Arm. We haven't tried a Mac or Windows yet. If you only want to see something run, `lake exe program` [below](#play-the-demo) is the quick way. Measured on December 27, 2026, on a cloud computer with 4 cores (an Intel Xeon at 2.1 GHz), starting from nothing. It grows with the code:

| | Time | Most memory at once | On the disk |
| --- | --- | --- | --- |
| `lake exe program`, only the demo and what it's made with | 7 minutes | 3 GB | 0.7 GB |
| `lake build`, everything, with every proof checked again at the end | 30 to 40 minutes | 7 to 9 GB | 2 GB |

Lean itself comes on top: 660 MB to download, and 3.4 GB on the disk. After the first time, a build only does again what has changed. If the memory is too small, `LEAN_NUM_THREADS=2 lake build` can help. It works on fewer files at the same time, and takes longer.

A merge doesn't wait for the check of `main`. We test a pull request before it goes in, and GitHub checks it too, but what counts is the check of `main` right after the merge. Until it has passed, the newest `main` can have something in it that doesn't hold. If it doesn't pass, an issue called "Main doesn't pass its check" opens by itself, and closes once `main` passes again. When merges come close together, the newest one gets checked, with all the others in it. The [site](https://leanlean.fillinger.xyz) shows only proofs that passed on `main`, and says from which version. On your own computer, `lake build` tells you for the version you have.

### Play the demo

To make [a program that's all ours](#a-whole-program), and run it, on Linux with an Intel or AMD chip. This doesn't need `lake build` first:

```sh
lake exe program
./life
```

That's Game of Life, in the folder `Demo`. The normal build leaves it out. GitHub builds it, checks its proofs and runs it when one of its own files changes, and once a day if anything else has. So a change to the compiler can break it, and then this badge is red a day later at most:

[![Check the demo](https://github.com/colsephiroth/leanlean/actions/workflows/demo.yml/badge.svg?branch=main)](https://github.com/colsephiroth/leanlean/actions/workflows/demo.yml)

Lean checks the demo's proofs while it builds it. `lake build DemoChecks` checks them all once more, and everything else with them.

It plays for 42 seconds, in a window with at least 64 letters in a line and 23 lines. That's for Linux itself. On Windows, WSL has a real Linux in it, so it should work there. Nobody has tried that yet.

### Run and compare the compiled code

To run the compiled code on your own computer, from a normal Lean program (Linux, on an Intel or AMD chip):

```sh
lake exe native
```

To compare the description of x86-64 with the chip of your own computer, one instruction at a time, and to try the compiled code with everything around it checked:

```sh
sudo apt install llvm python3       # llvm-mc reads the same bytes, to see if it agrees
lake env lean --run scripts/CasesX86.lean | scripts/compare_x86.py
```

To compare the description of Linux with the Linux of your own computer, and to run the whole programs one instruction at a time next to what Lean says:

```sh
sudo apt install binutils python3   # readelf reads the same files, to see if it agrees
lake env lean --run scripts/CasesLinux.lean | scripts/compare_linux.py
```

And the same for the Arm chip. On an Arm computer with Linux, this uses its own chip, and anywhere else an emulator:

```sh
sudo apt install llvm python3       # and qemu-user for the emulator
lake env lean --run scripts/CasesArm.lean | scripts/compare_arm.py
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
10. **No made-up answers unless the name says so.** `wrappingAdd` may start again at 0, because it says that it does. A plain `+` means that the answer fits.

## The layers

| Layer | What it is | Built on |
| --- | --- | --- |
| 1. Lean | Lean's own logic and its proof checker | nothing |
| 2. Memory and permissions | Bytes, and who may use which of them | 1 |
| 3. Hardware | Each kind describes itself: a core, a GPU, an AI chip | 2 |
| 4. Safe | Pieces that can't be used wrongly, such as `Buf` | 2 and 3 |
| 5. The compiler | Turns a Lean function into machine code, with a proof | 3 and 4 |
| 6. Programs | Lean's runtime first, then Lean itself, then anything | 4 and 5 |

Lean isn't told about computers anywhere. Layers 2 and 3 are where we describe them.

## Layer 2: memory and permissions

### Memory

```lean
abbrev Address (bits : Nat) := BitVec bits
abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev Mem (bits : Nat) := Address bits → Byte
```

- **Math:** Address(n) = {0, …, 2ⁿ − 1}, Word = {0, …, 2⁶⁴ − 1}, Byte = {0, …, 255}, and Mem(n) = the functions from Address(n) to Byte
- **English:** memory is a long row of numbered boxes with one byte in each. An address is the number of a box, and a word is what fits in a register.

`bits` is the size of an address, and the hardware says how big that is. The definitions here work for any size up to 64 bits. When you write Lean, `Buf`, `Heap`, `Ptr` and `New` alone mean 64-bit addresses.

### A piece of memory

```lean
abbrev Piece (bits : Nat := 64) := Address bits → Option Byte

def Piece.Apart (a b : Piece bits) : Prop := ∀ x, a x = none ∨ b x = none

def Piece.join (a b : Piece bits) : Piece bits := fun x => (a x).or (b x)
```

- **Math:** a piece is a partial function from Address(n) to Byte. Apart(a, b) means dom(a) ∩ dom(b) = ∅, and join(a, b) = a ∪ b.
- **English:** a piece is some of the boxes, and what's in them. Two pieces are apart if they share no box. Then you can join them into one, or cut one into two.

### Permissions

A pointer is split in two. The **address** is just a number, and anyone may copy it. The **permission** is the right to use what's there. That's the part you own, and it can be used only once.

```lean
structure Ptr (α : Type) (bits : Nat := 64) where
  addr : Address bits

structure Permission (c : Erased (Piece bits)) : Type where
  private mk ::

abbrev Owns (p : Ptr α bits) (x : Erased α) : Type := Permission (.mk (p.holds x.out))

@[extern "leanlean_read"]
def Ptr.readIn (p : Ptr α bits) (x : Erased α) {c : Erased (Piece bits)} (_own : @& Permission c)
    (_h : (p.holds x.out).PartOf c.out) : α := x.out

@[extern "leanlean_write"]
def Ptr.write (p : Ptr α bits) {x : Erased α} (_own : Owns p x) (y : α) : Owns p (.mk y) := ⟨⟩
```

- **Math:** write p ↦ x for "p holds x, and I own it". If c is a permission's piece and (p ↦ x) ⊆ c, then readIn(p) = x. After write(p, y), p ↦ x has become p ↦ y.
- **English:** to read, you show any permission that covers the place, and you keep it. So you can show it to as many functions as you like. To write, you hand it in and get back one that says what's there now.

That's all lending is: Lean's own `@&`, with no new kind of permission. A loan lasts for the whole call, and once every loan is back, the permission is yours to write with again. Reading a block is Lean's own `b[i]` or `b[i]?`.

A permission belongs to a piece of memory, and `Owns` is the permission for the piece at a pointer. The value inside it is there only for the proof, and `Erased` is Lean's own mark for that. What's left of the permission is empty, and our compiler has to drop it.

Lean's own compiler thinks nobody needs our writes, so it throws them away. That's why ours starts from the function itself, not from Lean's compiled version.

A number bigger than a byte has no order of bytes by itself, because chips don't agree on which one comes first. Whoever looks at a number's bytes in memory has to name an order:

```lean
@[instance_reducible] def lowestFirst : Stored UInt64

example (p : Ptr UInt64 bits) {x : Erased UInt64} (own : Owns p x) : UInt64 := p.read own
-- error: failed to synthesize instance of type class Stored UInt64
```

- **Math:** lowestFirst says that byte k of x is ⌊x / 2⁸ᵏ⌋ mod 2⁸. There can be other orders.
- **English:** that way a function gives the same answer on every chip. The heap's notes always use `lowestFirst`, and so does the compiler's account of eight bytes at once. A chip that does it the other way around has to turn the bytes.

### The four things you can do with one

| | What it means | Where it's used |
| --- | --- | --- |
| **Own** | One holder, who may read and write | Everywhere |
| **Lend** | Any number of readers, and no writer until they're done | Functions that only look. Lean's `@&` marks it |
| **Cut and join** | One permission becomes two, and back | Lists, and arrays shared out over a GPU |
| **Hand over** | You give it away, so you can't use it any more | Threads, devices and GPUs |

One rule covers all four: **a piece of memory has one writer or any number of readers, never both at once.**

## Layer 3: hardware

### Steps

```lean
structure Hardware (bits : Nat) (Event : Type) where
  Core    : Type
  step    : Core × Mem bits → Option ((Core × Mem bits) × List Event)
  reads   : Core × Mem bits → Address bits → Prop
  writes  : Core × Mem bits → Address bits → Prop
  gives   : Event → Address bits → Prop
  gets    : Event → Address bits → Prop
```

- **Math:** S = Core × Mem(n) for a number n that the hardware says, a partial function step : S ⇀ S × Event\*, two relations between states and addresses, and two between events and addresses
- **English:** a machine's state is its core and the memory. Each step takes it to the next state and may do something that can be seen from outside, or it stops. The hardware says which boxes a step reads and writes, and which ones an event gives away or gets.

Writing isn't the same as changing. Storing a 5 where there's already a 5 changes nothing, but it's still a write.

The memory is kept apart from the core, so "the same core with other memory" has a clear meaning. The rule for reading needs that.

### What every kind of hardware has to prove

Writing:

```lean
variable {bits : Nat} {Event : Type} (h : Hardware bits Event)

def Hardware.LeavesAlone (own : Address bits → Prop) (s : h.S) : Prop :=
  ∀ t es, h.step s = some (t, es) → ∀ a, ¬ own a → ¬ h.writes s a ∧ t.2 a = s.2 a
```

- **Math:** if s steps to t, then for every address a that isn't owned, a ∉ writes(s) and mem(t)(a) = mem(s)(a)
- **English:** a step writes only to memory that it owns, and everything else stays as it was.

Reading:

```lean
def Hardware.LooksSame (may : Address bits → Prop) (s s' : h.S) : Prop := s.1 = s'.1 ∧ ∀ a, may a → s.2 a = s'.2 a

def Hardware.LooksOnlyAt (may : Address bits → Prop) (s : h.S) : Prop :=
  (∀ a, (h.step s).isSome → h.reads s a → may a) ∧
  ∀ s', h.LooksSame may s s' →
    (h.step s = none ∧ h.step s' = none) ∨
    ∃ t t' es, h.step s = some (t, es) ∧ h.step s' = some (t', es) ∧ h.LooksSame may t t'
```

- **Math:** if s has a next step, then reads(s) ⊆ may. If s and s′ have the same core and agree on may, then both stop, or both step with the same events to states that agree again.
- **English:** a step reads only what it may look at, and nothing else can change what it does.

Kinds of hardware stay separate, because new ones will keep coming and we can't guess them. What they share is the permission rules. A core can hand an array to a GPU and get it back without knowing how the GPU works.

### Our x86-64

**The target is `x86_64-unknown-linux-gnu`: an ordinary Intel or AMD chip running Linux.** Compiled functions run on a real chip from the start, normal Lean can call them, and Lean's own C runtime can be replaced piece by piece.

Our description has thirty-five instructions:

- **Numbers:** copy a register, copy only its lowest byte or its lowest four, copy one only if two numbers weren't equal, put a number below 2³² in one, add, subtract, compare, multiply and divide.
- **Bits:** and, or, exclusive or, not, and move all bits to the left or to the right.
- **With a number inside:** add, subtract, compare, and, or, and move bits to the left or to the right, where the second number stands in the instruction itself.
- **Memory:** load a byte, store a byte, load eight bytes, store eight bytes, push a register onto the stack and pop one off it.
- **Where to go on:** call, return, and four jumps. One always jumps, one jumps if two numbers weren't equal, one if the first wasn't below the second, and one goes on at an address that's in a register.

They take 1 to 9 bytes, so it matters that no bytes can be read two ways:

```lean
theorem decode_iff (f : Nat → Byte) (i : Instr) : decode f = some i ↔ Fits f i
```

- **Math:** decode(f) = i if and only if f(k) = bytes(i)ₖ for every k < |bytes(i)|
- **English:** it finds an instruction exactly when that instruction's bytes are there. So a person only has to read the table of bytes, and what each instruction does.

Some instructions mean something only at the right moment:

```lean
def Core.Able (c : Core) : Instr → Prop
  | .div s => (c.r rdx).toNat < (c.r s).toNat
  | .jne _ | .movne _ _ => c.flags.zero ≠ none
  | .jae _ => c.flags.carry ≠ none
  | _ => True
```

- **Math:** able(div s) means rdx < s, so s ≠ 0 and ⌊(2⁶⁴ · rdx + rax) / s⌋ < 2⁶⁴. An instruction that looks at a flag is able if that flag is known, and all the others always are.
- **English:** the chip stops a program that divides by zero, or if the answer is too big for its register. And after some instructions, like `imul`, Intel's manual doesn't say what's in some of the flags. Code that divides at the wrong moment, or looks at such a flag, has no meaning here, so it gets no proof.

### Our Arm

**The target is any 64-bit Arm core that follows Arm's own rules for calls (AAPCS64).** Nothing about it needs an operating system, and Linux on Arm follows the same rules, so the same bytes are right for both.

This description has twenty-eight instructions, and they do nearly the same: put a number below 2¹⁶ in a register, change the next 16 bits of one, copy only the lowest byte, add, subtract, compare, multiply, divide, multiply and take that away from another number, the same six for bits, load and store a byte or eight bytes, call, return, and the same three jumps. Four have a number inside: add, subtract and compare, also for the stack pointer, and one that takes out some of the bits and moves them. Each one takes 4 bytes. Three things are different from x86-64:

- **A call puts the return address in a register,** `x30`, and not on the stack. A function that calls another one saves it first.
- **The stack pointer has to be a multiple of 16** when a load or a store uses it. The description gives anything else no meaning, so code that breaks this rule gets no proof.
- **Dividing by zero gives 0,** and nothing stops. That's what Lean says too.

A program with no operating system has to set up memory as ordinary memory first. Until then, a real core refuses to load or store eight bytes at an address that isn't a multiple of 8, and our description doesn't know about that.

### A program with only Linux under it

A chip by itself can work things out, but nobody sees that. A program that wants something from outside asks Linux, with the instruction `syscall`. For the program that's one step, and `process` in `X86/Linux.lean` says what comes of it. Everything else that a program does is what the chip's description says. So far a program can ask for three things: write some bytes to its standard output, wait for a while, and quit.

Linux decides things that nobody can know beforehand. It may take only some of the bytes, or wake the program up too early, or say that something went wrong. But `step` has one outcome. So what Linux is going to say stands in the state from the start, as a list of replies that the program can't look at:

```lean
structure Reply where
  took  : Nat
  error : Option (Fin 4095)
  rcx   : Word
  r11   : Word

inductive Event where
  | wrote (bytes : List Byte)
  | waited (nanos : Nat)
  | refused
  | quit (code : Byte)
  deriving DecidableEq, Repr
```

- **Math:** let r be the next reply to a program that wants to write the n boxes from a on, and k = min(took(r), n). Then m(a), …, m(a + k − 1) come out, and the program gets 2⁶⁴ − e for error number e, or k if there's none. `refused` shows if there's an error, or if k = 0 < n. If the program wants to wait for t nanoseconds instead, waited(t) shows and it gets 0, or `refused` shows and it gets 2⁶⁴ − e.
- **English:** Linux takes some of the bytes and says how many, or it says no. A program that waits does nothing for at least so long. `rcx` and `r11` have anything in them after that, because Linux promises nothing about those two. Any claim about a program has to hold for every list of replies. However a run went, there's a list with just what Linux said, so nothing is left out.

This is the first hardware here with something to see from outside. A write reads the boxes that it's asked to write, so a safe program can only print what's its own or what it was lent.

**What it leaves out:** Linux can stop a program at any moment, like when somebody presses Ctrl-C, or when a program writes to another one that's gone. No program can see that coming. A write can also take forever, if nobody reads what comes out, and a wait can take longer than it should, but not shorter. And what Linux took isn't on a disk yet, only out of the program's hands.

### Starting from a file

Linux gets a program from a file. In front it says which bytes go where in memory, and where to begin. `loads` in `X86/File.lean` says what Linux makes of such a file, for the few kinds that we need, and that's trusted. `file` makes one, and that isn't trusted:

```lean
theorem loads_file (code : List Byte) (memory : Nat) (short : front + code.length ≤ 2 ^ 27) (some_ : 0 < memory) (small : memory ≤ 2 ^ 31 + 2 ^ 30) :
    loads (file code memory) = some ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file code memory, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩]⟩
```

- **Math:** for |code| ≤ 2²⁷ − 232 and 0 < memory ≤ 2³¹ + 2³⁰, loads(file(code, memory)) is the whole file at 4194304, `memory` zeros at 2²⁸, and the first byte of the code to begin with
- **English:** Linux gets out of the file what went in. The program may look at the file and run it, but not change it. The zeros are its own memory, which it may change but not run. Linux makes a stack for each program too, but how big that is depends on the computer. Ours bring their own, so the claim can say that it's big enough.

## Layer 4: Safe

### What Safe means

```lean
def may (own lent : Address bits → Prop) : Address bits → Prop := fun a => own a ∨ lent a

structure Safe (h : Hardware bits Event) (handed lent later : Address bits → Prop) (done : h.S → Prop) (start : h.S)
    (own : h.S → Address bits → Prop) : Prop where
  begins  : ∀ a, own start a → handed a
  goesOn  : ∀ s, h.Reaches start s → done s ∨ (h.step s).isSome
  alone   : ∀ s, h.Reaches start s → ∀ s', h.LooksSame (may (own s) lent) s s' → h.LeavesAlone (own s) s'
  blind   : ∀ s, h.Reaches start s → h.LooksOnlyAt (may (own s) lent) s
  inside  : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.gaveAway es a → own s a
  honest  : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, own t a → (own s a ∧ ¬ h.gaveAway es a) ∨ h.given es a
  allowed : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.given es a → later a
```

- **Math:** own(start) ⊆ handed. For every state s that start can reach: s is a proper end or has a next step, writes(s) ⊆ own(s), and reads(s) ⊆ own(s) ∪ lent. If s steps to t, then own(t) ⊆ (own(s) minus what it gave away) ∪ what it was given, what it gave away is in own(s), and what it was given is in later.
- **English:** the program writes only to what's its own, looks only at that and at what it was lent, and never does something that has no meaning. It can't give away what it doesn't own, and it can't claim to own something that nobody gave it. `later` is what it may be handed while it runs, which is usually nothing. A program's own code is lent to it, so it can't change it.

What that gets you, proved for every safe program, whatever its proof claims that it owns:

```lean
theorem Safe.never_damages (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s) (a : Address bits)
    (now : ¬ handed a) (ever : ¬ later a) : s.2 a = start.2 a

theorem Safe.never_writes (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s)
    (goes : (h.step s).isSome) (a : Address bits) (writes : h.writes s a) : handed a ∨ later a

theorem Safe.never_tells (safe : Safe h handed lent nothing done start own) {s : h.S} (hs : h.Reaches start s) (start' : h.S)
    (same : h.LooksSame (may handed lent) start start') :
    ∃ s', h.Reaches start' s' ∧ s'.1 = s.1 ∧ (h.step s').map (·.2) = (h.step s).map (·.2)
```

- **Math:** for every state s it can reach, mem(s)(a) = mem(start)(a) for every a ∉ handed ∪ later, and writes(s) ⊆ handed ∪ later. If later = ∅ and start′ differs from start only outside handed ∪ lent, then start′ can reach an s′ with the same core as s, and the next step of both shows the same events.
- **English:** memory that nobody handed it stays as it was, however long it runs. That includes what it was only lent. It never even writes back the byte that was already there. And if you change memory that nobody handed or lent it, it still does the same, so it can't tell anyone what was in there.

Whoever claims that a program is safe also picks `done`, what counts as finished. If every state counts, "never gets stuck" means nothing, so read `done` in every claim. For compiled functions it isn't a choice: finished means back at whoever called.

Safe means no damage. A program that hangs is still safe, because servers are meant to run forever. Lean already asks normal functions to finish, and marks the ones that might not with `partial`. Safe doesn't say that the answer is right either. Both are extra promises you can add to a function.

### Sharing memory

"One writer or any number of readers" is proved, not assumed:

```lean
theorem side_by_side {h : ι → Hardware bits Event} {handed lent : ι → Address bits → Prop} {done : (i : ι) → (h i).S → Prop}
    {start : ((i : ι) → (h i).Core) × Mem bits} {own : (i : ι) → (h i).S → Address bits → Prop}
    (safe : ∀ i, Safe (h i) (handed i) (lent i) nothing (done i) (start.1 i, start.2) (own i))
    (rule : ∀ i j, i ≠ j → ∀ a, handed i a → ¬ handed j a ∧ ¬ lent j a)
    {now : ((i : ι) → (h i).Core) × Mem bits} (run : Together h start now) (i : ι) :
    ∃ m, (h i).Reaches (start.1 i, start.2) (now.1 i, m) ∧
      (h i).LooksSame (may (own i (now.1 i, m)) (lent i)) (now.1 i, m) (now.1 i, now.2)
```

- **Math:** let handedᵢ ∩ (handedⱼ ∪ lentⱼ) = ∅ for all i ≠ j. If the programs together reach (c, m), then each i alone reaches (cᵢ, mᵢ), and mᵢ agrees with m on everything i may look at.
- **English:** start any number of safe programs in one memory and let them take turns in any order. If nobody was handed what someone else owns or was lent, each one runs as if it were alone.

### Two ways to be safe

- **The easy way:** simple rules that Lean checks by itself, like Rust's. Most code never needs more.
- **The open way:** when the simple rules say no, you prove it yourself with permissions. Whoever uses your piece sees no difference.

The easy way is built out of the open one, so its rules can be proved and not trusted. One isn't proved yet: the use-it-once check. That's what makes this a limitless Rust: the limit is what's true, not what a fixed checker understands.

### Memory you own

```lean
def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

def bad (b : Buf) (h : 0 < b.size) : Buf × Buf := (b.set 0 7, b)
-- error: `b` is used twice.
-- It was already used up on this line. There's only one: a `Buf` may not be copied.
```

- **Math:** for |b| > 0, good(b) = b\[0 ↦ 7\] and bad(b) = (b\[0 ↦ 7\], b)
- **English:** `good` changes the first item where it sits. `bad` wants the changed block and the original, but there's only one block, so it doesn't build. If you want a copy, you ask for one.

`Buf` alone is a block with 64-bit addresses. A function for blocks on any computer says `Buf bits`, and nothing else about it changes:

```lean
def mark {bits : Nat} (b : Buf bits) (h : 0 < b.size) : Buf bits := b.set 0 7
```

- **Math:** for every n and every block b of Mem(n) with |b| > 0, mark(b) = b\[0 ↦ 7\]
- **English:** `compile_def` takes the size from the computer that it makes code for. On x86-64, `mark` and `good` have the same machine code.

Normal Lean values keep working as they do now. Lean cleans up behind them and copies when it has to. Owning memory is for when you want control.

### How often something may be used

Every type answers two questions: may you copy it, and may you forget it?

```lean
class NoCopy (α : Type)

class NoDrop (α : Type)
```

- **Math:** normally α has a map α → α × α that sends a to (a, a), and a map α → 1. NoCopy(α) takes away the first, and NoDrop(α) the second. A type can have both marks, one or neither.
- **English:** anything may be copied and forgotten unless its type says no. That way today's Lean types need no marks at all.

| | May forget it | Must use it |
| --- | --- | --- |
| **May copy it** | Normal: any number of times. All of today's Lean | Relevant: at least once |
| **May not copy it** | Affine: at most once. `Buf` | Linear: exactly once. A change you must save or throw away |

The related ideas come out of the same two switches:

- **Unique:** nobody else has this. It's true of anything that may not be copied, so it can be changed in place. For normal values, Lean already checks it while the program runs.
- **Zero uses:** it's only there for the proof and is gone when the program runs. Lean already does this for proofs, and for the value inside a permission.
- **Ordered:** exactly once, in a fixed order. It can be built on top of linear: each permission says which one comes next.

### The use-it-once check

Lean runs this check by itself on every new function in a file that imports LeanLean. It's what refuses `bad`, at the second `b`. It also works out what a general function asks of its items, and nobody has to write that down:

```lean
#needs List.reverse     -- works for anything.
#needs List.head?       -- works if α may be forgotten.
#needs List.replicate   -- works if α may be copied and forgotten.
```

- **Math:** reverse needs neither map. head? needs α → 1, because it drops the rest of the list. replicate needs both α → α × α and α → 1, because a list of length 0 forgets the value.
- **English:** Lean's own functions work on memory you own, wherever they can. About half of the functions in Lean's `List` never copy an item, so those work for a list of blocks.

The check isn't proved. It's there for early, readable errors. The compiler keeps its own account of permissions, which is proved, so it refuses bad and made-up permissions without asking the check. The check also stops someone from making up a permission, which Lean's `private` alone doesn't. It sees functions that are written in a file. A program that adds functions to Lean behind its back gets past it, but not past the compiler.

### When something goes wrong

Lean has three ways to take an item out of an array: `xs[i]` needs a proof that `i` isn't too big, `xs[i]?` gives back `some x` or `none`, and `xs[i]!` panics if `i` is too big.

```lean
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]? = some xs[i] ∧ xs[i]! = xs[i] := by simp [h]

example (xs : Array Nat) (i : Nat) (h : ¬ i < xs.size) : xs[i]? = none ∧ xs[i]! = default := by simp [h]
```

- **Math:** with n = |xs|: `xs[i]` is xᵢ and exists only for i < n. `xs[i]?` is xᵢ if i < n, otherwise none. `xs[i]!` is xᵢ if i < n, otherwise a default value.
- **English:** prove it's there, ask if it's there, or hope it's there.

What can fail says so in its type, as in Lean today. That includes asking for memory you own. `xs[i]!` stays, because old programs use it. But a proof about a function that uses it doesn't tell you that there's a default in there, so you get a warning:

```lean
def weekday (names : Array String) (day : Nat) : String := names[day]!
-- If there's nothing there, `names[day]!` quietly carries on with a default value.

def greeting (names : Array String) (day : Nat) : String := "Happy " ++ weekday names day
-- `weekday` can quietly carry on with a default value. It uses `xs[i]!`.
```

- **Math:** weekday(names, d) is names_d if d < |names|, and otherwise "". So greeting(names, d) = "Happy " for every d ≥ |names|.
- **English:** if there's no such day, nothing stops. The greeting just has no name in it. The first warning is about the spot itself, and the second one is about a function that you call.

The same goes for math that has no answer. On natural numbers, `3 - 5` is 0 in Lean, and so is `7 / 0`. Nearly every `-` in a program is fine, so there's only a warning if Lean can't rule the odd case out:

```lean
def moneyBack (paid price : Nat) : Nat := paid - price
-- If `paid` is smaller than `price`, `paid - price` quietly gives 0. Lean can't rule that out here.

def moneyBack? (paid price : Nat) : Option Nat := if price ≤ paid then some (paid - price) else none
```

- **Math:** moneyBack(a, b) = max(a - b, 0). moneyBack?(a, b) is a - b if b ≤ a, and otherwise none.
- **English:** if you pay too little, `moneyBack` says that you get 0 back. `moneyBack?` says that something is wrong. Lean sees the `if`, so it knows that the `-` in there is fine.

It's an ordinary Lean lint, so nothing stops building because of it, unless you ask for that. It says what to use instead. If the function could ask for something that rules it out, it writes that down too, ready to paste: `(_ : price ≤ paid := by known)`. The [next part](#rules-for-values) is about those. This is what it knows:

| What | Example | When there's a warning |
| --- | --- | --- |
| Everything in Lean's library that uses a default and has a `!` at the end, and `panic!`, `unreachable!` and `assert!` | `xs[i]!` | always, and also in the functions that call yours, however deep |
| A letter or a digit that nobody picked | `"".front` is `'A'` | the same |
| Natural numbers that stop at 0 | `3 - 5`, `Nat.pred 0`, `Int.toNat (-3)` | if Lean can't rule it out |
| Math that has no answer | `7 / 0`, `7 % 0`, `Nat.log2 0` | if Lean can't rule it out |
| A search that finds nothing and still gives a number or a place | `[1, 2].idxOf 9` is 2, and `"ab".find 'x'` is the end of the text | if Lean can't rule it out and nobody checks the answer |
| A plain `+`, `-`, `*` or `-x` on numbers with a fixed size | `200 + 100` is 44 in a `UInt8` | if Lean can't show that the answer fits |
| Making such a number from a bigger one | `Nat.toUInt8 300` is 44 | the same |
| A change to a list that does nothing | `[1, 2].set 9 0` is `[1, 2]`, and `[].tail` is `[]` | if Lean can't show that the place is there |
| A list that ends too early | `[1, 2].zip [3]` is `[(1, 3)]`, and `[1, 2].take 9` is `[1, 2]` | if Lean can't show that there's enough |

To rule something out, Lean goes by what's known at that spot: what the function asks for, an `if` or a `match` around it, an early `return` or `throw`, where a loop starts and ends, a `have` above it, and the rules that values have in their types. It gets a little time for that. So a warning doesn't mean that something is wrong, only that nobody has shown that it's right.

After a search, people often look at the answer first and check it then, like in `if i < xs.length`. So that counts too, as long as it really tells apart if something was found.

| To get this | Write this in a file | Or in `lakefile.toml`, under `[leanOptions]` |
| --- | --- | --- |
| Only your own code. That's the normal setting | | |
| Everything, so also inside other packages and Lean's own library | `set_option linter.panic.everything true` | `weak.linter.panic.everything = true` |
| No warnings | `set_option linter.panic false` | `weak.linter.panic = false` |
| The strict mode: each of these warnings is an error | `set_option linter.panic.strict true` | `weak.linter.panic.strict = true` |

With `in` behind it, a line like that is only for the next function. If you switch the warning off for a function, that means it's fine, so whoever calls it doesn't get one either.

Your own code is whatever is in the same package. A function from somewhere else is trusted unless its name ends in `!`, which is how Lean marks the ones that do this, or it's one of the 13 that give a letter or a digit that nobody picked. For everything that Lean tries to rule out, only the function that it's written in gets a warning. Many others have a `!` somewhere inside, for something that can't happen. We tried it on Lake, the build tool that comes with Lean, which has about 3,700 functions. The normal setting has a warning for 10% of them: 2% have such a spot, and the rest call one of those. Only 35 functions get one for something that Lean couldn't rule out, and in all of Lean it's 3% of 43,000. With everything, it's 41%. The extra ones that we looked at were nearly all for something that can't happen.

What gets through:

- a few that are the point, or that nearly everybody means: a `BitVec` and a `Fin`, which are made for wrapping around, bits that fall out with `<<<`, powers, and pieces of a text
- everything that Lean tries to rule out, if it's in a function from another package, with either setting
- a search whose answer gets checked, but then used anyway
- a function that isn't written in Lean and doesn't come with Lean
- a `!` in what a theorem says, because that doesn't run
- in the normal setting, a function from another package that does this and doesn't have a `!` in its name

Our own code is in the strict mode too: everything that our claims are built from, the heap, and all the examples. The files that only write proofs switch it off, because a wrong default there can only end in an error: Lean checks every proof that comes out. That isn't enough for a definition that a claim is built from. If a default hides in there, the claim says less than it seems to, and its proof still checks. So a test goes through all of those, and also through what they only say and never run. If Lean can't rule out a made-up answer somewhere, a line above has to say why it's fine. On an Arm chip, for example, dividing by 0 really does give 0.

### Rules for values

A type says what kind of thing something is. A rule says more: this price is at most what was paid, or this number is at most 100. Other languages call that a refinement type. Lean has two ways to write a rule already:

```lean
def exactChange (paid price : Nat) (_ : price ≤ paid := by known) : Nat := paid - price

abbrev Percent := {n : Nat // n ≤ 100}

def discount (price : Nat) (off : Percent) (_ : price < 10000 := by known) : Nat := price * off / 100
```

- **Math:** exactChange(a, b) = a - b, given b ≤ a. Percent = {n ∈ ℕ | n ≤ 100}. discount(a, p) = ⌊a · p / 100⌋, given a < 10000 and p ∈ Percent.
- **English:** next to the value, the price stays a plain number. In the type, the rule gets a name, and you can use it again. Either way, the function can rely on it: `paid - price` never stops at 0.

What Lean doesn't have is an easy way to get the proof. That's what `known` is for: it looks for one in what's known at that spot. Lean's `if _ : … then … else …` keeps what it found out, so with one of those around the call, `known` finds the rest:

```lean
def refund (paid price : Nat) : Option Nat := if _ : price ≤ paid then some (exactChange paid price) else none

#eval discount 50 ⟨20, by known⟩   -- 10
#eval exactChange 3 5   -- error: Lean can't show this here: 5 ≤ 3
```

- **Math:** refund(a, b) = a - b if b ≤ a, and otherwise none. discount(50, 20) = 10, and exactChange(3, 5) doesn't exist, because 5 > 3.
- **English:** a wrong value is an error before the program runs. If nobody checked, that's an error too, and it says what's missing.

Here's what `known` can use: what the function itself asks for, an `if _ : …` around the call, a `have` before it, and the rules that values have in their types. It tries Lean's `omega`, `grind` and `decide`, for a short time. If you have a proof yourself, hand it over: `exactChange a b h`, or `⟨n, h⟩` for a `Percent`.

A rule costs nothing. It's only there for the proofs, so it's gone in the machine code, on x86-64 and on Arm. The compiler uses it too: that's how it knows that `price * off` fits in a register.

Good to know:

- **A number for a `Percent`** is always `⟨n, by known⟩`. That's the same for what a function gets, for an answer and in a list.
- **The `_ :` matters.** Without it, Lean forgets what the `if` found out.
- **After an early `return` or `throw`,** Lean only knows what the `if` found out if there's an `else`. So write `if _ : paid < price then return 0 else`, and go on with the next line. It doesn't have to move to the right.
- **To compare a `Percent`,** write `off.1 < 50`. The `.1` is the plain number.
- **After a `match`,** Lean only knows the answer if you give it a name: `match h : x with`.
- **Not yet:** a compiled function that makes a list or a tree can't ask for a rule next to a value itself. What it uses can.

### No made-up answers

Lean gives an answer to everything, also where there isn't a right one. Sometimes that's just what you want: a hash is supposed to wrap around. Then the name should say so, and there are names for that:

```lean
example (x y : UInt64) : (x.wrappingAdd y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := x.toNat_wrappingAdd y

example (x y : UInt64) : (x.saturatingAdd y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := x.toNat_saturatingAdd y

example (x y z : UInt64) : x.checkedAdd y = some z ↔ x.toNat + y.toNat = z.toNat := x.checkedAdd_iff y z
```

- **Math:** wrappingAdd(x, y) = (x + y) mod 2⁶⁴ and saturatingAdd(x, y) = min(x + y, 2⁶⁴ - 1). checkedAdd(x, y) is x + y if that's below 2⁶⁴, and otherwise none.
- **English:** start again at 0, stop at the biggest number, or say that it doesn't fit. The last line says all there is to say about a checked one: if it gives an answer, that's the right one, and if there's a right one, it gives it.

They're ordinary functions in `LeanLean/Named.lean`, each with such a theorem behind it:

| Names | For | What happens if there's no right answer |
| --- | --- | --- |
| `wrappingAdd`, `wrappingSub`, `wrappingMul`, `wrappingNeg` | `UInt8` to `UInt64`, `Int8` to `Int64`, `USize` and `ISize` | it goes on at the other end |
| `saturatingAdd`, `saturatingSub`, `saturatingMul` | the same, and `saturatingSub` for a `Nat` | it stops at the biggest or the smallest number |
| `checkedAdd`, `checkedSub`, `checkedMul`, `checkedDiv`, `checkedMod` | the same, but the last two only from 0 on. For a `Nat`, `checkedSub`, `checkedDiv` and `checkedMod` | `none` |
| `ofNatWrapping`, `ofIntWrapping`, `ofNat?`, `ofInt?`, and Lean's own `ofNatClamp`, `ofIntClamp` and `Int.toNat?` | making one of those numbers from a `Nat` or an `Int` | it wraps, it's `none`, or it stops |
| `toUInt8Wrapping` and the like | making one from a bigger one of the same kind | only the lowest bits stay |
| `setIfInBounds`, `modifyIfInBounds`, `eraseIdxIfInBounds`, `insertIdxIfInBounds` | `List`. Lean has most of these for `Array` | nothing changes |
| `tailIfAny` and `dropLastIfAny`, and `popIfAny` | `List`, and `Array` | an empty one stays empty |
| `zipShortest`, `zipWithShortest`, `takeAtMost`, `dropAtMost`, and `extractAtMost` | `List` and `Array`, and the last one only `Array` | it stops where the list ends |

A wrapping one costs nothing. The tests check that `x.wrappingAdd y` and `x + y` become the same bytes. In a proof, `simp` and `grind` turn it back into the plain one, so everything that Lean knows about `+` still works.

A plain `+` is for when the answer fits. If Lean can't tell that it does, you get a warning:

```lean
def withTip (price tip : UInt8) : UInt8 := price + tip
-- If `price + tip` doesn't fit in a `UInt8`, it quietly goes on at the other end. Lean can't rule that out here.

def withSmallTip (price tip : UInt8) (_ : price.toNat + tip.toNat < 2 ^ 8 := by known) : UInt8 := price + tip
```

- **Math:** withTip(p, t) = (p + t) mod 2⁸. withSmallTip(p, t) is there only if p + t < 2⁸, and then it's p + t.
- **English:** a price of 200 and a tip of 100 make 44. The second one has a [rule](#rules-for-values) that this can't happen, so its `+` is fine. The warning writes out that rule, ready to paste. An `if` in the function would do as well.

This changes nothing about what a program does, and in other people's code it's never more than a warning. If you want to be sure, there's the strict mode. Then code with a made-up answer doesn't build, unless a name says so:

```lean
set_option linter.panic.strict true in def plainDouble (x : UInt64) : UInt64 := x + x
-- error: If `x + x` doesn't fit in a `UInt64`, it quietly goes on at the other end. Lean can't rule that out here.
```

- **Math:** plainDouble(x) = 2x mod 2⁶⁴, and that's only 2x for x < 2⁶³.
- **English:** say `x.wrappingAdd x` if it's supposed to wrap around, or say why it fits. Without `in`, that line is for the rest of the file, and in `lakefile.toml` it's for a whole project.

## Layer 5: the compiler

This is where the hard proving goes. We do it once, and every program gets it for free. If the compiler ever misses something, there's no proof and so no program, never a wrong one.

To know what it promises, read the chip (`X86.lean` or `Arm.lean`), the target (`X86/Target.lean` or `Arm/Target.lean`) and `Call.lean`. For functions that ask for memory there's also `Goes` and `Runs` in `New.lean`, and for those that look at a list or a type of your own, `Layout.lean` and `LeanLayout.lean`. Nobody has to read the rest of this layer.

### What a value is in a running program

```lean
class Passed (α : Type) (bits : Nat := 64) where
  words : α → List Word
  memory : α → Piece bits
  lent : α → List (Piece bits) := fun _ => []
  whole : α → Prop := fun _ => True
  known : α → α → Prop := fun _ _ => True
  long : ∀ x y, (words x).length = (words y).length := by exact fun _ _ => rfl
  one : ∀ {x y : α} {m : Mem bits}, whole x → whole y → words x = words y → known x y → (memory x).In m → (memory y).In m → lent x = [] → lent y = [] → x = y

structure Holds {α : Type} [Passed α bits] {T : Target bits} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words bits v).length), registers[i]?.map (· s.1) = some (Passed.words bits v)[i]
  memory : (Passed.memory v).In s.2
  lent   : ∀ c ∈ Passed.lent v, c.In s.2
```

- **Math:** words : α → Word\*, memory : α → Piece and lent : α → Piece\*, with lent(v) = \[\] and whole(v) true unless a type says otherwise. A state s holds v if (r₀(s), r₁(s), …) = words(v), memory(v) ⊆ mem and c ⊆ mem for every c in lent(v), where r₀, r₁, … are the registers that the computer uses for this. For a block b, words(b) = (|b|, addr b), with zeros in front of an address that's shorter than 64 bits, and memory(b) = addr b ↦ b. For a `Nat` n, words(n) = (n mod 2⁶⁴), and whole(n) means n < 2⁶⁴.
- **English:** a value is some numbers in registers, the memory that comes along, and a list of pieces of memory that it was only lent. If there are more numbers than registers, no state holds it. A block is its length, its address and its bytes. `whole` says that nothing gets lost on the way: a `Nat` has to fit in a register, and two blocks in one value may not share a box.

The last three lines are laws. Whoever says how a type is passed has to prove them.

- **Math:** |words(x)| = |words(y)| for all x and y. If x and y are whole, words(x) = words(y), memory(x) ⊆ m, memory(y) ⊆ m, lent(x) = lent(y) = \[\] and known(x, y), then x = y.
- **English:** what's in the registers and in memory stands for one value at most. So a claim can't be true of an answer with a wrong part: nobody can leave a part out of `words` and get a claim that's silent about it. `known` is always true, except for a heap. No register says where that is, because whoever called knows it already, and `Runs` says it separately. If you write a `Passed` by hand that makes such an exception, or one with `lent`, then `compile_def` refuses it for an answer. For an argument, nothing can check it: a `Passed` that asks for more than any caller has makes a claim that nobody can use. So read those.

A `UInt8` or a `Bool` takes up a whole register, with zeros in front. Not every C compiler makes sure of the zeros when it passes one.

A lent value comes with memory that you may look at but don't own. Only `Lent` puts something in that list:

```lean
structure Lent (α : Type) where
  value : α

instance {α : Type} [Passed α bits] : Passed (Lent α) bits where
  words x := Passed.words bits x.value
  memory _ := .empty
  lent x := [Passed.memory x.value]
  whole x := Passed.whole bits x.value
  long x y := Passed.long x.value y.value
  one := nofun
```

- **Math:** words(lent b) = words(b), memory(lent b) = ∅, lent(lent b) = \[memory(b)\] and whole(lent b) = whole(b). `one` asks nothing here, because lent(lent b) isn't \[\].
- **English:** you get the same numbers and may look at the memory, but it isn't yours. It's one loan, so the list has one piece in it. Nobody writes `Lent` in a program, because `@&` says it. The law above has nothing to check: an answer can't have a loan in it.

Several arguments are passed as pairs, first the numbers of the first one and then those of the second. The same block can be lent twice in one call, but blocks that a function owns never share a box. The promise needs a short word for "this was only lent":

```lean
def Passed.Lends {α : Type} [Passed α bits] (x : α) (a : Address bits) : Prop := ∃ c ∈ (Passed.lent x : List (Piece bits)), c.Has a
```

- **Math:** Lends(x, a) means a ∈ lent₁(x) ∪ lent₂(x) ∪ …
- **English:** this box is in one of the pieces that were only lent.

### The promise

For a function that needs no new memory, the promise is this:

```lean
structure Returns (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
      (fun a => row place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a : Address bits, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List (Piece bits)) = []
  fits : (Passed.words bits x).length ≤ T.argument.length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y
```

- **Math:** let n = stack. For every start s that holds x and has n free boxes of stack, there's an end t with s →\* t that is back at the caller, t holds y, and mem(t)(a) = mem(s)(a) for every a ∉ memory(x) ∪ stack(s, n). The run is Safe, with memory(x) ∪ stack(s, n) handed over, and the code, every piece of lent(x) and the slip lent. Also dom(memory(y)) ⊆ dom(memory(x)), lent(y) = \[\], |words(x)| ≤ the number of argument registers, pc(u) ∈ code for every u on the way, n < 2³¹, whole(x) and whole(y).
- **English:** call the code with x and enough free stack, and it always comes back with y. It changes no memory apart from what came with x and that free stack. What it gives back was its own, and when it comes back every loan is over. Until then only the bytes in the claim run, so those bytes hold everything that it calls. The slip is the place in memory that says where to go back to. The last line says that no number was too big for its register.

A claim that doesn't mention the stack means 0. `Tests/Before.lean` proves that such a claim says everything it said before the stack was added.

The promise says nothing about time, interrupts, other cores looking while the code runs, or what's left behind in registers that a function may use freely.

### How a call goes on Linux

What differs between computers sits in a `Target`:

```lean
abbrev linux : Target 64 where
  chip := chip
  pc c := c.pc
  argument := [fun c => c.r rdi, fun c => c.r rsi, fun c => c.r rdx, fun c => c.r rcx, fun c => c.r 8, fun c => c.r 9]
  answer := [fun c => c.r rax, fun c => c.r rdx]
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ wordAt s.2 (s.1.r rsp) = back
  slip c := row (c.r rsp) 8
  stack c n := row (c.r rsp - BitVec.ofNat 64 n) n
  kept c c' := c'.r rsp = c.r rsp + 8 ∧ ∀ q ∈ theirs, c'.r q = c.r q
```

- **Math:** argument = (rdi, rsi, rdx, rcx, r8, r9), answer = (rax, rdx), and slip = {rsp, …, rsp + 7} with the word there = back. stack(s, n) = {rsp − n, …, rsp − 1}. At the end rsp′ = rsp + 8, and r′ = r for r ∈ {rbx, rbp, r12, …, r15}.
- **English:** up to six numbers go in registers, in this order, and a block counts as two. A call puts the return address on the stack, and the caller lends those eight bytes. The function reads them and never writes there. The free stack is the n boxes right below. At the end the stack pointer is right, and the caller's own registers are as they were.

For `good`, the promise can be said without any of our own words for memory. Its code is 20 bytes: put 7 in a register, store it where the block starts, put the block's length and address where an answer goes, and go back.

```lean
theorem good_changes_one_byte (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S)
    (call : Call linux good.code place back b s) :
    ∃ t, (linux.until back).Reaches s t ∧ t.1.pc = back ∧ t.2 (s.1.r rsi) = 7 ∧ (∀ a, a ≠ s.1.r rsi → t.2 a = s.2 a) ∧
      t.1.r rax = s.1.r rdi ∧ t.1.r rdx = s.1.r rsi ∧ t.1.r rsp = s.1.r rsp + 8
```

- **Math:** mem(t) = mem(s)\[rsi(s) ↦ 7\], rax(t) = rdi(s), rdx(t) = rsi(s) and rsp(t) = rsp(s) + 8
- **English:** when it comes back, the byte at the block's address is 7, and every other byte in memory is what it was. The answer is the block's length and address, and the return address is off the stack.

### How a call goes on Arm

```lean
abbrev bare : Target 64 where
  chip := chip
  pc c := c.pc
  argument := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  answer := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ place.toNat % 4 = 0 ∧ s.1.x 30 = back ∧ s.1.sp.toNat % 16 = 0
  slip _ _ := False
  stack c n := row (c.sp - BitVec.ofNat 64 n) n
  kept c c' := c'.sp = c.sp ∧ ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → c'.x r = c.x r
```

- **Math:** argument = answer = (x0, …, x7) and slip = ∅. At the start x30 = back, place ≡ 0 mod 4 and sp ≡ 0 mod 16. stack(s, n) = {sp − n, …, sp − 1}. At the end sp′ = sp, and xᵣ′ = xᵣ for r from 18 to 30.
- **English:** up to eight numbers go in registers. The return address is in one too, so the caller lends no memory for it. At the end the stack pointer and the caller's registers are as they were.

The promise is the same `Returns`, and so is the function. Only the bytes and the number for the stack can differ:

```lean
compile_def sumTo for arm

theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 16 * n < 2 ^ 31) : Returns bare sumTo.arm.code n (sumTo n) (16 * n)
```

- **Math:** for every n < 2⁶⁴ with 16n < 2³¹, the code always comes back from n with 0 + 1 + … + n mod 2⁶⁴, in 16n boxes of stack
- **English:** this is `sumTo` from [further down](#stack-that-grows-with-the-input), which adds up the numbers to n by calling itself. A call that isn't done yet keeps `n` and the return address, 16 boxes. On x86-64 it's 32.

### One proof for every chip

Most of the compiler's proof doesn't know which chip it's about. It's written for any chip that has registers, a stack pointer and a place in the code. Such a chip says which instructions do each small step, like comparing two numbers or saving a register, and proves that they do. Calls, choices, loops, the stack and the heap then come from the shared proof. x86-64 and Arm both work that way, and RISC-V should fit too.

### Every size of address

The promise works for every address size. A tiny made-up machine shows that. It has registers of 64 bits and addresses of any size up to that, and its code is two bytes long: one stores a 7 where a register points to, the other goes back.

```lean
theorem mark_returns (b : Buf bits) (h : 0 < b.size) : Returns (machine bits) code b (mark b h)

example (b : Buf 32) (h : 0 < b.size) : Returns (machine 32) code b (mark b h) := mark_returns b h
```

- **Math:** for every n, the code on machine(n) comes back from b with b\[0 ↦ 7\]
- **English:** one proof covers every size, 32 bits included. On 64 bits, it's proved that the promise says exactly what it said before sizes could differ.

### What it can compile

This is the same on x86-64 and on Arm.

- **Arguments:** up to six numbers, or eight on Arm, where a block counts as two. An answer is one or two numbers.
- **Numbers:** `UInt8`, `UInt64`, `BitVec 64`, `Bool`, and a `Nat` that fits in a register, or [one of any size](#which-way-a-function-goes). Everything that Lean writes as `+`, `-`, `*`, `/`, `%`, `&&&`, `|||`, `^^^`, `~~~`, `<<<` or `>>>` works, and comparing. A number from 2³² on that's written in the code is made of two, with three instructions. Of the powers, only `2 ^ n` works on a number in a register. Functions that make values can also use [`Int`](#numbers-below-0), and powers of a `Nat` of any size.
- **Memory:** load one or eight bytes from memory that the function owns or was lent, and store them in memory it owns. It can own several blocks, ask for new ones and give them back.
- **Values:** look at a list, an array, a string, an `Option`, a pair, a structure or a type of your own that's marked `@&`. Or get one to keep, make new ones and clean up. That's all but a `ByteArray`, which it can only look at so far.
- **Choices:** `if`, `match`, `&&`, `||` and `b[i]?`.
- **Functions:** a function that makes values can get another function, call it, put it in a list and give it back. It can also [make new ones](#functions-that-make-a-function) while it runs.
- **Loops:** `for`, and functions that call themselves. Not `while`, a `for` loop that asks for memory, or two functions that call each other.
- **Calls:** other compiled functions, and C.

Anything it can't do gets an error. It opens up what a function uses, down to the steps with a permission, so a piece that you build yourself out of permissions works as well as `Buf`. On Arm, one function together with everything that it calls has to stay under 1 MB of code, because that's how far a jump there can go.

### Lending

```lean
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

#check first.compiled   -- (b : Buf) (h : 0 < b.size) : Returns linux first.code { value := b } (first b h)
```

- **Math:** for every b with |b| > 0, calling first.code with lent(b) always comes back, with b₀, and mem(t) = mem(s)
- **English:** the 9 bytes of `first` look at a block that belongs to somebody else. Nothing in memory changes, and the code never writes to the block, not even the byte that's there already. `{ value := b }` is how Lean prints `Lent.mk b`.

### One function calls another

The compiler puts what a function does right where it's used. Lean's own `@[noinline]` asks for a call instead:

```lean
@[noinline] def tripled (x : UInt64) : UInt64 := (x.wrappingAdd x).wrappingAdd x
@[noinline] def nineTimes (x : UInt64) : UInt64 := tripled (tripled x)

compile_def tripled
compile_def nineTimes

theorem nineTimes_compiled (x : UInt64) : Returns linux nineTimes.code x (nineTimes x) 32
```

- **Math:** for every x and every start s that calls the code with x and 32 free boxes of stack, the run ends with rax = 9x mod 2⁶⁴, rsp′ = rsp + 8, and mem′ = mem outside {rsp − 32, …, rsp − 1}
- **English:** one proof covers all 54 bytes, and those hold `tripled` too. The proof about `nineTimes` uses only the promise of `tripled`, not how it works.

A function can also lend its block for a call, get it back, and then write to it. The compiler works out how much stack a function needs, everything that it calls included, and that number is proved.

### Choices

```lean
def larger (x y : UInt64) : UInt64 := if x < y then y else x

compile_def larger

theorem larger_compiled (x y : UInt64) : Returns linux larger.code (x, y) (larger x y)
```

- **Math:** for all x and y, the code always comes back from (x, y) with max(x, y)
- **English:** there are two ways through the 17 bytes, and one claim for both. The compiler proves each way and puts the proofs together with "either x < y or not".

Lean's own library is full of small functions that choose, and they work the same way. `compile_def` looks inside, and puts what they do right where you use them. So `compare x y`, `Nat.ble`, or Lean's test whether a byte can be in a web address need nothing from you. And two structures with a single number in them, like two places in a string, can be compared like the numbers. If a library function is written in C, like `mixHash`, there's nothing to look into, and the error says so.

### Multiplying, dividing and bits

Here too, you write what you'd write anyway, and the machine code gives the answer that Lean gives, also where the chip has another idea:

```lean
def divide (x y : UInt64) : UInt64 × UInt64 := (x / y, x % y)

compile_def divide

theorem divide_compiled (x y : UInt64) : Returns linux divide.code (x, y) (x / y, x % y)
```

- **Math:** for all x and y, the code always comes back from (x, y) with (⌊x / y⌋, x mod y), and with (0, x) if y = 0
- **English:** what comes out of a division, and what's left over. An x86-64 chip stops a program that divides by zero. Lean says that x / 0 is 0 and x % 0 is x, so the code checks for a zero first and gives those answers. If you divide by a number that's written there, like `x / 10`, there's nothing to check, and for a power of two like `x / 8` the code moves bits, which is faster. Arm chips say the same as Lean, so `divide.arm.code` doesn't check anything either.

A number that's written in the function goes inside of the instruction, if it fits. On x86-64 that's any number below 2³¹. On Arm it's one below 4096 to add, subtract or compare, and to keep only the lowest bits it's 1, 3, 7 and so on. Any other number goes in a register first.

Moving bits has a trap too, on both kinds of chip: they look only at the last six bits of how far to go, so 64 places are the same as none. For a `UInt64`, Lean says the same. For a `Nat` nothing is left after 64 places, so the code asks first. Here it is for x86-64:

```lean
def shiftRight (a n : Nat) : Nat := a >>> n

example : shiftRight.code = assemble [.cmpNum rsi 64, .jae 10, .mov rax rdi, .mov rcx rsi, .shr rax, .ret, .num rax 0, .ret]
```

- **Math:** the code is: if n < 64 then ⌊a / 2ⁿ⌋, and else 0
- **English:** these are the 30 bytes, one instruction after the other. Moving a `Nat` to the left is different, because that can get too big for a register. There the compiler has to see that it's by less than 64 places. For a `Nat`, `2 ^ n` is the same as moving a 1 up by n places, so that works too.

### Loops

There's nothing new to write. A function that calls itself works, and so does Lean's `for`:

```lean
def gcd (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b

compile_def gcd

theorem gcd_compiled (a b : Nat) (a_fits : a < 2 ^ 64) (b_fits : b < 2 ^ 64) : Returns linux gcd.code (a, b) (Nat.gcd a b)
```

- **Math:** for all a, b < 2⁶⁴, the code always comes back from (a, b) with gcd(a, b)
- **English:** the machine code gives the same answer as Lean's own `Nat.gcd`. A `Nat` can be as big as you like and a register can't, so the claim says that both numbers fit. Whoever calls the function has to know that they do. The same goes for the length of a block, if the function compares it with something.

The promise says that the code always comes back, so a loop has to end. Lean already asks for that when you write the function: something gets smaller each time. The proof about the machine code uses the same thing. `partial` functions and `while` are refused.

### Stack that grows with the input

```lean
def sumTo (n : Nat) : UInt64 := match n with | 0 => 0 | n + 1 => (sumTo n).wrappingAdd (.ofNatWrapping (n + 1))

compile_def sumTo

theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns linux sumTo.code n (sumTo n) (32 * n)
```

- **Math:** for every n < 2⁶⁴ with 32n < 2³¹, the code always comes back from n with 0 + 1 + … + n mod 2⁶⁴, in 32n boxes of stack
- **English:** `sumTo` still has to add after the inner call, so each call that isn't done yet keeps 32 boxes. A fixed number doesn't work: the tests prove that 64 boxes aren't enough for every n. `room` says that it all has to fit in 2 GB.

The claim uses whatever gets smaller as the limit on how deep the calls go. A function that goes less deep than that asks for more stack than it uses. `gcd` calls itself as the very last thing, so it jumps back to its start and needs no stack.

### New memory

You write a normal `do` block, and `New` in the type says that the function asks for memory:

```lean
def copy (b : @& Buf) : New Buf := do
  let ⟨c, _⟩ ← Buf.new b.size
  return copyInto b c 0

compile_def copy

theorem copy_compiled (b : Buf) (heap : Heap) (b_size_fits : b.size < 2 ^ 64) : Runs linux copy.code (Lent.mk b) (copy b) heap 120
```

- **Math:** for every b with |b| < 2⁶⁴ and every heap H, the code always comes back from (b, H) with what copy(b) comes to on H: a new block, or the error. No box gets lost.
- **English:** `Buf.new n` gives you n boxes full of zeros, 16 at least, or an error. You never have to give a block back. When nobody uses it any more, the compiler puts that in, also when there's an error. `b.free` does it at a moment that you choose.

Running out is an ordinary error. Lean's own `try … catch` and `throw` work, and an error that nobody catches goes to whoever called:

```lean
def orSmaller (n : Nat) : New Buf := do
  try
    let ⟨b, _⟩ ← Buf.new n
    return b
  catch _ =>
    let ⟨b, _⟩ ← Buf.new 16
    return b
```

- **Math:** orSmaller(n) on H is new(H, n) if that's a block, and new(H, 16) otherwise.
- **English:** ask for the big block, and settle for a small one if there's no room. Whatever a function had when an error came goes back to the heap. A function that wants to keep its block even then borrows it with `@&`.

The type has to say `New` because in Lean the same question always has the same answer. If `Buf.new 16` were simply a `Buf`, two calls would give the same block, and two holders could own it. A function that asks for no memory doesn't change. A forgotten block can go back only if the function answers in `New`. Any other function has to give back what it owns, or gets no code.

`New Buf` is short for `Asks 64 Buf`. That's a list of what the function wants to do, one step after the other:

```lean
inductive Asks (bits : Nat) (α : Type) : Type where
  | done (answer : α)
  | fail (error : OutOfMemory)
  | ask (n : Nat) (then_ : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits α)
  | back (b : Buf bits) (then_ : Asks bits α)
  | make (then_ : Bool → Asks bits α)

abbrev New (α : Type) (bits : Nat := 64) := Asks bits α
```

- **Math:** New(α) is the smallest set with done(a), fail(e), ask(n, k), where k maps each answer to the rest, back(b, m), and make(k), where k maps yes and no to the rest.
- **English:** it says nothing about a heap. What comes of it depends on the heap that's there when it runs. `make` is for lists and other values, further down.

This is how it goes on a heap:

```lean
inductive Goes (all : Address bits → Prop) : Asks bits β → Heap bits → Except OutOfMemory β → Heap bits → Prop where
  | done {a h} : Goes all (.done a) h (.ok a) h
  | fail {e h} : Goes all (.fail e) h (.error e) h
  | ask {n k h r h'} (go : Goes all (k (h.new n).answer) (h.new n).heap r h') : Goes all (.ask n k) h r h'
  | back {b m h r h'} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size)
      (go : Goes all m (h.back b apart keep) r h') : Goes all (.back b m) h r h'
  | forget {m h r h'} (b : Buf bits) (mine : ∀ a : Address bits, (Passed.memory b).Has a → all a)
      (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size)
      (go : Goes all m (h.back b apart keep) r h') : Goes all m h r h'
```

- **Math:** write m, h ⇝ r, h′ for "m on heap h comes to r and leaves h′". Then done(a), h ⇝ ok a, h and fail(e), h ⇝ error e, h. If (x, h₁) = new(h, n) and k(x), h₁ ⇝ r, h′, then ask(n, k), h ⇝ r, h′. If m, h ∪ b ⇝ r, h′, then back(b, m), h ⇝ r, h′. If also b ⊆ all, then m, h ⇝ r, h′.
- **English:** each time the function asks, the heap decides. The last line is about blocks that nobody uses any more: they may go back at any moment. That's the only thing it leaves open, so nobody promises how many blocks a function holds on to at the same time.

The promise puts this together with `Returns`:

```lean
structure Runs (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : List Byte) (x : α) (m : Asks bits β)
    (h : Heap bits) (stack : Nat := 0) : Prop where
  ends : ∃ (r : Except OutOfMemory β) (h' : Heap bits), m.Goes (Passed.memory (x, h)).Has h r h' ∧
    Returns T code (x, h) (WithHeap.mk r h') stack ∧ h'.head = h.head ∧
    ∀ a : Address bits, (Passed.memory x).Has a ∨ (Passed.memory h).Has a → (Passed.memory r).Has a ∨ (Passed.memory h').Has a
```

- **Math:** there are r and h′ with m, h ⇝ r, h′, the code always comes back from (x, h) with (r, h′), h′ is where h was, and memory(x) ∪ memory(h) ⊆ memory(r) ∪ memory(h′)
- **English:** the `Returns` inside is the same promise as for every other function, so an error is just one of the answers. The heap decides if there's an error, not the code. Code that always says "out of memory" doesn't pass. No box gets lost, and none is in two places. `CanFail` says how two registers can tell an answer from an error: a block is never at address 0, so a 0 there is the error. `CanFail.Tells` is the proof that those two registers say all that there is to say about the answer.

A function that may give back a block of its own needs two conditions in its claim: the block shares no box with the heap, and it's `Keepable`. That means it isn't at address 0, has 16 boxes or more, and ends below 2⁶⁴. Every block that came from a heap is like that.

You can't prove that there will be enough memory, but you can prove that an answer is right:

```lean
theorem copy_right (b : Buf) : (copy b).Always fun c => c.size = max b.size 16 ∧ ∀ i (h : i < b.size) (h' : i < c.size), c[i] = b[i]
```

- **Math:** whatever the heap does, if copy(b) = c then |c| = max(|b|, 16), and cᵢ = bᵢ for every i < |b|
- **English:** if you get a copy, it holds the same bytes. `Runs.always` carries that over to the machine code.

### The heap

The heap is a Lean structure that owns all the free memory. Its notes sit inside that free memory: each free row says how long it is and where the next one starts, and rows that touch are joined. Handing out a block, taking one back and making a heap are ordinary Lean functions, compiled and proved like everything else.

```lean
theorem Heap.new_works (h : Heap bits) (n : Nat) (a : Address bits) (room : ∀ b, row a (max n 16 + 16) b → h.Free b) : ∃ b, (h.new n).answer = .ok b

theorem Heap.same_answers (h h' : Heap bits) (same : ∀ a, h.Free a ↔ h'.Free a) (n : Nat) :
    (∃ b, (h.new n).answer = .ok b) ↔ ∃ b, (h'.new n).answer = .ok b

theorem never_the_same_block (h : Heap bits) (n m : Nat) (b : {b : Buf bits // b.New n}) (c : {c : Buf bits // c.New m}) (first : (h.new n).answer = .ok b)
    (second : ((h.new n).heap.new m).answer = .ok c) (a : Address bits) : ¬ ((Passed.memory b.1).Has a ∧ (Passed.memory c.1).Has a)
```

- **Math:** if max(n, 16) + 16 boxes in a row are free, new(h, n) is a block. If free(h) = free(h′), then new(h, n) works exactly when new(h′, n) works. Two blocks handed out one after the other share no box.
- **English:** there's always a block if there's enough room in a row, nothing is handed out twice, and once everything is back the heap is as good as before. If the free memory is only there in pieces that are too small, `Buf.new` says no.

A program asks Linux for one big block when it starts, and `Heap.make` makes a heap of that. In `X86/Native.lean`, a bit of C called `boxesFromLinux` does the asking.

### Lists and types of your own

Here too, you write what you'd write anyway:

```lean
def total (xs : @& List UInt64) : UInt64 :=
  match xs with
  | [] => 0
  | x :: xs => x.wrappingAdd (total xs)

inductive Shape where
  | dot
  | circle (r : UInt64)
  | box (w h : UInt64)
  | painted (color : Color) (shape : Shape)
  | nothing
  | two (a b : Shape)

def Shape.area (s : @& Shape) : UInt64 :=
  match s with
  | dot => 1
  | circle r => (UInt64.wrappingMul 3 r).wrappingMul r
  | box w h => w.wrappingMul h
  | painted _ s => s.area
  | nothing => 0
  | two a b => a.area.wrappingAdd b.area

compile_def total
compile_def Shape.area
use_compiled total
use_compiled Shape.area

theorem total_compiled (xs : List UInt64) (xs_at : At leanLayout xs) (room : 48 * xs.length < 2 ^ 31) :
    Returns linux total.code xs_at (total xs) (48 * xs.length)
```

- **Math:** for every list xs and every place in memory where xs is, the code always comes back with x₁ + … + xₙ mod 2⁶⁴, in 48n boxes of stack, and mem′ = mem outside of those
- **English:** it doesn't matter where the list is, only that it's there. `xs_at` says that. After `use_compiled`, a normal Lean program hands its own lists to these 82 bytes, without copying anything. The function was only lent the list, so it can't change a single box of it. How much stack it takes depends on how long the list is. For a type of your own, that's how deep the value is, and the claim says `deep s`.

A function that calls itself as the very last thing needs no stack here either, so that's the way to go through a very long list.

**What a value is made of.** This comes from the type alone, and there's nothing in it about bytes:

```lean
inductive Part (α : Type) where
  | inside (size n : Nat)
  | linked (x : α)
  deriving Inhabited

inductive Made where
  | number (size n : Nat)
  | nat (n : Nat)
  | int (i : Int)
  | cell (tag : Nat) (parts : List (Part Made))
  | array (items : List Made)
  | bytes (items : List UInt8)
  | text (items : List UInt8) (letters : Nat)
  | fn (stands : List Obj → Word → Prop)
  | other

class MadeOf (α : Type) where
  made : α → Made
```

- **Math:** made(\[\]) = cell(0) and made(x :: xs) = cell(1, linked(made x), linked(made xs)). For a type T with constructors c₀, c₁, …, made(cᵢ p₁ … pₖ) = cell(i, q₁ … qₖ), where qⱼ is inside(s, pⱼ) for a number of s boxes and linked(made pⱼ) for everything else. made(#\[x₁, …, xₖ\]) = array(made x₁, …, made xₖ).
- **English:** a value is a tree of cells, one for each constructor that has something in it. `compile_def` works this out for a type of your own, so you never write it. Proofs and types aren't there when a program runs, so they aren't parts. A type that's only a choice between names is a number, and a structure with one thing in it is that thing. An array is a row of things, and a string is a row of bytes that also says how many letters it has. `fn` is for a function, and [says itself](#functions-that-get-a-function) which words stand for it. `other` is for what we can't describe yet, like a `Float`: a list can have those in it, but a function that looks at one gets an error.

**Which bytes that is.** All of that is in one place, and nothing else in the compiler knows it. It's the only part of this that has to do with Lean's own programs, so it can be swapped:

```lean
structure Layout where
  size   : List Kind → Nat
  tagAt  : Nat
  partAt : List Kind → Nat → Nat
  bare   : Nat → Word
  alone  : (size : Nat) → Option InWord
  nat    : InWord
  intBits : Nat
  real   : Word → Prop
  rows   : Rows
  tag_inside  : ∀ ks, tagAt < size ks
  part_inside : ∀ ks i k, ks[i]? = some k → partAt ks i + k.size ≤ size ks
  tag_apart   : ∀ ks i k, ks[i]? = some k → tagAt < partAt ks i ∨ partAt ks i + k.size ≤ tagAt
  parts_apart : ∀ ks i j k l, i ≠ j → ks[i]? = some k → ks[j]? = some l → partAt ks i + k.size ≤ partAt ks j ∨ partAt ks j + l.size ≤ partAt ks i
  bare_once   : ∀ i j, i < 256 → j < 256 → bare i = bare j → i = j
  bare_unreal : ∀ i, i < 256 → ¬ real (bare i)
  int_fits    : 0 < intBits ∧ nat.of (2 ^ intBits) ≤ 2 ^ 64
```

- **Math:** numbers tagAt, partAt(ks, i) and size(ks) for every list of kinds ks, a word bare(i) for each constructor without parts, a way to put numbers in words, a number of bits for a small whole number, the set real of words that can be the address of a cell, and five more numbers for arrays and strings. The box tagAt and the rows of the parts share no box and end before size(ks), the bare(i) are all different, and none is in real.
- **English:** which box says which constructor it is, where each part starts, and how big a cell is. A constructor with no parts needs no cell, only a word. Small numbers can go into a link, in the place of an address. `rows` says where an array or a string has its size, and where the first thing in it is. The last seven lines are proofs that two things never land in the same box, that nobody takes a number for an address, and that a small `Int` fits in a word.

`leanLayout` is how Lean itself does it. A cell starts with eight boxes for Lean's own use, and the last of those is the constructor's number. Then come the links and then the numbers, the big ones first. `[]` is the word 1, and `x :: xs` is 24 boxes. An array has its size after 8 boxes and its links after 24.

The two together say what it means that a value is in memory:

```lean
inductive Stands (L : Layout) (c : Piece bits) : Word → Made → Prop where
  | number {w : Word} {s n : Nat} (i : InWord) (is : L.alone s = some i) (small : i.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (i.of n)) : Stands L c w (.number s n)
  | boxed {w : Word} {s n : Nat} (is : L.alone s = none) (real : L.real w) (room : L.size [.inside s] ≤ 2 ^ bits)
      (there : (L.bytes (w.setWidth bits) ⟨0, [.inside s n]⟩).PartOf c) : Stands L c w (.number s n)
  | nat {w : Word} {n : Nat} (small : L.nat.of n < 2 ^ 64) (word : w = BitVec.ofNat 64 (L.nat.of n)) : Stands L c w (.nat n)
  | int {w : Word} {i : Int} (small : L.Holds i) (word : w = BitVec.ofNat 64 (L.intOf i)) : Stands L c w (.int i)
  | bare {w : Word} (i : Nat) (small : i < 256) (word : w = L.bare i) : Stands L c w (.cell i [])
  | cell {w : Word} {i : Nat} {parts : List (Part Made)} (some_ : parts ≠ []) (small : i < 256) (real : L.real w) (room : L.size (parts.map Part.kind) ≤ 2 ^ bits)
      (words : Nat → Word) (links : ∀ (j : Nat) (m : Made), parts[j]? = some (.linked m) → Stands L c (words j) m)
      (there : (L.bytes (w.setWidth bits) ⟨i, linkedTo words parts⟩).PartOf c) : Stands L c w (.cell i parts)
  | array {w : Word} {ms : List Made} (room : L.rows.linksAt + 8 * ms.length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 ms.length)
      (words : Nat → Word) (links : ∀ (j : Nat) (m : Made), ms[j]? = some m → Stands L c (words j) m)
      (there : ∀ j, j < ms.length → Says c (w.setWidth bits) (L.rows.linksAt + 8 * j) 8 (words j).toNat) : Stands L c w (.array ms)
  | bytes {w : Word} {bs : List UInt8} (room : L.rows.bytesAt + bs.length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 bs.length)
      (there : ∀ j b, bs[j]? = some b → Says c (w.setWidth bits) (L.rows.bytesAt + j) 1 b.toNat) : Stands L c w (.bytes bs)
  | text {w : Word} {bs : List UInt8} {l : Nat} (room : L.rows.textAt + (bs ++ L.rows.ends).length ≤ 2 ^ bits) (size : Says c (w.setWidth bits) L.rows.sizeAt 8 (bs ++ L.rows.ends).length)
      (letters : Says c (w.setWidth bits) L.rows.lettersAt 8 l) (small : l < 2 ^ bits)
      (there : ∀ j b, (bs ++ L.rows.ends)[j]? = some b → Says c (w.setWidth bits) (L.rows.textAt + j) 1 b.toNat) : Stands L c w (.text bs l)
  | fn {w : Word} {stands : List Obj → Word → Prop} : Stands L c w (.fn stands)
  | other {w : Word} : Stands L c w .other

structure At (L : Layout) {α : Type} [MadeOf α] (v : α) (bits : Nat := 64) where
  piece : Piece bits
  word  : Word
  is    : Stands L piece word (made v)
```

- **Math:** w stands for cell(i, p₁ … pₖ) in the piece c if there are words w₁ … wₖ where wⱼ stands for m in c for each pⱼ = linked(m), and bytes(w, cell(i, p₁ … pₖ with these words)) ⊆ c. For array(m₁ … mₖ), the size in c says k, and link j in c is a wⱼ that stands for mⱼ. Bytes and text have the bytes themselves there. Every word stands for fn(P) and for other here. An At(v) is a piece c and a word w that stands for made(v) in it.
- **English:** the cell is there, and so is everything that it links to. Two values can share a cell, and the piece can be bigger than the value. A function gets the word, and may look at the piece.

A program uses one layout all the way through, and every claim says which one. The facts that the compiler uses about it are proved once for all layouts, and it asks a layout only where something gets loaded. So a layout costs nothing when a program runs. `Tests/Layouts.lean` has a tiny made-up one that's different wherever it can be: the constructor's number comes first, the parts follow with no gaps, and every number sits in the link. The same functions compile with it, on both kinds of chip, without a change anywhere else.

**What doesn't work yet:**

- Looking at an `Int`, a float, a function, or a type that depends on a number. A letter, a `UInt16` or a `UInt32` works in a list, and not yet in a structure next to other things.
- A `Nat` in a value that's too big to go into the link. Functions that make values [work with those](#numbers-of-any-size), and ones that only look at them don't yet. So `use_compiled` says no to a type with a `Nat` in it, because a normal Lean program could have a big one there.
- Lean's own functions on lists that call themselves, like `List.length`, and `for x in xs` with a list. Write a function that calls itself.
- Comparing two lists with `==`. Names out of a few can be compared.
- A function that calls itself and also calls another one whose stack depends on its input.
- Remembering much at once. Everything that a function loads takes a register until the end, and there are seven of those for two arguments on x86-64. The error says so. A small function of its own, marked `@[noinline]`, helps.

### Arrays and strings

A function can look at these too, and it's the Lean that everybody writes:

```lean
def sum (xs : @& Array UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for x in xs do sum := sum.wrappingAdd x
  return sum

def get (xs : @& Array UInt64) (i : UInt64) (other : UInt64) : UInt64 := if h : i.toNat < xs.size then xs[i.toNat] else other

def known (xs : @& Array String) (s : @& String) : Bool := xs.contains s

theorem sum_compiled (xs : Array UInt64) (xs_at : At leanLayout xs) : Returns linux sum.code xs_at (sum xs) 48
```

- **Math:** for every array xs and every place in memory where xs is, the code always comes back with x₁ + … + xₙ mod 2⁶⁴, in 48 boxes of stack, and mem′ = mem outside of those. get(xs, i, o) = xᵢ if i < |xs|, and o if not. known(xs, s) = 1 ⟺ s ∈ {x₁, …, xₙ}.
- **English:** the claims are the same kind as for lists. After `use_compiled`, a normal Lean program hands over its own arrays and strings, and nothing gets copied.

`xs[i]` comes with a proof that there's something at `i`, so the machine doesn't ask again. It loads the link, and that's all. In `get`, the question is there because you wrote it, and `h` is the proof. When `i` can be anything, `xs[i]?` asks the question by itself, and
`xs.getD i other` says in the code what the answer is if there's nothing. `xs[i]!` makes an answer up without saying so, and `compile_def` says no to that:

```
This makes up an answer if there's nothing at that place:
  xs[i]!
Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
```

This is what works so far:

- **Arrays:** `xs[i]`, `xs[i]?`, `xs.getD`, `xs.size`, `xs.back?`, `for x in xs`, `for h : i in [0:xs.size]`, `foldl`, `any`, `all` and `contains`. There can be anything in them that a function can look at, like other arrays, and a type of your own can have an array in it, even one of that same type.
- **`ByteArray`:** `b[i]`, `b[i]?`, `b.size`, `for x in b` and `==`.
- **Strings:** `s.length` and `s.utf8ByteSize`, which are both only one load, `==`, and the bytes: `s.getUTF8Byte` and `for b in s.toUTF8`. And [the letters](#the-letters-of-a-string), with `p.get? s`, `s.front?` and the like.

`for x in xs` turns into a loop that counts, with `xs[i]` in the place of `x`. Lean has its own way to go through an array, and `for_in_array` in `Loop.lean` proves that it comes to the same. When two strings are compared, the code calls
`equalText` from `Same.lean`, which goes through both, one byte after the other. That's Lean too, with a proof that it answers right, where Lean's own programs use a piece of C.

**What doesn't work yet:** text that's written in a function that only looks, like in `s == "yes"`. In a function that makes a value, it works. Making [arrays](#making-and-changing-arrays) and [strings](#making-strings) has parts of its own, further down. Lean's own functions that go through a whole string, like `s.any`. Going through an array with something else than the functions
above, like `foldr`, and leaving a loop early with `return`.

### Making values and cleaning up

Leave out the `@&`, and the function gets the list to keep. Then it can make a new one from it, the way anybody would write that:

```lean
def half (xs : List UInt64) : List UInt64 := xs.map (· / 2)

def merge (xs ys : List UInt64) : List UInt64 := match xs, ys with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys
termination_by xs.length + ys.length

def insert (t : Tree UInt64) (x : UInt64) : Tree UInt64 := match t with
  | .leaf => .node .leaf x .leaf
  | .node l y r => if x < y then .node (insert l x) y r else if y < x then .node l y (insert r x) else .node l y r

compile_def half
compile_def merge
compile_def insert

theorem half_compiled (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux half.code leanCounts desk (desk, w, P) (half xs) others P (64 * xs.length) 304
```

- **Math:** let P be a pool where everything is right, where w stands for the list xs, and where the others hold whatever they hold. Then the code always comes back, in 304 boxes of stack, with a word that stands for [⌊x / 2⌋ : x ∈ xs], or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if fewer than 64 · |xs| boxes in a row were free.
- **English:** the answer is right, and nobody else's value changes. Not a byte of memory gets lost, and none is given back twice. There's no word like `clone` or `free` anywhere: `compile_def` puts all of that in. If nobody else has the list, it's changed in place, box by box, and takes no new memory. If somebody has it, or only its last half, then that part gets copied. When there's not enough memory, everything that the function had is cleaned up, and whoever called gets a 0.

**Who has what.** Many can have the same cell, so there can't be one permission for each cell. There's one for all of them together. The memory with all the cells in it is a *pool*, and every cell in there says how many have it. This is what it means that everything in a pool is right:

```lean
inductive Holder where
  | value (w : Word) (m : Made)
  | room (a : Word) (n : Nat)
  | note (s : Word)

def Fine (C : Counts L) (desk : Word) (c : Piece bits) (R : List Holder) : Prop :=
  ∃ M free lo hi, Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) ∧ Right L M (R.flatMap Holder.words) ∧ ∀ w m, .value w m ∈ R → Is L M w m
```

- **Math:** there are a set M of cells, some free cells, and a row of boxes that nobody has used yet, such that the bytes say just that, and every box of the pool is in exactly one of them. For every cell o in M that's counted, count(o) = |links to o| + |holders in R that have o| > 0. And for every (w, m) in R, w stands for m. At most one entry of R is a note, and then the note on the desk says that number.
- **English:** `R` has an entry for everybody outside who has something: an argument, a variable, somebody who waits further up. If the counts are right, a cell with no holder can't be there, so nothing is ever lost. A pool where a cell got lost, was given back twice, or has a count that's off by one isn't `Fine`, whatever anybody says. An entry can also be an empty cell that somebody has, or the note about how much of the stack is left, which only matters for functions that get other functions. A cell can also say that it stays for good. Then nobody counts, as in Lean.

And this is what a compiled function promises about it:

```lean
structure Gives (C : Counts L) (desk : Word) (y : Made) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 y :: R) ∧ b ≤ r.2.bytes.out.left desk + n
  none  : r.1 = 0 → Fine C desk r.2.bytes.out R ∧ b < n

def Makes (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (v : β) (others : List Holder) (P : Pool 64) (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool 64, Returns T code x r stack ∧ Gives C desk (MadeOf.made v) others (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a
```

- **Math:** the code always comes back from x with some (w, P′). If w ≠ 0, then w stands for v in P′, everything there is right, and at most *room* boxes that nobody had used are used now. If w = 0, everything in P′ is right for the others alone, and there were fewer than *room* boxes to begin with. P′ has all the boxes of P.
- **English:** `Returns` is the same promise as for every other function, so the code is safe and touches nothing outside of the pool. `Gives` says who has what afterwards.

**How it works.** For each function, `compile_def` first writes a second one in Lean, `half.making`, which has the pool in its hands and takes one step after the other: look at a cell, take it apart, fill a new one, let go of something. Each step is a small function with a proof about counts, and the type of `half.making` already says what the claim says. Then that function goes through the same compiler as every other. So nothing new has to be trusted for it, and the shared code that makes and cleans up is compiled and proved once, in `Pool/Code.lean`.

- **In place:** if a cell's count is 1, whoever has it may use its boxes again. So a function first asks for the count, and only then for new memory. A box around a number gets used again in the same way. The claim is only about the answer and the room, so it doesn't say this. The tests count it: on a list that nobody else has, these functions take no new memory. A long function that runs out of registers makes the new cell first and frees the old one after that, so it's one cell ahead.
- **Cleaning up** takes no extra memory and 160 boxes of stack, however deep a value is. While it goes through a value that nobody needs, it keeps its place in the counts of the cells that it's about to free.
- **How much room:** `half.room xs` says how many boxes are enough. `compile_def` writes that function too, by going through `half` once more and counting every new cell. It counts too much rather than too little, because it doesn't know who else has the list.
- **How Lean counts** is in one place, `Counts`, next to the layout: in which bits of a cell's first word the count, the size, the constructor and the number of links are. Everything else is proved for any `Counts`.
- **Any layout:** `Tests/OtherCounts.lean` has a second, made-up one, where numbers in a word look different and the first word of a cell has everything in another place. The same functions compile with it, on both kinds of chip: `X86/OtherCounts.lean` and `Arm/OtherCounts.lean`.

**Names, and a `Bool` in a structure.** A lot of code chooses between names, like the days of a week. These functions can match on them, compare them, put them in a list or a structure, and get them out again:

```lean
inductive Day where
  | mon | tue | wed | thu | fri | sat | sun
  deriving DecidableEq

structure Task where
  day  : Day
  done : Bool
  what : String

def freeDays (ds : List Day) : List Day := ds.filter fun d => d = .sat ∨ d = .sun
def Task.turn (t : Task) : Task := { t with done := !t.done }

compile_def freeDays
compile_def Task.turn
```

- **Math:** freeDays(ds) = [d : d ∈ ds, d ∈ {sat, sun}], and turn(day, done, what) = (day, ¬done, what)
- **English:** a program only has the number of a day, from 0 to 6. In a list, that number sits in the word. In a `Task`, the day and the `Bool` take one box each, behind the link to the text. A structure with only one number in it, like `structure Meters where value : Nat`, is just that number. And a type with a second name, like `def Mark := Day × Bool`, works like the first one.

**Functions in `IO`.** Most of Lean's own code is in `IO`, or in something built on top of it. So far these functions can stop with an error, catch one, pass on what another function did, take settings along, and go through a list or an array with `for`. They can also [read and write references](#functions-that-work-with-references), and that's all they can get to from outside so far:

```lean
def notZero (x : UInt64) : IO (List UInt64) := if x != 0 then return [x] else throw (.userError "zero")

def bothOf (x y : UInt64) : IO (List (List UInt64)) := do
  let a ← notZero x
  let b ← notZero y
  return [a, b]

compile_def notZero
compile_def bothOf

theorem bothOf_compiled (x y : UInt64) (world : Void IO.RealWorld) (desk : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out others) :
    Makes linux bothOf.code leanCounts desk (desk, x, y, P) (bothOf x y world) others P (bothOf.room x y world) 288

theorem bothOf_says (x y : UInt64) (world : Void IO.RealWorld) :
    bothOf x y world = if x = 0 ∨ y = 0 then .error (.userError "zero") world else .ok [[x], [y]] world
```

- **Math:** bothOf(x, y) = error "zero" if x = 0 or y = 0, and else ok [[x], [y]]. For all x, y and every world, the code comes back from (x, y) with that, or with 0 if there's less than room(bothOf, x, y) free.
- **English:** to Lean, a function in `IO` gets one more thing, the world, and hands it on with its answer. The world has nothing in it that anybody can look at, so like a proof, it isn't there when the program runs, and the claim holds for every world. What comes back is a small cell: number 0 with the answer in it, or number 1 with the error. That's how Lean's own runtime does it too. In a `BaseIO` nothing can go wrong, so there it's only the answer.

An error also stops a loop, and `return` in the middle of one works:

```lean
def allNotZero (xs : List UInt64) : IO (Array UInt64) := do
  let mut out := #[]
  for x in xs do
    if x == 0 then throw (.userError "zero")
    out := out.push x
  return out

compile_def allNotZero
```

- **Math:** allNotZero(xs) = error "zero" if 0 ∈ xs, and else ok xs
- **English:** one turn for each number. If there's a 0, the loop is over, and the array that it had so far is cleaned up. `LeanLean/RowWays.lean` proves that such a loop is a function that calls itself, for anything that a loop can run in.

A function in `IO` can also be a value. This makes a list of things to do, and nobody has done any of them yet:

```lean
def actions (n : Nat) : List (IO Nat) := [return n, return n + 1, throw (.userError "no")]

compile_def actions
```

- **Math:** actions(n) = [(world ↦ ok n), (world ↦ ok (n + 1)), (world ↦ error "no")]
- **English:** each thing to do is a new function that wants the world. Whoever does one calls it and hands over a word for the world. There's nothing in that word, but a call always hands over one word for each thing. What it means that a cell stands for such a function is the same as for any other: call it, and out comes what the function gives.

**Values that nobody here can describe.** Some values have something in them that this project can't describe yet: a number with a decimal point, a `Thunk` or a `Task`. A function can still keep such a value, hand it on, or let go of it, as long as it doesn't look inside. That goes for a part of a value too:

```lean
structure Settings where
  deep  : Nat
  say   : String → IO Unit
  extra : USize

structure Job where
  name  : String
  how   : Settings
  steps : List Nat

def Job.add (j : Job) (n : Nat) : Job := { j with steps := n :: j.steps }
compile_def Job.add

theorem add_compiled (lib : Lib linux leanCounts) (j : Job) (n : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made j) :: .value v (made n) :: others)) :
    MakesAnywhere lib.on Job.add.code leanCounts desk (desk, w, v, P) (j.add n) others P (Job.add.room j n) 256
```

- **Math:** add((name, how, steps), n) = (name, how, n :: steps), for every map lib.other that says what a value of `Settings` is made of
- **English:** `Settings` has a number in it that Lean's compiler keeps in a way of its own, so nobody here says what a `Settings` looks like. `lib.other` stands for that, and the claim holds whatever it is. So the new job has the very same settings as the old one, and nothing in them got lost or was given back twice. Whoever has a real `Settings` can say what it is.

This is how a function can take the settings of Lean's own compiler along. `nameOr : Option String → CoreM String` in `Tests/Unknown.lean` is one of those.

**Catching it when there's no room.** To Lean, `half xs` is simply a list, and nothing can go wrong with it. So in a function that wants to do something else when there's no room, one word says where that can happen, `make`:

```lean
def orNothing (xs : List UInt64) : New (List UInt64) := do
  try make (half xs) catch _ => return []

compile_def orNothing

theorem orNothing_compiled (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    MakesNew linux orNothing.code leanCounts desk (desk, w, P) (orNothing xs) others P (64 * xs.length) 304

theorem orNothing_says (xs : List UInt64) (enough : Prop) (r : Except OutOfMemory (List UInt64)) :
    (orNothing xs).Comes enough r ↔ r = .ok (half xs) ∨ ¬ enough ∧ r = .ok []
```

- **Math:** let *enough* say that 64 · |xs| boxes in a row are free at the start. The code always comes back with a word for some r that orNothing(xs) can come to. That's [⌊x / 2⌋ : x ∈ xs], or [] if not *enough*. The others hold what they held, and no memory is lost.
- **English:** `make (half xs)` works the list out now, and says so if there's no room. It's the same `New` as for blocks, with the same `try`, `catch` and `throw`. What the function had is cleaned up on the way to the `catch`, except for what's needed there. If the `catch` uses `xs` again, `half` can't change it in place, because then somebody else still needs it.

What a function in `New` can come to is ordinary math, with no pool in it:

```lean
inductive Comes (enough : Prop) : Asks bits β → Except OutOfMemory β → Prop where
  | done {a} : Comes enough (.done a) (.ok a)
  | fail {e} : Comes enough (.fail e) (.error e)
  | yes {k r} (go : Comes enough (k true) r) : Comes enough (.make k) r
  | no {k r} (few : ¬ enough) (go : Comes enough (k false) r) : Comes enough (.make k) r
```

- **Math:** done(a) ⇝ ok a, and fail(e) ⇝ error e. If k(yes) ⇝ r, then make(k) ⇝ r. If k(no) ⇝ r and not *enough*, then make(k) ⇝ r.
- **English:** if there was enough memory at the start, no `make` fails, and there's only one answer. If there wasn't, any of them can fail, and the claim doesn't say which. So it doesn't promise that a smaller second try works.

Inside of `New`, every value that may need memory has to be in a `make`. `compile_def` says so if one isn't.

**How fast it is.** Nobody has proved anything about time, so this is only measured: nanoseconds for each element, on one x86-64 server, next to what Lean's own compiler makes from the same functions. This was before there were arrays, and before numbers of any size.

| | Ours | Lean's |
| --- | --- | --- |
| `xs.map (· / 2)` on `UInt64`, nobody else has the list | 3.4 | 8.8 |
| `xs.map (· + 3)` on `Nat`, nobody else has the list | 3.1 | 4.2 |
| The same, and somebody else has the list | 17 | 6.0 |
| `merge`, two lists of 10,000 | 4.6 | 9.6 |
| `insert`, 100,000 numbers into a tree, for each one | 320 | 395 |
| A tree of 100,000 into a list | 50 | 80 |

Handing out a cell takes a few instructions, however much memory there is, because there's a list of free cells for each size. A number that's written in the function goes inside of the instruction. Before that, the first row was 5.0 and the second one 4.8 on the same server. The third row was 18, so it hardly got faster. A list that somebody else has takes 254 instructions for each element, because the code that shares what's in a cell works for every kind of cell: it goes through the links one by one, with a call for each of them.

**What doesn't work yet:**

- Handing these functions to normal Lean with `use_compiled`. Their memory comes from a pool, and Lean's own comes from Lean's runtime. Both sides need to take it from the same place first.
- In a function in `New`: blocks and values together, calling itself, and an answer that isn't a value in memory, like a number. A loop can go in an ordinary function, with `make` around the call.
- In `IO`: the time, tasks, files and printing. `compile_program` can print and wait, with a claim of its own.
- A number of two or four bytes in a structure next to other things. That goes for a letter too. In a list or an `Option`, all of these are fine. A `ByteArray`.
- An argument that's a proof, like `h : i < xs.length`, or an answer that uses a question as a proof.
- Two functions that call each other, and making a value on the way in a function that answers with a number.
- Values that several threads share. Lean writes a count below 0 in those. A pool belongs to one thread, and a cell with such a count isn't `Fine`, so no claim is about it.
- Calling something whose stack depends on its input, again and again from a function that calls itself. Putting a whole list into a tree is like that. The same limit holds for functions on numbers.
- Small code. A function brings along the code of everything that it calls, so the code that cleans up is in there several times. `half` is 8,369 bytes.
- Joining free cells. A cell that comes back is used again for one of the same size, so memory that was in small cells doesn't become a big one again. And `room` only counts boxes that nobody has used yet, so with many free cells a function can need much less than it says.

### Making and changing arrays

Arrays work the same way. This one sorts by swapping neighbors:

```lean
def sink (xs : Array Nat) (i : Nat) : Array Nat :=
  if _ : 0 < i ∧ i < xs.size then if xs[i] < xs[i - 1] then sink (xs.swap i (i - 1)) (i - 1) else xs else xs
def sortFrom (xs : Array Nat) (n i : Nat) : Array Nat := if i < n then sortFrom (sink xs i) n (i + 1) else xs
def sort (xs : Array Nat) : Array Nat := sortFrom xs xs.size 1

compile_def sort

theorem sort_compiled (xs : Array Nat) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux sort.code leanCounts desk (desk, w, P) (sort xs) others P (sort.room xs) 528

theorem sort_same (xs : Array Nat) : (sort xs).Perm xs
```

- **Math:** let P be a pool where everything is right, where w stands for the array xs, and where the others hold whatever they hold. Then the code always comes back, in 528 boxes of stack, with a word that stands for sort(xs), or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if fewer than room(xs) boxes in a row were free. And sort(xs) is a permutation of xs.
- **English:** it's the same promise as for lists, and the second theorem is ordinary math about an ordinary function. If nobody else has the array, every swap happens right where it is, with no new memory. If somebody has it, the first swap makes a copy, and the rest happens in there. So nobody ever sees their own array change.

`xs[i]` and `xs.swap i j` come with a proof that `i` and `j` are in range, and the machine doesn't ask again. Without a proof, say what should happen: `xs[i]?`, `xs.getD i v`, or `xs.setIfInBounds i v`, which leaves the array alone. `xs[i]!` is refused, because it makes up an answer.

**When it grows.** A block for an array always has a power of 2 as its size. So there's often room for one more, and when there isn't, the new block is twice as big:

```lean
def rowRoom (n : Nat) : Nat := max 32 n.nextPowerOfTwo

theorem oneMore_room (xs : Array Nat) (x : Nat) : oneMore.room xs x = rowNeed 24 (xs.size + 1)

theorem rowNeed_most (k : Nat) : rowNeed 24 k ≤ 32 + 2 * (24 + 8 * k)
```

- **Math:** rowRoom(n) = max(32, 2ᵏ) for the smallest k with n ≤ 2ᵏ. For `oneMore`, which is `xs.push x`, room(xs, x) = rowRoom(24 + 8 · (|xs| + 1)), and that's at most 32 + 2 · (24 + 8 · (|xs| + 1)).
- **English:** an array has 24 boxes in front for its counts, its size and its room, and then eight for each thing. A push needs a new block for all of that at most, and that one is never more than about twice as big as it has to be. Most pushes need nothing. After 1,000 of them, only nine blocks were ever asked for, and the old ones are free again.

This is what works so far:

- **One step:** `#[]`, `#[x, y]`, `push`, `popIfAny`, `set`, `swap`, `setIfInBounds`, `xs[i]`, `xs[i]?`, `getD`, `size` and `back?`.
- **Loops:** `for x in xs` and `for i in [a:b]`, also with `break`, `continue` and `return`.
- **All at once:** `map`, `filter`, `filterMap`, `foldl`, `foldr`, `any`, `all`, `++`, `reverse`, `extract`, `Array.replicate`, `Array.range`, `toList` and `List.toArray`.
- **What can be in there:** anything that a function can make, like other arrays, lists and types of your own. An array can also be a part of one of those.

Lean's own `map` or `reverse` is written with proofs in every step, and that's hard to turn into code. So for each of them there's a plain loop in `RowWays.lean`, with a proof that it's the same function. `compile_def` uses that proof, and nobody has to trust the loop:

```lean
theorem map_way (f : α → β) (xs : Array α) : Array.map f xs = mapOver f xs 0 #[]
```

- **Math:** (f(x₁), …, f(xₙ)) is what comes out when you start with the empty array and push f(x₁), then f(x₂), and so on.
- **English:** the loop is the same function as Lean's `map`. That also shows what isn't as good as it could be: `map` makes a second array, where Lean's own code puts the new things in the place of the old ones.

**What doesn't work yet:**

- Making a `ByteArray`.
- `room` for a loop counts every step as if it needed a new block, because it doesn't know who else has the array, or how much room there is. For `sort` that's far more than it ever takes. The answer is right either way, and the tests count what's really used.
- Asking for a proof in an argument, like `h : i < xs.size`. An `if h : …` inside of the function does the same.
- Taking one out in the middle or putting one in there, going through two arrays at once with `zip`, and Lean's own `qsort`.
- A loop that counts in bigger steps, like `for i in [0:n:2]`.

### Making strings

This is Lean's own way to put text together, and it compiles as it is:

```lean
def hello (name : String) : String := s!"Hello, {name}!"

compile_def hello

theorem hello_compiled (name : String) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made name) :: others)) :
    Makes linux hello.code leanCounts desk (desk, w, P) (hello name) others P (hello.room name) 368

theorem hello_is (name : String) : hello name = "Hello, " ++ name ++ "!"
```

- **Math:** let P be a pool where everything is right, and where w stands for the string name. Then the code always comes back, in 368 boxes of stack, with a word that stands for “Hello, ” · name · “!”, or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if fewer than room(name) boxes in a row were free. Here s · t is t written behind s.
- **English:** it's the same promise as for lists and arrays. The answer is the string that Lean says it is, with the right number of letters, also if some of them take four bytes.

A string is a block like an array's, with one byte for each place. It says how many bytes there are, how many letters they make, and how much room there is. `s ++ t` puts the bytes of `t` behind the ones of `s`, right where they are, if nobody else has `s` and there's room. Otherwise it goes
into a new block first, and that one's size is a power of 2 again. So a loop that adds to a string asks for only a few blocks, like `push` does for arrays:

```lean
def textNeed (at_ more k : Nat) : Nat := rowRoom (at_ + (k + more))
```

- **Math:** textNeed(32, 1, k) = the smallest power of 2 that's at least 32 + k + 1
- **English:** 32 boxes in front for its head, k bytes of text, and the 0 that Lean puts at the end of every string.

This is what works so far:

- **Text in the program:** `"any text"`. The machine code has the bytes in it, eight at a time, and writes them into a new block each time.
- **Putting together:** `s ++ t`, `s!"…{x}…"`, `s.push c`, `c.toString` and `String.singleton c`.
- **Numbers:** `toString n`, for a `UInt64` or any `Nat`. Up to 18 digits, and for every `UInt64`, that's always a block of 64 boxes, because such a number has at most 20 digits. A longer one gets cut into pieces of 18 digits, and each piece is text on its own. The proof says that these digits are the ones of Lean's own `toString`.
- **Questions:** `s = t`, `s == t`, `s.isEmpty`, `s.length` and `s.utf8ByteSize`. `s == "yes"` writes the text into a block, compares, and gives the block back.

**What doesn't work yet:**

- Lean's own functions that go through a whole string, like `s.toUpper`, `s.splitOn` and `s.toList`. A function of your own that does the same works, as [below](#the-letters-of-a-string).
- Text of more than about 3,600 bytes in one piece, because it has to fit in a small block.
- Negative numbers and fractions as text.

#### The letters of a string

A `Char` takes one byte in a string, or up to four. So nobody can jump to the fifth letter. Lean has places in a string for that, `String.Pos.Raw`, which count bytes:

```lean
def lettersFrom (s : String) (p : String.Pos.Raw) : List Char :=
  if h : p.atEnd s then [] else p.get' s h :: lettersFrom s (p.next' s h)
termination_by s.utf8ByteSize - p.byteIdx
decreasing_by exact less_left s p h

def louder (cs : List Char) (out : String) : String := match cs with
  | [] => out
  | c :: cs => louder cs (out.push c.toUpper)

compile_def lettersFrom
compile_def louder
```

- **Math:** lettersFrom(c₁ … cₙ, 0) = [c₁, …, cₙ], and louder([c₁, …, cₙ], s) = s · upper(c₁) · … · upper(cₙ)
- **English:** the first one takes a string apart, and the second one puts one together, with every letter from a to z as a capital. `lettersFrom` ends because each letter takes at least one byte, so there's less and less left.

To read a letter, the machine looks at its first byte. That says how many there are, and then it puts the bits of all of them together. Lean's own functions for that go through the string from the start each time. The compiler has a function that only looks at the one to four bytes, with a proof that it gives the same:

```lean
theorem letterAt_is (s : String) (p : String.Pos.Raw) : String.Pos.Raw.get s p = letterAt s p.byteIdx
```

- **Math:** for every string s and every p, the letter of s at byte p is what the bytes from p on say. If no letter starts there, it's A, as in Lean.
- **English:** that a string only ever has whole letters in it is part of Lean's own type `String`. So the code never has to check a byte that comes after the first.

This works in functions that make values, and in ones that only look:

- **From a string:** `p.get s`, `p.get' s h`, `p.get? s`, `p.next s`, `p.next' s h`, `p.atEnd s`, `s.front` and `s.front?`
- **With a letter:** `=`, `<`, `≤`, `c.toNat`, `c.val`, `c.utf8Size`, `c.toUpper`, `c.toLower`, `c.isDigit`, `c.isAlpha`, `c.isWhitespace` and their kind, and `match c with | 'a' => …`. The same goes for `match s with | "yes" => …` on a string
- **From a number:** `Char.ofNat n`, and `Char.ofNatAux n h` with a proof that there's such a letter
- **Numbers like that in general:** a letter is a `UInt32`, so those work too, and `UInt16`. Like all numbers here, they go in a register, and in a list they sit in the word itself.

### Numbers of any size

A `Nat` in Lean has no limit, and in a function that makes values it has none here either:

```lean
def add (xs : List Nat) (k : Nat) : List Nat := xs.map (· + k)

def factorials (n k m : Nat) : List Nat := match n with | 0 => [] | n + 1 => m :: factorials n (k + 1) (m * k)

theorem add_compiled (xs : List Nat) (k : Nat) (desk v w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value v (made xs) :: .value w (made k) :: others)) :
    Makes linux add.code leanCounts desk (desk, v, w, P) (add xs k) others P (add.room xs k) 544

theorem add_small (xs : List Nat) (k : Nat) (small : ∀ x ∈ xs, x + k < 2 ^ 63) : add.room xs k = 48 * xs.length
```

- **Math:** let P be a pool where everything is right, where v stands for the list xs and w for the number k. Then the code always comes back, in 544 boxes of stack, with a word that stands for [x + k : x ∈ xs], or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if fewer than room(xs, k) boxes in a row were free. If x + k < 2⁶³ for all x ∈ xs, then room(xs, k) = 48 · |xs|.
- **English:** there's no condition on how large a number is. The answer is right for all of them, and a function that only meets small numbers needs no more new memory than before.

**What a number looks like.** Up to 2⁶³ − 1 it goes in the link itself, as before. From 2⁶³ on it has a block of its own, which is counted, shared and cleaned up like every other one:

```lean
def wordsNat : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * wordsNat ws
```

- **Math:** nat(w₀, w₁, …) = w₀ + 2⁶⁴ · w₁ + 2¹²⁸ · w₂ + …
- **English:** the block has the number's digits, where each digit is a whole word and the lowest one comes first. In front of them it says how many there are, how many there's room for, and where they start. The last one is never 0, and a number that would fit in a link is never in a block. So each number looks one way only.

That's how Lean's own runtime keeps them, box by box: it uses the library GMP, and `leanCounts` says the same. We could have picked something simpler for a pool of our own. But compiled code and Lean are supposed to hand each other values later, and then nothing has to be copied. It costs 8 boxes for each number, for the address of the digits. In Lean's own blocks that address can also lead somewhere else, and here it always leads right behind itself.

**How it works out something.** `+`, `-`, `*`, `/` and `%` are each a function that belongs to the pool, like the ones for arrays, compiled and proved once in `Pool/Code.lean`. It first looks at the two words. If both numbers are small and so is the answer, that's a few instructions and no memory. Otherwise it makes a new block, goes through the words, gives back the rest, and lets go of the numbers that it got. Multiplying goes through all pairs of words, the way everybody learns it in school. Dividing goes bit by bit, in one block that has both answers in it at the end, and a power is one multiplication after the other. There are quicker ways for both, and their proofs are longer. `&&&`, `|||` and `^^^` go word by word.

A `Nat` that's small for sure stays in a register, and nothing is called for it. `compile_def` finds that out by itself, from the questions that the function asks and from the length of arrays. In `if h : i < xs.size then … xs[i] … i + 1`, everything about `i` is a single instruction, because no array has 2⁶³ places. And a comparison with a number that's small for sure only looks at the other one's word.

Dividing takes one line of math to see why it's right. Let V be what the block says, and D = m · 2ᵏ, where k is how many bits its lower half has:

```lean
structure Halfway (n D P V q : Nat) : Prop where
  is   : V + q * D = P * n + q
  less : q < P
  low  : V < D

theorem Halfway.done {A V q : Nat} (h : Halfway n (m * A) A V q) (pos : 0 < A) : V % A = n / m ∧ V / A = n % m
```

- **Math:** after t bits, V + q · D = 2ᵗ · n + q, with q < 2ᵗ and V < D. If all k bits are done and A = 2ᵏ, then V mod A = ⌊n / m⌋ and ⌊V / A⌋ = n mod m.
- **English:** at the start the block says n. Each bit doubles what's in it, and if that's D or more, it takes D away and sets the lowest bit. At the end the answer is in the lower half, and what's left over is in the upper half.

This is what works so far, for numbers of any size:

- **Working out:** `a + b`, `a.saturatingSub b`, `a * b`, `a / b`, `a % b`, `a ^ b`, `a <<< b`, `a >>> b`, `a &&& b`, `a ||| b`, `a ^^^ b`, `min`, `max`, and `match n with | 0 => … | n + 1 => …`
- **Asking:** `<`, `≤`, `=`, `≠` and `==`, also as a part of a longer question
- **Large numbers in the program**, like `123456789012345678901234567890`, and `x.toNat` of any `UInt64`
- **Answering with one:** `def sumOf (xs : List Nat) : Nat`
- **To something else:** `toString n`, and `UInt64.ofNat n`, which is the lowest word. The same goes for `UInt32`, `UInt16` and `UInt8`

**What doesn't work yet:**

- Looking at a value that's marked `@&`, with a number from 2⁶³ on in it. The claim says that the value lies in memory the way small numbers do. Without the mark it works, and then the function cleans the value up.
- Using a number's block again for the answer, if nobody else has it. Each large answer gets a new one, and the old one is free again afterwards. Lean does the same.

#### Which way a function goes

A function like `def twice (n : Nat) : Nat` needs no pool. If its numbers fit, it's three instructions. So `compile_def` tries the small way first, and there are two versions to have:

```lean
compile_def twice
compile_def twice at any size

theorem twice_fits (n : Nat) (n_fits : n < 2 ^ 64) (answer_fits : twice n < 2 ^ 64) :
  Returns linux twice.code n (twice n)

theorem twice_any (n : Nat) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) :
  Makes linux twice.any.code leanCounts desk (desk, w, P) (twice n) others P (twice.any.room n) 480
```

- **Math:** the first one says that for all n with n < 2⁶⁴ and 2n < 2⁶⁴, calling the code with n always comes back with 2n. The second one says that for all n, in a pool where w stands for n, the code comes back with a word that stands for 2n, or with 0 if fewer than room(n) boxes in a row were free.
- **English:** both are proved to give what the same Lean function gives. So they can't disagree, whoever picks one of them. The first one is 7 bytes and takes about a nanosecond. The second one is 5,853 bytes, takes about 7 for a small number, and has no limit.

If a function doesn't fit in registers at all, `compile_def` goes through a pool on its own. That's so for two kinds:

- **A number that may not fit,** like in `n * m > 1000`, or in `factorialBy n (p * (n + 1))`, where it gets larger each time around. This is only for a function that gets or gives a `Nat`.
- **A value that the function keeps,** like in `def isThere (x : Nat) (xs : List Nat) : Bool`. Somebody has to clean that up. With `@&` in front of the type the function only looks, and then the code is small again.

If neither way works, the error is the one from the first way. For a function that keeps a value, it says how to only look.

### Numbers below 0

An `Int` can be below 0. Lean has two constructors for it, and for the compiler it's a value like any other:

```lean
structure Place where
  x : Int
  y : Int

def Place.turn (p : Place) : Place := ⟨-p.y, p.x⟩

theorem turn_compiled (p : Place) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made p) :: others)) :
    Makes linux Place.turn.code leanCounts desk (desk, w, P) p.turn others P (Place.turn.room p) 336

theorem turn_small (p : Place) (small : -2 ^ 31 < p.y ∧ p.y < 2 ^ 31) : Place.turn.room p = 24
```

- **Math:** let P be a pool where everything is right, where w stands for the point p = (x, y). Then the code always comes back, in 336 boxes of stack, with a word that stands for (−y, x), or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if fewer than room(p) boxes in a row were free. If −2³¹ < y < 2³¹, then room(p) = 24.
- **English:** it turns a point by a quarter around the middle. The 24 boxes are for the new point, and small numbers in it need none.

**What an `Int` looks like.** An `Int` can be as large as you like, above 0 and below. From −2³¹ to 2³¹ − 1 it goes into a word:

```lean
def Layout.intOf (L : Layout) (i : Int) : Nat := L.nat.of (BitVec.ofInt L.intBits i).toNat
```

- **Math:** int(i) = 2 · (i mod 2³²) + 1, for −2³¹ ≤ i < 2³¹
- **English:** it's 32 bits, and below 0 it's counted down from 2³². So −1 looks like 2³² − 1. The 1 at the end says that it's no address.

Outside of that there's a block, and it's [the one for a large `Nat`](#numbers-of-any-size), with one more thing in it. The digits say how far the number is from 0, and the word that says how many digits there are also says the sign:

```lean
def sized (C : Counts L) (k : Nat) (below : Bool) : Nat := if below then (2 ^ C.bigSize.width - k) % 2 ^ C.bigSize.width else k
```

- **Math:** let |i| have k digits, and let bigSize be 31 bits wide, as in Lean. For i > 0 they say k, and the bit above them is 0. For i < 0 they say 2³¹ − k, and the bit above them is 1. As one number of 32 bits that's k or 2³² − k.
- **English:** so the digits of −2⁷⁰ and 2⁷⁰ are the same, and what tells them apart is the word in front of them. A number that would fit in a word is never in a block, so each `Int` looks one way only.

That's how Lean's own runtime does it on a computer with 64 bits, box by box: GMP keeps the sign in the size, and `leanCounts` says the same. From 2⁶³ on, `n : Nat` and `(n : Int)` are even the same block. Between 2³¹ and 2⁶³ they aren't: there a `Nat` still fits in a word, and an `Int` doesn't.

**How it works out something.** `intAdd` in `Whole.lean` is ordinary Lean, and `int_add` proves that it's Lean's own `+` for every pair of numbers:

```lean
def intAdd (i j : Int) : Int :=
  if intSmall i = true ∧ intSmall j = true then intSigned ((intLow i).wrappingAdd (intLow j))
  else if intNeg i = true then if intNeg j = true then intBelow (intPlus i j) else intGap j i
  else if intNeg j = true then intGap i j else .ofNat (intPlus i j)

theorem int_add : Int.add = intAdd
```

- **Math:** if both are between −2³¹ and 2³¹ − 1, then i + j is worked out mod 2⁶⁴, and nothing gets lost. Otherwise i + j is −(|i| + |j|), |j| − |i|, |i| − |j| or |i| + |j|, by the two signs.
- **English:** two small numbers go through registers. Anything else goes through the functions for large natural numbers, which were there already. New in the pool are only the steps from one to the other: asking for the sign, comparing, taking the size, and putting a sign on a number. If the number needs 64 bits or more and nobody else has the block, the sign changes right there, without copying a digit.

`Pool/Whole.lean` compiles it once, together with `-`, `*`, `/` and `%`, and every program calls those. Nobody has to trust any of it: if one of these functions were wrong, its proof wouldn't go through. `i / j` and `i % j` follow Lean, so what's left is never below 0, and `i / 0` is 0.

**What a claim says.** The same as for a large `Nat`: for all inputs, the right answer or "out of memory", and the second one only if fewer than `f.room` boxes in a row were free. As long as every number stays between −2³¹ and 2³¹ − 1, the numbers themselves need no room at all.

This is what works so far, in functions that make values:

- **Working out:** `i + j`, `i - j`, `i * j`, `-i`, `i / j`, `i % j`, `i.natAbs`, `i.toNat`, `min`, `max`, and `(n : Int)` for a `Nat`
- **Asking:** `<`, `≤`, `=`, `≠` and `==`, and `match i with | .ofNat n => … | .negSucc n => …`
- **Large numbers in the program**, like `-18446744073709551616`
- **Keeping them:** in lists, arrays, trees and structures of your own

**What doesn't work yet:**

- Functions that answer with a number and only look at values, so ones that get an `Int` with `@&`. They don't know what an `Int` looks like. Without the mark it works, and then the function cleans the value up.
- Powers, bits and `toString`.
- Short code. A function that adds two `Int`s has about 40,000 bytes, because everything that it calls comes along each time. With two small numbers only a small part of that runs.

### Functions that get a function

A function can get another one, and only find out which one when the program runs:

```lean
def twice (f : List UInt64 → List UInt64) (xs : List UInt64) : List UInt64 := f (f xs)
def maps (f : UInt64 → UInt64) (xs : List UInt64) : List UInt64 := xs.map f

compile_def twice
compile_def maps

theorem twice_compiled (lib : Lib linux leanCounts) (f : List UInt64 → List UInt64) (xs : List UInt64) (desk w v spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made f) :: .value v (made xs) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    MakesAnywhere lib.on twice.code leanCounts desk (desk, w, v, P) (f (f xs)) (.note spare :: others) P (twice.room lib f xs spare) (max 192 spare.toNat)
```

- **Math:** for every function f and every s < 2³¹: if w stands for f and v for xs in a pool P where everything is right, and the note on the desk says s, then the code always comes back with a word that stands for f(f(xs)), or with 0. It needs max(192, s) boxes of stack. 0 only comes if s < 1280, or if fewer than room(f, xs, s − 256) + room(f, f(xs), s − 256) boxes in a row were free.
- **English:** it's the same promise as for every other function that makes values, and it holds for any `f` that anybody could hand over. Nobody has to know which one. `twice` lets `f` be shared or lets go of it, like any other value.

**What it means that a word stands for a function.** For a number or a list, that's a question about the bytes in a cell. For a function it can't be, because nobody can look at code and see which function it is. So here a word comes with a promise:

```lean
def Lib.Stands {T : Target 64} {C : Counts L} (lib : Lib T C) {α β : Type} [MadeOf α] [MadeOf β] (f : α → β) (M : List Obj) (w : Word) : Prop :=
  ∃ (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte), Is L M w (.cell i (.linked (.nat a.toNat) :: ps)) ∧ L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    ∀ (desk : Word) (x : α) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f x)) (.note spare :: others) (P.bytes.out.left desk) (lib.room f x spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a
```

- **Math:** w stands for f if it leads to a cell whose first link is a number a that fits in a link, there's code at a, and for every x, every s with 1024 ≤ s < 2³¹ and every pool where v stands for x and the note says s, that code always comes back from (w, v) with a word for f(x), in s boxes of stack and room(f, x, s) boxes of new memory, or with 0
- **English:** the word leads to an ordinary cell. The first thing in it is the address of some code, and behind that is whatever the function remembers, like the 3 in `(· + 3)`. The code gets that cell and the argument. What it promises is what `compile_def` proves for any function that makes values, so nothing new has to be trusted. Copying, sharing and cleaning up a function is what it is for every other cell.

**What it costs to call one** isn't something that the caller can know. For the stack, there's a note at the end of the pool's desk that says how much of it is left for functions that somebody handed over. Before such a call, the caller looks at it. If there's enough, it takes 256 boxes off for itself, and puts them back afterwards. If there isn't, it gives up with 0, as if there was no memory. So a function that calls itself too often through other functions ends in an error and not in a crash. For new memory, the claim has a name, `lib.room f x s`:

```lean
class Lib (T : outParam (Target 64)) {L : outParam Layout} (C : outParam (Counts L)) where
  text : List Byte
  base : Word
  room : ∀ {α β : Type}, (α → β) → α → Word → Nat
```

- **Math:** a row of bytes and where it is, and a number room(f, x, s) for every function f, every x and every s.
- **English:** `text` is the code of all the functions that get handed around, in one row somewhere in memory. A claim holds for any such text. `room` only exists in proofs, and no program looks at it. Whoever puts a whole program together knows all of its functions, and can say what it is, or that it's 2⁶⁴, which says nothing. The note is `Holder.note` from above, one box of memory that nothing else in the pool ever writes to, and that's proved.

Here nothing is left open. The code of `inFront` is the only text, and `(x :: ·)` is a cell with its address and `x`:

```lean
theorem twice_in_front (base : Word) (low : base.toNat < 2 ^ 63) (x : UInt64) (xs : List UInt64) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made ((base.toNat, x, none) : Remembers)) :: .value v (made xs) :: .note 1280 :: others)) :
    MakesAnywhere (linux.with base inFront.code) twice.code leanCounts desk (desk, w, v, P) (x :: x :: xs) (.note 1280 :: others) P 48 1280
```

- **Math:** if base < 2⁶³, w stands for (base, x, none) and v for xs, the note says 1280, and the code of `inFront` is at base, then the code of `twice` always comes back with x :: x :: xs, in 1280 boxes of stack, or with 0 if fewer than 48 boxes in a row were free
- **English:** `twice` was compiled without knowing about `inFront`, and the two together still have a proof with no gap in it. The tests also do this on real chips, with four functions to hand over.

**Coming by twice.** `Returns` watches the chip until it's back at the caller. With functions that get handed around, that isn't enough: `f` can call `g`, and `g` can call `f` again, so the chip can come by at the caller's address in the middle of it. So these claims are about the whole way from the call to the end:

```lean
structure Comes (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  works : Compile.Works T code x y stack False
  fits  : (Passed.words bits x).length ≤ T.argument.length
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y

theorem Comes.returns {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat} (h : Comes T code x y stack) (none_ : T.text = []) :
    Returns T code x y stack
```

- **Math:** there's a way s → … → t from the call to the end where every step keeps to what was handed over or lent, with everything else as in `Returns`. If there's no text, Comes(code, x, y, n) ⇒ Returns(code, x, y, n).
- **English:** the promise is the same one, said about the way and not about the first time that the chip is back. `MakesAnywhere` is `Makes` with this in the place of `Returns`.

**How a function lies in memory.** It's a cell like the one for a pair, and not the special kind that Lean's own runtime has for functions. Lean's runtime could count and free ours, but neither side could call the other's anyway: our code gets the pool and can say that there's no room, and Lean's knows neither. So the simpler one it is, until both sides take their memory from the same place.

**What doesn't work yet:**

- A function argument in a function in `New`, or in one that calls C.
- With two arguments, `f x y` is two calls: `f x` gives a function, and that one gets `y`.

### Functions that make a function

`fun x => x + k` is a new function for every `k`. The compiled code can make those while it runs, keep them in a list, and give them back:

```lean
def adders (ks : List Nat) : List (Nat → Nat) := match ks with
  | [] => []
  | k :: ks => (fun x => x + k) :: adders ks

compile_def adders

theorem adders_compiled (lib : Lib linux leanCounts) (ks : List Nat) (desk w home : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made ks) :: others)) (kept : adders.making.kept lib home) (small : 64 * ks.length + 240 < 2 ^ 31) :
    MakesAnywhere lib.on adders.code leanCounts desk (desk, w, home, P) (adders ks) others P (adders.room ks) (64 * ks.length + 240)
```

- **Math:** let ks be a list of n numbers with 64n + 240 < 2³¹. If w stands for ks in a pool where everything is right, and the code of `fun x => x + k` lies in the text and ends at home, then the code always comes back from (w, home) with a word that stands for [x ↦ x + k : k ∈ ks], or with 0 if there weren't room(ks) free boxes in a row. It needs 64n + 240 boxes of stack.
- **English:** you get a real list of real functions, and each remembers its own `k`. What a word for one of them promises is the same as [above](#functions-that-get-a-function), so whoever can call a function can call these.

**How it's done.** `compile_def` turns `fun x => x + k` into a function of its own. It gets the new cell and `x`, and it finds `k` in the cell:

```lean
def closure {E α β : Type} (f : Nat × E → Held α → β) (c : Nat × E) : α → β := fun x => f c ⟨x⟩

structure Lib.Kept {T : Target 64} {C : Counts L} (lib : Lib T C) {E α β : Type} [MadeOf E] [MadeOf α] [MadeOf β] (code : List Byte) (f : Nat × E → Held α → β) (a : Word) : Prop where
  there : lib.on.Has code a
  small : L.nat.of a.toNat < 2 ^ 64
  keeps : ∀ (e : E) (desk : Word) (x : α) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .note spare :: others) →
    ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f (a.toNat, e) ⟨x⟩)) (.note spare :: others) (P.bytes.out.left desk) (lib.room (closure f (a.toNat, e)) x spare) r ∧
      ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a
```

- **Math:** closure(f, c) is the function x ↦ f(c, x). Kept(code, f, a) says that code lies at a, that a fits in a link, and that for every e, every x and every s with 1024 ≤ s < 2³¹ the code comes back from a cell for (a, e) and a word for x with a word for f((a, e), x), in s boxes of stack, or with 0.
- **English:** making a function is making an ordinary pair: first the address of the code, and then everything that the function remembers. With `Kept`, that pair is the function. No step in the machine code does that, only the proof. It remembers only what it needs, and it holds that like any other cell does, so it all gets cleaned up together.

**Where the code is.** The code for new functions lies in one row, `adders.making.block`, somewhere in the text. The function that makes them gets one more argument, `home`: the address where that row ends. A new function that makes another one finds `home` with the address in its own cell. `compile_def` proves that each piece keeps its promise wherever it lies, as `adders.making_new_1.promise`, so whoever puts a program together only has to put the row into the text.

Here nothing is left open. `shiftEach x ks` makes a new function for each number, puts them all in a list, calls each one, and cleans them up:

```lean
def shiftEach (x : UInt64) (ks : List UInt64) : List UInt64 := callAll x (shifts ks)

theorem shiftEach_alone (base : Word) (low : base.toNat < 2 ^ 63) (x : UInt64) (ks : List UInt64) (desk w s : Word) (enough : 1536 + 256 * ks.length ≤ s.toNat) (small : s.toNat < 2 ^ 31)
    (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made ks) :: .note s :: others)) :
    MakesAnywhere (linux.with base shiftEach.making.block) shiftEach.code leanCounts desk (desk, x, w, base + 3702, P) (ks.map x.wrappingAdd) (.note s :: others) P (104 * ks.length) s.toNat
```

- **Math:** let base < 2⁶³, n = |ks| and 1536 + 256n ≤ s < 2³¹. If w stands for ks and the note says s, then with the code of the new function at base, the code always comes back from (x, w) with [(x + k) mod 2⁶⁴ : k ∈ ks], or with 0 if fewer than 104n boxes in a row were free. It needs s boxes of stack.
- **English:** the two pieces of code are all that there is, and nothing in the claim is unknown any more. The 104 boxes for each number are 48 for the function and its place in the first list, and 56 for the answer and its place in the second.

**However deep it goes.** Whoever calls an unknown function can't know how much of the stack that needs. So a new function looks at the note itself before it calls itself in the middle, like for each item of a list or each part of a tree, and so does everything that it calls. If too little is left, that's the same error as for no memory. A function like `doubled` can have two versions of its code that way: this one for new functions, and the one without the note, whose claim says how much stack it needs.

**Two arguments** are two functions: `fun x y => x + y + k` gets `x` and gives back a new function that remembers `x` and `k`. So giving a function only some of its arguments works too, and so do `f ∘ g` and `flip f`.

**No new one if it's clear which one it is.** In `xs.map fun x => x + k`, the compiler knows the function, and puts it right into the loop. There's no cell and no call.

**What doesn't work yet:**

- It can only remember values and numbers, not blocks of memory or proofs.
- Making one in a function in `New`.
- One that compares two letters.
- The list of costs says how big the code of the function itself is, and not yet how big the row with the code of its new functions is.

### Functions that work with references

`IO.mkRef` makes a reference: a place that a function can read and write. Lean's own code gets most of its state that way.

```lean
@[noinline] def push (r : IO.Ref (List Nat)) (x : Nat) : BaseIO Unit := do
  let xs ← r.get
  r.set (x :: xs)

compile_def push
```

- **Math:** push(r, x) puts x :: S(r) in r, where S(r) is what's in there now
- **English:** it reads the list that's in `r`, puts one more number in front, and writes that back.

To Lean, `mkRef`, `get` and `set` are sealed boxes. No theorem says that you read what you wrote, so nothing can be proved about `push` itself. That's why `compile_def` writes the function a second time, as a list of what it does with references, one step after the other:

```lean
theorem push_does : push.does r x = .read r fun xs => .write r (x :: xs) fun _ => .done ()
```

- **Math:** push.does(r, x) = read(r, xs ↦ write(r, x :: xs, _ ↦ done))
- **English:** read `r`, and call that `xs`. Then write `x :: xs`. Then it's done. `push.does_is` is the proof that with Lean's own `get` and `swap` for these steps, this is `push`.

**The four rules.** Somebody has to say what comes of such a step, and that's these four lines. A store is a list of what's in all the references, by their numbers.

```lean
noncomputable def on : Doing σ α → Store → Option (α × Store)
  | done y, S => some (y, S)
  | read r k, S => (S.get? r).bind fun x => (k x).on S
  | write r x k, S => (S.get? r).bind fun old => (k old).on (S.put r x)
  | new x k, S => if refNumber (refOf S.length) = S.length then (k ⟨refOf S.length, ⟨x⟩⟩).on (S ++ [⟨x⟩]) else none
```

- **Math:** for a store S and a reference r in it:
  1. on(done(y), S) = (y, S)
  2. on(read(r, k), S) = on(k(S(r)), S)
  3. on(write(r, x, k), S) = on(k(S(r)), S[r ↦ x])
  4. on(new(x, k), S) = on(k(r'), S[r' ↦ x]), where r' is the next reference that isn't in S
- **English:** when it's done, nothing changes any more. Reading gives what was written last. Writing changes that one reference and no other, and hands back what was there before. A new reference is none of the ones that there are.

If `r` isn't in the store, the answer is `none`: there's no rule, and nobody promises anything. The rules are a definition and not an axiom. So they can't make anything false provable, whatever they say. You only have to believe that they say what references do. The number in the last rule is there because Lean doesn't say that there are enough references to make another one. `EnoughRefs` says it, and whoever wants to know what comes of a new one assumes it.

The claim is about the machine code and those rules:

```lean
theorem push_compiled (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (MadeOf.made r) :: .value v (MadeOf.made x) :: .store S.made :: others)) (answer : Unit) (does : (push.does r x).on S = some (answer, S')) :
    MakesOn linux push.code leanCounts desk (desk, w, v, P) (ST.Out.mk answer world : ST.Out IO.RealWorld Unit) S' others P 208

theorem push_says (is : S.get? r = some xs) : (push.does r x).on S = some ((), S.put r (x :: xs))
```

- **Math:** if push(r, x) leads from S to S', then the code always comes back, and S' is what's in the references then. If S(r) = xs, then S' = S[r ↦ x :: xs].
- **English:** `h` says that all the references in the store are in memory that only this function may touch. So the claim says nothing about a reference that another thread can get to, because somebody else could write in between. If there isn't enough room, the code comes back with 0, everything is cleaned up, and there's still a store, but the claim doesn't say what's in it.

Two references can be the same one, and one can lead to another. Functions like these can call each other and themselves, run in loops, and stop with an error. What was written before the error stays written. `StateRefT` works too, and that's how most of Lean's own code hands its state along:

```lean
def counted (xs : List Nat) : StateRefT Nat BaseIO (List Nat) := do
  modify (· + 1)
  let n ← get
  return n :: xs

compile_def counted
```

- **Math:** counted(xs) turns the state n into n + 1, and its answer is (n + 1) :: xs
- **English:** the state is in a reference, and that comes along as one more argument.

No memory gets lost here either, but for one case that's the same in Lean's own runtime: a reference that leads to itself, through something that's in it. Its count never gets to 0, so nobody cleans it up. In a function whose claim has no store, there can't be a reference that nobody knows of.

So far the claim doesn't say how much room such a function needs, because that would depend on what's in the references. And it can't make a function on the way, or get one.

### What a function costs

`compile_def f` also writes down what the code needs, so nobody has to keep a comment up to date:

```lean
structure Cost where
  bytes : Nat
  stack : Nat
  room  : Option Nat
```

- **Math:** cost(f, x) = (bytes, stack, room), with room ∈ ℕ ∪ {none}
- **English:** how many bytes of code there are, how much of the stack it needs at most, and how much new memory at most, each with everything that the function calls. `none` means that the claim doesn't say. That's so for functions that ask the heap with `Buf.new`.

You see it when you hover over `f.code`, `f.compiled`, or the `f` in `compile_def f`. This says it too:

```lean
#cost gcd           -- 'gcd' costs 71 bytes of code, no stack, no new memory. That's proved.
#cost factorial     -- at most `32 * n + 32` boxes of stack, no new memory. That's proved.
#cost Making.half   -- 304 boxes of stack, at most `Making.half.room xs` boxes of new memory (40 for each turn of `loop`, 24 for each turn of `reverseAux`)
#cost Making.oneMore   -- at most `Making.oneMore.room xs x` boxes of new memory (a block for an array)
#cost gcd for arm   -- That's proved.
```

- **Math:** stack(gcd, (a, b)) = room(gcd, (a, b)) = 0, stack(factorial, n) = 32n + 32, and room(half, xs) = 40|xs| + 24|xs|. For `oneMore`, room(xs, x) = rowRoom(24 + 8 · (|xs| + 1)).
- **English:** the numbers are ordinary definitions, `gcd.cost` and so on. `gcd.cost_holds` is the claim again with those numbers in it, together with the length of the code, so they can't differ from it. What's in brackets is read from `half.room`, to help people. The proof is about `half.room xs` itself. How big a block for an array has to be depends on the array, so there it only says how many blocks.

So a proof can use them. Here are two ways to halve every number in a list, `half` with a `map` and `halve` as a function that calls itself:

```lean
theorem half_or_halve (xs : List UInt64) :
    (half.cost xs).stack = 304 ∧ (half.cost xs).room = some (64 * xs.length) ∧
    (halve.cost xs).stack = 48 * xs.length + 240 ∧ (halve.cost xs).room = some (40 * xs.length)
```

- **Math:** with n = |xs|: stack(half) = 304 and room(half) = 64n, while stack(halve) = 48n + 240 and room(halve) = 40n
- **English:** neither is simply the better one. `halve` needs less new memory, and `half` needs the same bit of stack however long the list is. So the numbers stay separate and never become one score. Which one matters depends on what the code is for.

How many instructions run, and how often they read and write memory, can become more such numbers. They'd come out of a claim too. An estimate, like one for the speed, would have a name of its own that says so.

**Nothing gets worse unnoticed.** `costs.txt` has these numbers for every function that the tests compile, one line each. The build stops if one of them isn't true any more, and says what got worse. If that's on purpose, one command puts the new numbers in, and then the pull request shows them:

```sh
cp .lake/build/costs.txt costs.txt
```

This only keeps track. It makes nothing faster.

### Calling C

The compiler refuses C unless you name it. Then what the C should do becomes a condition of the claim:

```lean
@[noinline] def square (x : UInt64) : UInt64 := x.wrappingMul x
def polynomial (x : UInt64) : UInt64 := (square (x.wrappingAdd 1)).wrappingAdd (tripled x)

c_code square stack 0 := "uint64_t square(uint64_t x) { return x * x; }"

compile_def polynomial trusting square

theorem polynomial_compiled (real : RealChip)
    (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x))
    (x : UInt64) : Returns (linuxOn real) polynomial.code x (polynomial x) 32
```

- **Math:** (∀x: square.code comes back from x with x²) ⇒ (∀x: polynomial.code comes back from x with x² + 5x + 1), on any real chip, mod 2⁶⁴
- **English:** if these bytes of C square a number, the whole program is right. The condition is about the bytes, so nobody can swap the C later. Everything that calls `polynomial` gets the same condition.

`linuxOn real` is a chip that does what our description says, and also has the instructions that we haven't described. C uses many of those. Everything proved for `linux` holds there too, with no condition: that's `on_real`. On Arm it's `bareOn real` and `bare`, and `c_code square for arm` makes the bytes.

```lean
#trusts polynomial   -- 'polynomial' trusts this code to do what it should, without a proof: square
#trusts nineTimes    -- 'nineTimes' trusts no other code. It's proved all the way down.
```

- **Math:** trusts(f) = the conditions H₁, …, Hₖ in H₁ ∧ … ∧ Hₖ ⇒ Returns(f). For a function that's proved all the way down, k = 0.
- **English:** it reads the theorem itself, so it shows every condition. It can't tell you if a condition is true. If one is false, the claim says nothing, and Lean can't notice.

This works for C that stands on its own: it uses its arguments, its own piece of stack and a block that it's lent or given. C that has a variable of its own, or uses code from elsewhere like `malloc`, is refused. That only catches mistakes: C that writes to an address it made up still gets through. The condition also says that the C writes nowhere else, and needs no more stack than the number after `stack`. Nobody checks that number. A condition can also be proved away, by describing the instructions that the C uses and proving its machine code. `Tests/X86/CallsC.lean` does that for `square`, where our own compiler makes the same bytes, so the proof was there already.

## Layer 6: programs, and what they may reach

### A whole program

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
- **English:** `gun` is a pattern that sends out a new glider every 30 steps. `main.file` is a program file of 60,840 bytes that does the same as this `main`. There's nothing in it from Lean's runtime or from C: it makes its own boards and strings, and cleans up behind itself. It asks for 256 MB of memory, and uses very little of that. The proof counts every new block as if nobody ever used it again.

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

**How it grows into any `main : IO Unit`:** Lean itself doesn't say what `IO.print` and `IO.sleep` do. Those are pieces of C with no meaning in Lean. So the claim is about what comes out, and says nothing about `main`. The command puts in what everybody knows about them. A bigger program does more such things, with something to work out in between, and what it does next can depend on what Linux said. That's a list of wishes, just like `Asks` for memory. `process`, `loads` and the loop that writes stay as they are, and each new wish needs a line about what Linux does. The words of the command come from the stack that Linux makes, and `Starts` doesn't say so yet.

### What a program may reach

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

## What you have to trust

1. **Lean's logic and its proof checker.** The build stops if any proof rests on more than Lean's own three axioms. [con-leche](https://github.com/leanprover/con-leche), a Lean checker that is itself proved, can double-check it.
2. **Our description of the chip.** No proof can show that it matches the metal, and Intel and AMD publish no precise model to check against.
   - It covers one core that nobody interrupts, says nothing about time, and takes every address for plain memory. So whoever calls the code has to hand over only addresses where there's really memory. Safe code never touches any others.
   - It says which boxes a step reads and writes. Safe checks by itself that nothing else changes and that nothing else matters. A step that reads something and ignores it, or stores the byte that was there already, is something that Safe knows only from the description.
   - We compare it with real chips. So far 95,568 single instructions matched an Intel Xeon and an AMD EPYC, with every choice of registers, and LLVM reads the same bytes the same way. Where the manual says that a flag could be anything, the description says so too, and nothing gets compared. On Arm, 11,200 single instructions matched a Neoverse N2 and a Neoverse V3, and LLVM agrees there too. Both also refused every load and store with a stack pointer that wasn't a multiple of 16. GitHub decides which chip a run gets, and the run names it.
3. **Linux.** It starts the program, gives it memory and files, and has to keep a program's registers and memory as they were whenever it takes over for a moment. For a whole program of our own, there's a description of what it does: `loads` and `Starts` for the start, and `process` for a write, for a wait and for quitting. We compare that with a real Linux: 1,588 single writes, 402 waits, 63 program files and 60,337 steps of whole programs matched, and `readelf` sees the same in the files. Linux also refuses a file with too many entries in front, and so does `loads`. A normal Lean program needs more of Linux than that, and nobody describes it. It often promises more memory than the computer has. If it can't deliver later, it stops the program, and no program can see that coming.
4. **That a whole program gets to the disk as it is.** The proof is about a list of bytes in Lean. `writeProgram` writes that list to a file, and an ordinary Lean program runs it, so Lean's own compiler and runtime have a hand in it. Lean has no proofs about what's on a disk. A check on GitHub writes Game of Life to the disk this way, starts it, and compares all that it shows with a recording. It does that when the demo changes, and once a day if anything else has.
5. **What's around our bytes when normal Lean calls them.** Once it's on the disk, a whole program from `compile_program` has nothing around it, so this and the next two are only about bytes in a normal Lean program. That's Lean's own compiler, the C compiler and the linker. They have to put the bytes in the program as they are, and call them by the rules. Nothing checks how much stack is left when normal Lean calls in. If it's less than the claim says, Linux stops the program. Lean arrays also need a bit of C, because Lean keeps an array behind a header of its own, and so does asking Linux for the first big block.
6. **C that a compiled function calls.** Its claim names what that C is trusted to do. A claim about `linux` with nothing in front of it trusts no other code. Each piece of C that gets replaced or proved comes off this list.
7. **That Lean puts its values in memory the way `leanLayout` says.** This only matters where our code and Lean's hand each other values. It's what `lean.h` says for the version in `lean-toolchain`, and nobody has proved it. For each type that gets described, `compile_def` asks Lean's own compiler where it puts every part, and stops if that's not the same. `lake exe native` tries it on many thousands of lists, trees and structures that Lean's runtime made, some of them shared by several threads. Lean keeps its own count in the first boxes of a cell. The layout says nothing about those, so no function that only looks at a value uses them. One that makes values does, and `leanCounts` says where the count is, how it goes up and down, and when a cell stays for good. That's also what `lean.h` says. How a `Nat` from 2⁶³ on looks, and an `Int` that needs more than 32 bits, comes from the source of Lean's runtime and of GMP, because `lean.h` leaves it out, and nothing compares it with a real one yet. So far all of this only matters for values in our own pool, because normal Lean can't call those functions yet.
8. **What references do.** Lean says nothing about `IO.mkRef`, `get` and `set`, so [four rules](#functions-that-work-with-references) of ours do: `Doing.on` in `Doing.lean`. This only matters for functions that work with references. The rules are only for references that no other thread can get to, and each claim has that as a condition: they have to be in memory that belongs to this function alone. They're a definition, so they can't make anything false provable. But if Lean's own references did something else, the claim would be about other ones than yours. Whoever wants to say what a new reference does also assumes that Lean never runs out of them (`EnoughRefs`).
9. **That the claims say what we mean.** They're short and written in Lean, so a person can read them. That includes what each claim counts as finished, what a program has to print (`Prints` and `Plays` in `X86/Program.lean`), the rules of a game that it plays (`life` and `picture` in `Demo/Life.lean`), what a block is in a running program (`Passed (Buf bits)` in `Buf.lean`), and what a list is there (`Stands` in `Layout.lean`).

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
   4. [Numbers of any size](#numbers-of-any-size). Working out, comparing, bits and text are done, and so is [`Int`](#numbers-below-0), except for powers, bits and text.
   5. Functions as values. [Calling one](#functions-that-get-a-function) that somebody hands over is done, and [making new ones](#functions-that-make-a-function) while the program runs is too.

   Then the compiled code and Lean's own can hand each other values both ways. For that, both have to take their memory from the same place.

10. Make a whole program that's all ours, in steps:
   1. One that prints a number. This is done.
   2. One that shows a picture, waits, and goes on to the next one. This is done.
   3. Any `main : IO Unit`. Strings and new lists are there now, so this can start.
   4. Whole programs for Arm Linux, once larger `Int`s are in. Today only a program for x86-64 Linux can start, print and wait by itself.
   5. Programs for a Mac with one of Apple's own chips, so that Game of Life runs there too. The code is Arm code again, but macOS differs from Linux in two ways:
      - **A signature:** on those chips, macOS only starts a file that's signed. The signature doesn't need anybody's name in it, so whoever makes the file can add it.
      - **Apple's loader and library:** on those chips, macOS refuses a program that doesn't start through Apple's loader. The loader brings in Apple's library, and only a program that asks the system through that library is promised to keep working. So both join the list of what you have to trust, next to macOS itself.

11. Keep track of [what code costs](#what-a-function-costs), in steps:
   1. The bytes, the stack and the new memory. This is done.
   2. After arrays and strings: a proved limit for how many instructions run, and for how often they read and write memory.
   3. A simple model of each chip's caches, with their sizes as settings. No proof about being right depends on it.
   4. Cycles in a model of the chip that's written down for everyone to see: from the number of instructions, the longest chain of them where each one waits for the one before, and how many the chip can start at once. That's no promise about seconds, so it gets compared with real chips. The first test is a plain sum of an array next to one with SIMD, and our descriptions don't have any SIMD instructions yet.

New features are settled on x86-64 first. Arm catches up once they're merged and stable, before much gets built on top of them. That shows early if a habit of one chip has slipped into the parts that are meant for every chip.

The next kinds of hardware to add are RISC-V, WebAssembly and graphics chips, in that order. Anything else is far in the future.

Running with no operating system is in scope too, on a Raspberry Pi 4 for example. The goal is a small operating system that's made for one thing: compiling Lean. When that comes isn't settled. A Raspberry Pi needs whole programs on Arm first, and compiling Lean there needs a compiler that can do all of Lean. Today a whole program of ours relies on Linux for five things, and each of them needs something else in its place:

- **Getting started:** Linux reads the file, puts the bytes where they belong, and jumps to the first instruction. Without it, that's up to whatever the computer runs first. On a Raspberry Pi 4 that's the maker's own firmware. `loads` and `Starts` would get a version for that.
- **Memory:** Linux hands over a block of zeros, and has set it up as ordinary memory. Without it, the program has to be told which addresses have memory behind them, clear it, and [set it up](#our-arm) by itself.
- **Printing:** Linux takes the bytes. Without it, they go to a device, like a serial port. That's number 6 of the open list, and it takes the place of `process`.
- **Waiting and quitting:** Linux wakes a program up and ends it. Without it, waiting means looking at the chip's own clock, and quitting means switching the computer off or standing still.
- **Being left alone:** Linux takes the core away now and then, and gives it back with everything as it was. It also stops a program that does something it can't. Without it, nobody interrupts the program as long as it leaves interrupts off, but nobody catches it either.

Then Linux comes off the list of what you have to trust. The firmware and our description of the devices go on it.

## Still open

1. **Where the use-it-once check is too strict.** It refuses Lean's own `for` over a list of blocks, taking one item out of an array with `xs[i]`, and code that works for any monad. Lending doesn't settle these, because it only covers a function's arguments.
2. **Memory that goes back and forth.** A program that may be handed memory while it runs can claim it got some back when it didn't. `Tests/Gaps.lean` shows it. Closing that takes a rule about two programs together.
3. **Lending to another program that's running.** A function can lend a block for a call, but lending between programs that run at the same time still needs rules. The sharing proof is about programs that take turns one step at a time, and real cores are looser about the order in which others see their writes. That can't matter while nobody looks at what somebody else writes, but the last step of that argument isn't proved.
4. **Running code that was just written.** Real cores read instructions ahead, so after a store nobody knows whether the old or the new bytes run. Our description gives that no meaning yet, and a program that loads another program will need it.
5. **Locks.** How several threads take turns with one permission. That needs atomics, the instructions that change a box in one go that nobody can get in between.
6. **Devices.** Our chips take every address for plain memory, so there's no way yet to use a device by its address, which is what C has `volatile` for. `Returns` covers the answer, the memory at the end and which boxes the code may read and write. It doesn't say which reads and writes happen on the way, or in what order, and with a device that's what counts. The plan is that a device is something you own, and that its reads and writes show in the function's type, as asking for memory does now.
7. **Calling Lean's own C runtime.** That takes conditions about memory that C keeps between calls, code that sits elsewhere in the program, C that calls other C, Lean's objects and their reference counts, and answers in new memory. Boxing C in, so that the chip blocks what it wasn't handed, needs a system layer of our own. Lean programs marked `unsafe` or `partial` have to run too, and we still have to say what we can promise about them.
8. **Running out of memory in ordinary Lean code.** Code that asks for memory itself gets an error it can handle. A function like `List.map` can run out too, and its type doesn't say so. Its compiled version gives the error to its caller, and the claim says so. A function that says `New` can catch it there, with [`make`](#making-values-and-cleaning-up). What's still missing is one that does that and also calls itself.
9. **What the heap can't do yet.** It can't ask Linux for more while the program runs. When it's full, that's the error, even if Linux still has memory.
10. **What's still tied to 64 bits.** Registers hold 64 bits, so a chip with smaller ones doesn't fit yet. The compiler also works out addresses only where they're as wide as a register. WebAssembly needs a few more rules there.
11. **Arm code in normal Lean programs.** It has run on a real Arm chip, but only in our tests. A normal Lean program can't call it yet.
12. **C's own layout.** `Layout` is meant for that too, once something needs it, like passing a structure to C or talking to Linux. Three things have to change then. In C, a structure with only one constructor has no box for its number, `none` is address 0 whatever its number is, and a list of numbers can have the numbers right in its cells. So a layout has to see the whole type, and not only one constructor.
13. **Hardware that breaks without saying so.** A bit in memory can flip, or a chip can add wrong. No proof rules that out, because the check runs on the same chip. What can be proved is something like "if at most one bit flips, the answer is still right", for a described computer whose memory sometimes flips a bit. That costs speed and memory, and `Safe` would have to change, because today it assumes that memory only changes when a step writes to it.

14. **The rest of `IO`.** Reading, files, the words of the command, and saying what went wrong: ours only leaves a 1. A program that writes to another one that's gone gets stopped by Linux, unless it asks for an error first. Lean's runtime does that, and ours has to do it too, going by rule 9.

## Ideas for later

Nothing here is decided or started.

1. **A box for code without a proof,** like compiled Rust or C. We'd prove the box once, and whatever runs in it touches only what it was handed. There could be two kinds with the same promise: checks in the code itself, put there by a proved compiler for WebAssembly, and the chip's own virtualization, for finished machine code. The code should run just as it would on a plain computer that has only what it was handed, so it can't tell that there's a box. Time is the hard part, so a clock is one more thing you hand over. And safety must never depend on the code not knowing.
2. **Faster code with a proof.** You write the clear version, prove that a fast one is equal, and swap it in with Lean's own `@[csimp]`. Our compiler doesn't follow those swaps yet. The same could go for machine code: anyone or anything may suggest faster bytes, and they only get in with a proof. That proof is about what the code does and not how fast it is, so speed still has to be measured.
3. **Changing a program while it runs, with a live view into it.** Each call to a function that you mark would go through a pointer to its newest version. A patch gets in with a proof that it keeps the promise, and one that really changes the promise waits for a quiet moment. Looking in and patching would each take a permission. This needs number 4 of the open list first, running code that was just written. The old repo had a trial of it.
4. **One file for every chip.** A program file would hold the code for every chip that we have a target for, and several versions of a function where that pays. When it starts, it picks the versions that should be fastest on the computer it's on. The files would get large, and [what code costs](#what-a-function-costs) could say which versions are worth their place. This is for the far future.
   - **What it needs:** whole programs on more than one kind of chip, to begin with. Then something in front that picks the chip, because a Linux program names one kind of chip in its file, and Linux doesn't start it on another. [Cosmopolitan](https://jart.dev/cosmo3/) puts a small shell script there, so it can be done, but then the shell is one more thing to trust. To pick between versions on one kind of chip, our descriptions have to say which instructions a chip may lack, and how a program finds out.
   - **What could be proved:** every version is proved against the same Lean function, so the answer is the same whatever gets picked. The stack and the new memory can differ, so the claim would give the most that any version takes. It would also say that no version runs on a chip that lacks one of its instructions. We'd still have to trust what the chip says about itself. And which version is fastest has to be measured.
5. **A program that compiles itself.** Once everything it takes to compile Lean is written in Lean, and LeanLean can compile all of that, a program file could hold its own source and the compiler. It gets compiled on the computer where it runs, for exactly that chip. That's also a smaller way to have one file for every chip: the compiler is in there once for each kind of chip, and the program only once, as source. This is for the far future too.
   - **What it needs:** LeanLean has to compile Lean and itself first, because the compiler in the file has to be machine code already. What the source uses from Lean's library has to come along. The new code has to get started: the program can write it to a new file and ask Linux to run that, or run it right where it is, and that needs number 4 of the open list. Compiling takes time, so it should keep the result for the next start.
   - **What could be proved:** the compiler makes a proof along with the code, so the program can check that proof and refuse to run anything without one. The checker is in the file as machine code too, with a proof that it does what the checker in Lean does. Going from "the checker said yes" to "so it's true" is the one step that Lean can't prove about itself. There we trust Lean's rules, as we do today. And there's a good test: given its own source, the compiler has to make the very same bytes again.
6. **A processor with a proved design.** Nothing proves today that a chip does what our description of it says. We only compare the two on real chips. If the chip's design is proved too, what's left to trust is how that design becomes a real chip. This has been done once for a whole compiler: [CakeML's proved compiler ran on Silver](https://trustworthy.systems/publications/full_text/Loow_KTMNAF_19.pdf), a small proved processor, on a board with a programmable chip. There it took around four hours to compile a program that prints one line. People at Google [work on such a proof](https://talks.cam.ac.uk/talk/index/240673/) for a CHERIoT processor, a small kind of RISC-V that checks every pointer. Neither proof is in Lean, so joining one to ours would be real work.

## Where everything is

The files follow the layers. Every definition has its meaning in math and in plain English above it.

| Layer | File | What it says |
| --- | --- | --- |
| 2 | `LeanLean/Memory.lean` | memory, and pieces of it that you can cut and join |
| 2 | `LeanLean/Permission.lean` | pointers, and the right to use what they point at |
| | `LeanLean/Show.lean` | how Lean prints a few of these things |
| 3 | `LeanLean/Hardware.lean` | what a machine is, how big its addresses are, and what it says about its own steps |
| 4 | `LeanLean/Safe.lean` | what Safe means, and three proofs of what it's worth |
| 4 | `LeanLean/Together.lean` | many programs at once: one writer or any number of readers |
| 4 | `LeanLean/Buf.lean` | a block of memory that you own |
| 4 | `LeanLean/Uses.lean` | how often something may be used |
| 4 | `LeanLean/Once.lean` | the use-it-once check |
| | `LeanLean/Named.lean` | names that say what happens when an answer doesn't fit |
| | `LeanLean/Known.lean` | rules for values: the tactic `known`, which looks for the proof |
| | `LeanLean/Rules.lean` | which rules a value has in its type |
| | `LeanLean/Panic.lean` | the warning for functions that quietly use a default |
| | `LeanLean/PanicMath.lean` | the same warning for math that has no answer, and for searches that find nothing |
| | `LeanLean/PanicFits.lean` | the same for what doesn't fit: a plain `+`, and changes to a list that do nothing |
| 5 | `LeanLean/Call.lean` | what it means that machine code computes a function |
| 5 | `LeanLean/Account.lean` | part of the compiler's proof: what permissions say about memory |
| 5 | `LeanLean/Run.lean` | part of the compiler's proof: a run whose steps are all known |
| 5 | `LeanLean/Middle.lean` | the small language between Lean and machine code, and what it means |
| 5 | `LeanLean/Loop.lean` | what a `for` loop is, as a function that calls itself |
| 5 | `LeanLean/Glue.lean` | part of the compiler's proof: small facts that the command puts together |
| 5 | `LeanLean/Chip.lean` | part of the compiler's proof: what it has to know about a chip with registers |
| 5 | `LeanLean/Code.lean` | part of the compiler's proof: from the middle to bytes, for every such chip |
| 5 | `LeanLean/Real.lean` | what's proved for our description of a chip holds on every real one |
| 5 | `LeanLean/C.lean` | getting the bytes of a C function, and seeing what a claim trusts |
| 5 | `LeanLean/Read.lean` | going through a Lean function, once for every way through it |
| 5 | `LeanLean/Heap.lean` | the memory that nobody uses: handing it out and taking it back |
| 5 | `LeanLean/New.lean` | functions that ask for memory, and what their machine code promises |
| 5 | `LeanLean/ReadNew.lean` | going through such a function |
| 5 | `LeanLean/Layout.lean` | what it means that a list or a type of your own is in memory, for any layout |
| 5 | `LeanLean/LeanLayout.lean` | Lean's own layout |
| 5 | `LeanLean/Describe.lean` | working out what a type is made of, and asking Lean's compiler if it sees that the same way |
| 5 | `LeanLean/Look.lean` | part of the compiler's proof: small facts about looking at a value |
| 5 | `LeanLean/Same.lean` | finding out if two strings are the same, with the proof |
| 5 | `LeanLean/Counts.lean` | how a layout counts who has a cell, and how Lean's own does it |
| 5 | `LeanLean/Books.lean` | what it means that every count is right, and that no memory is lost |
| 5 | `LeanLean/Pool.lean` | the memory with all the cells in it, and taking one or giving it back |
| 5 | `LeanLean/LetGo.lean` | cleaning up a value that nobody needs, with no extra memory |
| 5 | `LeanLean/Cells.lean` | filling a new cell, and what's true for whoever has it |
| 5 | `LeanLean/Steps.lean` | what a function that makes values promises, and the small steps that it's made of |
| 5 | `LeanLean/Functions.lean` | what it means that a word stands for a function, and calling one that somebody hands over |
| 5 | `LeanLean/RowRoom.lean` | how big an array's block gets, and working that out in registers |
| 5 | `LeanLean/RowCopy.lean` | what an array looks like in memory, and copying one |
| 5 | `LeanLean/RowOwn.lean` | getting an array to yourself: the same one if nobody else has it, and a copy if somebody does |
| 5 | `LeanLean/RowOps.lean` | the steps: push, pop, set, swap, and getting one thing out |
| 5 | `LeanLean/RowMade.lean` | the same steps, said about a Lean array |
| 5 | `LeanLean/RowWays.lean` | Lean's own loops over arrays as plain ones, with the proofs that they're the same |
| 5 | `LeanLean/Text.lean` | what a string looks like while it's being written, and putting one behind another |
| 5 | `LeanLean/TextMore.lean` | text from the program, numbers as text, and comparing two strings |
| 5 | `LeanLean/TextMade.lean` | the same steps, said about a Lean string |
| 5 | `LeanLean/Letters.lean` | how one to four bytes make a letter, and that Lean's functions find the same one |
| 5 | `LeanLean/LetterMade.lean` | the letter at a place in a string that's in a pool, and where the next one starts |
| 5 | `LeanLean/LetterText.lean` | a letter as one byte to four, in a string of its own |
| 5 | `LeanLean/BigMath.lean` | the math of numbers in several words: adding and multiplying with what's carried over |
| 5 | `LeanLean/Big.lean` | what a large number looks like, making one, and throwing away the words that it doesn't need |
| 5 | `LeanLean/BigSum.lean` | adding, subtracting and comparing, word by word |
| 5 | `LeanLean/BigTimes.lean` | multiplying, word by word |
| 5 | `LeanLean/BigMade.lean` | the same steps, said about a `Nat` |
| 5 | `LeanLean/BigDivide.lean` | dividing, bit by bit, and what's left over |
| 5 | `LeanLean/BigBits.lean` | `&&&`, `\|\|\|` and `^^^`, word by word |
| 5 | `LeanLean/BigSteps.lean` | asking about a `Nat`, on the word alone if one side is small for sure |
| 5 | `LeanLean/Whole.lean` | `Int`: what its word says if it's small, and working with ones of any size, by way of natural numbers |
| 5 | `LeanLean/BigInt.lean` | the pool's functions for an `Int`: its sign, comparing, its size, and going from a `Nat` to an `Int` and back |
| 5 | `LeanLean/Cost.lean` | what a compiled function costs, and the command `#cost` |
| 5 | `LeanLean/Compile.lean` | the command `compile_def` |
| 5 | `LeanLean/PoolCode.lean` | the command that compiles the pool's own functions for a layout |
| 5 | `LeanLean/BigText.lean` | a number of any size as text, 18 digits at a time, and its lowest word |
| 5 | `LeanLean/Refs.lean` | what a reference looks like in memory, and reading, writing and making one |
| 5 | `LeanLean/Doing.lean` | what a function does with references, as a list of steps, and the four rules that say what comes of each |
| 5 | `LeanLean/Doings.lean` | what a function with references promises, and the same rules one step at a time |
| 5 | `LeanLean/Does.lean` | writing down that list for a function, with the proof that it's the same function |
| 5 | `LeanLean/Making.lean` | writing the second function for one that makes values, step by step |
| 6 | `LeanLean/Decimal.lean` | a number as text, in memory that a function has already |

Those work for any chip. Then there's a set of files for each kind of computer:

| Layer | x86-64 with Linux | Arm | What it says |
| --- | --- | --- | --- |
| 3 | `X86.lean` | `Arm.lean` | the chip, with thirty-five and twenty-eight instructions |
| 5 | `X86/Target.lean` | `Arm/Target.lean` | how programs there call each other |
| 3 | `X86/Linux.lean` | | a program with only Linux under it: writing, waiting and quitting |
| 3 | `X86/File.lean` | | what Linux makes of a program file, and a file of our own |
| 5 | `X86/Straight.lean` | `Arm/Straight.lean` | part of the proof: running a few instructions |
| 5 | `X86/Numbers.lean` | | which instructions work out a number, and the proof that they do |
| 5 | `X86/Code.lean` | `Arm/Code.lean` | which instructions do each of the other small steps, and the proof that they do |
| 5 | `X86/Functions.lean` | `Arm/Functions.lean` | the few instructions that call a function that somebody handed over |
| 5 | `X86/Real.lean` | `Arm/Real.lean` | what `Real.lean` says, for this chip |
| 5 | `Heap/Code.lean` | `Heap/Arm.lean` | the heap as machine code |
| 5 | `Rows.lean` | `Rows.lean` | comparing strings as machine code, for both chips |
| 5 | `Pool/Code.lean` | `Pool/Arm.lean` | making and cleaning up as machine code, for Lean's own layout. `Pool/Ready.lean` has the same functions in Lean. `Pool/Digits.lean` and `Pool/DigitsArm.lean` are for numbers of any size as text |
| 5 | `Pool/Ints.lean` | `Pool/IntsArm.lean` | the pool's functions for an `Int` as machine code |
| 5 | `Pool/Whole.lean` | `Pool/WholeArm.lean` | adding, multiplying and dividing `Int`s as machine code |
| 6 | `X86/Program.lean` | | what a whole program promises |
| 6 | `X86/Start.lean` | | part of the proof: the code in front, and that it does what `Program.lean` says |
| 6 | `X86/Pictures.lean` | | the same for a program that shows one picture after the other |
| 6 | `X86/MakeProgram.lean` | | the command `compile_program` |
| | `X86/Native.lean` | | calling the bytes from a normal Lean program |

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
- `X86/ValueCheats.lean`: a value that's really there, box by box, and code that cheats when it looks at one, like using the link without asking if there is one.
- `X86/NativeValues.lean`: a normal Lean program that hands its own lists, trees and structures to the bytes.
- `Rows.lean`, `X86/Rows.lean` and `Arm/Rows.lean`: functions that look at arrays, bytes and strings, and their machine code.
- `X86/RowCheats.lean`: an array and a string that are really there, box by box, and what those boxes can't stand for.
- `X86/NativeRows.lean`: a normal Lean program that hands its own arrays and strings to the bytes.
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
- `Whole.lean`, `X86/Whole.lean`, `X86/WholeMore.lean`, `Arm/Whole.lean` and `Arm/WholeMore.lean`: functions on numbers that can be below 0, and their machine code.
- `X86/WholeClaims.lean`: what such a claim looks like, and how much memory it takes.
- `Handed.lean`, `X86/Handed.lean` and `Arm/Handed.lean`: functions that get another function, a few to hand over, and their machine code.
- `X86/HandedClaims.lean`: what those claims look like, and a function that's really there, as a cell and some code, and gets handed over.
- `Single.lean`, `X86/Single.lean` and `Arm/Single.lean`: functions on structures with one number in them, and on things that come with a proof, and their machine code.
- `Days.lean`, `X86/Days.lean` and `Arm/Days.lean`: functions that work with names and with a `Bool` in a structure, and their machine code.
- `WithIO.lean`, `X86/WithIO.lean`, `X86/WithIOLoops.lean`, `Arm/WithIO.lean` and `Arm/WithIOLoops.lean`: functions in `IO` that work something out, and their machine code.
- `X86/WithIOClaims.lean`: what such a claim looks like, and what comes of one of the functions.
- `Unknown.lean`, `X86/Unknown.lean` and `Arm/Unknown.lean`: functions that hand on values that nobody here can describe, and their machine code.
- `X86/UnknownClaims.lean`: what such a claim looks like.
- `FreshIO.lean`, `X86/FreshIO.lean` and `Arm/FreshIO.lean`: functions in `IO` as values, and their machine code.
- `Refs.lean`, `X86/Refs.lean` and `Arm/Refs.lean`: functions that work with references, and their machine code.
- `X86/RefsClaims.lean`: what such a claim looks like, and what the four rules make of a function.
- `Letters.lean`, `X86/Letters.lean` and `Arm/Letters.lean`: functions that take strings apart into letters and put letters together, and their machine code.
- `LettersLook.lean`, `X86/LettersLook.lean` and `Arm/LettersLook.lean`: functions that answer with a letter or a number of two or four bytes, and ones that look at the letters of a string.
- `Fresh.lean`, `X86/Fresh.lean`, `X86/FreshMore.lean`, `Arm/Fresh.lean` and `Arm/FreshMore.lean`: functions that make new ones, and their machine code.
- `X86/FreshClaims.lean`: what those claims look like, one with nothing left open, and what's refused.
- `RefusedValues.lean`: functions on values that the compiler says no to, and what it says.
- `Layouts.lean`: a tiny made-up layout, and the same functions compiled with it.
- `X86/CallsC.lean`: functions that call C, what gets refused, and what a condition is worth if it's false.
- `Before.lean`: the promise as it was before calls and several arguments, and as it was when every address had 64 bits, word for word, and the proof that none of it got lost.
- `X86/Cheats.lean` and `Arm/Cheats.lean`: wrong and harmful machine code that can't pass for `good`.
- `X86/Program.lean`: small whole programs, and what they print.
- `X86/ProgramCheats.lean`: programs that go wrong, most of them only when something else does: one that ignores a full disk, one that prints a byte too many, one that runs past its end.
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
- `Toy.lean` and `Safety.lean`: a tiny made-up machine, a few programs that are safe, and eleven that aren't.
- `Gaps.lean`: harmful programs that the first sketch of Safe let through, and what today's version still lets through.
- `Sizes.lean`: a tiny made-up machine with addresses of any size, the promise for a piece of its code, and a check that the shared files never say how big an address is.
- `Tools.lean`: what the tests for each chip share.
- `Claims.lean`: what the two programs in `scripts/` share.

`Demo/` isn't part of the normal build:

- `Life.lean`: Game of Life, with the plain rules, a quick way to do it, and the proof that they're the same.
- `Program.lean`, `Step.lean`, `Picture.lean` and `Memory.lean`: the whole program that plays it, its machine code, and how much memory it can need.
- `Write.lean`: writes it to the disk.

`Checks.lean` runs at the end of the build, and stops it if a Lean file isn't part of it, if anything rests on more than Lean's own three axioms (an unfinished proof does), or if `leanchecker`, the separate checker that comes with Lean, doesn't accept a proof. That catches a file that switched Lean's own check off. `DemoChecks.lean` does the same for the demo, and the build stops if anything outside of the demo uses it. `leanchecker` leaves out a file that it accepted before, but only if nothing it looks at has changed since: the file itself, everything that the file imports, `Checks.lean` and Lean.

`Costs.lean` stops the build if a compiled function doesn't cost what `costs.txt` says, and says how to put in the new numbers.

`Readme.lean` stops the build if this file shows Lean that isn't in the code. It looks at every block marked `lean`: a definition or a theorem has to stand in the code word for word, and what Lean says in a comment behind a command has to be what Lean really says. It also wants the math and the English under each block. The rest of the text, numbers included, is up to whoever writes it.

`site/` makes [leanlean.fillinger.xyz](https://leanlean.fillinger.xyz), the page with a map of all this, again after every merge. `log/` has the talks behind the design, and what was decided when and why.

## From the old repo

This is a first guess, to be checked piece by piece before anything is copied. So far twenty-eight Arm instructions were needed, written new from Arm's manual, and the old compiler proof wasn't:

| Likely to carry over | Likely to be replaced | Waiting for a place |
| --- | --- | --- |
| The description of Arm and the tests against Arm's official model | The Lean-like syntax | The proofs about secrets |
| The compiler proof, as the middle step | How programs and their promises were written | RISC-V and CHERIoT |
| The rules for who holds which byte | | Arrays, text and big numbers, which may work as ready-made parts |

## License

LeanLean is under the [Apache License 2.0](LICENSE), like Lean itself.
