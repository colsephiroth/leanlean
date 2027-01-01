# Layer 3: hardware

*A chapter of the design. [README.md](../README.md#the-layers) has the others.*

## Steps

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

## What every kind of hardware has to prove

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

## Our x86-64

**The target is `x86_64-unknown-linux-gnu`: an ordinary Intel or AMD chip running Linux.** Compiled functions run on a real chip from the start, normal Lean can call them, and Lean's own C runtime can be replaced piece by piece.

Our description has forty-nine instructions:

- **Numbers:** copy a register, copy only its lowest byte or its lowest four, copy one only if two numbers weren't equal, or only if one of them isn't a number, put a number below 2³² in one, add, subtract, compare, multiply and divide.
- **Bits:** and, or, exclusive or, not, and move all bits to the left or to the right.
- **With a number inside:** add, subtract, compare, and, or, and move bits to the left or to the right, where the second number stands in the instruction itself.
- **Memory:** load a byte, store a byte, load eight bytes, store eight bytes, push a register onto the stack and pop one off it.
- **Where to go on:** call, return, and four jumps. One always jumps, one jumps if two numbers weren't equal, one if the first wasn't below the second, and one goes on at an address that's in a register.

- **With a decimal point:** copy 64 bits into a register for such numbers and back, add, subtract, multiply, divide, take the square root, four ways to compare, and turn a whole number into one with a point and back.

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
  | .movp _ _ => c.flags.parity ≠ none
  | .reckon .. | .ask .. | .order .. | .ofWhole .. | .toWhole .. => False
  | _ => True
```

- **Math:** able(div s) means rdx < s, so s ≠ 0 and ⌊(2⁶⁴ · rdx + rax) / s⌋ < 2⁶⁴. An instruction that looks at a flag is able if that flag is known. The five kinds that calculate with a decimal point never are, and all the others always are.
- **English:** the chip stops a program that divides by zero, or if the answer is too big for its register. And after some instructions, like `imul`, Intel's manual doesn't say what's in some of the flags. Code that divides at the wrong moment, or looks at such a flag, has no meaning here, so it gets no proof.

### Numbers with a decimal point

The compiler doesn't use these yet. Lean already says exactly what comes out of `+`, `-`, `*`, `/`, `sqrt` and comparing for a `Float`, down to the last bit, in `Float.Model`. Our description uses that, so nobody has to describe rounding a second time:

```lean
def calculated (op : Point.Calc) (a b : Word) : Word :=
  if op ≠ .sqrt ∧ Point.NaN a then Point.quiet a
  else if Point.NaN b then Point.quiet b
  else
    let f := op.lean (Point.model a) (Point.model b)
    if f.isNaN then 0xfff8000000000000#64 else Point.bits f
```

- **Math:** let f be what Lean says that a and b make. Then calculated(a, b) = f if f is a number. If a or b isn't one, it's the first of them that isn't, with bit 51 on. Otherwise it's 0xfff8000000000000. For the square root, a doesn't count.
- **English:** the chip does what Lean says. Only what comes out of something like 0 / 0 looks different: many patterns of bits stand for "not a number", Lean has just one of them, and the chip makes another one.

All of this depends on a setting of the chip, in a register called MXCSR. It says how to round, what to do with very small numbers, and if something like 0 / 0 stops the program. Linux starts every program with the usual setting, and the rules for calls say that each function has to leave it like that.

```lean
def Core.Can (usual : Bool) (c : Core) (i : Instr) : Prop := c.Able i ∨ usual = true ∧ i.Point
```

- **Math:** can(usual, c, i) means that c is able to run i, or that the setting is the usual one and i is about numbers with a point
- **English:** if nobody knows the setting, these instructions have no meaning. `linux` says nothing about it, so no claim about `linux` can rest on them. In `linuxOn real`, `real.usual` says if it's the usual one.

Such a register has 128 bits, and a `Float` only takes the lower 64. Our instructions don't look at the others. `movq` sets them to 0, and the rest leave them as they are. The description says that too, because C that our code calls can count on it:

```lean
def Core.clearUpper (c : Core) (d : Reg) : Core := { c with upper := fun q => if q = d then 0 else c.upper q }
```

- **Math:** upper[d ↦ 0]
- **English:** the upper half of this register is 0 now, and all the other ones stay.

## Our Arm

**The target is any 64-bit Arm core that follows Arm's own rules for calls (AAPCS64).** Nothing about it needs an operating system, and Linux on Arm follows the same rules, so the same bytes are right for both.

This description has twenty-eight instructions, and they do nearly the same: put a number below 2¹⁶ in a register, change the next 16 bits of one, copy only the lowest byte, add, subtract, compare, multiply, divide, multiply and take that away from another number, the same six for bits, load and store a byte or eight bytes, call, return, and the same three jumps. Four have a number inside: add, subtract and compare, also for the stack pointer, and one that takes out some of the bits and moves them. Each one takes 4 bytes. Three things are different from x86-64:

- **A call puts the return address in a register,** `x30`, and not on the stack. A function that calls another one saves it first.
- **The stack pointer has to be a multiple of 16** when a load or a store uses it. The description gives anything else no meaning, so code that breaks this rule gets no proof.
- **Dividing by zero gives 0,** and nothing stops. That's what Lean says too.

A program with no operating system has to set up memory as ordinary memory first. Until then, a real core refuses to load or store eight bytes at an address that isn't a multiple of 8, and our description doesn't know about that.

## Our WebAssembly

**The target is any engine that follows WebAssembly 3.0, called from JavaScript.** Every browser has one, and so does Node. WebAssembly isn't a chip: the engine turns its code into code for the real one. For a program that makes no difference, so it gets described in the same form.

This description has twenty-eight instructions. The numbers are the same as on the two chips: add, subtract, multiply, divide, the same five for bits, equal, and below. Then there's putting a number on the pile, getting and setting a local in three ways, picking one of two numbers, going from 64 bits to 32 and back, load and store a byte or eight bytes, `if` and its `end`, call, return, and a call that takes the place of the one that's running. The last one is the front of a function, which says how many locals it has. They take 1 to 11 bytes, and [the same theorem](#our-x86-64) says that no bytes can be read two ways.

Four things are different from a chip:

- **The code isn't in memory.** It's in a file of its own, and no instruction can get at it. A place in the code is the number of a byte in this file.
- **There are no registers.** Each call has its own numbered locals, and a pile of numbers that instructions take from and put on.
- **The engine keeps track of calls,** where no program can see it. How much room there is for that depends on the engine.
- **The engine looks at the whole file first,** and refuses it if something doesn't fit. So a file has to be fine before anything in it means something.

A file is a list of functions, all for numbers of 64 bits. JavaScript can call the first one, by the name `run`:

```lean
structure Function where
  gets  : Nat
  more  : Nat
  gives : Nat
  code  : List Instr
  deriving DecidableEq, Repr
```

- **Math:** a function is (gets, more, gives, code), with three numbers and a row of instructions. A module is a row of functions f₀, f₁, …
- **English:** how many numbers it gets, how many other locals it has, how many numbers it gives back, and its instructions.

```lean
def Module.Fine (m : Module) : Prop := 0 < m.length ∧ m.length ≤ most ∧ m.bytes.length ≤ 2 ^ 30 ∧ ∀ f ∈ m, f.Fine m
```

- **Math:** 0 < |m| ≤ 1000000, |bytes(m)| ≤ 2³⁰, and every function in m is fine
- **English:** an engine takes the file. A function is fine if each instruction finds the right kind of numbers on the pile, if the right number of them is left at the end, and if it isn't too big. All browsers have the same limits for that.

```lean
theorem Module.bytes_once {m m' : Module} (fine : m.Short) (fine' : m'.Short) (h : m.bytes = m'.bytes) : m = m'
```

- **Math:** if bytes(m) = bytes(m′), then m = m′, for all m and m′ whose numbers and lengths are below 2³²
- **English:** no file stands for two modules. Every fine module is short, so a claim about some bytes is about exactly one module.

A loop is a function that calls itself with `return_call`. It gives its own room back first, so it can go on forever. Browsers can do that since Chrome 112, Firefox 121 and Safari 18.2.

Nobody can see how much room an engine takes for a call. So we count 256 for each one, and 32 more for each local and for each number that's ever on the pile. That's more than we've measured in any engine: 164 for a call, and 21 for each local or number.

**What it leaves out:** numbers with a point, SIMD, tables, tags, growing the memory, 64-bit addresses, and everything that a program could ask JavaScript for. Safari's engine has a quirk that isn't in the specification: if a memory has all 4 GB, one of its compilers stops a program that goes to the very last box. So that box doesn't count here.

## A program with only Linux under it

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

## Starting from a file

Linux gets a program from a file. In front it says which bytes go where in memory, and where to begin. `loads` in `X86/File.lean` says what Linux makes of such a file, for the few kinds that we need, and that's trusted. `file` makes one, and that isn't trusted:

```lean
theorem loads_file (code : List Byte) (memory : Nat) (short : front + code.length ≤ 2 ^ 27) (some_ : 0 < memory) (small : memory ≤ 2 ^ 31 + 2 ^ 30) :
    loads (file code memory) = some ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file code memory, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩]⟩
```

- **Math:** for |code| ≤ 2²⁷ − 232 and 0 < memory ≤ 2³¹ + 2³⁰, loads(file(code, memory)) is the whole file at 4194304, `memory` zeros at 2²⁸, and the first byte of the code to begin with
- **English:** Linux gets out of the file what went in. The program may look at the file and run it, but not change it. The zeros are its own memory, which it may change but not run. Linux makes a stack for each program too, but how big that is depends on the computer. Ours bring their own, so the claim can say that it's big enough.

## Still open

- **The next kinds of hardware.** WebAssembly is [described](#our-webassembly) and compared with real engines, and next the compiler has to make code for it. After that come RISC-V and graphics chips. Anything else is far in the future.
- **Devices.** Our chips take every address for plain memory, so there's no way yet to use a device by its address, which is what C has `volatile` for. `Returns` covers the answer, the memory at the end and which boxes the code may read and write. It doesn't say which reads and writes happen on the way, or in what order, and with a device that's what counts. The plan is that a device is something you own, and that its reads and writes show in the function's type, as asking for memory does now.
- **Running code that was just written.** Real cores read instructions ahead, so after a store nobody knows whether the old or the new bytes run. Our description gives that no meaning yet, and a program that loads another program will need it.
- **What's still tied to 64 bits.** Registers hold 64 bits, so a chip with smaller ones doesn't fit yet. The compiler also works out addresses only where they're as wide as a register. WebAssembly has addresses of 32 bits in numbers of 64, code outside of memory, and a pile in place of registers. [The promise](Compiler.md#how-a-call-goes-from-javascript) works for all of that, and the compiler doesn't yet.
- **Hardware that breaks without saying so.** A bit in memory can flip, or a chip can add wrong. No proof rules that out, because the check runs on the same chip. What can be proved is something like "if at most one bit flips, the answer is still right", for a described computer whose memory sometimes flips a bit. That costs speed and memory, and `Safe` would have to change, because today it assumes that memory only changes when a step writes to it.

**An idea for later: a processor with a proved design.** Nothing proves today that a chip does what our description of it says. We only compare the two on real chips. If the chip's design is proved too, what's left to trust is how that design becomes a real chip. This has been done once for a whole compiler: [CakeML's proved compiler ran on Silver](https://trustworthy.systems/publications/full_text/Loow_KTMNAF_19.pdf), a small proved processor, on a board with a programmable chip. There it took around four hours to compile a program that prints one line. People at Google [work on such a proof](https://talks.cam.ac.uk/talk/index/240673/) for a CHERIoT processor, a small kind of RISC-V that checks every pointer. Neither proof is in Lean, so joining one to ours would be real work.
