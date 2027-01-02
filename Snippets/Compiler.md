# Layer 5: the compiler

*A chapter of the design. [README.md](../README.md#the-layers) has the others.*

This is where the hard proving goes. We do it once, and every program gets it for free. If the compiler ever misses something, there's no proof and so no program, never a wrong one.

To know what it promises, read the chip (`X86.lean` or `Arm.lean`), the target (`X86/Target.lean` or `Arm/Target.lean`) and `Call.lean`. For functions that ask for memory there's also `Goes` and `Runs` in `New.lean`, and for those that look at a list or a type of your own, `Layout.lean` and `LeanLayout.lean`. Nobody has to read the rest of this layer.

## What a value is in a running program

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
- **English:** a value is some numbers in registers, the memory that comes along, and a list of pieces of memory that it was only lent. For an answer, all the numbers have to be in registers. For an argument, there can be more, as [the next part](#the-promise) says. A block is its length, its address and its bytes. `whole` says that nothing gets lost on the way: a `Nat` has to fit in a register, and two blocks in one value may not share a box.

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

## The promise

A computer has only so many registers to hand numbers over in. The other numbers of an argument are in memory, on the stack, one after the other. These say where that is:

```lean
def Target.number (T : Target bits) (s : T.chip.S) (i : Nat) : Option Word :=
  match T.argument[i]? with
  | some r => some (r s.1)
  | none => T.more.map fun start => wordAt s.2 (start s.1 + BitVec.ofNat bits (8 * (i - T.argument.length)))

def Target.Free (T : Target bits) {α : Type} [Passed α bits] (x : α) (c : T.chip.Core) (n : Nat) (a : Address bits) : Prop := T.stack c n a ∨ T.Over c (Passed.words bits x).length a

def Target.Fits (T : Target bits) (n : Nat) : Prop := n ≤ T.argument.length ∨ T.more.isSome = true ∧ 8 * n < 2 ^ 31
```

- **Math:** let k = |argument|, and let more be a map from cores to addresses, if the computer has one. number(s, i) = argumentᵢ(core(s)) for i < k, and the word at more(core(s)) + 8(i − k) in mem(s) for i ≥ k. Over(c, l) = {more(c), …, more(c) + 8(l − k) − 1}. Free(x, c, n) = stack(c, n) ∪ Over(c, |words(x)|). n fits if n ≤ k, or if there's a map more and 8n < 2³¹.
- **English:** the first few numbers are in registers, and the others lie on the stack. A function may write over those while it runs, just as it may use the `n` free boxes. That's how C does it, so whoever calls doesn't count on them any more. WebAssembly has no such place in memory, and there a function gets all its numbers as locals.

For a function that needs no new memory, the promise is this:

```lean
structure Returns (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.Free x s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.Free x s.1 stack a)
      (fun a => T.Takes place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a : Address bits, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List (Piece bits)) = []
  fits : T.Fits (Passed.words bits x).length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y
  accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length
```

- **Math:** let n = stack. For every start s that holds x and has n free boxes of stack, there's an end t with s →\* t that is back at the caller, t holds y, and mem(t)(a) = mem(s)(a) for every a ∉ memory(x) ∪ Free(x, s, n). The run is Safe, with memory(x) ∪ Free(x, s, n) handed over, and the boxes that the code takes up, every piece of lent(x) and the slip lent. Also dom(memory(y)) ⊆ dom(memory(x)), lent(y) = \[\], |words(x)| fits, pc(u) ∈ code for every u on the way, n < 2³¹, whole(x), whole(y), and accepts(code, |words(x)|, |words(y)|).
- **English:** call the code with x and enough free stack, and it always comes back with y. It changes no memory apart from what came with x, that free stack, and the boxes with the numbers that didn't fit in registers. What it gives back was its own, and when it comes back every loan is over. Until then only the bytes in the claim run, so those bytes hold everything that it calls. The slip is the place in memory that says where to go back to. `Takes` stands for the boxes of memory that the code is in, and on x86-64 and Arm that's all of it. The line `whole` says that no number was too big for its register. The last one is only about computers that look at code before they run it, like WebAssembly. A chip takes any bytes, so there it says nothing.

A claim that doesn't mention the stack means 0. `Tests/Before.lean` proves that such a claim says everything it said before the stack was added. It also proves that for an argument that fits in registers, a claim says the same as it did when that was the only way, no more and no less.

The promise says nothing about time, interrupts, signals, other cores looking while the code runs, or what's left behind in registers that a function may use freely. An interrupt or a signal can change what's below the stack pointer, so code that counts on it can go wrong and still have this promise. [Ours doesn't count on it](../TRUST.md#what-a-signal-can-change), and the build checks that.

## How a call goes on Linux

What differs between computers sits in a `Target`:

```lean
abbrev linux : Target 64 where
  chip := chip
  pc c := c.pc
  argument := [fun c => c.r rdi, fun c => c.r rsi, fun c => c.r rdx, fun c => c.r rcx, fun c => c.r 8, fun c => c.r 9]
  more := some fun c => c.r rsp + 8
  answer := [fun c => c.r rax, fun c => c.r rdx]
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ wordAt s.2 (s.1.r rsp) = back
  slip c := row (c.r rsp) 8
  stack c n := row (c.r rsp - BitVec.ofNat 64 n) n
  kept c c' := c'.r rsp = c.r rsp + 8 ∧ ∀ q ∈ theirs, c'.r q = c.r q
```

- **Math:** argument = (rdi, rsi, rdx, rcx, r8, r9), more(s) = rsp + 8, answer = (rax, rdx), and slip = {rsp, …, rsp + 7} with the word there = back. stack(s, n) = {rsp − n, …, rsp − 1}. At the end rsp′ = rsp + 8, and r′ = r for r ∈ {rbx, rbp, r12, …, r15}.
- **English:** the first six numbers go in registers, in this order, and a block counts as two. A call puts the return address on the stack, and the caller lends those eight bytes. The function reads them and never writes there. The seventh number is right above them, then the eighth, and so on. The free stack is the n boxes right below. At the end the stack pointer is right, and the caller's own registers are as they were.

For `good`, the promise can be said without any of our own words for memory. Its code is 20 bytes: put 7 in a register, store it where the block starts, put the block's length and address where an answer goes, and go back.

```lean
theorem good_changes_one_byte (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S)
    (call : Call linux good.code place back b s) :
    ∃ t, (linux.until back).Reaches s t ∧ t.1.pc = back ∧ t.2 (s.1.r rsi) = 7 ∧ (∀ a, a ≠ s.1.r rsi → t.2 a = s.2 a) ∧
      t.1.r rax = s.1.r rdi ∧ t.1.r rdx = s.1.r rsi ∧ t.1.r rsp = s.1.r rsp + 8
```

- **Math:** mem(t) = mem(s)\[rsi(s) ↦ 7\], rax(t) = rdi(s), rdx(t) = rsi(s) and rsp(t) = rsp(s) + 8
- **English:** when it comes back, the byte at the block's address is 7, and every other byte in memory is what it was. The answer is the block's length and address, and the return address is off the stack.

## How a call goes on Arm

```lean
abbrev bare : Target 64 where
  chip := chip
  pc c := c.pc
  argument := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  more := some fun c => c.sp
  answer := (List.range 8).map fun i c => c.x (BitVec.ofNat 5 i)
  called code place back s := (∀ a, row place code.length a → s.1.wrote a = false) ∧ place.toNat % 4 = 0 ∧ s.1.x 30 = back ∧ s.1.sp.toNat % 16 = 0
  slip _ _ := False
  stack c n := row (c.sp - BitVec.ofNat 64 n) n
  kept c c' := c'.sp = c.sp ∧ ∀ r : Reg, 18 ≤ r.toNat → r.toNat ≤ 30 → c'.x r = c.x r
```

- **Math:** argument = answer = (x0, …, x7), more(s) = sp and slip = ∅. At the start x30 = back, place ≡ 0 mod 4 and sp ≡ 0 mod 16. stack(s, n) = {sp − n, …, sp − 1}. At the end sp′ = sp, and xᵣ′ = xᵣ for r from 18 to 30.
- **English:** the first eight numbers go in registers, and the ninth is right where the stack pointer is. The return address is in one too, so the caller lends no memory for it. At the end the stack pointer and the caller's registers are as they were.

The promise is the same `Returns`, and so is the function. Only the bytes and the number for the stack can differ:

```lean
compile_def sumTo for arm

theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 16 * n < 2 ^ 31) : Returns bare sumTo.arm.code n (sumTo n) (16 * n)
```

- **Math:** for every n < 2⁶⁴ with 16n < 2³¹, the code always comes back from n with 0 + 1 + … + n mod 2⁶⁴, in 16n boxes of stack
- **English:** this is `sumTo` from [further down](#stack-that-grows-with-the-input), which adds up the numbers to n by calling itself. A call that isn't done yet keeps `n` and the return address, 16 boxes. On x86-64 it's 32.

## One proof for every chip

Most of the compiler's proof doesn't know which chip it's about. It's written for any chip that has registers, a stack pointer and a place in the code. Such a chip says which instructions do each small step, like comparing two numbers or saving a register, and proves that they do. Calls, choices, loops, the stack and the heap then come from the shared proof. x86-64 and Arm both work that way, and RISC-V should fit too.

## Every size of address

The promise works for every address size. A tiny made-up machine shows that. It has registers of 64 bits and addresses of any size up to that, and its code is two bytes long: one stores a 7 where a register points to, the other goes back.

```lean
theorem mark_returns (b : Buf bits) (h : 0 < b.size) : Returns (machine bits) code b (mark b h)

example (b : Buf 32) (h : 0 < b.size) : Returns (machine 32) code b (mark b h) := mark_returns b h
```

- **Math:** for every n, the code on machine(n) comes back from b with b\[0 ↦ 7\]
- **English:** one proof covers every size, 32 bits included. On 64 bits, it's proved that the promise says exactly what it said before sizes could differ.

## Code that isn't in memory

On x86-64 and Arm, code lies in the same memory as everything else. That isn't so everywhere: a [WebAssembly](Hardware.md#our-webassembly) program can't read or write its own code, and the place of a byte of code there isn't an address. So a `Target` can say that its code is elsewhere, and which byte of it is at which place. Then the code takes up no boxes of memory:

```lean
def Target.Takes (T : Target bits) (place : Address bits) (n : Nat) : Address bits → Prop :=
  match T.elsewhere with
  | none => row place n
  | some _ => nothing
```

- **Math:** Takes(p, n) = {p, …, p + n − 1} if the code is in memory, and ∅ if it's elsewhere
- **English:** these are the boxes that nobody may hand over in a call, because the code is in them. If it's elsewhere, there are none like that.

The tiny machine from above shows that too. In `Tests/Elsewhere.lean`, it has its code in the core, and the same two bytes keep the same promise. The code is at 0 there, and so is the block that it changes:

```lean
theorem is_a_call (code : List Byte) (short : code.length ≤ 2) :
    ∃ (b : Buf 32) (h : 0 < b.size), Call (machine 32) code 0 100 b (tryOut code) ∧ (Passed.memory (Sizes.mark b h)) (0 : Address 32) = some 7
```

- **Math:** there's a block b with a call of the code at 0, and memory(b\[0 ↦ 7\])(0) = 7
- **English:** somebody can really call the code like that. In one memory that's impossible, because the function would write over its own code.

Whoever describes such a computer has to prove that no step changes the code. So the claim still says which bytes run. For x86-64 and Arm, `Tests/Before.lean` proves that the promise says what it always said. The compiler itself only makes code for memory so far.

## How a call goes from JavaScript

For WebAssembly, `code` is a whole file, and a call is this:

```js
const { instance } = await WebAssembly.instantiate(code, { js: { memory } })
instance.exports.run(…)
```

The target says the same in Lean:

```lean
abbrev fromJS : Target 64 where
  chip := machine
  pc c := c.now.place
  argument := arguments
  answer := answers
  called code place back s := place = 0 ∧ s.1.file.bytes = code ∧ s.1.file.Fine ∧ s.1.size < 2 ^ 32 ∧
    (∃ f ∈ s.1.file.head?, s.1.now.locals.length = f.gets) ∧ s.1.now.number = 0 ∧ s.1.now.pile = [] ∧ s.1.now.open_ = 0 ∧ ∃ caller ∈ s.1.waiting.head?, caller.place = back
  slip _ _ := False
  stack _ _ _ := False
  kept c c' := ∃ caller rest, c.waiting = caller :: rest ∧
    c' = { c with now := { caller with pile := c'.gave.reverse ++ caller.pile }, waiting := rest, gave := c'.gave }
  elsewhere := some fun c => c.file.code
  stays := by
    rintro _ ⟨⟩ s t es st
    exact congrArg Module.code (machine_file st)
  there c a := a.toNat < c.size
  enough c n := n ≤ c.left
  accepts code gets gives := ∃ m : Module, m.bytes = code ∧ m.Fine ∧ ∃ f ∈ m.head?, f.gets = gets ∧ f.gives = gives
```

- **Math:** argument = (local₀, …, local₉₉₉) and answer = (gave₀, …, gave₉₉₉). At the start place = 0, the file is fine, its bytes are the code, and there are fewer than 2³² boxes of memory. slip = stack = ∅. there(c) = {0, …, size(c) − 1}, enough(c, n) means n ≤ left(c), and accepts(code, k, l) means that code = bytes(m) for a fine m whose first function gets k numbers and gives l. At the end, whoever called has the answers on top of their pile, and everything else is as it was.
- **English:** a function gets its numbers as its first locals, and they're `BigInt` in JavaScript. It gets no slip and no stack in memory, because the engine keeps those to itself. The number for the stack in a claim is how much room the engine needs for calls. A claim is only about files that an engine takes, and only for callers who hand over memory that's really there.

The last three lines are things that a chip never asks for. Each of them could make a claim that sounds good and that nobody can use, so this is proved as well:

```lean
theorem can_be_called {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {stack : Nat} (claim : Returns fromJS code x y stack) {mem : Mem 64}
    (has : (Passed.memory x).In mem) (lent : ∀ c ∈ Passed.lent x, c.In mem) (apart : ∀ a : Word, (Passed.memory x).Has a → ¬ Passed.Lends x a)
    (near : ∀ a : Word, (Passed.memory x).Has a ∨ Passed.Lends x a → a.toNat < 2 ^ 32 - 1) : ∃ s, Call fromJS code 0 (BitVec.ofNat 64 (2 ^ 40)) x s stack
```

- **Math:** let Returns(code, x, y, n). If m has memory(x) and lent(x) in it, those two share no box, and all their boxes are below 2³² − 1, then there's a call of the code with x and n
- **English:** every claim about WebAssembly has somebody who can call that code. Without the line `accepted` in the promise, any claim at all would be true about a file that every engine refuses.

The compiler doesn't make WebAssembly yet. `Tests/Wasm.lean` has four small modules by hand, with their claims: twice a number, a function that calls another one, a loop, and a byte in memory. The loop takes as many rounds as its number says, and never more room than one of them needs:

```lean
theorem rounds_returns (x : UInt64) : Returns fromJS rounds.bytes x (x + x) 416
```

- **Math:** for every x, the file comes back from x with 2x mod 2⁶⁴, in 416 of room for calls
- **English:** that's up to 2⁶⁴ − 1 rounds. With one less than the room it needs, a claim like this is false, and that's proved too.

## What it can compile

This is the same on x86-64 and on Arm.

- **Arguments:** up to 128 numbers, where a block counts as two. The first six are in registers on x86-64, and the first eight on Arm. An answer is one or two numbers.
- **Numbers:** `UInt8`, `UInt64`, [`USize`](#numbers-as-wide-as-an-address), `BitVec 64`, `Bool`, and a `Nat` that fits in a register, or [one of any size](#which-way-a-function-goes). Everything that Lean writes as `+`, `-`, `*`, `/`, `%`, `&&&`, `|||`, `^^^`, `~~~`, `<<<` or `>>>` works, and comparing. A number from 2³² on that's written in the code is made of two, with three instructions. Of the powers, only `2 ^ n` works on a number in a register. Functions that make values can also use [`Int`](#numbers-below-0), and powers of a `Nat` or an `Int` of any size.
- **Memory:** load one or eight bytes from memory that the function owns or was lent, and store them in memory it owns. It can own several blocks, ask for new ones and give them back.
- **Values:** look at a list, an array, a string, an `Option`, a pair, a structure or a type of your own that's marked `@&`. Or get one to keep, make new ones and clean up. [Lean's own hash maps](#hash-maps) are such values too. That's all but a `ByteArray`, which it can only look at so far. Lean's own `Expr`, `Level` and `Name` work too. New ones have [a hash in them](#leans-own-names-and-expressions), and that comes from Lean's own C.
- **Choices:** `if`, `match`, `&&`, `||` and `b[i]?`.
- **Functions:** a function that makes values can get another function, call it, put it in a list and give it back. It can also [make new ones](#functions-that-make-a-function) while it runs.
- **Ways to do something:** a function can answer with [a default value, a place in a list, or a way to compare or add](#functions-that-answer-with-a-way-to-do-something).
- **Loops:** `for`, `while`, and functions that call themselves or [each other](#functions-that-call-each-other). If nobody proved that they end, [the claim is about the calls that do](#functions-that-nobody-proved-to-end). Not a `for` loop that asks for memory.
- **Calls:** other compiled functions, and C.

Anything it can't do gets an error. It opens up what a function uses, down to the steps with a permission, so a piece that you build yourself out of permissions works as well as `Buf`. On Arm, one function together with everything that it calls has to stay under 1 MB of code, because that's how far a jump there can go.

## Calling it from normal Lean

After `use_compiled double`, every compiled Lean program that says `double` runs the proved bytes. That only works if the proof is there, and Lean's proof checker has to agree that it's about the very bytes that will run. The proof can also be one of your own.

- **How:** it uses Lean's own `@[extern]` and `@[csimp]`.
- **Which functions:** so far the ones on `UInt64`, `UInt8`, `Bool`, `Float`, and [lists and types of your own](#lists-and-types-of-your-own) that are marked `@&`.
- **Where:** in programs that are compiled, for x86-64 Linux. `#eval` can't run a function after that. If somebody builds the program for Windows, a Mac or an Arm chip, the C compiler stops and says why.
- **Arm:** `compile_def double for arm` makes `double.arm.code` and `double.arm.compiled`. There's no `use_compiled` for Arm yet.

In this chapter, the proof about `f` is often called `f_compiled`. Those stand in `Tests/`, and each one is `f.compiled` under another name.

## Lending

```lean
def first (b : @& Buf) (h : 0 < b.size) : UInt8 := b[0]

#check first.compiled   -- (b : Buf) (h : 0 < b.size) : Returns linux first.code { value := b } (first b h)
```

- **Math:** for every b with |b| > 0, calling first.code with lent(b) always comes back, with b₀, and mem(t) = mem(s)
- **English:** the 9 bytes of `first` look at a block that belongs to somebody else. Nothing in memory changes, and the code never writes to the block, not even the byte that's there already. `{ value := b }` is how Lean prints `Lent.mk b`.

## One function calls another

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

**Each function is there once.** The code of a function has its own part first, and then the part of every function that it needs, whoever calls it. So `nineTimes` calls `tripled` twice, and there's one `tripled`. If two functions call a third one, both calls go to the same place:

```lean
theorem nineTimes_anywhere (whole : List Byte) (at_ : Nat) (there : nineTimes.linked whole at_) (x : UInt64) :
    Compile.ComesFrom linux ⟨whole, at_⟩ x (nineTimes x) 32
```

- **Math:** let whole be any bytes where the part of `nineTimes` begins at byte at_, and the part of `tripled` somewhere behind it, with the distance to it in both calls. Then a call to byte at_ always comes back from x with 9x mod 2⁶⁴
- **English:** the proof about a function is for any place that it can stand in, so it's done once. To put code together, the compiler fills in how far each call goes, and Lean checks that everybody is where the calls say. `nineTimes.linked` says that, and `nineTimes.anywhere` is this theorem. `ComesFrom` promises the same as `Returns`, for a function that starts somewhere inside of the code.

Functions that a program hands around as values are the exception: the code of each of them stands by itself, with everything that it needs.

A function can also lend its block for a call, get it back, and then write to it. The compiler works out how much stack a function needs, everything that it calls included, and that number is proved.

## Choices

```lean
def larger (x y : UInt64) : UInt64 := if x < y then y else x

compile_def larger

theorem larger_compiled (x y : UInt64) : Returns linux larger.code (x, y) (larger x y)
```

- **Math:** for all x and y, the code always comes back from (x, y) with max(x, y)
- **English:** there are two ways through the 17 bytes, and one claim for both. The compiler proves each way and puts the proofs together with "either x < y or not".

Lean's own library is full of small functions that choose, and they work the same way. `compile_def` looks inside, and puts what they do right where you use them. So `compare x y`, `Nat.ble`, or Lean's test whether a byte can be in a web address need nothing from you. And two structures with a single number in them, like two places in a string, can be compared like the numbers. If a library function is written in C, like `mixHash`, there's nothing to look into, and the error says so.

## Multiplying, dividing and bits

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

### Numbers as wide as an address

A `USize` is as wide as an address on the computer: 32 or 64 bits. Lean's logic leaves open which, so nobody can prove that it's 64. We only make code for chips where it is. The code works with the 64 bits that stand for the number, and for each step there's a proof that this gives the bits for the right answer:

```lean
theorem usize_and : plain (a &&& b) = plain a &&& plain b
theorem usize_add : plain (a + b) = plain a + plain b
```

- **Math:** plain(a ∧ b) = plain(a) ∧ plain(b), bit by bit, for both sizes. And numBits = 64 ⇒ plain(a + b) = plain(a) + plain(b), mod 2⁶⁴.
- **English:** `plain x` is the number with 64 bits that stands for `x`. Taking the bits that two numbers share comes out the same for both sizes. A sum doesn't: with 32 bits it starts again at 0 after 2³² − 1. So `usize_add` is only for 64 bits, and has that in front.

If the proof about a function uses one of the second kind, then its claim has the same thing in front. Otherwise there's nothing:

```lean
def mapPlace (hash : UInt64) (size : Nat) : Nat := (hash.toUSize &&& (.ofNat size - 1)).toNat
def eitherWay (a b : USize) : USize := if a < b then a &&& b else (a ^^^ b) >>> 4

theorem mapPlace_compiled (wide : System.Platform.numBits = 64) (hash : UInt64) (size : Nat) (fits : size < 2 ^ 64) :
    Returns linux mapPlace.code (hash, size) (mapPlace hash size)
theorem eitherWay_compiled (a b : USize) : Returns linux eitherWay.code (a, b) (eitherWay a b)
```

- **Math:** numBits = 64 ⇒ for every h < 2⁶⁴ and every s < 2⁶⁴, the code always comes back from (h, s) with mapPlace(h, s). For eitherWay it's so for all a and b, with nothing in front.
- **English:** `mapPlace` is how a hash map finds the list for a key. With more than 2³² lists, that's another one for 32 bits than for 64. So no code can be right for both, and the claim says which one it's about. That's [something to trust](../TRUST.md), and `#trusts` says for each function if it's there. Nobody has to ask for it: the compiler first looks for a proof without it.

**What doesn't work yet:** an `ISize`, and turning a `USize` into a `Float`.

### Numbers with a decimal point

A `Float` works with `+`, `-`, `*`, `/`, `sqrt`, `<`, `≤`, `==`, and with numbers that you write out, like `0.1`:

```lean
def far (x y : Float) : Float := (x * x + y * y).sqrt

theorem far_compiled (real : RealChip) (points : real.Points) (x y : Float) :
    Returns (linuxOn real) far.code (x, y) (far x y) 48
```

- **Math:** for all x and y, on every chip with the usual setting, the code always comes back from (x, y) with √(x² + y²), where each step is rounded the way Lean says
- **English:** the answer is Lean's, down to the last bit. Such a number has only 64 bits, so after most steps it isn't exact: `0.1 + 0.2` isn't `0.3`. Lean says which number comes out each time, and so does the claim. It holds for ∞, for -0 and for what isn't a number, like `0 / 0`.

The claim has one condition, `points`. A chip has a setting for how to round, and a program can change it. So the claim is about chips where it's the usual one:

```lean
def RealChip.Points (real : RealChip) : Prop := ∀ r, real.ready r → real.usual r = true
```

- **Math:** usual(r) for every state r that the chip can be in when somebody calls a function
- **English:** whenever our code gets called, the chip rounds to the nearest number, doesn't skip very small ones, and doesn't stop at `0 / 0`. Linux starts every program that way. That's [something to trust](../TRUST.md), and `#trusts` says for each function if it's there. Nobody has to ask for it. A function that only looks at the bits, like `-x`, `x.abs` or `x.isNaN`, doesn't have it, and works on Arm too.

Such numbers can also be in lists and in types of your own:

```lean
def meanOf (xs : List Float) : Float := xs.foldl (· + ·) 0 / xs.length.toFloat
```

- **Math:** (x₁ + … + xₙ) / n, rounded in each step, and "not a number" for n = 0
- **English:** the claim is [the one for functions that work with values in memory](#making-values-and-cleaning-up), with `points` in front.

A number goes in and out as its 64 bits, in an ordinary register. For each calculation the code copies it to one of the chip's own registers for such numbers, and copies the answer back. That takes time, but no function has to remember two kinds of registers. Not a number has many patterns of bits on a chip and only one in Lean, so after each calculation the code puts Lean's own one there.

Whole numbers of up to 64 bits work in both directions, and so do `minimum` and `maximum`:

```lean
def percent (part all : UInt64) : UInt8 := (part.toFloat / all.toFloat * 100 + 0.5).toUInt8
```

- **Math:** ⌊100 · part / all + ½⌋, rounded in each step, and 255 if that's too large for a byte
- **English:** a `Float` only has room for 53 bits, so `toFloat` rounds a large number. `toUInt8` leaves out what's behind the point, and the answer for `0 / 0` is 0. `toFloat` works for a `Nat` too. If it's in a register, that's the same code.

The chip has an instruction for `toFloat`, but it takes the 64 bits as a number that can be below 0. So for one of 2⁶³ or more, our code puts the bits together itself. In the other direction it never needs that kind of instruction, because the whole number stands in the bits already, just shifted.

A `Nat` or an `Int` can also be far too large for a register. Then our code takes its first 64 digits, and notes if there's a 1 anywhere behind those. That's all it takes to round it the way Lean does:

```lean
def average (ns : List Nat) : Float := (ns.foldl (· + ·) 0).toFloat / ns.length.toFloat

theorem whole_way (n : Nat) : Float.ofNat n = whole n
```

- **Math:** whole(n) = the `Float` that's closest to n, for every n ∈ ℕ. If two are just as close, it's the one that ends in an even digit. From 2¹⁰²⁴ − 2⁹⁷⁰ on, it's ∞.
- **English:** `whole` is our own function, and this says that it gives exactly what Lean's gives. So `average` compiles for a list of any numbers. `Float.ofScientific m below e` is m · 10ᵉ or m / 10ᵉ, and that's what Lean does with `1.5e300` in a file. It goes the same way, after multiplying or dividing by the power of ten, and it's the closest `Float` too.

`floor`, `ceil`, `round`, `sin`, `cos` and `toString` are C in Lean, and Lean says nothing about what comes out of them. So nobody can prove anything about them. Here each one has a function in Lean that stands for it, with proved code like any other. The claim says in front that the two are the same:

```lean
lean_code Float.floor := Point.floor

def downTo (step x : Float) : Float := (x / step).floor * step

compile_def downTo trusting Float.floor

theorem downTo_compiled (real : RealChip) (points : real.Points) (floor_is : ∀ y : Float, y.floor = Point.floor y) (step x : Float) :
    Returns (linuxOn real) downTo.code (step, x) (downTo step x) 48
```

- **Math:** (∀y: floor(y) by Lean = floor(y) by us) ⇒ (∀s, x: downTo.code comes back from (s, x) with ⌊x / s⌋ · s, rounded in each step), on every chip with the usual setting
- **English:** if Lean's `floor` gives what ours gives, then everything around it is right down to the last bit. There's no code in there without a proof, and no C.

What ours gives is proved, for each number that isn't ∞:

```lean
theorem floor_value {x : Float} (h : x.isFinite) : value (floor x) = (value x).floor
theorem ceil_value {x : Float} (h : x.isFinite) : value (ceil x) = (value x).ceil
theorem round_value {x : Float} (h : x.isFinite) : value (round x) = if value x < 0 then -((-value x + 1 / 2).floor : Rat) else (value x + 1 / 2).floor
```

- **Math:** |x| < ∞ ⇒ value(floor(x)) = ⌊value(x)⌋, value(ceil(x)) = ⌈value(x)⌉, and value(round(x)) = ⌊value(x) + ½⌋, or −⌊−value(x) + ½⌋ below 0
- **English:** the value of a `Float` is a fraction, and Lean has those. `round` goes to the nearest whole number, and away from 0 if two are just as near.

A function of your own can stand for one that Lean leaves to C in the same way, with `lean_code`. It doesn't have to be about a `Float`.

**`toString`** writes six digits behind the point, like Lean's own. They're the nearest ones, and that's proved too. **`sin` and `cos`** work with whole numbers of up to 400 bits, so they need a pool, like everything that makes new values. They give the `Float` that's nearest to the right answer for every number that anybody has tried. That's not proved: Lean has no real numbers, so it can't even say what a sine is.

**`sin` and `cos` can end in another last bit than in Lean.** Lean asks the C library of the computer, and the usual one on Linux gives the one next to the nearest `Float` for about 1 number in 1,000. Lean doesn't say which of them it means, so the claim can't either.

**What doesn't work yet:** `exp`, `log`, `x ^ y` and the other functions that Lean leaves to C, until somebody writes them in Lean. Calculating with these in a function that gets handed around, in a whole program from `compile_program`, and on Arm. The error says so.

## Loops

There's nothing new to write. A function that calls itself works, and so does Lean's `for`:

```lean
def gcd (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else if a < b then gcd a (b - a) else gcd (a - b) b
termination_by a + b

compile_def gcd

theorem gcd_compiled (a b : Nat) (a_fits : a < 2 ^ 64) (b_fits : b < 2 ^ 64) : Returns linux gcd.code (a, b) (Nat.gcd a b)
```

- **Math:** for all a, b < 2⁶⁴, the code always comes back from (a, b) with gcd(a, b)
- **English:** the machine code gives the same answer as Lean's own `Nat.gcd`. A `Nat` can be as big as you like and a register can't, so the claim says that both numbers fit. Whoever calls the function has to know that they do. The same goes for the length of a block, if the function compares it with something.

The promise says that the code always comes back, so a loop has to end. Lean already asks for that when you write the function: something gets smaller each time. The proof about the machine code uses the same thing. Without such a proof, [the promise is a smaller one](#functions-that-nobody-proved-to-end).

## Functions that call each other

Two or more functions can go back and forth. In Lean they stand in a `mutual` block:

```lean
mutual
def even (n : Nat) : Bool := match n with
  | 0 => true
  | n + 1 => odd n
def odd (n : Nat) : Bool := match n with
  | 0 => false
  | n + 1 => even n
end

compile_def even

theorem even_compiled (n : Nat) (n_fits : n < 2 ^ 64) (small : 32 * n < 2 ^ 31) : Returns linux even.code n (even n) (32 * n)
theorem odd_compiled (n : Nat) (n_fits : n < 2 ^ 64) (small : 32 * n < 2 ^ 31) : Returns linux odd.code n (odd n) (32 * n)
```

- **Math:** for every n below 2⁶⁴ with 32n < 2³¹, the first code always comes back from n with 1 if n is even, and else with 0, and the second one the other way round
- **English:** each function has a claim of its own, and it says the same as for a function by itself. Nobody has to know that they were compiled together.

`compile_def even` works out both of them and proves both at once: if every inner call does what it should, then so does each of the two, and something gets smaller with each call. For that, Lean's own reason why they end is good enough, also with `termination_by` and a pair in it. `compile_def odd` then only puts the same pieces together with `odd` in front. So everybody's code is there once, and calls go forward and back.

It works for values too, and for types that have each other in them:

```lean
inductive Rose where
  | leaf (n : Nat)
  | node (kids : List Rose)
  deriving Inhabited

mutual
def Rose.turned (t : Rose) : Rose := match t with
  | .leaf n => .leaf (n + 1)
  | .node kids => .node (allTurned kids [])
def allTurned (ts out : List Rose) : List Rose := match ts with
  | [] => out
  | t :: ts => allTurned ts (t.turned :: out)
end

theorem turned_compiled (t : Rose) (desk w : Word) (others : List Holder) (P : Pool) (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made t) :: others))
    (small : 48 * deep t + 480 < 2 ^ 31) : Makes linux Rose.turned.code leanCounts desk (desk, w, P) t.turned others P (Rose.turned.room t) (48 * deep t + 480)
```

- **Math:** turned(leaf(n)) = leaf(n + 1), and turned(node(t₁, …, tₘ)) = node(turned(tₘ), …, turned(t₁)). For every tree t, the code comes back with turned(t), or with 0 if there wasn't enough room
- **English:** one function goes through a tree, and the other one through a list of trees. `deep t` counts one step for each branch and one for each item of a list, and that's how much of the stack it can take.

**What it costs.** A call from one function to another one always takes a piece of the stack, also if it's the last thing that the function does. Only a call to itself becomes a jump there. So `even n` takes `32 * n` boxes, and one function that counts down by itself takes none.

If nobody proved that they end, there's [one more thing in the claim](#when-they-call-each-other).

## Functions that nobody proved to end

Lean doesn't always ask for a proof that a function ends. A `while` loop may go on forever, and so may a function with `partial_fixpoint` behind it.

```lean
def gcd (a b : UInt64) : UInt64 := Id.run do
  let mut a := a
  let mut b := b
  while b != 0 do
    (a, b) := (b, a % b)
  return a

compile_def gcd
```

- **Math:** gcd(a, b) = a if b = 0, and else gcd(b, a mod b)
- **English:** the loop goes on until `b` is 0.

The promise about this one is only about the calls that end. For that, `compile_def` first writes down what one turn of the loop does, if the rest of the loop may give nothing. Then it writes what comes of that if there are at most `k` turns:

```lean
theorem gcd_loop : gcd.loop.once = fun again a b => if (b != 0) = true then again b (a % b) else some a

theorem gcd_loop_within (k : Nat) : gcd.loop.within k = Nat.repeat gcd.loop.once k fun _ _ => none

#eval (Ending.gcd.within 3 48 18, Ending.gcd.within 4 48 18) -- (none, some 6)
```

- **Math:** within(k) = once(once(… once(nothing) …)), k times
- **English:** `gcd.within k a b` is the answer if there are never more than `k` calls inside of each other, and otherwise nothing. For 48 and 18 it takes four: three turns, and one more look at the condition. Both are ordinary Lean, so anybody can read them and try them. With `for arm` behind it, it's `gcd.arm.within`, unless the same file has compiled `gcd` for x86-64 before.

```lean
theorem gcd_is (a b r : UInt64) (k : Nat) (h : gcd.within k a b = some r) : gcd a b = r

theorem gcd_compiled (a b : UInt64) (k : Nat) (ends : (gcd.within k a b).isSome) : Returns linux gcd.code (a, b) (gcd a b) 32
```

- **Math:** for all a, b and k: if within(k)(a, b) is an answer, it's gcd(a, b), and the code always comes back from (a, b) with gcd(a, b)
- **English:** if this call ends, the machine code gives what `gcd` gives. The claim says nothing about a call that goes on forever, and `#trusts` says that too.

Where a loop has `break`, `return`, an error or another loop in it, `once` has all of that. What comes after the loop is in there as well, right where the loop ends. An inner loop with a `return` hands back where it stands, and if that was the end of everything. That's a value in memory, so then the function needs a pool, even if it only gets and gives numbers. If a function calls another one that nobody proved to end, that one gets a `within` too, with what's left of `k`.

If no call can ever end, like with `while true` and no way out, there's an error. Another loop inside of it is no way out either, unless there's a `return` in that one. What `compile_def` looks for is a way through the text that gets to an end. If a condition is always true, and that's not clear from how it's written, only a proof can find out. A claim about the calls that end would say nothing then.

**Calling it from normal Lean.** Lean may call `gcd` with any two numbers, and it takes for granted that something comes back. So `use_compiled` wants a proof that every call ends:

```lean
theorem gcd.ends (a b : UInt64) : ∃ k, (gcd.within k a b).isSome

use_compiled gcd

theorem gcd_always (a b : UInt64) : Returns linux gcd.code (a, b) (gcd a b) 32
```

- **Math:** for all a and b there's a k with within(k)(a, b) ≠ nothing, so the code always comes back from (a, b) with gcd(a, b)
- **English:** `b` gets smaller with each turn, so every call ends. With that proof the condition is gone, and it's a claim like every other. `use_compiled` looks for a theorem with this name, and Lean checks that it says this.

**When the function still has something to do after the inner call,** each call inside of another one takes a piece of the stack. Nobody knows beforehand how many there will be, so the claim has a stack that grows with `k`, like `32 * k + 496`, and the condition that this is less than 2 GB. A loop needs the same for every `k`.

### Partial functions

For a `while` loop, Lean has an equation that says what the loop does. For a `partial` function it has nothing. All that a proof can use about this one is that it takes a `Nat` and gives one back:

```lean
partial def steps (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + steps (if n % 2 = 0 then n / 2 else 3 * n + 1)

compile_def steps
```

- **Math:** steps(n) = 0 if n ≤ 1, and else 1 + steps(n/2) for an even n, and 1 + steps(3n + 1) for an odd one
- **English:** how many steps it takes from `n` to 1. Nobody knows if that ends for every `n`.

So no claim can say what `steps n` is. It names the answer instead, as `y`:

```lean
#eval Partly.steps.within 112 27 -- some 111

theorem steps_compiled (n k y : Nat) (ends : steps.within k n = some y) (desk w : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) (small : 32 * k + 624 < 2 ^ 31) :
    Makes linux steps.code leanCounts desk (desk, w, P) y others P (steps.room n k (by simp [ends])) (32 * k + 624)
```

- **Math:** for all n, k and y: if within(k)(n) = y, the code comes back from n with y
- **English:** `steps.within` is ordinary Lean, written from the text of `steps`. If it comes to `y`, then so does the machine code.

What does `steps.within` have to do with `steps`? Lean can't say that they're the same, but `compile_def` proves these two for each function:

```lean
theorem steps_once (g : Nat → Nat) (again : Nat → Option Nat) (inner : ∀ n, again n = some (g n)) (n : Nat) :
    steps.once again n = some (if n ≤ 1 then 0 else 1 + g (if n % 2 = 0 then n / 2 else 3 * n + 1))

theorem steps_is (as_written : ∀ n, steps n = if n ≤ 1 then 0 else 1 + steps (if n % 2 = 0 then n / 2 else 3 * n + 1))
    (k n y : Nat) (h : steps.within k n = some y) : steps n = y
```

- **Math:** if every inner call gives g(…), then once gives what the text says, with g in it. And if steps(n) = (the text) for every n, then within(k)(n) = y ⇒ steps(n) = y
- **English:** the first one holds without any condition. The second one has your text in it as you wrote it, and says what's left to believe: that `steps` does what's written there. For a compiled Lean program, that's so.

### When they call each other

Hofstadter's two sequences are defined by each other, and each inner call has another one inside of its argument:

```lean
mutual
partial def female (n : UInt64) : UInt64 := if n == 0 then 1 else n.wrappingSub (male (female (n.wrappingSub 1)))
partial def male (n : UInt64) : UInt64 := if n == 0 then 0 else n.wrappingSub (female (male (n.wrappingSub 1)))
end
```

- **Math:** F(0) = 1, M(0) = 0, F(n) = n − M(F(n − 1)) and M(n) = n − F(M(n − 1))
- **English:** to know one of them, you need the other one. That they end isn't clear right away, so they're `partial` here.

What each of them does in one call, `once`, gets both functions. `together` has both of them side by side, and does that `k` times:

```lean
theorem female_once (female' male' : UInt64 → Option UInt64) (n : UInt64) :
    female.once female' male' n = if n == 0 then some 1 else (female' (n.wrappingSub 1)).bind fun r => (male' r).bind fun r => some (n.wrappingSub r)
theorem female_together (k : Nat) : female.together k = Nat.repeat (fun w => (female.once w.1 w.2, male.once w.1 w.2)) k (fun _ => none, fun _ => none)
theorem female_within (k : Nat) : female.within k = (female.together k).1
theorem male_within (k : Nat) : male.within k = (female.together k).2

theorem female_compiled (n : UInt64) (k : Nat) (y : UInt64) (ends : female.within k n = some y) (small : 32 * k < 2 ^ 31) : Returns linux female.code n y (32 * k)
```

- **Math:** (F′, M′)(k) = once(once(… once(nothing, nothing) …)), k times, where once(f, m) = (F with f and m inside, M with f and m inside). If F′(k)(n) = y, the code always comes back from n with y
- **English:** `female.within k` is the first part of that, and `male.within k` is the second one. So it still means the same: the answer, if there are never more than `k` calls inside of each other, whoever calls whom.

A function that calls itself from inside of a loop works in the same way. There the function and its loop are the two that call each other, and each turn of the loop counts as a call.

A function that calls a `partial` one gets a claim of the same kind. `use_compiled` always says no to those: no proof can say that our code gives the same answer as `steps`, because Lean doesn't know what that is.

## Stack that grows with the input

```lean
def sumTo (n : Nat) : UInt64 := match n with | 0 => 0 | n + 1 => (sumTo n).wrappingAdd (.ofNatWrapping (n + 1))

compile_def sumTo

theorem sumTo_compiled (n : Nat) (n_fits : n < 2 ^ 64) (room : 32 * n < 2 ^ 31) : Returns linux sumTo.code n (sumTo n) (32 * n)
```

- **Math:** for every n < 2⁶⁴ with 32n < 2³¹, the code always comes back from n with 0 + 1 + … + n mod 2⁶⁴, in 32n boxes of stack
- **English:** `sumTo` still has to add after the inner call, so each call that isn't done yet keeps 32 boxes. A fixed number doesn't work: the tests prove that 64 boxes aren't enough for every n. `room` says that it all has to fit in 2 GB.

The claim uses whatever gets smaller as the limit on how deep the calls go. A function that goes less deep than that asks for more stack than it uses. `gcd` calls itself as the very last thing, so it jumps back to its start and needs no stack.

## New memory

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

## The heap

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

A program asks Linux for one big block when it starts, and `Heap.make` makes a heap of that. In `X86/Native.lean`, a bit of C called `boxesFromLinux` does the asking. A heap can't ask for more later. When it's full, that's the error, even if Linux still has memory.

## Lists and types of your own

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
  | special (kind : Special) (n : Nat)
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
  | ref (number : Nat)
  | other

class MadeOf (α : Type u) where
  made : α → Made
```

- **Math:** made(\[\]) = cell(0) and made(x :: xs) = cell(1, linked(made x), linked(made xs)). For a type T with constructors c₀, c₁, …, made(cᵢ p₁ … pₖ) = cell(i, q₁ … qₖ), where qⱼ is inside(s, pⱼ) for a number of s boxes, special(usize, pⱼ) for a `USize`, special(float, bits(pⱼ)) for a `Float`, and linked(made pⱼ) for everything else. made(#\[x₁, …, xₖ\]) = array(made x₁, …, made xₖ).
- **English:** a value is a tree of cells, one for each constructor that has something in it. `compile_def` works this out for a type of your own, so you never write it. Proofs and types aren't there when a program runs, so they aren't parts. A type that's only a choice between names is a number, and a structure with one thing in it is that thing. An array is a row of things, and a string is a row of bytes that also says how many letters it has. `fn` is for a function, and [says itself](#functions-that-get-a-function) which words stand for it. `ref` is for [a reference](#functions-that-work-with-references), and only says which one it is. `other` is for what we can't describe yet, like a `Float32`: a list can have those in it, but a function that looks at one gets an error.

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

`leanLayout` is how Lean itself does it. A cell starts with eight boxes for Lean's own use, and the last of those is the constructor's number. Then come the links, then every `USize`, and then the other numbers, the big ones first. `[]` is the word 1, and `x :: xs` is 24 boxes. An array has its size after 8 boxes and its links after 24.

**A `USize` or a `Float` in a value.** Lean keeps those two in a way of their own, and `special` is for them:

```lean
structure Mixed where
  bright : Bool
  x      : UInt64
  weight : Float
  name   : String
  room   : USize
  half   : UInt32
  y      : UInt64
  more   : USize

def Special.reads : Special → UInt64 → UInt64
  | usize, n => n
  | float, n => Point.usual n
```

- **Math:** in a cell for `Mixed`, the parts start at name 8, room 16, more 24, x 32, weight 40, y 48, half 56 and bright 60. reads(usize, n) = n. reads(float, n) = 0x7ff8000000000000 if n is one of the patterns for NaN, and n otherwise.
- **English:** both `USize` come first, right behind the link, even if one of them is written last. For a `Float` it's another thing: there are about 2⁵³ ways to write "not a number" with 64 bits, a chip can make any of them, and to Lean they're all the same. So a cell can have any of those, and the code turns it into the one that Lean says when it loads it. Without that, `x.toBits` would give an answer that Lean's logic says is impossible.

A function can load such a number, hand it on, put it in a new value, use one that's written in the program, and [calculate with it](#numbers-with-a-decimal-point).

**A `UInt16`, a `UInt32` or a letter in a value** takes two boxes or four, and the code goes through them one by one, because the instructions that we have here load and store one byte or eight. `fourBytes` puts them together again:

```lean
def fourBytes (a b c d : UInt8) : UInt32 := UInt32.ofNat (a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat)
```

- **Math:** fourBytes(a, b, c, d) = a + 2⁸ · b + 2¹⁶ · c + 2²⁴ · d
- **English:** the lowest byte comes first. In a register, that's three shifts and three times `|||`, and then the number stays there. An instruction that loads four bytes at once would be faster, and it'd be one more thing to compare with real chips.

A type can have a `@[computed_field]`, and Lean's own `Expr`, `Level` and `Name` do. Lean works that field out once, when it makes the value, and keeps it in the cell. So the cell has more in it than the constructor says, and the layout gets that too, in front of everything else:

```lean
theorem name_made (p : Name) (s : String) : made (Name.str p s) = .cell 1 [.inside 8 (Name.str p s).hash.toNat, .linked (made p), .linked (made s)] := rfl
```

- **Math:** for every name p and string s, the name p.s is a cell with constructor 1, the number hash(p.s) in eight boxes, a link to p and a link to s
- **English:** `hash` is Lean's own function. It ends in C code that Lean can't look into, and that's fine here: the claim only says that this number is the one in the cell. It's one more thing to trust about Lean, and [the list](../TRUST.md) says so.

Asking such a value for the field loads that number, however big the value is. A constructor without parts has no cell, so there the compiler works it out. That goes for `Name.anonymous.hash`, which is 1723. For the number that a `Level` keeps it takes C too, because Lean doesn't say how it gets the one for `Level.zero`.

To make a new value of such a type, the code works the field out first and puts it in the new cell with the rest. For Lean's own types that takes [some of Lean's C](#leans-own-names-and-expressions). If Lean runs anything else in the place of a constructor, with `implemented_by` or C code, `compile_def` doesn't look into such a value or make one, and it says why. A list of them is fine, and so is a structure with one in it.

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
      (reads : Reads words parts) (there : (L.bytes (w.setWidth bits) ⟨i, linkedTo words parts⟩).PartOf c) : Stands L c w (.cell i parts)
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

- **Math:** w stands for cell(i, p₁ … pₖ) in the piece c if there are words w₁ … wₖ where wⱼ stands for m in c for each pⱼ = linked(m), reads(q, wⱼ) = n for each pⱼ = special(q, n), and bytes(w, cell(i, p₁ … pₖ with these words)) ⊆ c. For array(m₁ … mₖ), the size in c says k, and link j in c is a wⱼ that stands for mⱼ. Bytes and text have the bytes themselves there. Every word stands for fn(P) and for other here. An At(v) is a piece c and a word w that stands for made(v) in it.
- **English:** the cell is there, and so is everything that it links to. Two values can share a cell, and the piece can be bigger than the value. A function gets the word, and may look at the piece.

A program uses one layout all the way through, and every claim says which one. The facts that the compiler uses about it are proved once for all layouts, and it asks a layout only where something gets loaded. So a layout costs nothing when a program runs. `Tests/Layouts.lean` has a tiny made-up one that's different wherever it can be: the constructor's number comes first, the parts follow with no gaps, and every number sits in the link. The same functions compile with it, on both kinds of chip, without a change anywhere else.

**What doesn't work yet:**

- Looking at an `Int`, a `Float32`, a function, or a type that depends on a number.
- A `Nat` in a value that's too big to go into the link. Functions that make values [work with those](#numbers-of-any-size), and ones that only look at them don't yet. So `use_compiled` says no to a type with a `Nat` in it, however deep it sits, because a normal Lean program could have a big one there. It's the same for an `Int`. It goes by the claim: a part that the claim says nothing about, like a function or a `Thunk`, can have any number in it.
- Lean's own functions on lists that call themselves, like `List.length`, and `for x in xs` with a list. Write a function that calls itself.
- Comparing two lists with `==`. Names out of a few can be compared.
- A function that calls itself and also calls another one whose stack depends on its input.
- Working something out where a lot of numbers wait for each other, like `a / (b / (c / (d / …)))` with nine of them. Each one waits in a register. What a function got before can go on the stack, and these can't yet. The error says so, and a small function of its own, marked `@[noinline]`, helps.

## Arrays and strings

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
`xs.getD i other` says in the code what the answer is if there's nothing. `xs[i]!` works too, and has [a part of its own](#when-something-is-missing).

This is what works so far:

- **Arrays:** `xs[i]`, `xs[i]?`, `xs[i]!`, `xs.getD`, `xs.size`, `xs.back?`, `for x in xs`, `for h : i in [0:xs.size]`, `foldl`, `any`, `all` and `contains`. There can be anything in them that a function can look at, like other arrays, and a type of your own can have an array in it, even one of that same type.
- **`ByteArray`:** `b[i]`, `b[i]?`, `b[i]!`, `b.size`, `for x in b` and `==`.
- **Strings:** `s.length` and `s.utf8ByteSize`, which are both only one load, `==`, and the bytes: `s.getUTF8Byte` and `for b in s.toUTF8`. And [the letters](#the-letters-of-a-string), with `p.get? s`, `s.front?` and the like.

`for x in xs` turns into a loop that counts, with `xs[i]` in the place of `x`. Lean has its own way to go through an array, and `for_in_array` in `Loop.lean` proves that it comes to the same. When two strings are compared, the code calls
`equalText` from `Same.lean`, which goes through both, one byte after the other. That's Lean too, with a proof that it answers right, where Lean's own programs use a piece of C.

**What doesn't work yet:** text that's written in a function that only looks, like in `s == "yes"`. In a function that makes a value, it works. Making [arrays](#making-and-changing-arrays) and [strings](#making-strings) has parts of its own, further down. Lean's own functions that go through a whole string, like `s.any`. Going through an array with something else than the functions
above, like `foldr`, and leaving a loop early with `return`.

## When something is missing

In Lean, `xs[i]!`, `xs.head!`, `x.get!`, `panic!`, `unreachable!` and `assert!` all carry on with a default. The machine code does the same:

```lean
def name (xs : Array String) (i : Nat) : String := "Happy " ++ xs[i]!

theorem missing (xs : Array String) (i : Nat) (h : xs.size ≤ i) : name xs i = "Happy " := by simp [name, h]

theorem name_compiled (xs : Array String) (i : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: .value v (made i) :: others)) :
    Makes linux name.code leanCounts desk (desk, w, v, P) (name xs i) others P (name.room xs i) 368
```

- **Math:** name(xs, i) = "Happy " followed by xsᵢ if i < |xs|, and "Happy " alone if not. The code comes back with name(xs, i) for every i, or with 0 if there wasn't enough room, and it needs at most 368 boxes of stack.
- **English:** to Lean's logic, `xs[i]!` is an ordinary function, and `missing` is an ordinary proof about it. So the claim is the same kind as for every other function, and there's nothing new to trust.

The default is the one that Lean has for that type: 0, `""`, `[]`, `#[]`, or what you said in your own `instance : Inhabited`. In `IO`, it's an error that you can catch.

**What the claim doesn't say:** when something is missing, a program from Lean's own compiler also prints a message, like `PANIC at …`. Our code prints nothing, and goes on without a word. Nothing in Lean's logic says that there's a message, so no claim can speak of one. If you want to notice it, use `xs[i]?` or an error.

Whether a project allows such answers is up to [the lint](Safe.md#when-something-goes-wrong), and not to the compiler. You get a warning where the function is written. If nobody could warn you there, like for one from Lean's library, it's at `compile_def`. With `weak.linter.panic.strict = true` in `lakefile.toml`, it's an error. LeanLean's own code has that on.

**What doesn't work yet:** a default that's a new value, like the `#[]` in `rows[i]![j]!`, in a function that only borrows `rows` with `@&`. Without the `@&`, it works.

## Making values and cleaning up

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

- **Math:** let P be a pool where everything is right, where w stands for the list xs, and where the others hold whatever they hold. Then the code always comes back, in 304 boxes of stack, with a word that stands for [⌊x / 2⌋ : x ∈ xs], or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than 64 · |xs| boxes that nobody had ever used.
- **English:** the answer is right, and nobody else's value changes. Not a byte of memory gets lost, and none is given back twice. There's no word like `clone` or `free` anywhere: `compile_def` puts all of that in. If nobody else has the list, it's changed in place, box by box, and takes no new memory. If somebody has it, or only its last half, then that part gets copied. When there's not enough memory, everything that the function had is cleaned up, and whoever called gets a 0.

**Who has what.** Many can have the same cell, so there can't be one permission for each cell. There's one for all of them together. The memory with all the cells in it is a *pool*, and every cell in there says how many have it. This is what it means that everything in a pool is right:

```lean
inductive Holder where
  | value (w : Word) (m : Made)
  | room (a : Word) (n : Nat)
  | note (s : Word)
  | store (S : List Made)
  | forGood (K : Word → Prop) (n : Nat)

def Fine (C : Counts L) (desk : Word) (c : Piece bits) (R : List Holder) : Prop :=
  ∃ M free lo hi, Good C desk c M free (R.flatMap Holder.rooms) lo hi (R.flatMap Holder.notes) ∧ Right L M (R.flatMap Holder.words) ∧ ∀ w m, .value w m ∈ R → Is L M w m
```

- **Math:** there are a set M of cells, some free cells, and a row of boxes that nobody has used yet, such that the bytes say just that, and every box of the pool is in exactly one of them. For every cell o in M that's counted, count(o) = |links to o| + |holders in R that have o| > 0. And for every (w, m) in R, w stands for m. At most one entry of R is a note, and then the note on the desk says that number. At most one is a store S, and then thing i of S is what's in reference number i. Without one, no cell is a reference. For every forGood(K, n) in R, all boxes of the pool lie in a row of n, and every cell in M that isn't counted is in K.
- **English:** `R` has an entry for everybody outside who has something: an argument, a variable, somebody who waits further up. If a cell is counted, then somebody has it. So a pool where a counted cell got lost, was given back twice, or has a count that's off by one isn't `Fine`, whatever anybody says. A cell can also say that it stays for good. Then nobody counts, as in Lean. That would be an easy way to lose one, so an entry can say which cells do that: with `.forGood K n` in `R`, only the ones in `K`. A new pool has none (`Fine.start`), and every pool has an entry like that that fits (`Fine.forGood`). Only a reference that leads to itself can still get lost, because it has a holder: itself. An entry can also be an empty cell that somebody has, or the note about how much of the stack is left, which only matters for functions that get other functions. Or it's what's in all the references.

And this is what a compiled function promises about it:

```lean
structure Gives (C : Counts L) (desk : Word) (y : Made) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 y :: R) ∧ b ≤ r.2.bytes.out.left desk + n
  none  : r.1 = 0 → Fine C desk r.2.bytes.out R ∧ b < n

def Makes (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (v : β) (others : List Holder) (P : Pool 64) (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool 64, Returns T code x r stack ∧ Gives C desk (MadeOf.made v) (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

def still (C : Counts L) (R : List Holder) (stack : Nat) : List Holder := R.filter fun
  | .forGood _ n => decide (n + 8 * (held R + stack + 1024) ≤ 8 * C.most)
  | _ => true
```

- **Math:** the code always comes back from x with some (w, P′). If w ≠ 0, then w stands for v in P′, everything there is right, and at most *room* boxes that nobody had used are used now. If w = 0, everything in P′ is right for the others alone, and there were fewer than *room* boxes that nobody had ever used to begin with. P′ has all the boxes of P. The others are the same as before, but without every forGood(K, n) for which n + 8 · (h + stack + 1024) > 8 · most. Here h is how many values they have, and for Lean's own counts, most is 2³¹ − 1.
- **English:** `Returns` is the same promise as for every other function, so the code is safe and touches nothing outside of the pool. `Gives` says who has what afterwards. `still` says who's still there: everybody who has a value, and whoever knows which cells stay for good. So the function can't get rid of a cell by saying that it stays for good, and nothing gets lost. There's one exception. If a cell gets more holders than a count can say, then it has to stay, in Lean's own runtime too. Each holder takes eight boxes somewhere. So in a pool with less than 16 GB, that can't happen. The claim is more careful than it would have to be, and takes 8 boxes off those 16 GB for each box of stack that the call may use. With 1 MB of stack that's 8 MB, and with 1 GB it's half of the 16 GB. In a larger one, everything else in the claim still holds, but it doesn't say any more which cells stay for good. `Gives` only counts the part of the pool that nobody has ever used, and not the cells that came back. The code looks for one of those first, but the claim doesn't promise that it helps. So in a program that has used up its new memory, the claim allows 0 for every function that needs any, also if everything is free again.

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
- **Many answers:** a copy like `{ s with depth := 5 }` takes each `Bool` from one cell to the next as the number that it is, and asks nothing. So the settings of a program can have as many of them as they like. In `Meta.withReducible k`, there are 17.

**A `match` that looks at more than a constructor.** A pattern can also have a letter or a number written in it, and it can keep a proof of what it found:

```lean
def placeOf (xs : Array Char) (i : Nat) : Option Nat :=
  if h : i < xs.size then
    match xs[i] with
    | 'z' => some 0
    | _   => some i
  else none

def firstTwo (xs : List Nat) : Nat := match h : xs.length with
  | 0     => 7
  | 1     => xs[0]
  | _ + 2 => xs[1]

compile_def placeOf
compile_def firstTwo
```

- **Math:** placeOf(xs, i) = none if i ≥ |xs|, 0 if xsᵢ = z, and else i. And firstTwo(xs) = 7 if |xs| = 0, x₀ if |xs| = 1, and else x₁
- **English:** Lean makes a function of its own from each `match`. For a letter, that one asks whether the two are the same, and carries what comes next over to the letter with a proof. Nothing of that proof is there when the program runs, so `compile_def` proves that the answer is the same without it, and goes on with a plain question. In `firstTwo`, `h` is what makes `xs[0]` and `xs[1]` allowed. It stays in the proofs, and the machine code only has the length.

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

- **Math:** bothOf(x, y) = error "zero" if x = 0 or y = 0, and else ok [[x], [y]]. For all x, y and every world, the code comes back from (x, y) with that, or with 0 if there were fewer than room(bothOf, x, y) boxes that nobody had ever used.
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
- **English:** one turn for each number. If there's a 0, the loop is over, and the array that it had so far is cleaned up. `LeanLean/Runtime/Core/RowWays.lean` proves that such a loop is a function that calls itself, for anything that a loop can run in.

A function in `IO` can also be a value. This makes a list of things to do, and nobody has done any of them yet:

```lean
def actions (n : Nat) : List (IO Nat) := [return n, return n + 1, throw (.userError "no")]

compile_def actions
```

- **Math:** actions(n) = [(world ↦ ok n), (world ↦ ok (n + 1)), (world ↦ error "no")]
- **English:** each thing to do is a new function that wants the world. Whoever does one calls it and hands over a word for the world. There's nothing in that word, but a call always hands over one word for each thing. What it means that a cell stands for such a function is the same as for any other: call it, and out comes what the function gives.

**How often something gets done** isn't in the claim. If a function gets something to do, its claim only says what the function answers:

```lean
def once (a : IO UInt64) : IO UInt64 := a
def twice (a : IO UInt64) : IO UInt64 := do let _ ← a; a

compile_def once
compile_def twice

theorem once_passes_for_twice (lib : Lib linux leanCounts) (a : IO UInt64) (world : Void IO.RealWorld) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made a) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    ∃ room, MakesAnywhere lib.on once.code leanCounts desk (desk, w, P) (twice a world) (.note spare :: others) P room (max 192 spare.toNat)
```

- **Math:** for every a and every world there's a number *room* such that the code of once always comes back with twice(a), or with 0 if fewer than *room* boxes in a row were free
- **English:** that's the claim about `twice`, and the code of `once` has it too. To Lean, `twice a` can end in another world than `once a`. But the world isn't there when the program runs, so the claim leaves it out. It can't tell once from twice, or which of two things came first.

Nothing that's proved is wrong because of that. The word for something to do promises to leave everything else as it was, what's in the references too, and `changes_nothing` in `Tests/X86/HowOften.lean` proves it. So these claims are for things to do that only work something out, like the ones in `actions`. One that really does something, like writing to a reference, can't keep the promise. If somebody hands one over anyway, the claim says nothing.

This is only so for functions that have nothing to do with a reference themselves, as far as anybody can see. One that gets a reference as well, or a state like in `StateRefT`, has [a claim that says more](#handing-over-code-that-has-a-state). There, once doesn't pass for twice.

**Values that nobody here can describe.** Some values have something in them that this project can't describe yet: a `Float32`, a `Thunk` or a `Task`. A function can still keep such a value, hand it on, or let go of it, as long as it doesn't look inside. That goes for a part of a value too:

```lean
structure Settings where
  deep  : Nat
  say   : String → IO Unit
  later : Thunk Nat
  extra : USize

structure Job where
  name  : String
  how   : Settings
  steps : List Nat

def Job.add (j : Job) (n : Nat) : Job := { j with steps := n :: j.steps }
compile_def Job.add

theorem job_add_compiled (lib : Lib linux leanCounts) (j : Job) (n : Nat) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made j) :: .value v (made n) :: others)) :
    MakesAnywhere lib.on Job.add.code leanCounts desk (desk, w, v, P) (j.add n) others P (Job.add.room j n) 256
```

- **Math:** add((name, how, steps), n) = (name, how, n :: steps), for every map lib.other that says what a `Thunk Nat` is made of
- **English:** `later` is something that only gets worked out when somebody asks, and nobody here says what that looks like in memory. `lib.other` stands for it, and the claim holds whatever it is. So the new job has the very same settings as the old one, and nothing in them got lost or was given back twice. Whoever has a real `Thunk` can say what it is.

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

- **Math:** let *enough* say that at the start, there are 64 · |xs| boxes that nobody has ever used. The code always comes back with a word for some r that orNothing(xs) can come to. That's [⌊x / 2⌋ : x ∈ xs], or [] if not *enough*. The others hold what they held, and no memory is lost.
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
- In `IO`: a claim that says how often something gets done that a function got, and in which order.
- In `IO`: a loop like `for h : i in [a:b]` that uses `h`. Ask for it inside of the loop, with `if h : i < b`.
- A `ByteArray`.
- A `match` on a value whose type has a number in it that the `match` finds out about, like a list that says in its type how long it is. It works if everything that the function has to keep goes to the stack, and that's how Lean's own `List.mergeSort` compiles.
- An argument that's a proof, like `h : i < xs.length`, or an answer that uses a question as a proof.
- Making a value on the way in a function that answers with a number.
- In a function on numbers: calling something whose stack depends on its input, again and again from a function that calls itself.
- Values that several threads share. Lean writes a count below 0 in those. A pool belongs to one thread, and a cell with such a count isn't `Fine`, so no claim is about it.
- Small code. A function brings along the code of everything that it needs, each part once. That's 3,489 bytes for `half`, and most of it cleans up.
- Joining free cells. A cell that comes back is used again for one of the same size, so memory that was in small cells doesn't become a big one again. And `room` only counts boxes that nobody has ever used, so with many free cells a function can need much less than it says. A claim that counts free cells too would say that a loop which gives back what it takes can go on forever. There isn't one yet.

## Making and changing arrays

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

- **Math:** let P be a pool where everything is right, where w stands for the array xs, and where the others hold whatever they hold. Then the code always comes back, in 528 boxes of stack, with a word that stands for sort(xs), or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than room(xs) boxes that nobody had ever used. And sort(xs) is a permutation of xs.
- **English:** it's the same promise as for lists, and the second theorem is ordinary math about an ordinary function. If nobody else has the array, every swap happens right where it is, with no new memory. If somebody has it, the first swap makes a copy, and the rest happens in there. So nobody ever sees their own array change.

`xs[i]` and `xs.swap i j` come with a proof that `i` and `j` are in range, and the machine doesn't ask again. Without a proof, say what should happen: `xs[i]?`, `xs.getD i v`, or `xs.setIfInBounds i v`, which leaves the array alone. `xs[i]!` gives [Lean's default](#when-something-is-missing).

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
- **Loops:** `for x in xs`, `for i in [a:b]` and `for i in [a:b:s]`, which goes up by `s`, also with `break`, `continue` and `return`.
- **All at once:** `map`, `mapIdx`, `zipIdx`, `filter`, `filterMap`, `foldl`, `foldr`, `any`, `all`, `++`, `reverse`, `extract`, `Array.replicate`, `Array.range`, `toList` and `List.toArray`.
- **What can be in there:** anything that a function can make, like other arrays, lists and types of your own. An array can also be a part of one of those.

Lean's own `map` or `reverse` is written with proofs in every step, and that's hard to turn into code. So for each of them there's a plain loop in `RowFill.lean`, with a proof that it's the same function. `compile_def` uses that proof, and nobody has to trust the loop:

```lean
theorem map_way (f : α → β) (xs : Array α) : Array.map f xs = mapOver f xs 0 #[]
```

- **Math:** (f(x₁), …, f(xₙ)) is what comes out when you start with the empty array and push f(x₁), then f(x₂), and so on.
- **English:** the loop is the same function as Lean's `map`. That also shows what isn't as good as it could be: `map` makes a second array, where Lean's own code puts the new things in the place of the old ones.

**What doesn't work yet:**

- Making a `ByteArray`.
- `room` for a loop counts every step as if it needed a new block, because it doesn't know who else has the array, or how much room there is. For `sort` that's far more than it ever takes. The answer is right either way, and the tests count what's really used.
- Asking for a proof in an argument, like `h : i < xs.size`. An `if h : …` inside of the function does the same.
- Putting one in the middle with `insertIdx`, `mapFinIdx`, where the function also gets the proof that the place is in range, and Lean's own `qsort`.

### Hash maps

Lean's own `Std.HashMap` and `Std.HashSet` compile as they are:

```lean
def putIn (m : Std.HashMap Nat Nat) (k v : Nat) : Std.HashMap Nat Nat := m.insert k v
def dropFrom (m : Std.HashMap Nat Nat) (k : Nat) : Std.HashMap Nat Nat := m.erase k
def timesSeen (xs : List Nat) : Std.HashMap Nat Nat := xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}

theorem putIn_compiled (wide : System.Platform.numBits = 64) (m : Std.HashMap Nat Nat) (k v : Nat) (desk mw kw vw : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value mw (made m) :: .value kw (made k) :: .value vw (made v) :: others)) :
    Makes linux putIn.code leanCounts desk (desk, mw, kw, vw, P) (m.insert k v) others P (putIn.room m k v) 816
```

- **Math:** numBits = 64 ⇒ for every map m and all k and v, the code always comes back with m\[k ↦ v\], or with 0 if there were fewer than room(m, k, v) boxes that nobody had ever used. It needs at most 816 boxes of stack.
- **English:** the map, the key and the value can be of any size. The key's place goes by [a `USize`](#numbers-as-wide-as-an-address), so the claim has in front that this has 64 bits.

A hash map has a row of lists, and each key belongs to one of them. If nobody else has the map, the code changes that one list where it is. For that it takes the list out first:

```lean
theorem insert_eq.{a, b} : @DHashMap.insert.{a, b} = @insert.{a, b}
```

- **Math:** Lean's insert = insert
- **English:** the second one is ours. It's the same function, and it hands the list over to a small one of its own before anything in the row changes. The way Lean writes it, the code would look at the row again later on. Then the old row would have to stay, and each change would copy all of it. In the same way, `replace` and `erase` for a list are loops here, so a longer list doesn't take more stack.

**What doesn't work yet:**

- Keys that aren't numbers. For a `String` or a `Name`, Lean works out the hash [in C](#leans-own-names-and-expressions).
- `room` for a loop like `timesSeen` counts far more than it ever takes, for the same reason as with arrays.

## Making strings

This is Lean's own way to put text together, and it compiles as it is:

```lean
def hello (name : String) : String := s!"Hello, {name}!"

compile_def hello

theorem hello_compiled (name : String) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made name) :: others)) :
    Makes linux hello.code leanCounts desk (desk, w, P) (hello name) others P (hello.room name) 368

theorem hello_is (name : String) : hello name = "Hello, " ++ name ++ "!"
```

- **Math:** let P be a pool where everything is right, and where w stands for the string name. Then the code always comes back, in 368 boxes of stack, with a word that stands for “Hello, ” · name · “!”, or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than room(name) boxes that nobody had ever used. Here s · t is t written behind s.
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

- A few of Lean's own functions that go through a whole string, like `s.toUpper` and `s.splitOn`. Most of them do, as [below](#leans-own-loops).
- Text of more than about 3,600 bytes in one piece, because it has to fit in a small block.
- Negative numbers and fractions as text.

### The letters of a string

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

### Lean's own loops

Lean has one way to go through a string, a range or a list: an iterator, which says each time what's next. Then `filter`, `take` and `zip` work for all of them:

```lean
def smallDivisors (n : Nat) : List Nat := (2...=n).iter.takeWhile (fun x => x * x ≤ n) |>.filter (· ∣ n) |>.toList

def pieces (s : String) : List String := (s.split ' ').toList.map (·.copy)
```

- **Math:** smallDivisors(n) = [x | x = 2, 3, …, n; x² ≤ n; x ∣ n], and pieces(s₁ · ␣ · … · ␣ · sₖ) = [s₁, …, sₖ] if there's no space ␣ in any sᵢ
- **English:** the divisors of `n` from 2 up to its square root, and the pieces of a text between its spaces.

Lean writes the loop for all iterators at once, and at that point nobody knows yet if it ends. So that loop asks an axiom whether there's a proof, and no machine can do that. The compiler has a loop of its own, for iterators that can say how many steps are left at most:

```lean
class OneByOne (σ β : Type) where
  step   : σ → IterStep σ β
  left   : σ → Nat
  yields : ∀ {s s' x}, step s = .yield s' x → left s' < left s
  skips  : ∀ {s s'}, step s = .skip s' → left s' < left s
```

- **Math:** a map step : σ → (σ × β) ∪ σ ∪ {done} and a map left : σ → ℕ, so that left(s′) < left(s) for each step from s to s′
- **English:** from where it is now, an iterator gives something and goes on, or only goes on, or it's done. `left` gets smaller each time, so it ends.

For each kind of iterator there's a proof that this loop does the same as Lean's. So the claim is about the function that you wrote, and it's as strong as any other: the code always comes back, with the answer that Lean says. `iter_way` in `LeanLean/Runtime/Core/IterWays.lean` is that proof for `for x in it do …`.

What's left for the machine is a plain loop. `map`, `filter`, `filterMap` and `takeWhile` go into the body of the loop that they're about. A loop over numbers counts, one over a string goes from byte to byte, and `s.contains`, `s.all` and `s.split` look for the next letter that fits. `s.startsWith t` goes through both texts at the same time. From the end of a string, all its letters go in an array first.

This works so far:

- **Ranges:** `a...b`, `a...=b`, `*...b` and their kind for `Nat`, with `for x in …`, `for h : x in …`, `.toList`, `.toArray` and `.iter`
- **Lists and arrays:** `xs.iter`, and `for x in xs[a...b]`
- **From one iterator to another:** `map`, `filter`, `filterMap`, `take`, `drop`, `takeWhile`, `dropWhile` and `zip`
- **What comes out:** `fold`, `toList`, `toArray`, `any`, `all`, `intercalateString` and `for`
- **Strings:** `for c in s`, `s.toList`, `s.foldl`, `s.chars`, `s.any`, `s.all`, `s.contains`, `s.split`, `s.isNat`, `s.toNat?`, `s.map`, `s.revChars`, and `copy` for a piece. What they look for is a letter or a function on letters. With a longer text, only `s.startsWith` works, and nothing that looks for it further on.

An iterator with no end, like `1...*`, doesn't work yet, not even with `take`. Neither does one over the places in a string, like `s.positions`.

### Functions that ask for a proof

A function can ask for something to be true, and then whoever calls it has to prove that:

```lean
def backFrom (xs : Array Nat) (i : Nat) (h : i ≤ xs.size) : List Nat := match i with
  | 0 => []
  | n + 1 => xs[n] :: backFrom xs n (by omega)

def addUp (xs ys : List Nat) (h : xs.length = ys.length) : List Nat := match xs, ys, h with
  | [], [], _ => []
  | x :: xs, y :: ys, h => (x + y) :: addUp xs ys (by simpa using h)

compile_def backFrom
compile_def addUp
```

- **Math:** backFrom(xs, i) = [xᵢ₋₁, …, x₀] for i ≤ |xs|, and addUp(xs, ys) = [x₁ + y₁, …, xₙ + yₙ] for |xs| = |ys|
- **English:** the first one gives everything before place `i`, from the back. The second one adds up two lists, item by item. Both are only for arguments that fit.

A proof isn't there when the program runs. It takes no register, and nobody looks at it. But the compiler does, and it saves work:

- **No question about the range:** `backFrom` reads `xs[n]` right away, because the proof says that there is an item `n`.
- **No code for what can't happen:** in `addUp`, one list can't be over before the other. The compiler proves that from `h`, so that case is just a way out that nobody ever takes.

A proof can also be a part of a value. A `Fin xs.length` is a number with a proof that it's a place in `xs`, and to the machine it's just the number. So this has no question in it either:

```lean
def itemAt (xs : List String) (i : Fin xs.length) : List String := [xs.get i]
```

- **Math:** itemAt(xs, i) = [xᵢ] for i ∈ {0, …, |xs| − 1}
- **English:** the type of `i` speaks of `xs`, the other argument. That's fine, also when one such function calls another.

In a structure, a proof can also be about another field. A `String.Slice` is a piece of a text: the text, two places in it, and the proofs that a letter starts at each of them:

```lean
def upToThere (s : String.Slice) (a b : s.Pos) : s.Subslice := if h : a ≤ b then s.subslice a b h else s.subslice b b (by simp)
```

- **Math:** upToThere(s, a, b) = (a, b) if a ≤ b, and (b, b) otherwise
- **English:** the part of `s` from `a` up to `b`, or nothing if `b` comes first. What's in memory is only the two places. `h` goes into the answer as a proof, so the machine code has nothing of it.

The claim about the compiled function asks for the same proof, so it says nothing about arguments that don't fit. Lean makes sure that nobody calls the function with those. Somebody who calls the machine code from C has to make sure of it themselves.

### Deciding a question

`if a = b` works for numbers, because a chip can compare those. For a type of your own, somebody has to say how to find out. Lean writes that function when you ask for it, and it gives a `Decidable (a = b)`: yes or no, with the proof.

```lean
inductive Chain where
  | stop
  | link (n : Nat) (more : Chain)
  deriving DecidableEq

def oneIfSame (a b : Chain) (xs : List Nat) : List Nat := if a = b then 1 :: xs else xs

compile_def instDecidableEqChain.decEq
compile_def oneIfSame
```

- **Math:** oneIfSame(a, b, xs) = [1, x₁, …, xₙ] if a = b, and xs otherwise
- **English:** `Chain` is a type of our own, and `instDecidableEqChain.decEq` is what Lean wrote for it. It calls itself, so it's compiled first. If one doesn't call itself, that isn't needed.

When the program runs, the proof isn't there, and what's left is a `Bool`. So the code is for `f.decided`, or for `f.arm.decided` with `for arm` behind it:

```lean
def nothingIn (xs : @& List UInt64) : Decidable (xs = []) := inferInstance

compile_def nothingIn
```

- **Math:** nothingIn.decided(xs) = 1 if xs = [], and 0 otherwise
- **English:** the claim is about `nothingIn.decided`, which is `true` where `nothingIn` has a proof that the list is empty, and `false` where it has one that it isn't.

The compiler goes through the function the way it's written, and leaves out every proof in it. This works for `if`, `a == b`, `decide`, and for `∧`, `∨` and `¬` of such questions. For two lists, a function that makes values gets one of its own that compares only those. A function that only looks can't do that yet.

### Functions that answer with a way to do something

Lean's own code is full of functions that give back a default value, a way to order things, or a place to go on from in a list. In Lean, each of those is a structure, and what's in it decides what it is when the program runs.

**One thing in it:** then it's that thing, with nothing around it.

```lean
def startWith (n : Nat) : Inhabited (List Nat) := ⟨[n, n]⟩
def through (xs : List Nat) : Std.Iter (α := Std.Iterators.Types.ListIterator Nat) Nat := xs.iter
def oneMore (x : UInt64) : Inhabited UInt64 := ⟨x.wrappingAdd 1⟩

compile_def startWith
compile_def through
compile_def oneMore

theorem startWith_compiled (n : Nat) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) :
    Makes linux startWith.code leanCounts desk (desk, w, P) (startWith n) others P 48 192

theorem oneMore_compiled (x : UInt64) : Returns linux oneMore.code x (oneMore x)
```

- **Math:** startWith(n) = \[n, n\], through(xs) = xs and oneMore(x) = (x + 1) mod 2⁶⁴
- **English:** `Inhabited` holds a default value. The first function gives back a list and the last one a number in a register, just as if they said `List Nat` and `UInt64`. An iterator over a list remembers what's still to come, and that's a list too. So `through` has nothing to do.

**A function in it:** then the program [makes a new function](#functions-that-make-a-function).

```lean
def hashFrom (k : UInt64) : Hashable UInt64 := ⟨fun x => x ^^^ k⟩

compile_def hashFrom
```

- **Math:** hashFrom(k) = (x ↦ x ⊕ k)
- **English:** a way to turn a number into a hash. The new function remembers `k`, and whoever has it can call it. It's the same for a way to compare two values, to add them or to put one behind the other.

**Only something that's true:** then nothing is left of it.

```lean
def farBelow (k : Nat) : LT Nat := ⟨fun a b => a + k < b⟩

compile_def farBelow

theorem order_is_nothing (i : LT Nat) : made i = .cell 0 []
```

- **Math:** made(i) = cell(0), for every way i to order numbers
- **English:** `farBelow` says what `<` means, and no program ever asks that. Lean's own programs hand over a word that says "constructor 0", so the machine code gives that word. The claim promises no more: it's the same for every order.

Somebody's own `LT Nat` or `Add Nat` can be around while the compiler writes a claim. It pays no attention to them, so in a claim `<` and `+` always mean what they mean for everybody.

## Numbers of any size

A `Nat` in Lean has no limit, and in a function that makes values it has none here either:

```lean
def add (xs : List Nat) (k : Nat) : List Nat := xs.map (· + k)

def factorials (n k m : Nat) : List Nat := match n with | 0 => [] | n + 1 => m :: factorials n (k + 1) (m * k)

theorem add_compiled (xs : List Nat) (k : Nat) (desk v w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value v (made xs) :: .value w (made k) :: others)) :
    Makes linux add.code leanCounts desk (desk, v, w, P) (add xs k) others P (add.room xs k) 544

theorem add_small (xs : List Nat) (k : Nat) (small : ∀ x ∈ xs, x + k < 2 ^ 63) : add.room xs k = 48 * xs.length
```

- **Math:** let P be a pool where everything is right, where v stands for the list xs and w for the number k. Then the code always comes back, in 544 boxes of stack, with a word that stands for [x + k : x ∈ xs], or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than room(xs, k) boxes that nobody had ever used. If x + k < 2⁶³ for all x ∈ xs, then room(xs, k) = 48 · |xs|.
- **English:** there's no condition on how large a number is. The answer is right for all of them, and a function that only meets small numbers needs no more new memory than before.

**What a number looks like.** Up to 2⁶³ − 1 it goes in the link itself, as before. From 2⁶³ on it has a block of its own, which is counted, shared and cleaned up like every other one:

```lean
def wordsNat : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * wordsNat ws
```

- **Math:** nat(w₀, w₁, …) = w₀ + 2⁶⁴ · w₁ + 2¹²⁸ · w₂ + …
- **English:** the block has the number's digits, where each digit is a whole word and the lowest one comes first. In front of them it says how many there are, how many there's room for, and where they start. The last one is never 0, and a number that would fit in a link is never in a block. So each number looks one way only.

That's how Lean's own runtime keeps them: it uses the library GMP, and `leanCounts` says the same about the kind of block, the room, the size, the sign, and where to find the digits. We could have picked something simpler for a pool of our own. But compiled code and Lean are supposed to hand each other values later, and this way each can read the other's numbers without a copy. It costs 8 boxes for each number, for the address of the digits.

Two things are still different, so neither may give back a number of the other one yet. In Lean's own blocks the address leads to a second block, and here it always leads right behind itself. And in front, Lean writes that the block has 24 boxes, where ours has a 0.

**How it works out something.** `+`, `-`, `*`, `/` and `%` are each a function that belongs to the pool, like the ones for arrays, compiled and proved once in `Pool/Code.lean`. It first looks at the two words. If both numbers are small and so is the answer, that's a few instructions and no memory. Otherwise it makes a new block, goes through the words, gives back the rest, and lets go of the numbers that it got. Multiplying goes through all pairs of words, the way everybody learns it in school. Dividing goes bit by bit, in one block that has both answers in it at the end. There are quicker ways for both, and their proofs are longer. A power multiplies `n` by itself, then that by itself, and so on, so `n ^ k` takes about as many multiplications as `k` has bits, or twice that. `n >>> k` first compares `n` with 2⁶², 2¹²⁴, 2²⁴⁸, and so on, and stops when `n` is smaller. Then nothing is left of it. So it only makes 2ᵏ if that isn't much longer than `n`, and `1 >>> 1000000` is quick and takes no memory. `n.testBit k` does the same. `toString n` divides once for every 18 digits, so it's slow for a very large number: twice as many digits take about eight times as long. `&&&`, `|||` and `^^^` go word by word.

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

### Numbers whose width is an argument

A `BitVec 64` fits in a register. In a function on `BitVec w`, nobody knows how large `w` is until the function runs, so there the number can have any size:

```lean
def wideSum (w : Nat) (x y : BitVec w) : BitVec w := x + y
def ones (w : Nat) (x : BitVec w) : BitVec w := x.cpop
def clockTimes (n : Nat) (a b : Fin n) : Fin n := a * b

compile_def wideSum

theorem wideSum_compiled (w : Nat) (x y : BitVec w) (desk a b c : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value a (made w) :: .value b (made x) :: .value c (made y) :: others)) :
    Makes linux wideSum.code leanCounts desk (desk, a, b, c, P) (x + y) others P (wideSum.room w x y) 688
```

- **Math:** wideSum(w, x, y) = (x + y) mod 2ʷ, for every w and all x, y < 2ʷ. ones(x) is how many bits of x are 1, and clockTimes(n, a, b) = (a · b) mod n, for a, b < n.
- **English:** the machine code adds the two numbers, works out 2ʷ, and keeps what's left over. The claim holds for every width, and there's no condition on how large it is.

In memory, such a number is only the number:

```lean
theorem wide_is_nat (w : Nat) (x : BitVec w) : made x = made x.toNat
theorem below_is_nat (n : Nat) (i : Fin n) : made i = made i.val
```

- **Math:** made(x) = made(nat(x)), and made(i) = made(nat(i)) for i < n
- **English:** that it's below 2ʷ, or below n, is a proof, and proofs aren't there when the program runs. Lean's own runtime keeps these numbers the same way.

If a width is only in the type of something else, the function lets go of it as soon as nothing works with it any more.

**What doesn't work yet:** a function that goes through the width itself, like `BitVec.reverse`, which takes one bit off and calls itself with a smaller `w`. A structure that has numbers of such a width in it, like the one that `BitVec` divides with bit by bit. And one that puts a lot of steps on `BitVec`s in a row, like dividing with a sign, gets very long, because each step is written out where it's used.

### Which way a function goes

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

- **Math:** the first one says that for all n with n < 2⁶⁴ and 2n < 2⁶⁴, calling the code with n always comes back with 2n. The second one says that for all n, in a pool where w stands for n, the code comes back with a word that stands for 2n, or with 0 if there were fewer than room(n) boxes that nobody had ever used.
- **English:** both are proved to give what the same Lean function gives. So they can't disagree, whoever picks one of them. The first one is 7 bytes and takes about a nanosecond. The second one is 5,853 bytes, takes about 7 for a small number, and has no limit.

If a function doesn't fit in registers at all, `compile_def` goes through a pool on its own. That's so for two kinds:

- **A number that may not fit,** like in `n * m > 1000`, or in `factorialBy n (p * (n + 1))`, where it gets larger each time around. This is only for a function that gets or gives a `Nat`.
- **A value that the function keeps,** like in `def isThere (x : Nat) (xs : List Nat) : Bool`. Somebody has to clean that up. With `@&` in front of the type the function only looks, and then the code is small again.

If neither way works, the error is the one from the first way. For a function that keeps a value, it says how to only look.

## Numbers below 0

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

- **Math:** let P be a pool where everything is right, where w stands for the point p = (x, y). Then the code always comes back, in 336 boxes of stack, with a word that stands for (−y, x), or with 0. After that, everything in the pool is right again, and the others hold just what they held. 0 only comes if there were fewer than room(p) boxes that nobody had ever used. If −2³¹ < y < 2³¹, then room(p) = 24.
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

That's how Lean's own runtime does it on a computer with 64 bits: GMP keeps the sign in the size, and `leanCounts` says the same. From 2⁶³ on, `n : Nat` and `(n : Int)` are even the same block. Between 2³¹ and 2⁶³ they aren't: there a `Nat` still fits in a word, and an `Int` doesn't.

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

**What a claim says.** The same as for a large `Nat`: for all inputs, the right answer or "out of memory", and the second one only if there were fewer than `f.room` boxes that nobody had ever used. As long as every number stays between −2³¹ and 2³¹ − 1, the numbers themselves need no room at all.

This is what works so far, in functions that make values:

- **Working out:** `i + j`, `i - j`, `i * j`, `-i`, `i / j`, `i % j`, `i.natAbs`, `i.toNat`, `min`, `max`, and `(n : Int)` for a `Nat`
- **Asking:** `<`, `≤`, `=`, `≠` and `==`, and `match i with | .ofNat n => … | .negSucc n => …`
- **Large numbers in the program**, like `-18446744073709551616`
- **Keeping them:** in lists, arrays, trees and structures of your own

**What doesn't work yet:**

- Functions that answer with a number and only look at values, so ones that get an `Int` with `@&`. They don't know what an `Int` looks like. Without the mark it works, and then the function cleans the value up.
- Powers, bits and `toString`.
- Short code. `intAdd` has 8,773 bytes, with everything that it needs. With two small numbers only a small part of that runs.

## Functions that get a function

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

- **Math:** for every function f and every s < 2³¹: if w stands for f and v for xs in a pool P where everything is right, and the note on the desk says s, then the code always comes back with a word that stands for f(f(xs)), or with 0. It needs max(192, s) boxes of stack. 0 only comes if s < 1280, or if there were fewer than room(f, xs, s − 256) + room(f, f(xs), s − 256) boxes that nobody had ever used.
- **English:** it's the same promise as for every other function that makes values, and it holds for any `f` that anybody could hand over. Nobody has to know which one. `twice` lets `f` be shared or lets go of it, like any other value.

**What it means that a word stands for a function.** For a number or a list, that's a question about the bytes in a cell. For a function it can't be, because nobody can look at code and see which function it is. So here a word comes with a promise:

```lean
def Lib.Stands {T : Target 64} {C : Counts L} (lib : Lib T C) {α β : Type} [MadeOf α] [MadeOf β] (f : α → β) (M : List Obj) (w : Word) : Prop :=
  ∃ (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte), Is L M w (.cell i (.linked (.nat a.toNat) :: ps)) ∧ L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    ∀ (desk : Word) (x : α) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f x)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room f x spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a
```

- **Math:** w stands for f if it leads to a cell whose first link is a number a that fits in a link, there's code at a, and for every x, every s with 1024 ≤ s < 2³¹ and every pool where v stands for x and the note says s, that code always comes back from (w, v) with a word for f(x), in s boxes of stack and room(f, x, s) boxes of new memory, or with 0
- **English:** the word leads to an ordinary cell. The first thing in it is the address of some code, and behind that is whatever the function remembers, like the 3 in `(· + 3)`. The code gets that cell and the argument. What it promises is what `compile_def` proves for any function that makes values, so nothing new has to be trusted. Copying, sharing and cleaning up a function is what it is for every other cell.

**What it costs to call one** isn't something that the caller can know. For the stack, there's a note at the end of the pool's desk that says how much of it is left for functions that somebody handed over. Before such a call, the caller looks at it. If there's enough, it takes 256 boxes off for itself, and puts them back afterwards. If there isn't, it gives up with 0, as if there was no memory. So a function that calls itself too often through other functions ends in an error and not in a crash. For new memory, the claim has a name, `lib.room f x s`:

```lean
class Lib (T : outParam (Target 64)) {L : outParam Layout} (C : outParam (Counts L)) where
  text : List Byte
  base : Word
  room : ∀ {α β : Type}, (α → β) → α → Word → Nat
  other : ∀ {α : Type}, α → Made
  roomOn : ∀ {σ β : Type}, Made → Doing σ β → Store → Word → Nat := fun _ _ _ _ => 2 ^ 64
```

- **Math:** a row of bytes and where it is, and a number room(f, x, s) for every function f, every x and every s, and what each x is made of that nobody here can describe. And a number roomOn(x, t, S, s) for a function that works with references: x is what it gets, t is what it does, and S is what's in the references.
- **English:** `text` is the code of all the functions that get handed around, in one row somewhere in memory. A claim holds for any such text. `room` only exists in proofs, and no program looks at it. Whoever puts a whole program together knows all of its functions, and can say what it is, or that it's 2⁶⁴, which says nothing. `other` is for [values that nobody here can describe](#making-values-and-cleaning-up), and a claim holds for every `other`. The note is `Holder.note` from above, one box of memory that nothing else in the pool ever writes to, and that's proved.

Here nothing is left open. The code of `inFront` is the only text, and `(x :: ·)` is a cell with its address and `x`:

```lean
theorem twice_in_front (base : Word) (low : base.toNat < 2 ^ 63) (x : UInt64) (xs : List UInt64) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made ((base.toNat, x, none) : Remembers)) :: .value v (made xs) :: .note 1280 :: others)) :
    MakesAnywhere (linux.with base inFront.code) twice.code leanCounts desk (desk, w, v, P) (x :: x :: xs) (.note 1280 :: others) P 48 1280
```

- **Math:** if base < 2⁶³, w stands for (base, x, none) and v for xs, the note says 1280, and the code of `inFront` is at base, then the code of `twice` always comes back with x :: x :: xs, in 1280 boxes of stack, or with 0 if there were fewer than 48 boxes that nobody had ever used
- **English:** `twice` was compiled without knowing about `inFront`, and the two together still have a proof with no gap in it. The tests also do this on real chips, with four functions to hand over, and with ones that another function has made there.

**Coming by twice.** `Returns` watches the chip until it's back at the caller. With functions that get handed around, that isn't enough: `f` can call `g`, and `g` can call `f` again, so the chip can come by at the caller's address in the middle of it. So these claims are about the whole way from the call to the end:

```lean
structure Comes (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  works : Compile.Works T code x y stack False
  fits  : T.Fits (Passed.words bits x).length
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y

theorem Comes.returns {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat} (h : Comes T code x y stack) (none_ : T.text = [])
    (accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length := by exact trivial) : Returns T code x y stack
```

- **Math:** there's a way s → … → t from the call to the end where every step keeps to what was handed over or lent, with everything else as in `Returns`. If there's no text, and the computer accepts the code, Comes(code, x, y, n) ⇒ Returns(code, x, y, n).
- **English:** the promise is the same one, said about the way and not about the first time that the chip is back. `MakesAnywhere` is `Makes` with this in the place of `Returns`.

**How a function lies in memory.** It's a cell like the one for a pair, and not the special kind that Lean's own runtime has for functions. Lean's runtime could count and free ours, but neither side could call the other's anyway: our code gets the pool and can say that there's no room, and Lean's knows neither. So the simpler one it is, until both sides take their memory from the same place.

**What doesn't work yet:**

- A function argument in a function in `New`, or in one that calls C.
- With two arguments, `f x y` is two calls: `f x` gives a function, and that one gets `y`.
- If the function that it gets is something to do in `IO`, and there's no reference in sight, the claim is only about the answer, and [not about how often it gets done](#making-values-and-cleaning-up). With a reference, it's about [what's in there afterwards](#handing-over-code-that-has-a-state) too.

## Functions that make a function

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

- **Math:** let ks be a list of n numbers with 64n + 240 < 2³¹. If w stands for ks in a pool where everything is right, and the code of `fun x => x + k` lies in the text and ends at home, then the code always comes back from (w, home) with a word that stands for [x ↦ x + k : k ∈ ks], or with 0 if there were fewer than room(ks) boxes that nobody had ever used. It needs 64n + 240 boxes of stack.
- **English:** you get a real list of real functions, and each remembers its own `k`. What a word for one of them promises is the same as [above](#functions-that-get-a-function), so whoever can call a function can call these.

**How it's done.** `compile_def` turns `fun x => x + k` into a function of its own. It gets the new cell and `x`, and it finds `k` in the cell:

```lean
def closure {E α β : Type} (f : Nat × E → Held α → β) (c : Nat × E) : α → β := fun x => f c ⟨x⟩

structure Lib.Kept {T : Target 64} {C : Counts L} (lib : Lib T C) {E α β : Type} [MadeOf E] [MadeOf α] [MadeOf β] (code : List Byte) (f : Nat × E → Held α → β) (a : Word) : Prop where
  there : lib.on.Has code a
  small : L.nat.of a.toNat < 2 ^ 64
  keeps : ∀ (e : E) (desk : Word) (x : α) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .note spare :: others) →
    ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f (a.toNat, e) ⟨x⟩)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room (closure f (a.toNat, e)) x spare) r ∧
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
    MakesAnywhere (linux.with base shiftEach.making.block) shiftEach.code leanCounts desk (desk, x, w, base + 2203, P) (ks.map x.wrappingAdd) (.note s :: others) P (104 * ks.length) s.toNat
```

- **Math:** let base < 2⁶³, n = |ks| and 1536 + 256n ≤ s < 2³¹. If w stands for ks and the note says s, then with the code of the new function at base, the code always comes back from (x, w) with [(x + k) mod 2⁶⁴ : k ∈ ks], or with 0 if there were fewer than 104n boxes that nobody had ever used. It needs s boxes of stack.
- **English:** the two pieces of code are all that there is, and nothing in the claim is unknown any more. The 104 boxes for each number are 48 for the function and its place in the first list, and 56 for the answer and its place in the second.

**However deep it goes.** Whoever calls an unknown function can't know how much of the stack that needs. So a new function looks at the note itself before it calls itself in the middle, like for each item of a list or each part of a tree, and so does everything that it calls. If too little is left, that's the same error as for no memory. A function like `doubled` can have two versions of its code that way: this one for new functions, and the one without the note, whose claim says how much stack it needs.

**Two arguments** are two functions: `fun x y => x + y + k` gets `x` and gives back a new function that remembers `x` and `k`. So giving a function only some of its arguments works too, and so do `f ∘ g` and `flip f`.

**No new one if it's clear which one it is.** In `xs.map fun x => x + k`, the compiler knows the function, and puts it right into the loop. There's no cell and no call.

**What doesn't work yet:**

- It can only remember values and numbers, not blocks of memory or proofs.
- Making one in a function in `New`.
- One that compares two letters.
- The list of costs says how big the code of the function itself is, and not yet how big the row with the code of its new functions is.

## Functions that work with references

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
    MakesOn linux push.code leanCounts desk (desk, w, v, P) (ST.Out.mk answer world : ST.Out IO.RealWorld Unit) S' (push.does r x) S others P (push.room r x S world) 208

theorem push_says (is : S.get? r = some xs) : (push.does r x).on S = some ((), S.put r (x :: xs))

theorem push_room (is : S.get? r = some xs) (world : Void IO.RealWorld) : push.room r x S world = 24
```

- **Math:** if push(r, x) leads from S to S', then the code always comes back, and S' is what's in the references then. Or it comes back with 0, but only if there were fewer than room(push, r, x, S) boxes that nobody had ever used. If S(r) = xs, then S' = S[r ↦ x :: xs] and room(push, r, x, S) = 24.
- **English:** `h` says that all the references in the store are in memory that only this function may touch. So the claim says nothing about a reference that another thread can get to, because somebody else could write in between. `push.room` says how much room is enough. That can depend on what's in the references, so it gets the store too. Here it's always one new cell.

**When there isn't enough room.** Then the code comes back with 0, and everything is cleaned up. What it had written until then stays written, just as with any other error. `first n` is the first `n` steps of a function, and `Stops` says that `T` is what's in the references after some of them, by the same four rules:

```lean
def Stops (t : Doing σ α) (S T : Store) : Prop := ∃ n, (t.first n).on S = some ((), T)

theorem Stops.get? {t : Doing σ α} {S T : Store} (h : t.Stops S T) {τ : Type} [MadeOf β] {r : ST.Ref τ β} {x : β} (is : S.get? r = some x) : ∃ x', T.get? r = some x'

theorem push_stops {T : Store} (is : S.get? r = some xs) (h : (push.does r x).Stops S T) : T = S ∨ T = S.put r (x :: xs)
```

- **Math:** T is what's in the references after some of the steps of t if on(first(n, t), S) = ((), T) for some n. Then every reference in S has something in T too, of the same type. For push(r, x) with S(r) = xs, T is S or S[r ↦ x :: xs].
- **English:** so whoever gets the 0 can go on with the references. Code that writes something else in them before it gives up breaks the promise, and so does code that gives up when there's enough room. `Tests/X86/RefCheats.lean` has one of each, with a proof.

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

**In `CoreM` and `MetaM`.** Most of Lean's own code runs in one of these two. They get their settings and a reference with their state, and their errors aren't the ones of `IO`. So whenever a step of `IO` runs in there, Lean turns its error into one of the other kind:

```lean
def ask (r : IO.Ref Nat) : CoreM Nat := r.get

def takeInCore (r : IO.Ref (List Nat)) : CoreM Nat := do
  let ref := (← read).ref
  (takeOut r).toEIO fun _ => Exception.error ref (.ofFormatWithInfos ⟨.text "there's nothing left", {}⟩)

compile_def takeInCore
```

- **Math:** ask(r) = S(r). And takeInCore(r) takes x out of S(r) = x :: xs and answers x. If S(r) = [], it stops with an error.
- **English:** `takeOut` is in `IO`, and it stops with “empty” if there's nothing in the list. In `CoreM` that becomes a message, with the place in the file that Lean is at. Reading a reference never goes wrong, but `ask` still goes this way: Lean writes every step of `IO` like that.

In the list of steps, that's `either`: one way to go on after an answer, and one after an error. What comes then can have another kind of error, or none at all. `IO.toEIO`, `EIO.toBaseIO`, `catchExceptions` and `finally` are the same thing.

```lean
def either (t : Doing σ (Except ε α)) (f : α → Doing σ β) (h : ε → Doing σ β) : Doing σ β := t.bind fun
  | .ok a => f a
  | .error e => h e

theorem takeInCore_empty (is : S.get? r = some []) : (takeInCore.does r context state).on S = some (.error (nothingLeft context), S)

theorem ask_compiled (lib : Lib linux leanCounts) (r : IO.Ref Nat) (n : Nat) (is : S.get? r = some n) (world : Void IO.RealWorld) (desk u v w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value u (MadeOf.made r) :: .value v (MadeOf.made context) :: .value w (MadeOf.made state) :: .store S.made :: others)) :
    MakesOnAnywhere lib.on ask.code leanCounts desk (desk, u, v, w, P) (EST.Out.ok n world : EST.Out Lean.Exception IO.RealWorld Nat) S (ask.does r context state) S others P 16 208
```

- **Math:** either(t, f, h) goes on with f(a) if t answers a, and with h(e) if t stops with the error e. If S(r) = [], then takeInCore(r) stops with the error nothingLeft, and S stays as it is. And if S(r) = n, then the code always comes back with n, or with 0 if there were fewer than 16 boxes that nobody had ever used.
- **English:** `either` is made of the steps that were there already, so there's no fifth rule. The settings of `CoreM` have things in them that [nobody here can describe](#making-values-and-cleaning-up), so the claim is for any `lib`. `MakesOnAnywhere` is to `MakesOn` what `MakesAnywhere` is to `Makes`.

No memory gets lost here either, but for one case that's the same in Lean's own runtime: a reference that leads to itself, through something that's in it. Its count never gets to 0, so nobody cleans it up. It still has a holder, so the claim doesn't rule that out. In a function whose claim has no store, there can't be a reference that nobody knows of.

### Handing over code that has a state

Lean's own code does this all the time: a function gets another one, and that one reads and changes the same state.

```lean
def feed (f : Nat → BaseIO Nat) (r : IO.Ref Nat) : BaseIO Nat := do
  let n ← r.get
  f n

compile_def feed

theorem feed_does : feed.does f r = .read r fun n => f n
```

- **Math:** feed.does(f, r) = read(r, n ↦ f(n))
- **English:** it reads the number that's in `r`, and hands it to `f`. In the list of steps, `f n` is a list of steps too: whatever `f` does with `n`. `feed.does_is` is the proof that this is `feed`, for every `f` in `BaseIO` that does those steps.

So the four rules say what comes of it, and there's no fifth one for `f`. The claim is the one that every function with references has:

```lean
theorem feed_compiled (lib : Lib linux leanCounts) (world : Void IO.RealWorld) (desk w v spare : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made f) :: .value v (made r) :: .store S.made :: .note spare :: others)) (does : (feed.does f r).on S = some (y, S')) (small : spare.toNat < 2 ^ 31) :
    MakesOnAnywhere lib.on feed.code leanCounts desk (desk, w, v, P) (ST.Out.mk y world : ST.Out IO.RealWorld Nat) S' (feed.does f r) S (.note spare :: others) P (feed.room lib f r S world spare) (max 208 spare.toNat)

theorem feed_says (is : S.get? r = some n) (h : (f n).on S = some (y, S')) : (feed.does f r).on S = some (y, S')
```

- **Math:** let w stand for f and v for r, and let the note say s < 2³¹. If the steps of feed(f, r) lead from S to S′ with the answer y, then the code always comes back with y, and S′ is what's in the references then. Or it comes back with 0, but only if there were fewer than room(feed, f, r, S, s) boxes that nobody had ever used. If S(r) = n and f(n) leads from S to S′ with y, then so does feed(f, r).
- **English:** it holds for any `f` that anybody could hand over, and what `f` writes is a part of the claim. Nobody has to know which one it is.

**What a word for such a function promises.** It's `Lib.Stands` from [above](#functions-that-get-a-function), with the claim about references in the place of the one about values:

```lean
def Lib.StandsOn {T : Target 64} {C : Counts L} (lib : Lib T C) {α : Type u} {σ β : Type} [MadeOf α] [MadeOf β] (F : α → Doing σ β) (M : List Obj) (w : Word) : Prop :=
  ∃ (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte), Is L M w (.cell i (.linked (.nat a.toNat) :: ps)) ∧ L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    ∀ (desk : Word) (x : α) (y : β) (S S' : Store) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → (F x).on S = some (y, S') →
      Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .store S.made :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧
        GivesOn C desk (made y) S'.made ((F x).Stops S) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.roomOn (made x) (F x) S spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a
```

- **Math:** w stands for F if it leads to a cell whose first link is a number a that fits in a link, there's code at a, and for every x, every s with 1024 ≤ s < 2³¹, and all S, S′ and y where F(x) leads from S to S′ with y: from (w, v), where v stands for x, S is in the references and the note says s, that code always comes back with a word for y, and S′ is in the references then. Or it comes back with 0, and then T is in the references for some T with Stops(F(x), S, T), and there were fewer than roomOn(x, F(x), S, s) boxes that nobody had ever used.
- **English:** `F x` is the list of steps for `x`, like `feed.does f r`. The cell is the same as for any other function: the address of the code, and behind that whatever it remembers, like a reference. The promise is what `compile_def` proves for any function with references, so nothing new has to be trusted. A function with several arguments gets them as one, as a pair. If it can stop with an error, it gives back an `Except`, and the caller makes the kind of answer from it that Lean wants.

Here nothing is left open. `bump` is put together by hand, and it remembers a reference:

```lean
def bump (c : Remembers Nat) (x : Nat) : BaseIO Nat := do
  let old ← c.2.1.get
  c.2.1.set (old + x)
  return old

theorem feed_bump (base : Word) (low : base.toNat < 2 ^ 63) (is : S.get? r = some n) (world : Void IO.RealWorld) (desk w v : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made ((base.toNat, r, none) : Remembers Nat)) :: .value v (made r) :: .store S.made :: .note 1280 :: others)) :
    MakesOnAnywhere (linux.with base bump.code) feed.code leanCounts desk (desk, w, v, P) (ST.Out.mk n world : ST.Out IO.RealWorld Nat) (S.put r (n + n)) (feed.does (bump.does (base.toNat, r, none)) r) S (.note 1280 :: others) P (2 ^ 64) 1280
```

- **Math:** say base < 2⁶³, the code of `bump` is at base, w stands for (base, r, none) and v for r, S(r) = n, and the note says 1280. Then the code of `feed` always comes back from (w, v) with n, and then S[r ↦ n + n] is what's in the references. Or it comes back with 0. It needs 1280 boxes of stack.
- **English:** `feed` only reads the reference. Still there's twice as much in it afterwards, because `bump` has the same one, and the claim says so. This one doesn't say how much memory is enough: 2⁶⁴ boxes is more than there are.

**Code that leaves something out has no claim.** `again` does something twice. `skip` never does it, and `justOnce` does it once. Both are in `Tests/X86/RefCheats.lean`, with the proof that neither can pass for `again`:

```lean
def again (a : StateRefT (List Nat) BaseIO Unit) : StateRefT (List Nat) BaseIO Unit := do a; a

theorem once_breaks_it (call : Enters lib.on justOnce.code place back (desk, w, v, P) s (max 208 spare.toNat)) (far : ¬ (row place justOnce.code.length back ∨ lib.on.Runs back)) (small : spare.toNat < 2 ^ 31)
    (h : Fine leanCounts desk P.bytes.out (.value w (made a) :: .value v (made r) :: .store S.made :: .note spare :: R)) (other : .value u (made r) ∈ R)
    (once : (a r).on S = some ((), T)) (after : T.get? r = some l) (after' : S'.get? r = some l') (differ : ¬ (l = [] ↔ l' = [])) (world : Void IO.RealWorld)
    (enough : justOnce.room lib a r S world spare ≤ P.bytes.out.left desk) (n : Nat) :
    ¬ MakesOnAnywhere lib.on justOnce.code leanCounts desk (desk, w, v, P) (ST.Out.mk () world) S' (again.does a r) S (.note spare :: R) P n (max 208 spare.toNat)
```

- **Math:** let a lead from S to T, and let S′ be what's in the references after twice a. If only one of the lists T(r) and S′(r) is empty, somebody else still has r, and there's enough room, then the code of `justOnce` doesn't keep the promise of `again`, for any amount of room n.
- **English:** the answer of both is `()`, so a claim about the answer couldn't tell them apart. This one is about what's in the reference, and after one call that's something else than after two. The code can end in only one way, so it can't leave both.

**Making one.** If it's clear which function goes in, nobody has to make one. For `forEach (fun x => r.modify (· + x)) r xs`, there's a version of `forEach` with that function in it, and `for` in Lean works the same way. Otherwise it's a new cell, as in [the last chapter](#functions-that-make-a-function):

```lean
def nested (f : Nat → BaseIO Unit) (r : IO.Ref Nat) : Nat → BaseIO Unit
  | 0 => do f (← r.get)
  | n + 1 => nested (fun x => do f x; r.modify (· + n)) r n

compile_def nested

def closureOn {E : Type u} {α : Type v} (f : Nat × E → Held α → Doing σ β) (c : Nat × E) : α → Doing σ β := fun x => f c ⟨x⟩
```

- **Math:** nested(f, r, 0) = f(S(r)), and nested(f, r, n + 1) = nested(x ↦ (f(x); r ↦ S(r) + n), r, n). closureOn(f, c) is the function x ↦ f(c, x).
- **English:** each round makes a new function around the one before. It remembers `f`, `r` and `n`, so it's a cell with the address of its code and those three. `closureOn` is `closure` for steps, and `Lib.KeptOn` is `Lib.Kept` for them.

Lean's own loops like `mapM`, `forM`, `filterM` and `foldlM` hand functions over like this. And it works in `CoreM` and `MetaM` too. There a function that gets handed over also gets the settings and the references with the state.

**What doesn't work yet:**

- A function that gets handed over can't itself get one that works with references.
- A thing to do with references can't lie in a list or in a structure.
- If a function never sees a reference, like `twice (a : IO UInt64)`, its claim is [only about the answer](#making-values-and-cleaning-up).

## A whole part of Lean

`grind` is one of Lean's own tactics. When there's a sum or a product in what it should prove, it multiplies everything out and puts it in order. So (x + y)² and x² + 2xy + y² come out as the same thing. That's `toPoly`, with the 35 functions that it needs. This compiles it as it stands in Lean, and nothing about it was changed for that:

```lean
compile_def Lean.Grind.CommRing.Expr.toPoly

theorem toPoly_means (e : Expr) (desk w spare : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made e) :: .note spare :: others)) (small : spare.toNat < 2 ^ 31) :
    ∃ r : Word × Pool, Returns linux Expr.toPoly.code (desk, w, P) r (max 736 spare.toNat) ∧
      (r.1 = 0 → P.bytes.out.left desk < Expr.toPoly.room e spare) ∧
      (r.1 ≠ 0 → ∃ p : Poly, Fine leanCounts desk r.2.bytes.out (.value r.1 (made p) :: still leanCounts (.note spare :: others) (max 736 spare.toNat)) ∧
        ∀ {α : Type} [CommRing α] (x : Context α), p.denote x = e.denote x)
```

- **Math:** let s = max(736, spare). For every formula e, the code comes back from e with at most s boxes of stack. Either memory or the stack didn't reach, or there's a polynomial p in memory with p(x₁, x₂, …) = e(x₁, x₂, …) in every commutative ring, for all x₁, x₂, … there.
- **English:** Lean proved long ago that multiplying out doesn't change what a formula means. Together with the claim from `compile_def`, that now holds for the machine code. How deep the calls go depends on the formula, so the code looks how much of the stack is left before it goes deeper. `spare` is how much it may use.

The scripts that compare the code with a real chip give it (x + y + z)⁸ and 401 other formulas, and the answers have to be the same as from the code that Lean's own compiler makes.

`toPoly` is long, and what it needs again and again would be in there many times. So if a function gets too long, the compiler calls what's in it more than once and gets to a function that calls itself.

## A long function

Everything that comes after an `if` is there once for each answer, and Lean goes through each of those ways from the start to the end. So a function takes much longer to compile when it gets longer. This one has five questions, one after the other. That makes 32 ways:

```lean
def eachAlone (a b c d e : Nat) : List Nat :=
  let a := if a % 2 = 0 then a / 10 else a + 1
  let b := if b % 2 = 0 then b / 10 else b + 1
  let c := if c % 2 = 0 then c / 10 else c + 1
  let d := if d % 2 = 0 then d / 10 else d + 1
  let e := if e % 2 = 0 then e / 10 else e + 1
  [a, b, c, d, e]
```

- **Math:** eachAlone(a, b, c, d, e) = [f(a), f(b), f(c), f(d), f(e)], where f(n) = ⌊n / 10⌋ if n is even, and n + 1 otherwise
- **English:** each number loses its last digit if it's even, and gets one more if it isn't.

`compile_def` makes it in parts. A part is a new function that does just what stood there, so Lean knows by definition that both are the same. Here it finds `if a % 2 = 0 then a / 10 else a + 1`, and then it only has to call that five times. A large value that's all written out, like a list of the twelve months, comes in pieces in the same way.

The claim is still about the function that you wrote, and nobody has to trust anything new. You only see the difference in two places: it's compiled sooner, and the code has some more calls in it. Most functions stay in one piece. A function comes in parts if it's very long, or if it's long and needs more registers than there are, and only if that takes at least half of the work away. If it has to stay in one piece and the registers aren't enough, the code doesn't ask any more if an old piece of memory can be used again, because that's one more question each time.

## What a function costs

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
#cost factorial     -- at most `32 * n + 32` boxes of stack, no new memory. That's proved if 'product' needs at most 0 boxes of stack. It's C, and that number is somebody's word, so nobody has proved it.
#cost Making.half   -- 304 boxes of stack, at most `Making.half.room xs` boxes of new memory (40 for each turn of `loop`, 24 for each turn of `reverseAux`)
#cost Making.oneMore   -- at most `Making.oneMore.room xs x` boxes of new memory (a block for an array)
#cost gcd for arm   -- That's proved.
```

- **Math:** stack(gcd, (a, b)) = room(gcd, (a, b)) = 0, stack(factorial, n) = 32n + 32, and room(half, xs) = 40|xs| + 24|xs|. For `oneMore`, room(xs, x) = rowRoom(24 + 8 · (|xs| + 1)).
- **English:** the numbers are ordinary definitions, `gcd.cost` and so on. `gcd.cost_holds` is the claim again with those numbers in it, together with the length of the code, so they can't differ from it. What's in brackets is read from `half.room`, to help people. The proof is about `half.room xs` itself. How big a block for an array has to be depends on the array, so there it only says how many blocks. `factorial` calls `product`, which is C here, and how much of the stack that needs is somebody's word. `#cost` looks at the claim itself, so a `gcd.cost` that somebody wrote by hand gets an error. And it reads the claim as `#trusts` does, so with an unfinished proof, or a condition that can never hold, it says that instead of "proved".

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

## Calling C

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

C can use its own small types, like `uint8_t` and `_Bool`:

```lean
@[noinline] def lowByte (x : UInt64) : UInt8 := x.toUInt8Wrapping

c_code lowByte stack 0 := "uint8_t lowByte(uint64_t x) { return x; }"

theorem lowByte_is_right (real : RealChip) (x : UInt64) : Returns (linuxOn real) lowByte.code x (lowByte x)
```

- **Math:** for every x, lowByte.code comes back from x with x mod 2⁸, on any real chip
- **English:** a byte leaves 56 bits of a register over. The rules for calls say that C may leave anything in those, on x86-64 and on Arm. But `Returns` is about the whole register, with zeros in front. So `c_code` lets the C compiler make one more function around yours, which gives back a `uint64_t`, and takes the bytes of that. Then C that's right can meet its condition. For `lowByte` that's one instruction, and often it's none. Alone, the bytes of `lowByte` could never meet it: `plain_bytes_leave_something` proves that for every real chip.

Structures work too. Ours puts each number in a register of its own, and C packs two `uint32_t` into one, or puts a larger structure on the stack. So the function around yours gets the numbers one by one, and lets C put the structure together:

```lean
@[noinline] def addTwo (p : UInt32 × UInt32) : UInt64 := p.1.toUInt64.wrappingAdd p.2.toUInt64

c_code addTwo stack 0 := "struct two { uint32_t a, b; }; uint64_t addTwo(struct two t) { return (uint64_t)t.a + t.b; }"
```

- **Math:** addTwo(a, b) = a + b, for a, b < 2³²
- **English:** the bytes take `a` and `b` from two registers, as our code hands them over. The C has to take as many numbers as the Lean function has, and answer with as many. Otherwise there's an error, because it would calculate with whatever is in a register that nobody filled.

A `Float` is a `double` in C. That one comes and goes in a register of another kind, and `c_code` sees to that too.

The same C gives the same `a * b + c` on x86-64 and on Arm. Arm has one instruction for that, which rounds only once, and `c_code` tells the C compiler to leave it out. A plain `char` goes from -128 to 127 on both too.

This works for C that stands on its own: it uses its arguments, its own piece of stack, a block that it's lent or given, and numbers and tables that it only reads. Those come right behind the instructions, as a part of the bytes. C that has a variable of its own that it changes, or uses code from elsewhere like `malloc`, is refused. So is C that answers with a structure where not every part takes 8 bytes. That only catches mistakes: C that writes to an address it made up still gets through. The condition also says that the C writes nowhere else, and needs no more stack than the number after `stack`. That number is somebody's word. There's only an error if it's less than what the C compiler itself writes down for one function in there. All of the C's own data counts, also the parts that it never uses, because the C compiler has it touch the stack every 2,048 boxes on the way down. That way it can't step over the page below the stack, and Linux stops the program if there's too little. C with an array whose size isn't fixed is refused: its piece of the stack would grow while it runs, and one number for all arguments could hardly be right. A condition can also be proved away, by describing the instructions that the C uses and proving its machine code. `Tests/X86/CallsC.lean` does that for `square`, where our own compiler makes the same bytes, so the proof was there already.

### Lean's own names and expressions

Each new `Expr` gets a number that Lean works out for it: a hash, how many variables are open, how deep it is, and four answers, like whether there's a free variable in it. Lean does that in C, and `LeansC.lean` has that C. So a function that makes expressions compiles if you name what it needs:

```lean
compile_def Lean.mkApp trusting Lean.Expr.mkAppData

theorem mkApp_compiled (real : RealChip)
    (trust_mkAppData : ∀ f a, Returns (linuxOn real) Expr.mkAppData.code (f, a) (Expr.mkAppData f a))
    (f a : Expr) (desk f_word a_word : Word) (others : List Holder) (P : Pool)
    (fine : Fine leanCounts desk P.bytes.out (.value f_word (made f) :: .value a_word (made a) :: others)) :
    Makes (linuxOn real) mkApp.code leanCounts desk (desk, f_word, a_word, P) (mkApp f a) others P (mkApp.room f a) 192
```

- **Math:** (∀f, a: mkAppData.code comes back from (f, a) with mkAppData(f, a)) ⇒ mkApp.code makes f a, or says that there's no room, on any real chip
- **English:** Lean's own function `mkApp` puts two expressions together, and nothing about it was changed. `Lean.Expr.mkAppData` is the C that Lean itself calls there. If that C does what it should, then the machine code makes the same value as Lean, with the same number in it.

If you leave one out, the error says which one it is. Without a name in the claim, no C gets called. This is all of it:

| C | what it's for |
|---|---|
| `mixHash`, `mixHash32` | make one hash out of two |
| `textHash`, `numberHash` | the hash of a string, and of a `Nat` in a literal |
| `exprData`, `Lean.Expr.mkAppData`, `levelData` | put the hash and the rest into one number |

Lean keeps the number of open variables in 20 bits, and the depth of a level in 24. If one of them gets too large, Lean's own C stops the whole program. The machine code here asks before it calls, and gives up, the same as when there's no room.

## What a claim leaves to you

A claim is only as good as what's in front of it. `#trusts` reads it and says that in words:

```lean
#trusts double       -- 'double' trusts no other code. It's proved all the way down.
#trusts polynomial   -- 'polynomial' trusts this code to do what it should, without a proof: square
#trusts gcd          -- 'gcd' trusts no other code. The proof is about calls where this holds: - `a < 2 ^ 64`: `a` fits in a register - `b < 2 ^ 64`: `b` fits in a register
```

- **Math:** trusts(f) = the conditions H₁, …, Hₖ in H₁ ∧ … ∧ Hₖ ⇒ Returns(f). For a function that's proved all the way down, k = 0.
- **English:** `double` leaves nothing open. For `polynomial`, somebody has to make sure that the C squares a number. For `gcd`, whoever calls it has to have numbers that fit in a register.

It knows every kind of claim in this chapter, for x86-64 and for Arm, and the ones for whole programs.

**A condition that never holds.** If it can never hold, the claim is still true, and it's worth nothing. Lean can't object, because anything follows from something false:

```lean
def next (x : UInt64) : UInt64 := x.wrappingAdd 1
def next.code : List Byte := []
theorem next.compiled (h : (1 : Nat) < 0) (x : UInt64) : Returns linux next.code x (next x) := absurd h (by decide)
#trusts Trusts.next   -- The claim about 'Trusts.next' is worth nothing, because this can never hold: - `1 < 0`
```

- **Math:** 1 < 0 ⇒ Returns(next), and that's true for any bytes at all, also for none
- **English:** these are no bytes at all, and still there's a "proof" that they add 1. `#trusts` tries to prove that the conditions can't all hold, and gives a warning if it finds a proof. No program can always find out. So if there's a condition that it doesn't know, it shows that condition and says that it can't tell.

The claims that `compile_def` writes only have conditions that `#trusts` knows, and a test goes over all of ours. But a claim can also be your own. So `#trusts` looks at more than the conditions: if the proof is finished, if it rests on an axiom of somebody's own, and if the claim is about this function, all of its arguments and one of our computers. It works for a theorem too, like `#trusts my_theorem`. The claim itself still counts, and not what `#trusts` says about it: nobody has proved that its words are right.

## Still open

What the compiler can't do yet is on [the board](https://github.com/colsephiroth/leanlean/issues?q=is%3Aissue+is%3Aopen+label%3Apiece), and each part above says what's missing there. These are larger questions:

- **One memory for both.** Compiled code and Lean's own should hand each other values both ways. For that, both have to take their memory from the same place.
- **Arm code in normal Lean programs.** It has run on a real Arm chip, but only in our tests. A normal Lean program can't call it yet.
- **Calling Lean's own C runtime.** That takes conditions about memory that C keeps between calls, code that sits elsewhere in the program, C that calls other C, Lean's objects and their reference counts, and answers in new memory. Boxing C in, so that the chip blocks what it wasn't handed, needs a system layer of our own.
- **C's own layout.** `Layout` is meant for that too, once something needs it, like passing a structure to C or talking to Linux. Three things have to change then. In C, a structure with only one constructor has no box for its number, `none` is address 0 whatever its number is, and a list of numbers can have the numbers right in its cells. So a layout has to see the whole type, and not only one constructor.
- **Running out of memory in ordinary Lean code.** Code that asks for memory itself gets an error it can handle. A function like `List.map` can run out too, and its type doesn't say so. Its compiled version gives the error to its caller, and the claim says so. But the claim only counts memory that nobody has ever used, not what came back. So once that's gone, it allows the error whenever a function needs a cell, even where the code would still find a free one. A function that says `New` can catch the error, with [`make`](#making-values-and-cleaning-up). What's still missing is one that does that and also calls itself.
- **Claims that count with signals and interrupts.** Today a check shows that [nothing below the stack pointer](../TRUST.md#what-a-signal-can-change) matters to our code, and a claim doesn't say it. For that, others would get to change those boxes between any two steps in our description of the computer. The claims would keep their words. It isn't enough to ask that every read is at or above the stack pointer: `readsAgain` in `Tests/Signals.lean` does that, and still goes wrong. This matters once a program runs [with no operating system](Programs.md#with-no-operating-system) and uses interrupts, so it comes before that.
