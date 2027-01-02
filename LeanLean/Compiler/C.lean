import LeanLean.Compiler.Describe
import Lean

/-! # Calling a bit of C

C comes with no proof. So a program that calls C can't have the same claim as one that doesn't. What the C is supposed to do becomes a condition of
the claim, in plain sight:

```
theorem f.compiled (real : RealChip) (trust_square : ∀ x, Returns (linuxOn real) square.code x (square x)) (x : UInt64) :
    Returns (linuxOn real) f.code x (f x) 40
```

**Math:** (∀x, square.code comes back from x with square(x)) ⇒ (∀x, f.code comes back from x with f(x))

**English:** if the C does what `square` says, then the whole program does what `f` says. The condition is about the very bytes that run, so it's either
true or false, and nobody can swap them later. If it's false, the claim says nothing at all. That's why it has to be somewhere where everyone sees it.

Why `linuxOn real` and not `linux`? Our description of the chip gives a meaning to forty-nine instructions, and C uses many more. For `linux`, the condition
would be false for nearly all C, and then the claim would be empty. `linuxOn real` is a chip that does all that ours does, and more. On Arm it's the same, with `bareOn real` and `bare`.

This file is about getting the bytes, and about seeing what a claim trusts. It isn't trusted itself: the claims say which bytes they mean.
-/

namespace LeanLean.Compile.Command
open Lean Elab Command

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-- A kind of computer that there can be machine code for. -/
structure Computer where
  /-- What to call it in a message. -/
  name   : String
  /-- What comes between the function's name and `code`. -/
  names  : Name := .anonymous
  /-- What the C compiler calls it. -/
  triple : String
  /-- The number that an object file has for its chip. -/
  number : Nat
  /-- What else the C compiler needs to hear. -/
  flags  : Array String := #[]
  deriving Inhabited

def x64 : Computer where
  name   := "x86-64"
  triple := "x86_64-unknown-linux-gnu"
  number := 62
  -- The first one leaves out a mark at the beginning for a check that Linux doesn't do for our bytes. The other one is about the stack, and it's explained below.
  flags  := #["-fcf-protection=none", "-mllvm", "-no-x86-call-frame-opt"]

def arm64 : Computer where
  name   := "Arm"
  names  := `arm
  triple := "aarch64-unknown-linux-gnu"
  number := 183
  -- With the first one, the code finds everything by how far away it is, and never by where it is itself. With the other one it leaves `x18` alone. Arm's rules say that it's up to the system who owns that register,
  -- and our own functions leave it alone too.
  flags  := #["-mcmodel=tiny", "-ffixed-x18"]

/-- What comes after the name of a function in a command, like `compile_def f for arm`. -/
def Computer.after (c : Computer) : String := if c.names.isAnonymous then "" else s!" for {c.names}"

/-! ## Which functions can be called -/

/-- A function that has machine code. -/
structure Compiled where
  /-- How much of the stack it needs. -/
  stack  : Nat
  /-- Is it C? Then there's no proof. -/
  isC    : Bool
  /-- The C that it calls, directly or not. -/
  trusts : Array Name
  deriving Inhabited

initialize callees : SimplePersistentEnvExtension (Name × Compiled) (NameMap Compiled) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, c) => m.insert n c
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, c) => m.insert n c) m) {} }

/-- Several functions that call each other were made from one, or from others that do. Lean doesn't know that they belong together, so here it's written down, for each of them. -/
initialize families : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, c) => m.insert n c
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, c) => m.insert n c) m) {} }

/-- What's known about the machine code of `f` for this kind of computer. It's written down under the name that comes before `code`. -/
def Computer.callee? (c : Computer) (env : Environment) (f : Name) : Option Compiled := (callees.getState env).find? (f ++ c.names)

unsafe def bytesOfUnsafe (code : Name) : CoreM (List Byte) := do
  -- Only the packed one runs, if there is one: see `addBytes` in `Compile.lean`.
  let packed := (Compiler.CSimp.ext.getState (← getEnv)).map.find? code
  evalConst (List Byte) (packed.elim code (·.toDeclName))
/-- Work out what `f.code` is, by running it. That's quick, and it's enough to know how long some code is. For bytes that will run, there's `provedBytes`. -/
@[implemented_by bytesOfUnsafe] opaque bytesOf (code : Name) : CoreM (List Byte)

/-- What `f.code` is, and Lean's proof checker says so too.

A claim is about `f.code` the way the proofs see it, and what comes out when Lean runs it can be something else: with `@[implemented_by]`, anybody can put another list there without a proof. So whoever takes the
bytes out of Lean asks for these. -/
def provedBytes (code : Name) : CoreM (List Byte) := do
  let same (a b : Expr) : CoreM Bool := do ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b)
  unless ← same (← getConstInfo code).type (mkApp (mkConst ``List [0]) (mkConst ``Byte)) do throwError "'{code}' isn't a list of bytes."
  let bytes ← bytesOf code
  unless ← same (mkConst code) (toExpr bytes) do
    throwError "When '{code}' runs, other bytes come out than the ones that the proofs are about. Something takes the place of a part of it without a proof, like @[implemented_by] does."
  return bytes

/-! ## From C to bytes

The C compiler is the one that comes with Lean. It writes an object file, and here we take the bytes out of it. Only functions that stand on their own
get through. If the C uses a variable that lives outside the function, or calls anything that isn't in the same bit of C, then it's more than these bytes,
and a condition about the bytes alone would be false.

What it only reads can come along: a number like `0.1`, or a table. The C compiler keeps those apart from the code. Here they go right behind it, and then they're a part of the bytes too. -/

/-- The number in `n` bytes from `at_` on, lowest first. -/
private def little (b : ByteArray) (at_ n : Nat) : Nat := (List.range n).foldr (fun k r => r * 256 + (b.get! (at_ + k)).toNat) 0

/-- The text from `at_` on, up to the first 0. -/
private partial def textAt (b : ByteArray) (at_ : Nat) (s : String := "") : String :=
  if b.size ≤ at_ || b.get! at_ = 0 then s else textAt b (at_ + 1) (s.push (Char.ofNat (b.get! at_).toNat))

/-- Put `n` bytes of a number at `at_`, lowest first. -/
private def putLittle (b : ByteArray) (at_ n v : Nat) : ByteArray := (List.range n).foldl (fun b k => b.set! (at_ + k) (v / 256 ^ k).toUInt8) b

/-- A place in the bytes says how far away something else is, and only now that's known: it's `far` boxes away from there. -/
private def fillIn (computer : Computer) (b : ByteArray) (kind at_ : Nat) (far : Int) : Except String ByteArray := do
  let bits (n : Nat) (v : Int) : Nat := (v % 2 ^ n).toNat
  -- On x86-64 it's a number of 32 bits. On Arm it's a part of the instruction: how many instructions it is to what gets loaded, or how many boxes to an address.
  if computer.number = 62 && (kind = 2 || kind = 4) then return putLittle b at_ 4 (bits 32 far)
  let word := little b at_ 4
  let keep (at_ n : Nat) (word : Nat) : Nat := word - word / 2 ^ at_ % 2 ^ n * 2 ^ at_
  if computer.number = 183 && kind = 273 && far % 4 = 0 then return putLittle b at_ 4 (keep 5 19 word + bits 19 (far / 4) * 2 ^ 5)
  if computer.number = 183 && kind = 274 then return putLittle b at_ 4 (keep 5 19 (keep 29 2 word) + bits 2 far * 2 ^ 29 + bits 19 (far / 4) * 2 ^ 5)
  throw "It uses something that lies outside of the function, in a way that I don't know."

/-- The bytes of the one function called `name` in an object file, and what it only reads right behind it, like `0.1` or a table. Is there anything like that? -/
def functionIn (computer : Computer) (o : ByteArray) (name : String) : Except String (List Byte × Bool) := do
  unless 64 ≤ o.size && little o 0 4 = 0x464c457f && little o 18 2 = computer.number do throw s!"That's not an object file for {computer.name}."
  let part (i : Nat) := little o 40 8 + i * 64
  let start (i : Nat) := little o (part i + 24) 8
  let size (i : Nat) := little o (part i + 32) 8
  let names := little o 62 2
  let mut text : Option Nat := none
  let mut symbols : Option Nat := none
  let mut missing := #[]
  let mut reads := #[]
  for i in [0:little o 60 2] do
    let called := textAt o (start names + little o (part i) 4)
    let kind := little o (part i + 4) 4
    let flags := little o (part i + 8) 8
    if size i = 0 then continue
    if called = ".text" then text := some i
    else if kind = 2 then symbols := some i
    else if kind = 4 || kind = 9 then missing := missing.push i
    else if flags / 2 % 2 = 1 then
      -- It's there while the program runs. If the C never changes it, the bytes can take it along.
      if flags % 2 = 0 && kind = 1 then reads := reads.push i
      else throw s!"It has memory of its own ({called}). Nobody hands that over in a call, so the condition would be false."
  let some code := text | throw "There's no code in it."
  let some table := symbols | throw "There's no function in it."
  -- The code comes first, then the rest, each at a multiple of 8.
  let mut all := o.extract (start code) (start code + size code)
  let mut places : Std.HashMap Nat Nat := .ofList [(code, 0)]
  for i in reads do
    all := all ++ ⟨.replicate ((8 - all.size % 8) % 8) 0⟩
    places := places.insert i all.size
    all := all ++ o.extract (start i) (start i + size i)
  -- Now it's known how far it is from one to the other.
  for r in missing do
    -- That's about a part that never gets there, like one for a debugger.
    let some base := places[little o (part r + 44) 4]? | continue
    unless little o (part r + 4) 4 = 4 do throw "The C compiler wrote down where things are in a way that I don't know."
    for k in [0:size r / 24] do
      let e := start r + k * 24
      let info := little o (e + 8) 8
      let s := start table + info / 2 ^ 32 * 24
      let some to := places[little o (s + 6) 2]? | throw "It uses something that isn't in here, like another function or a variable of its own. So these bytes alone can't do what it does."
      let at_ := base + little o e 8
      let more : Int := (little o (e + 16) 8 : Int) - if little o (e + 16) 8 < 2 ^ 63 then 0 else 2 ^ 64
      all ← fillIn computer all (info % 2 ^ 32) at_ (to + little o (s + 8) 8 + more - at_)
  let mut found := false
  for k in [0:size table / 24] do
    let s := start table + k * 24
    if o.get! (s + 4) / 16 = 1 && little o (s + 6) 2 = code then
      let called := textAt o (start (little o (part table + 40) 4) + little o s 4)
      unless called = name && little o (s + 8) 8 = 0 do throw s!"There should be one function in it, called '{name}', and this has '{called}'."
      found := true
  unless found do throw s!"There's no function called '{name}' in it."
  return (all.toList.map (·.toBitVec), !reads.isEmpty)

/-- Run Lean's own C compiler on a bit of C, or on its own text for instructions, and go on with what it says. -/
private def clang {α : Type} (computer : Computer) (source : String) (args : Array String) (then_ : String → IO (Except String α)) (isC : Bool := true) : IO (Except String α) := do
  let clang := (← IO.appDir) / "clang"
  IO.FS.withTempDir fun dir => do
    let file := dir / if isC then "code.c" else "code.s"
    IO.FS.writeFile file source
    -- Arm has one instruction for `a * b + c`, and it rounds once. C may use that, and then the same C gives another answer there than on x86-64. With `-ffp-contract=off`, every step rounds, on both.
    -- And a plain `char` goes from 0 to 255 on Arm, and from -128 to 127 on x86-64. With `-fsigned-char`, it's the second one on both.
    let forC := computer.flags ++ #["-Wall", "-Werror", "-ffreestanding", "-ffp-contract=off", "-fsigned-char", "-Duint8_t=__UINT8_TYPE__", "-Duint16_t=__UINT16_TYPE__", "-Duint32_t=__UINT32_TYPE__", "-Duint64_t=__UINT64_TYPE__"]
    let out ← IO.Process.output { cmd := clang.toString, args := args ++ (if isC then forC else #[]) ++ #[s!"--target={computer.triple}", file.toString] }
    if out.exitCode ≠ 0 then return .error s!"The C compiler says:\n{out.stderr.replace dir.toString ""}"
    then_ out.stdout

/-! ### C with a lot of data of its own

Linux stops a program that runs out of stack, because it keeps a page below every stack that nobody may touch. A page is 4,096 boxes. C puts all of its own data on the stack in one step, and that step can
be longer than a page. Then the C lands behind the page, in memory that belongs to something else, and nobody notices. So the C compiler gets told to touch the stack on the way down:

- `-fstack-clash-protection` makes it do that at all. A C compiler that can't do it for some chip says so, and `-Werror` makes that an error here.
- `-mstack-probe-size=2048` makes it touch the stack every 2,048 boxes. It would be every 4,096, and on x86-64 that isn't enough: C may use 128 boxes below the stack pointer, and a call puts 8 more there.
  Those come on top, and then a step can still be a bit longer than a page.
- `-fstack-usage` makes it write down if a function's piece of the stack grows while it runs, as it does for `uint8_t t[n]` and `alloca`. That gets refused. On x86-64, Clang doesn't touch all of it if such a
  piece has to begin at a round address, or if a big structure gets handed over after it. And `stack n` is one number for every argument, so it could hardly be right.
- `-mllvm -no-x86-call-frame-opt` is only for x86-64. If some call in a function has more numbers than fit in registers, Clang likes to put them on the stack one by one, and goes down for each call by itself. Then
  it also goes down by itself for a big structure that gets handed over, and doesn't touch that. With this, it goes down for all calls at once, right at the beginning, where it touches the stack.

Assembly inside the C can still move the stack pointer by itself. If it says so, the C compiler refuses it, and if it doesn't, nobody notices. -/

/-! ### Reading 16 boxes at once

On x86-64, some instructions stop the program if they read 16 boxes from an address that isn't a multiple of 16. The C compiler uses those for `-x`, for example: there it reads a pattern of 16 boxes that it made
itself. That pattern comes right behind the code, and the code can be anywhere. So here each such instruction becomes two: one that may read from anywhere and puts it in `xmm15`, and the same one as before, with
`xmm15` in place of the address. Reading from the stack stays the way it is, because the rules for calls say where that begins.

That happens in the text that the C compiler makes of the C, before that becomes bytes. -/

/-- An instruction with what it's about, from a line of that text. What's between brackets stays together. -/
private def pieces (line : String) : String × List String :=
  let line := (((line.splitOn "#").headD "").replace "\t" " ").trimAscii.toString
  let what := (line.splitOn " ").headD ""
  let rest := (line.drop what.length).toString
  let (all, last, _) := rest.foldl (init := ([], "", 0)) fun (all, now, deep) c =>
    if c == ',' && deep = 0 then (all ++ [now.trimAscii.toString], "", deep)
    else (all, now.push c, if c == '(' then deep + 1 else if c == ')' then deep - 1 else deep)
  (what, all ++ [last.trimAscii.toString])

/-- The same line, or the two that take its place. -/
private def fromAnywhere (line : String) : List String :=
  let (what, all) := pieces line
  -- These read only 8 or 4 boxes, or they're fine with any address.
  let fine := ["sd", "ss", "sd2si", "ss2si", "sd2siq", "ss2siq", "sd2sil", "ss2sil", "si2sd", "si2ss", "si2sdq", "si2ssq", "si2sdl", "si2ssl"].any (fun e => what.endsWith e)
    || ["movq", "movd", "movups", "movupd", "movdqu", "movhps", "movlps", "movhpd", "movlpd", "cvtdq2pd", "cvtps2pd"].contains what
  match all.reverse with
  | to :: froms =>
    match froms.find? (·.contains '(') with
    | some at_ =>
      if fine || !to.startsWith "%xmm" || at_.endsWith "(%rsp)" || at_.endsWith "(%rbp)" then [line]
      else [s!"\tmovups\t{at_}, %xmm15", s!"\t{what}\t{", ".intercalate (all.map fun a => if a == at_ then "%xmm15" else a)}"]
    | none => [line]
  | [] => [line]


/-- How much of the stack each function takes for itself, as the C compiler writes it down: `code.c:1:10:square	0	static`. This gives back the most. -/
private def mostOf (said : String) : Except String Nat := do
  let mut most := 0
  for line in said.splitOn "\n" do
    if line.isEmpty then continue
    let [_, size, how] := line.splitOn "\t" | throw s!"I can't read what the C compiler wrote about the stack: {line}"
    if how.startsWith "dynamic" then
      throw "Its piece of the stack grows while it runs, like for an array with a size that isn't fixed. Then nobody can say beforehand how much it needs, and it could go past the end of the stack \
        without anybody noticing. Give the array a fixed size."
    let some n := size.toNat? | throw s!"I can't read what the C compiler wrote about the stack: {line}"
    most := max most n
  return most

/-- Let the C compiler turn a bit of C into the bytes of the function called `name`. The number is how much of the stack one function in there takes at least, itself or another one that it calls. -/
private def bytesOfC (computer : Computer) (source name : String) : IO (Except String (List Byte × Nat)) :=
  IO.FS.withTempDir fun dir => do
    let o := dir / "code.o"
    let own := #["-Os", "-fno-asynchronous-unwind-tables", "-fno-stack-protector", "-fno-jump-tables", "-fstack-clash-protection", "-mstack-probe-size=2048"]
    clang computer source (#["-c", "-fstack-usage", "-o", o.toString] ++ own) fun _ => do
      let said ← IO.FS.readFile (dir / "code.su")
      let plain ← IO.FS.readBinFile o
      match show Except String _ from do return (← mostOf said, ← functionIn computer plain name) with
      | .error why => return .error why
      | .ok (most, bytes, reads) =>
        unless reads && computer.number = 62 do return .ok (bytes, most)
        clang computer source (#["-S", "-o", "-"] ++ own) fun text => do
          let lines := text.splitOn "\n"
          let changed := lines.flatMap fromAnywhere
          if changed.length = lines.length then return .ok (bytes, most)
          if text.contains "xmm15" then return .error "It needs all 16 registers for numbers with a decimal point, and one of them should stay free here."
          clang computer ("\n".intercalate changed) #["-c", "-o", o.toString] (fun _ => return (·.1, most) <$> functionIn computer (← IO.FS.readBinFile o) name) (isC := false)

/-! ### Numbers that don't fill a register

A `uint8_t` is 8 bits, and a register has 64. What's in the other 56? The rules for calls say that it can be anything, on both chips, for what goes in and for what comes out:

- **x86-64** (System V ABI, "Parameter Passing"): "the excess bits that would not be present in the memory representation of the type are unspecified", and whoever takes the value has to
  extend it. For a `_Bool`, the lowest 8 bits are 0 or 1, and the rest is unspecified too.
- **Arm** (AAPCS64, "Parameter passing"): "any unused bits in the register have unspecified value", and an answer comes back the way an argument goes in. A `_Bool` is a byte.

C compilers use that. `uint8_t low(uint64_t x) { return x; }` becomes `mov rax, rdi`, so for 300 all of the 300 comes back. But `Returns` wants the whole register, with zeros in front. So for bytes
like that the condition would be false on every chip, though the C is right.

That's why `c_code` doesn't take the bytes of that function alone. It lets the C compiler make one around it that gets and gives whole registers:

```
uint64_t leanlean_call(uint64_t a0) { return (uint8_t)low(a0); }
```

C itself says what comes out of that: a `uint64_t` fills the register. The C compiler puts `low` right into it, and clears the bits only where they aren't clear already. For what goes in it's the other
way around. Ours always come with zeros in front, and that's more than the rules ask for. But Clang takes it for granted that an `int8_t` comes with its sign in front, and so does code for a
`char`. Here that gets sorted out by C too.

### Structures

Ours puts each number of a structure in a register of its own, one after the other. C doesn't: it packs two `uint32_t` into one register, and a structure of more than 16 bytes comes on the stack, or behind an
address on Arm. If one that takes two registers finds only one left, all of it goes on the stack. So the function around it gets the numbers one by one, and lets C put the structure together:

```
uint64_t leanlean_call(uint64_t a0, uint64_t a1) { return (uint64_t)add((struct two){a0, a1}); }
```

Whatever C does with a structure after that, it does on both sides of the call, and the C compiler makes that call disappear.

A `double` has a register of another kind, both ways. Ours always hand over its 64 bits in an ordinary one, so the function around it sorts that out too:

```
uint64_t leanlean_call(uint64_t a0) { double r; r = root(__builtin_bit_cast(double, a0)); return r != r ? 0x7ff8000000000000 : __builtin_bit_cast(uint64_t, r); }
```

Nobody has to trust this. It's a way to get bytes for which the condition can be true. -/

/-- What C calls the whole numbers that fit in a register, and if they fill it. -/
private def wholeNumbers : List (String × Bool) := [("_Bool", false), ("char", false), ("signed char", false), ("unsigned char", false), ("short", false), ("unsigned short", false),
  ("int", false), ("unsigned int", false), ("long", true), ("unsigned long", true), ("long long", true), ("unsigned long long", true)]

/-- What a function in C gets or gives. -/
private inductive Kind where
  | number (fills : Bool)
  /-- A `double` or a `float`. Those come and go in other registers. -/
  | point (double : Bool)
  | address
  /-- With the name and the type of each field. -/
  | struct (fields : Array (String × Kind))
  /-- A number that takes two registers. -/
  | wide
  | nothing
  | other
  deriving Inhabited

/-- What the C compiler says about a bit of C. -/
private structure Said where
  all : Array Json

private def Said.of (j : Json) : Said := ⟨(j.getObjValAs? (Array Json) "inner").toOption.getD #[]⟩
private def textOf (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
/-- The type of something, without the names that the C itself gave to types. -/
private def typeIn (j : Json) : String :=
  let t := (j.getObjVal? "type").toOption.getD .null
  let plain := textOf t "desugaredQualType"
  if plain.isEmpty then textOf t "qualType" else plain

/-- The first declaration that this talks about. A `typedef` for a structure without a name says it like that. -/
private partial def meantBy? (j : Json) : Option String :=
  match (j.getObjVal? "decl").toOption with
  | some d => some (textOf d "id")
  | none => (Said.of j).all.findSome? meantBy?

/-- Is this the type of an address? `uint8_t *[2]` is two of them in a row, and that's something else. For an address of something longer, like a function, the `*` stands in brackets: `uint64_t (*)(uint64_t)`. -/
private def isAddress (type : String) : Bool :=
  let type := ["const", "volatile", "restrict", "__restrict"].foldl (fun t word => t.replace word "") type
  type.trimAsciiEnd.endsWith "*" || (type.splitOn "*)").length > 1

private partial def Said.kindOf (c : Said) (type : String) (deep : Nat := 4) : Kind :=
  let pointer := isAddress type
  let type := (type.replace "const " "").replace "volatile " ""
  let struct (is : Json → Bool) : Kind :=
    match c.all.find? fun d => textOf d "kind" == "RecordDecl" && textOf d "tagUsed" == "struct" && (d.getObjValAs? Bool "completeDefinition").toOption == some true && is d with
    | some d => if deep = 0 then .other else
      .struct <| (Said.of d).all.filter (textOf · "kind" == "FieldDecl") |>.map fun f =>
        (textOf f "name", if (f.getObjVal? "isBitfield").toOption.isSome || (textOf f "name").isEmpty then .other else c.kindOf (typeIn f) (deep - 1))
    | none => .other
  if pointer then .address
  else if type == "void" then .nothing
  else if type == "__int128" || type == "unsigned __int128" then .wide
  else if let some (_, fills) := wholeNumbers.find? (·.1 == type) then .number fills
  else if type == "double" || type == "float" then .point (type == "double")
  else if type.startsWith "enum " then .number false
  else if let some d := c.all.find? fun d => textOf d "kind" == "TypedefDecl" && textOf d "name" == type then
    if (typeIn d).startsWith "struct " then struct fun s => some (textOf s "id") == meantBy? d
    else if deep = 0 then .other else c.kindOf (typeIn d) (deep - 1)
  else if type.startsWith "struct " then
    -- One without a name of its own goes by the name that a `typedef` gives it.
    let named := c.all.find? fun d => textOf d "kind" == "TypedefDecl" && "struct " ++ textOf d "name" == type
    if c.all.any fun s => textOf s "kind" == "RecordDecl" && "struct " ++ textOf s "name" == type then struct fun s => "struct " ++ textOf s "name" == type
    else match named with | some d => struct fun s => some (textOf s "id") == meantBy? d | none => .other
  else .other

/-- Does an answer like this fill every register that it comes back in? A structure of up to two numbers comes back in one register each if they take eight boxes each. -/
private def Kind.fills : Kind → Bool
  | .number f => f
  | .address | .wide | .nothing => true
  | .struct fs => 0 < fs.size && fs.size ≤ 2 && fs.all fun | (_, .number f) => f | (_, .address) => true | _ => false
  | .point _ | .other => false

/-- How many registers it takes in our way of handing over values, one for each number. -/
private partial def Kind.count : Kind → Nat
  | .number _ | .point _ | .address => 1
  | .wide => 2
  | .struct fs => (fs.map (·.2.count)).sum
  | .nothing | .other => 0

/-- Put an argument of the type `type` together from the numbers `a…`, beginning with `next`. `place` says which part of the argument this is, like `.first.size`. There's nothing if a part of it is of a kind that
we don't hand over. -/
private partial def Kind.from? (k : Kind) (type place : String) (next : Nat) : Option String :=
  match k with
  | .number _ => some s!"a{next}"
  | .point true => some s!"__builtin_bit_cast(double, a{next})"
  | .address => some s!"(__typeof__((({type}*)0)->{place.drop 1}))a{next}"
  | .struct fs => do
    let mut parts := #[]
    let mut next := next
    for (name, k) in fs do
      parts := parts.push (← k.from? type s!"{place}.{name}" next)
      next := next + k.count
    let inside := "{" ++ ", ".intercalate parts.toList ++ "}"
    return if place.isEmpty then s!"({type}){inside}" else inside
  | .point false | .wide | .nothing | .other => none

/-- C that gets and gives whole registers, and how many of them. -/
private structure Around where
  source : String
  takes  : Nat
  gives  : Nat

/-- The C with a function around `name` that gets and gives whole registers. An answer that's a number becomes an `answer` first, the way C turns one number into another. -/
private def wrapped (c : Said) (source name answer : String) : Except String Around := do
  let some f := c.all.findRev? fun d => textOf d "kind" == "FunctionDecl" && textOf d "name" == name | throw s!"There's no function called '{name}' in it."
  if (f.getObjValAs? Bool "variadic").toOption == some true then throw s!"'{name}' can get any number of things. So far C can only get a fixed number of them."
  let mut takes := #[]
  let mut gets := #[]
  for p in (Said.of f).all do
    unless textOf p "kind" == "ParmVarDecl" do continue
    let own := textOf ((p.getObjVal? "type").toOption.getD .null) "qualType"
    let kind := c.kindOf (typeIn p)
    let type := s!"__typeof__({own})"
    if kind matches .address then
      gets := gets.push s!"a{takes.size}"
      takes := takes.push s!"{type} a{takes.size}"
    else
      let some it := kind.from? type "" takes.size | throw s!"'{name}' gets a '{own}'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those."
      gets := gets.push it
      for _ in [0:kind.count] do takes := takes.push s!"uint64_t a{takes.size}"
  let type := ((typeIn f).takeWhile (· ≠ '(')).trimAsciiEnd.copy
  let call := s!"{name}({", ".intercalate gets.toList})"
  let kind := c.kindOf type
  let inside := "[[clang::always_inline]] "
  let (gives, back) ← match kind with
    | .number _ =>
      if answer == "double" then throw s!"'{name}' answers with a '{type}', and the function in Lean answers with a Float. In C that's a double."
      pure ("uint64_t", s!"{inside}return ({answer}){call};")
    -- What isn't a number has many patterns of bits, and Lean knows only one.
    | .point true =>
      unless answer == "double" do throw s!"'{name}' answers with a double, and the function in Lean doesn't answer with a Float."
      pure ("uint64_t", s!"double r; {inside}r = {call}; return r != r ? 0x7ff8000000000000 : __builtin_bit_cast(uint64_t, r);")
    | .nothing => pure ("void", s!"{inside}{call};")
    | _ =>
      unless kind.fills do
        throw s!"'{name}' answers with a '{type}'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, a double, an address, \
          or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t."
      pure (s!"__typeof__({type})", s!"{inside}return {call};")
  -- With a wish of its own for where the parts lie, a structure could still come back in memory.
  let size := s!"_Static_assert(sizeof(__typeof__({type})) == {8 * kind.count}, \"the parts of the answer have to lie next to each other\");"
  return {
    source := "\n".intercalate <| ["#pragma clang attribute push(__attribute__((internal_linkage)), apply_to = function)", source, "#pragma clang attribute pop"] ++
      (if kind matches .struct _ then [size] else []) ++
      [s!"{gives} {around}({if takes.isEmpty then "void" else ", ".intercalate takes.toList}) \{ {back} }", ""]
    takes := takes.size, gives := kind.count }
where around := "leanlean_call"

/-- What comes out of a bit of C. -/
structure FromC where
  bytes : List Byte
  /-- How many registers it takes the arguments from. -/
  takes : Nat
  /-- How many registers it puts the answer in. -/
  gives : Nat
  /-- One function in there takes this much of the stack for itself, so it can't do with less. It can need more: this leaves out other functions that are at work at the same time, and up to 128 boxes below the
  stack pointer on x86-64. -/
  stack : Nat

/-- Let Lean's own C compiler turn a bit of C into bytes. They get and give whole registers, and `answer` is what C calls the type of the Lean function's answer. -/
def compileC (computer : Computer) (source name answer : String) : IO (Except String FromC) := do
  -- First just as it is. If there's anything wrong with it, that's about the C that somebody wrote.
  if let .error why ← bytesOfC computer source name then return .error why
  let around ← clang computer source #["-fsyntax-only", "-Xclang", "-ast-dump=json"] fun said => return do
    wrapped (.of (← Json.parse said)) source name answer
  match around with
  | .error why => return .error why
  | .ok around => return (← bytesOfC computer around.source "leanlean_call").map fun (bytes, stack) => { bytes, takes := around.takes, gives := around.gives, stack }

/-- What C calls the type of an answer. Everything that isn't a smaller number fills its register. -/
partial def smallInC (type : Expr) : MetaM String := do
  let type ← Meta.whnf type
  if type.isAppOfArity ``Subtype 2 then return ← smallInC type.appFn!.appArg!
  let some c := type.getAppFn.constName? | return "uint64_t"
  if c == ``Bool then return "_Bool"
  if c == ``Float then return "double"
  if let some (_, size) := sizeOfNumber.find? (·.1 == c) then return s!"uint{8 * size}_t"
  unless (← getEnv).find? c matches some (.inductInfo _) do return "uint64_t"
  if ← isChoice c then return "uint8_t"
  if let some i ← onlyField? c then return ← Meta.withLocalDeclD `x type fun x => do smallInC (← Meta.inferType (.proj c i x))
  return "uint64_t"

/-! The command itself, `c_code`, is in `Compile.lean`. It has to know how many registers the Lean function takes. -/

/-! ## What does a claim trust? -/

/-- The code that a statement of the form `∀ …, Returns … code …` or `∀ …, Runs … code …` is about. -/
partial def codeIn : Expr → Option Name
  | .forallE _ _ b _ => codeIn b
  | .mdata _ e => codeIn e
  | e =>
    if e.isAppOfArity ``Returns 10 then e.getArg! 6 |>.constName?
    else if e.isAppOfArity ``Runs 13 then e.getArg! 8 |>.constName? else none

/-- The function that some code is for: `f`, for `f.arm.code`. -/
def Computer.functionOf (c : Computer) (code : Name) : Name :=
  let f := code.getPrefix
  if !c.names.isAnonymous && c.names.isSuffixOf f then f.getPrefix else f

/-- The conditions of a claim that say what some code does. This looks only at the claim itself. -/
partial def trusted : Expr → List Name
  | .forallE _ d b _ => (codeIn d).toList ++ trusted b
  | .mdata _ e => trusted e
  | _ => []

/-- Something that somebody wrote by hand and that decides what this statement means: what a value looks like, or what `<` is for the numbers of Lean's own library. That's for what C should do. With the wrong one,
no C could ever do it, and then the claim that rests on it would say nothing. -/
partial def byHandIn? (e : Expr) : StateRefT NameSet MetaM (Option Name) := e.getUsedConstants.findM? fun c => do
  if (← get).contains c then return false
  modify (·.insert c)
  let env ← getEnv
  let info ← getConstInfo c
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => [`LeanLean, `Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot
  if (described.getState env).contains c then return (← info.value?.mapM fun v => return (← byHandIn? v).isSome).getD false
  if ours c then return false
  Meta.forallTelescopeReducing info.type fun _ type => do
    let type ← Meta.whnf type
    return (← Meta.isClass? type).isSome && ([``MadeOf, ``Choice, ``Passed].any type.isAppOf || type.getUsedConstants.all ours)

/-- Each `f.within` that `compile_def` wrote from the text of `f`, in this file and in all that it imports. Somebody can write one by hand too, and then nobody knows what it has to do with `f`. -/
initialize fromText : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension { addEntryFn := NameSet.insert, addImportedFn := fun es => es.foldl (fun s e => e.foldl NameSet.insert s) {} }

/-- Does this say that a call of `f` ends, `(f.within k x).isSome = true`? Then the claim about `f` is only about the calls that do. With a `partial` function in it, it also says what the answer is: `f.within k x = some y`. -/
def saysItEnds (f : Name) (p : Expr) : Bool := match p.getAppFnArgs with
  | (``Eq, #[_, o, .const ``Bool.true _]) => o.isAppOfArity ``Option.isSome 2 && about o.appArg!
  | (``Eq, #[_, o, y]) => y.isAppOf ``Option.some && about o
  | _ => false
where about (e : Expr) : Bool := match e.getAppFn.constName? with
  -- For another computer, its name comes in between.
  | some (.str g "within") => g == f || g.getPrefix == f
  | _ => false

/-! `#trusts` is in `Trusts.lean`. It has to know every kind of claim, and most of them come later than this file. -/

end LeanLean.Compile.Command
