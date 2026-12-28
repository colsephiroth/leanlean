import LeanLean.Describe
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

Why `linuxOn real` and not `linux`? Our description of the chip gives a meaning to thirty-five instructions, and C uses many more. For `linux`, the condition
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
  flags  := #["-fcf-protection=none"]

def arm64 : Computer where
  name   := "Arm"
  names  := `arm
  triple := "aarch64-unknown-linux-gnu"
  number := 183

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
and a condition about the bytes alone would be false. -/

/-- The number in `n` bytes from `at_` on, lowest first. -/
private def little (b : ByteArray) (at_ n : Nat) : Nat := (List.range n).foldr (fun k r => r * 256 + (b.get! (at_ + k)).toNat) 0

/-- The text from `at_` on, up to the first 0. -/
private partial def textAt (b : ByteArray) (at_ : Nat) (s : String := "") : String :=
  if b.size ≤ at_ || b.get! at_ = 0 then s else textAt b (at_ + 1) (s.push (Char.ofNat (b.get! at_).toNat))

/-- The bytes of the one function called `name` in an object file. -/
def functionIn (computer : Computer) (o : ByteArray) (name : String) : Except String (List Byte) := do
  unless 64 ≤ o.size && little o 0 4 = 0x464c457f && little o 18 2 = computer.number do throw s!"That's not an object file for {computer.name}."
  let part (i : Nat) := little o 40 8 + i * 64
  let start (i : Nat) := little o (part i + 24) 8
  let size (i : Nat) := little o (part i + 32) 8
  let names := little o 62 2
  let mut text : Option Nat := none
  let mut symbols : Option Nat := none
  for i in [0:little o 60 2] do
    let called := textAt o (start names + little o (part i) 4)
    let kind := little o (part i + 4) 4
    if size i = 0 then continue
    if called = ".text" then text := some i
    else if kind = 2 then symbols := some i
    else if kind = 4 || kind = 9 then
      throw "It uses something that isn't in here, like another function or a variable of its own. So these bytes alone can't do what it does."
    else if little o (part i + 8) 8 / 2 % 2 = 1 then
      throw s!"It has memory of its own ({called}). Nobody hands that over in a call, so the condition would be false."
  let some code := text | throw "There's no code in it."
  let some table := symbols | throw "There's no function in it."
  let mut found := false
  for k in [0:size table / 24] do
    let s := start table + k * 24
    if o.get! (s + 4) / 16 = 1 && little o (s + 6) 2 ≠ 0 then
      let called := textAt o (start (little o (part table + 40) 4) + little o s 4)
      unless called = name && little o (s + 8) 8 = 0 do throw s!"There should be one function in it, called '{name}', and this has '{called}'."
      found := true
  unless found do throw s!"There's no function called '{name}' in it."
  return (List.range (size code)).map fun k => (o.get! (start code + k)).toBitVec

/-- Run Lean's own C compiler on a bit of C, and go on with what it says. -/
private def clang {α : Type} (computer : Computer) (source : String) (args : Array String) (then_ : String → IO (Except String α)) : IO (Except String α) := do
  let clang := (← IO.appDir) / "clang"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "code.c") source
    let out ← IO.Process.output { cmd := clang.toString, args := args ++ computer.flags ++ #["-Wall", "-Werror", s!"--target={computer.triple}", "-ffreestanding",
      "-Duint8_t=__UINT8_TYPE__", "-Duint16_t=__UINT16_TYPE__", "-Duint32_t=__UINT32_TYPE__", "-Duint64_t=__UINT64_TYPE__", (dir / "code.c").toString] }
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

Assembly inside the C can still move the stack pointer by itself. If it says so, the C compiler refuses it, and if it doesn't, nobody notices. -/

/-- Let the C compiler turn a bit of C into the bytes of the function called `name`. -/
private def bytesOfC (computer : Computer) (source name : String) : IO (Except String (List Byte)) :=
  IO.FS.withTempDir fun dir => do
    let o := dir / "code.o"
    clang computer source #["-c", "-Os", "-fno-asynchronous-unwind-tables", "-fno-stack-protector", "-fstack-clash-protection", "-mstack-probe-size=2048", "-fstack-usage", "-o", o.toString] fun _ => do
      if ((← IO.FS.readFile (dir / "code.su")).splitOn "\tdynamic").length ≠ 1 then
        return .error "Its piece of the stack grows while it runs, like for an array with a size that isn't fixed. Then nobody can say beforehand how much it needs, and it could go past the end of the stack \
          without anybody noticing. Give the array a fixed size."
      return functionIn computer (← IO.FS.readBinFile o) name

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

Nobody has to trust this. It's a way to get bytes for which the condition can be true. -/

/-- What C calls the whole numbers that fit in a register, and if they fill it. -/
private def wholeNumbers : List (String × Bool) := [("_Bool", false), ("char", false), ("signed char", false), ("unsigned char", false), ("short", false), ("unsigned short", false),
  ("int", false), ("unsigned int", false), ("long", true), ("unsigned long", true), ("long long", true), ("unsigned long long", true)]

/-- What a function in C gets or gives. -/
private inductive Kind where
  | number (fills : Bool)
  | address
  /-- With the type of each field. -/
  | struct (fields : Array Kind)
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

private partial def Said.kindOf (c : Said) (type : String) (deep : Nat := 4) : Kind :=
  let type := (type.replace "const " "").replace "volatile " ""
  let struct (is : Json → Bool) : Kind :=
    match c.all.find? fun d => textOf d "kind" == "RecordDecl" && textOf d "tagUsed" == "struct" && (d.getObjValAs? Bool "completeDefinition").toOption == some true && is d with
    | some d => if deep = 0 then .other else
      .struct <| (Said.of d).all.filter (textOf · "kind" == "FieldDecl") |>.map fun f => if (f.getObjVal? "isBitfield").toOption.isSome then .other else c.kindOf (typeIn f) (deep - 1)
    | none => .other
  if type.contains '*' then .address
  else if type == "void" then .nothing
  else if type == "__int128" || type == "unsigned __int128" then .struct #[.number true, .number true]
  else if let some (_, fills) := wholeNumbers.find? (·.1 == type) then .number fills
  else if type.startsWith "enum " then .number false
  else if let some d := c.all.find? fun d => textOf d "kind" == "TypedefDecl" && textOf d "name" == type then
    if (typeIn d).startsWith "struct " then struct fun s => some (textOf s "id") == meantBy? d
    else if deep = 0 then .other else c.kindOf (typeIn d) (deep - 1)
  else if type.startsWith "struct " then struct fun s => "struct " ++ textOf s "name" == type
  else .other

/-- Does an answer like this fill every register that it comes back in? A structure of up to two numbers comes back in one register each if they take eight boxes each. -/
private def Kind.fills : Kind → Bool
  | .number f => f
  | .address => true
  | .struct fs => 0 < fs.size && fs.size ≤ 2 && fs.all fun | .number f => f | .address => true | _ => false
  | .nothing => true
  | .other => false

/-- The C with a function around `name` that gets and gives whole registers. An answer that's a number becomes an `answer` first, the way C turns one number into another. -/
private def wrapped (c : Said) (source name answer : String) : Except String String := do
  let some f := c.all.findRev? fun d => textOf d "kind" == "FunctionDecl" && textOf d "name" == name | throw s!"There's no function called '{name}' in it."
  let mut takes := #[]
  for p in (Said.of f).all do
    unless textOf p "kind" == "ParmVarDecl" do continue
    let type := typeIn p
    let own := textOf ((p.getObjVal? "type").toOption.getD .null) "qualType"
    match c.kindOf type with
    | .number _ => takes := takes.push s!"uint64_t a{takes.size}"
    | .address | .struct _ => takes := takes.push s!"__typeof__({own}) a{takes.size}"
    | _ => throw s!"'{name}' gets a '{own}'. So far C can only get whole numbers, addresses and structures of those."
  let type := (((typeIn f).splitOn " (").head!)
  let call := s!"{name}({", ".intercalate ((List.range takes.size).map fun i => s!"a{i}")})"
  let kind := c.kindOf type
  let (gives, back) ← match kind with
    | .number _ => pure ("uint64_t", s!"return ({answer}){call};")
    | .nothing => pure ("void", s!"{call};")
    | _ =>
      unless kind.fills do
        throw s!"'{name}' answers with a '{type}'. That can leave something else in a part of the registers, and nothing clears it. So far C can answer with a whole number, an address, \
          or a structure of one or two numbers or addresses that take 8 bytes each, like a uint64_t."
      pure (s!"__typeof__({type})", s!"return {call};")
  return "\n".intercalate ["#pragma clang attribute push(__attribute__((internal_linkage)), apply_to = function)", source, "#pragma clang attribute pop",
    s!"{gives} {around}({if takes.isEmpty then "void" else ", ".intercalate takes.toList}) \{ [[clang::always_inline]] {back} }", ""]
where around := "leanlean_call"

/-- Let Lean's own C compiler turn a bit of C into bytes. They get and give whole registers, and `answer` is what C calls the type of the Lean function's answer. -/
def compileC (computer : Computer) (source name answer : String) : IO (Except String (List Byte)) := do
  -- First just as it is. If there's anything wrong with it, that's about the C that somebody wrote.
  if let .error why ← bytesOfC computer source name then return .error why
  let around ← clang computer source #["-fsyntax-only", "-Xclang", "-ast-dump=json"] fun said => return do
    wrapped (.of (← Json.parse said)) source name answer
  match around with
  | .error why => return .error why
  | .ok around => bytesOfC computer around "leanlean_call"

/-- What C calls the type of an answer. Everything that isn't a smaller number fills its register. -/
partial def smallInC (type : Expr) : MetaM String := do
  let type ← Meta.whnf type
  if type.isAppOfArity ``Subtype 2 then return ← smallInC type.appFn!.appArg!
  let some c := type.getAppFn.constName? | return "uint64_t"
  if c == ``Bool then return "_Bool"
  if let some (_, size) := sizeOfNumber.find? (·.1 == c) then return s!"uint{8 * size}_t"
  unless (← getEnv).find? c matches some (.inductInfo _) do return "uint64_t"
  if ← isChoice c then return "uint8_t"
  if let some i ← onlyField? c then return ← Meta.withLocalDeclD `x type fun x => do smallInC (← Meta.inferType (.proj c i x))
  return "uint64_t"

def cCode (computer : Computer) (f n : Syntax) (source : TSyntax `str) (stack : Nat) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if (computer.callee? (← getEnv) name).isSome then throwErrorAt f "'{name}' has machine code already."
  unless stack < 2 ^ 31 do throwErrorAt n "That's more stack than a function may ask for."
  let symbol := (getExternNameFor (← getEnv) `c name).getD name.getString!
  let answer ← liftTermElabM do Meta.forallTelescopeReducing (← getConstInfo name).type fun _ type => smallInC type
  let bytes ← match ← compileC computer source.getString symbol answer with
    | .ok bytes => pure bytes
    | .error why => throwErrorAt source why
  let code := name ++ computer.names ++ `code
  liftCoreM do
    addAndCompile <| .defnDecl
      { name := code, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := toExpr bytes
        hints := .abbrev, safety := .safe }
    addDocStringCore code s!"What a C compiler made of the C code for `{name}`. Nobody has proved that it does what `{name}` says."
  modifyEnv (callees.addEntry · (name ++ computer.names, { stack, isC := true, trusts := #[name] }))

/-- `c_code f stack n := "…"` says that this bit of C is the code for the Lean function `f`, and that it needs `n` boxes of the stack at most. It makes
`f.code`, the bytes that Lean's own C compiler turns it into. `c_code f for arm stack n := "…"` does the same for a 64-bit Arm, and makes `f.arm.code`.

Nobody proves here that the C does what `f` says. Any claim that rests on it has that as a condition.

Nobody checks `n` either. All of the C's own data counts, also the parts that it never uses, because the C touches the stack on its way down. If there's less stack left than it needs, Linux stops the program.

The C gets the numbers that `f`'s argument is made of, one after the other. For a block that's `uint64_t size, uint8_t* address`. A number can have any type in C that it fits in, like
`uint8_t` or `_Bool`: the bytes clear what C leaves in the rest of the register. Two numbers come back as a structure of two that take 8 bytes each. -/
elab (name := cCodeCmd) "c_code " f:ident &" stack " n:num " := " source:str : command => cCode x64 f n source n.getNat

@[inherit_doc cCodeCmd]
elab "c_code " f:ident " for " &"arm" &" stack " n:num " := " source:str : command => cCode arm64 f n source n.getNat

/-! ## What does a claim trust? -/

/-- The code that a statement of the form `∀ …, Returns … code …` or `∀ …, Runs … code …` is about. -/
private partial def codeIn : Expr → Option Name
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

/-- Does this say that a call of `f` ends, `(f.within k x).isSome = true`? Then the claim about `f` is only about the calls that do. -/
def saysItEnds (f : Name) (p : Expr) : Bool := match p.getAppFnArgs with
  | (``Eq, #[_, o, .const ``Bool.true _]) => o.isAppOfArity ``Option.isSome 2 && about o.appArg!
  | _ => false
where about (e : Expr) : Bool := match e.getAppFn.constName? with
  -- For another computer, its name comes in between.
  | some (.str g "within") => g == f || g.getPrefix == f
  | _ => false

def showTrusts (computer : Computer) (f : Syntax) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let some info := (← getEnv).find? (name ++ computer.names ++ `compiled) |
    if let some { isC := true, .. } := computer.callee? (← getEnv) name then
      logInfoAt f m!"'{name}' is C itself. Nobody has proved what it does."
    else throwErrorAt f "There's no claim about the machine code of '{name}'."
  unless codeIn info.type = some (name ++ computer.names ++ `code) do
    throwErrorAt f "'{name ++ computer.names}.compiled' isn't a claim about '{name ++ computer.names}.code'."
  -- `Returns` takes the answer second to last, and that's `f` with its arguments.
  let (conditions, ends) ← liftTermElabM <| Meta.forallTelescope info.type fun xs claim => do
    let ends ← xs.anyM fun x => return saysItEnds name (← Meta.inferType x)
    let xs ← xs.filterM fun x => return !saysItEnds name (← Meta.inferType x)
    let its := (claim.getArg! (if claim.isAppOf ``Runs then 10 else 8)).getAppArgs
    -- Whether a number fits, or whether two blocks are apart, is for whoever calls the function to know. That's no code.
    let aboutArguments (p : Expr) := [``LT.lt, ``Piece.Apart, ``Heap.Keepable].any p.isAppOf
    let conditions ← (← xs.filterM fun x => do return !its.contains x && (← Meta.isProp (← Meta.inferType x)) && !aboutArguments (← Meta.inferType x)).mapM fun x => do
      let type ← Meta.inferType x
      match codeIn type with
      | some c => return m!"{computer.functionOf c}"
      | none => return m!"{← Meta.ppExpr type}"
    return (conditions, ends)
  let ends : MessageData := if ends then m!"\nNobody proved that every call of '{name}' ends, so the claim is only about the calls that do. It says nothing about a call that goes on forever." else m!""
  if conditions.isEmpty then logInfoAt f m!"'{name}' trusts no other code. It's proved all the way down.{ends}"
  else logInfoAt f m!"'{name}' trusts this code to do what it should, without a proof: {MessageData.joinSep conditions.toList ", "}{ends}"

/-- `#trusts f` says what the claim about `f`'s machine code takes for granted, and `#trusts f for arm` does the same for Arm. It reads the claim itself. Every condition counts that
isn't one of `f`'s own arguments, so one that's hidden behind another name shows up too. For a function that's proved all the way down, there's nothing. -/
elab (name := trustsCmd) "#trusts " f:ident : command => showTrusts x64 f

@[inherit_doc trustsCmd]
elab "#trusts " f:ident " for " &"arm" : command => showTrusts arm64 f

end LeanLean.Compile.Command
