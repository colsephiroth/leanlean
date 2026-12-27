import LeanLean.New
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
/-- Work out what `f.code` is. -/
@[implemented_by bytesOfUnsafe] opaque bytesOf (code : Name) : CoreM (List Byte)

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

/-- Let Lean's own C compiler turn a bit of C into bytes. -/
def compileC (computer : Computer) (source name : String) : IO (Except String (List Byte)) := do
  let clang := (← IO.appDir) / "clang"
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "code.c") source
    let out ← IO.Process.output { cmd := clang.toString, args := #["-c", "-Os", "-Wall", "-Werror", s!"--target={computer.triple}", "-ffreestanding",
      "-Duint8_t=__UINT8_TYPE__", "-Duint64_t=__UINT64_TYPE__", "-fno-asynchronous-unwind-tables", "-fno-stack-protector"] ++ computer.flags ++ #[
      (dir / "code.c").toString, "-o", (dir / "code.o").toString] }
    if out.exitCode ≠ 0 then return .error s!"The C compiler says:\n{out.stderr.replace dir.toString ""}"
    return functionIn computer (← IO.FS.readBinFile (dir / "code.o")) name

def cCode (computer : Computer) (f n : Syntax) (source : TSyntax `str) (stack : Nat) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if (computer.callee? (← getEnv) name).isSome then throwErrorAt f "'{name}' has machine code already."
  unless stack < 2 ^ 31 do throwErrorAt n "That's more stack than a function may ask for."
  let symbol := (getExternNameFor (← getEnv) `c name).getD name.getString!
  let bytes ← match ← compileC computer source.getString symbol with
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

The C gets the numbers that `f`'s argument is made of, one after the other. For a block that's `uint64_t size, uint8_t* address`. -/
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

def showTrusts (computer : Computer) (f : Syntax) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let some info := (← getEnv).find? (name ++ computer.names ++ `compiled) |
    if let some { isC := true, .. } := computer.callee? (← getEnv) name then
      logInfoAt f m!"'{name}' is C itself. Nobody has proved what it does."
    else throwErrorAt f "There's no claim about the machine code of '{name}'."
  unless codeIn info.type = some (name ++ computer.names ++ `code) do
    throwErrorAt f "'{name ++ computer.names}.compiled' isn't a claim about '{name ++ computer.names}.code'."
  -- `Returns` takes the answer second to last, and that's `f` with its arguments.
  let conditions ← liftTermElabM <| Meta.forallTelescope info.type fun xs claim => do
    let its := (claim.getArg! (if claim.isAppOf ``Runs then 10 else 8)).getAppArgs
    -- Whether a number fits, or whether two blocks are apart, is for whoever calls the function to know. That's no code.
    let aboutArguments (p : Expr) := [``LT.lt, ``Piece.Apart, ``Heap.Keepable].any p.isAppOf
    (← xs.filterM fun x => do return !its.contains x && (← Meta.isProp (← Meta.inferType x)) && !aboutArguments (← Meta.inferType x)).mapM fun x => do
      let type ← Meta.inferType x
      match codeIn type with
      | some c => return m!"{computer.functionOf c}"
      | none => return m!"{← Meta.ppExpr type}"
  if conditions.isEmpty then logInfoAt f m!"'{name}' trusts no other code. It's proved all the way down."
  else logInfoAt f m!"'{name}' trusts this code to do what it should, without a proof: {MessageData.joinSep conditions.toList ", "}"

/-- `#trusts f` says what the claim about `f`'s machine code takes for granted, and `#trusts f for arm` does the same for Arm. It reads the claim itself. Every condition counts that
isn't one of `f`'s own arguments, so one that's hidden behind another name shows up too. For a function that's proved all the way down, there's nothing. -/
elab (name := trustsCmd) "#trusts " f:ident : command => showTrusts x64 f

@[inherit_doc trustsCmd]
elab "#trusts " f:ident " for " &"arm" : command => showTrusts arm64 f

end LeanLean.Compile.Command
