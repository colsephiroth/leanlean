import LeanLean.Compile

/-! # From a normal Lean program to the compiled bytes

Lean has its own way to say "the code for this function is something else": `@[extern]`. And it has its own way to say "use this function in place
of that one, because they're proved equal": `@[csimp]`. This file only fills those in.

Lean's compiler goes through C. So the bytes go into the C program as they are, in the part of it that can be run, and C calls them the way it
calls any function on Linux. That's the call that `X86.linux` describes. The C compiler never looks into them.

What this adds to the things we trust: Lean's own compiler and the C compiler, for everything around our bytes, and that they put the bytes in
the program just as they are and call them by the rules.
-/

namespace LeanLean.X86
open Lean Elab Command Compile.Command

/-- The bytes as something that C can call. `type` is how C should see it. -/
def asC (type : String) (code : List Byte) : String :=
  let bytes := ",".intercalate (code.map fun b => toString b.toNat)
  "({ static const unsigned char code[] __attribute__((section(\".text.leanlean\"), aligned(16))) = {" ++ bytes ++ "}; (" ++ type ++ ")code; })"

/-- `run_code f.code in "type" "how" def g … := …` means that `g` runs the bytes `f.code`. The first text says how C should see the bytes, and
the second how to call them: `CODE` stands for the bytes there, and `#1` for the first argument.

Lean believes this without a proof, as it does with any `@[extern]`. So say next to it why `g` is what the bytes do. -/
elab "run_code " code:ident " in " type:str c:str " def " id:ident sig:Parser.Command.optDeclSig " := " val:term : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo code
  let text := Syntax.mkStrLit <| c.getString.replace "CODE" (asC type.getString (← liftCoreM (bytesOf name)))
  elabCommand (← `(@[extern $(mkIdent `c):ident inline $text:str] def $id:ident $sig:optDeclSig := $val))

/-- The same for code that does something in memory that Lean's own programs don't know about, like taking a block from the heap. `g` has no meaning in Lean then, so no proof can say
anything about it. It has to be in `BaseIO`, because it matters when it runs. -/
elab "run_code " code:ident " in " type:str c:str " opaque " id:ident sig:Parser.Command.declSig : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo code
  let text := Syntax.mkStrLit <| c.getString.replace "CODE" (asC type.getString (← liftCoreM (bytesOf name)))
  elabCommand (← `(@[extern $(mkIdent `c):ident inline $text:str] opaque $id:ident $sig:declSig))

/-! ## Memory from Linux

Compiled functions get their memory from a heap, and `Heap.make` makes one out of a block. That block has to come from somewhere, and on Linux that's `mmap`. A program asks once,
when it starts. If Linux says no, there's no heap, and the program knows right away.

This is C, and it's trusted. So is what Linux says: if `mmap` answers with an address, then there really are that many boxes in a row, and nobody else in this program uses them. There's
one thing to know about that. Unless somebody changed its settings, Linux promises more memory than the computer has, and looks for it only when a box is used for the first time. If
there's none left by then, it stops a program. No program can see that coming, whatever language it's in. -/

/-- Ask Linux for `n` boxes in a row, full of zeros. The answer is the address of the first one, or 0 if Linux says no. -/
@[extern c inline "({ void* mmap(void*, size_t, int, int, int, long); void* p = mmap(0, #1, 3, 0x22, -1, 0); p == (void*)-1 ? (uint64_t)0 : (uint64_t)p; })"]
opaque boxesFromLinux (n : UInt64) : BaseIO UInt64

/-- How much of the stack a claim about some code asks for. -/
private def stackIn : Expr → Expr
  | .forallE _ _ b _ => stackIn b
  | .mdata _ e => stackIn e
  | .app _ n => n
  | e => e

/-- What `use_compiled` does. -/
def useCompiled (f : Ident) (trusting : Array Ident := #[]) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let trusting ← trusting.mapM fun c => liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let code := name ++ `code
  liftTermElabM do
    let number := mkConst ``UInt64
    unless ← Meta.isDefEq (← getConstInfo name).type (← mkArrow number number) do
      throwErrorAt f "So far this is only for functions from UInt64 to UInt64, and '{name}' has type{indentExpr (← getConstInfo name).type}"
    unless (← getEnv).contains code do throwErrorAt f "Compile it first, with compile_def."
    let claim := (← getConstInfo (name ++ `compiled)).type
    let trusts := (trusted claim).toArray.map (·.getPrefix)
    let ends (target : Expr) := Meta.withLocalDeclD `x number fun x => do
      Meta.mkForallFVars #[x] (← Meta.mkAppM ``Returns #[target, mkConst code, x, .app (mkConst name) x, stackIn claim])
    let right ← if trusts.isEmpty then ends (mkConst ``linux) else
      Meta.withLocalDeclD `real (mkConst ``RealChip) fun real => do
        let conditions ← trusts.mapM fun c => do
          let some callee := x64.callee? (← getEnv) c | throwErrorAt f "The claim trusts '{c}', and I don't know what that is."
          return (c, ← conditionAt real c callee.stack)
        Meta.withLocalDeclsDND conditions fun that => do Meta.mkForallFVars (#[real] ++ that) (← ends (mkApp (mkConst ``linuxOn) real))
    unless ← Meta.isDefEq claim right do throwErrorAt f "There's no proof that the code is right."
    for c in trusts do
      unless trusting.contains c do
        throwErrorAt f "This is right only if the C code of '{c}' does what it should, and nobody has proved that.\nTo use it anyway, say so: use_compiled {name} trusting {c}."
  let named (n : Name) := mkIdentFrom f (`_root_ ++ n)
  elabCommand (← `(run_code $(named code) in "uint64_t (*)(uint64_t)" "CODE(#1)" def $(named (name ++ `native)) (x : UInt64) : UInt64 := $(named name) x))
  elabCommand (← `(@[csimp] theorem $(named (name ++ `native_eq)) : @$(named name) = @$(named (name ++ `native)) := rfl))

/-- `use_compiled f` means that every Lean program after this runs `f.code` where it says `f`. This is for functions from a number to a number.

It takes the proof as a condition: without `f.compiled` there's an error. If that claim rests on C that nobody has proved, there's an error too, unless
you say `use_compiled f trusting g`. It only works in programs that are compiled, not with `#eval`.

Nobody checks beforehand that there's enough stack left. `f.compiled` says how much it takes. Linux stops a program that runs out. -/
elab (name := useCompiledCmd) "use_compiled " f:ident : command => useCompiled f

@[inherit_doc useCompiledCmd]
elab "use_compiled " f:ident &" trusting" cs:(ppSpace ident)+ : command => useCompiled f (cs.map fun c => ⟨c.raw⟩)

end LeanLean.X86
