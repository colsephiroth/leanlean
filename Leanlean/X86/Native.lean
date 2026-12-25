import Leanlean.X86.Target
import Lean

/-! # From a normal Lean program to the compiled bytes

Lean has its own way to say "the code for this function is something else": `@[extern]`. And it has its own way to say "use this function in place
of that one, because they're proved equal": `@[csimp]`. This file only fills those in.

Lean's compiler goes through C. So the bytes go into the C program as they are, in the part of it that can be run, and C calls them the way it
calls any function on Linux. That's the call that `X86.linux` describes. The C compiler never looks into them.

What this adds to the things we trust: Lean's own compiler and the C compiler, for everything around our bytes, and that they put the bytes in
the program just as they are and call them by the rules.
-/

namespace Leanlean.X86
open Lean Elab Command

/-- The bytes as something that C can call. `type` is how C should see it. -/
def asC (type : String) (code : List Byte) : String :=
  let bytes := ",".intercalate (code.map fun b => toString b.toNat)
  "({ static const unsigned char code[] __attribute__((section(\".text.leanlean\"), aligned(16))) = {" ++ bytes ++ "}; (" ++ type ++ ")code; })"

unsafe def bytesOfUnsafe (code : Name) : CommandElabM (List Byte) := liftCoreM <| evalConst (List Byte) code
/-- Work out what `f.code` is. -/
@[implemented_by bytesOfUnsafe] opaque bytesOf (code : Name) : CommandElabM (List Byte)

/-- `run_code f.code in "type" "how" def g … := …` means that `g` runs the bytes `f.code`. The first text says how C should see the bytes, and
the second how to call them: `CODE` stands for the bytes there, and `#1` for the first argument.

Lean believes this without a proof, as it does with any `@[extern]`. So say next to it why `g` is what the bytes do. -/
elab "run_code " code:ident " in " type:str c:str " def " id:ident sig:Parser.Command.optDeclSig " := " val:term : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo code
  let text := Syntax.mkStrLit <| c.getString.replace "CODE" (asC type.getString (← bytesOf name))
  elabCommand (← `(@[extern $(mkIdent `c):ident inline $text:str] def $id:ident $sig:optDeclSig := $val))

/-- `use_compiled f` means that every Lean program after this runs `f.code` where it says `f`. This is for functions from a number to a number.

It takes the proof as a condition: without `f.compiled` there's an error. It only works in programs that are compiled, not with `#eval`. -/
elab "use_compiled " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let code := name ++ `code
  liftTermElabM do
    unless ← Meta.isDefEq (← getConstInfo name).type (← mkArrow (mkConst ``UInt64) (mkConst ``UInt64)) do
      throwErrorAt f "So far this is only for functions from UInt64 to UInt64, and '{name}' has type{indentExpr (← getConstInfo name).type}"
    unless (← getEnv).contains code do throwErrorAt f "Compile it first, with compile_def."
    let claim ← Meta.withLocalDeclD `x (mkConst ``UInt64) fun x => do
      Meta.mkForallFVars #[x] (← Meta.mkAppM ``Returns #[mkConst ``linux, mkConst code, x, .app (mkConst name) x])
    unless ← Meta.isDefEq (← getConstInfo (name ++ `compiled)).type claim do throwErrorAt f "There's no proof that the code is right."
  let named (n : Name) := mkIdentFrom f (`_root_ ++ n)
  elabCommand (← `(run_code $(named code) in "uint64_t (*)(uint64_t)" "CODE(#1)" def $(named (name ++ `native)) (x : UInt64) : UInt64 := $(named name) x))
  elabCommand (← `(@[csimp] theorem $(named (name ++ `native_eq)) : @$(named name) = @$(named (name ++ `native)) := rfl))

end Leanlean.X86
