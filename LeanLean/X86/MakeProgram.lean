import LeanLean.X86.Start

/-! # Layer 6: from a Lean `main` to a file that Linux can run

`compile_program main` takes an ordinary Lean program and makes a program file that has nothing in it from Lean's runtime or from C, with a proof of what it prints. So far that's for programs
that print one number.

What's proved is about the text: `main.prints` says which bytes come out. It doesn't say that `main` prints them, and it can't. Lean itself doesn't say what `IO.println` does: that's a piece
of C with no meaning in Lean. The command goes by what everybody knows it does, which is to print `toString x` and end the line. If that were wrong, `main.prints` would still be right. -/

namespace LeanLean.X86
open Lean Meta Elab Command Compile.Command

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-- The number that a program prints, and its type. It has to look like `IO.println x`. -/
def printed (name : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo name
  let some value := info.value? | throwError "I can't look into '{name}'."
  unless ← isDefEq info.type (mkApp (mkConst ``IO) (mkConst ``Unit)) do throwError "A program has the type IO Unit, and '{name}' has the type{indentExpr info.type}"
  let (``IO.println, #[α, how, x]) := (← zetaReduce value).consumeMData.getAppFnArgs |
    throwError "So far I can only make a program that prints one number, like this:\n  def {name.getString!} : IO Unit := IO.println (gcd 1071 462)"
  unless [``Nat, ``UInt64].any (← whnfR α).isConstOf do throwError "So far a program can print a Nat or a UInt64, and this has the type{indentExpr α}"
  -- Somebody could have another idea of how to write a number.
  unless ← isDefEq how (← synthInstance (mkApp (mkConst ``ToString [0]) (← whnfR α))) do throwError "So far a program can only print a number the way Lean normally does."
  return (x, ← whnfR α)

/-- `compile_program f`, for a program `f : IO Unit` that's `IO.println x`, makes

- `f.answer`: the number that it prints, as a function without an argument. That's what `compile_def` compiles.
- `f.file`: the program file. `writeProgram` puts it on the disk.
- `f.prints`: the proof that the file prints that number and quits. If the number is a `Nat`, this has a condition: it has to fit in a register. For a `UInt64` there's nothing to show. -/
elab "compile_program " f:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let (x, α) ← printed name
  let (answer, file, prints) := (name ++ `answer, name ++ `file, name ++ `prints)
  if (← getEnv).contains file then throwError "'{name}' is compiled already."
  let before ← getEnv
  try
    addDecl <| .defnDecl { name := answer, levelParams := [], type := mkForall `u .default (mkConst ``Unit) α, value := mkLambda `u .default (mkConst ``Unit) x, hints := .abbrev, safety := .safe }
    addDocStringCore answer s!"The number that `{name}` prints."
    compile x86 (mkIdentFrom f (`_root_ ++ answer))
    let code := mkConst (answer ++ `code)
    let compiled := mkApp (mkConst (answer ++ `compiled)) (mkConst ``Unit.unit)
    forallTelescope (← inferType compiled) fun fits said => do
      let stack := said.appArg!
      addAndCompile <| .defnDecl { name := file, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := mkApp2 (mkConst ``numberFile) code stack, hints := .abbrev, safety := .safe }
      let size := s!"{(← bytesOf file).length} bytes"
      addDocStringCore file s!"The program file of `{name}`, for x86-64 with Linux. It has {size}, and the code that works out the number is some of them."
      Compile.Costs.sayOnHover f name s!"For {x86.name}: a program file of {size}."
      let short ← mkDecideProof (← mkAppM ``LT.lt #[← mkAppM ``List.length #[code], mkNatLit (2 ^ 26)])
      let proof := mkAppN (mkConst (if α.isConstOf ``Nat then ``prints_nat else ``prints_uint64)) #[code, mkApp (mkConst answer) (mkConst ``Unit.unit), stack, mkAppN compiled fits, short]
      let text ← mkAppM ``HAppend.hAppend #[← mkAppM ``toString #[x], mkStrLit "\n"]
      -- The condition is about the number itself, and not about a name that we made up for it.
      let conditions ← fits.mapIdxM fun i h => do
        return (if fits.size == 1 then `answer_fits else .mkSimple s!"answer_fits_{i}", (← inferType h).replace fun e => if e.isAppOfArity answer 1 then some x else none)
      let claim ← withLocalDeclsDND conditions fun hs => mkForallFVars hs (mkApp2 (mkConst ``Prints) (mkConst file) text)
      addDecl <| .thmDecl { name := prints, levelParams := [], type := claim, value := ← mkLambdaFVars fits proof }
      addDocStringCore prints s!"Linux starts the file of `{name}`, and it prints that number, ends the line and quits. It's Safe from the first instruction to the last."
  catch e =>
    setEnv before
    throw e

/-- Put a program file on the disk, as something that can be run. -/
def writeProgram (path : System.FilePath) (file : List Byte) : IO Unit := do
  IO.FS.writeBinFile path ⟨(file.map UInt8.ofBitVec).toArray⟩
  let all : IO.AccessRight := { read := true, write := false, execution := true }
  IO.setAccessRights path { user := { all with write := true }, group := all, other := all }

end LeanLean.X86
