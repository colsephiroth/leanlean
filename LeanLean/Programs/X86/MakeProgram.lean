import LeanLean.Programs.X86.Pictures
import LeanLean.Compiler.Making
import LeanLean.Compiler.Trusts

/-! # Layer 6: from a Lean `main` to a file that Linux can run

`compile_program main` takes an ordinary Lean program and makes a program file that has nothing in it from Lean's runtime or from C, with a proof of what it prints. So far that's for two
kinds of programs: some print one number, and some show one picture after the other.

What's proved is about the text: `main.prints` says which bytes come out. It doesn't say that `main` prints them, and it can't. Lean itself doesn't say what `IO.println` does: that's a piece
of C with no meaning in Lean. The command goes by what everybody knows it does, which is to print `toString x` and end the line. If that were wrong, `main.prints` would still be right. The same goes for
`IO.print`, `IO.sleep` and `main.plays`. -/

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
    throwError "So far I can only make a program that prints one number, like this:\n  def {name.getString!} : IO Unit := IO.println (gcd 1071 462)\nOr one that shows one picture after the other. The comment of `compile_program` has an example."
  unless [``Nat, ``UInt64].any (← whnfR α).isConstOf do throwError "So far a program can print a Nat or a UInt64, and this has the type{indentExpr α}"
  -- Somebody could have another idea of how to write a number.
  unless ← isDefEq how (← synthInstance (mkApp (mkConst ``ToString [0]) (← whnfR α))) do throwError "So far a program can only print a number the way Lean normally does."
  return (x, ← whnfR α)

/-- **English:** this is what a program with pictures looks like. Start with `first`. Then `count` times: print the text for what we have, wait for `ms` thousandths of a second, and go on to the next one. -/
def showing {σ : Type} (first : σ) (look : σ → String) (next : σ → σ) (count : Nat) (ms : UInt32) : IO Unit := do
  let mut now := first
  for _ in [0:count] do
    IO.print (look now)
    IO.sleep ms
    now := next now

/-- The parts of a program that shows pictures. -/
structure Showing where
  σ     : Expr
  first : Expr
  look  : Expr
  next  : Expr
  count : Nat
  ms    : Nat

/-- Is this a program that shows pictures? Lean itself finds out, by looking whether it's the same as `showing` for some parts. -/
def showing? (value : Expr) : MetaM (Option Showing) := do
  let some parts ← withNewMCtxDepth do
    let σ ← mkFreshExprMVar (mkSort 1)
    let first ← mkFreshExprMVar σ
    let look ← mkFreshExprMVar (← mkArrow σ (mkConst ``String))
    let next ← mkFreshExprMVar (← mkArrow σ σ)
    let count ← mkFreshExprMVar (mkConst ``Nat)
    let ms ← mkFreshExprMVar (mkConst ``UInt32)
    let some wanted := (← getConstInfo ``showing).value? | return none
    unless ← isDefEq value (← zetaReduce (wanted.beta #[σ, first, look, next, count, ms])) do return none
    let parts ← [σ, first, look, next, count, ms].mapM fun e => return (← instantiateMVars e).eta
    return if parts.any (·.hasExprMVar) then none else some parts
    | return none
  let [σ, first, look, next, count, ms] := parts | return none
  let some count ← getNatValue? (← instantiateMVars count) | throwError "How many pictures there are has to be a number that's written there, and this is{indentExpr count}"
  let some ms := (← whnf (mkApp (mkConst ``UInt32.toNat) ms)).rawNatLit? | throwError "How long to wait has to be a number that's written there, and this is{indentExpr ms}"
  return some ⟨σ, first, look, next, count, ms⟩

/-- Compile one part of a program, and give back the name that it has. A part without a name gets one: that's `part`. -/
def compilePart (f : Ident) (part : Name) (e : Expr) : TermElabM Name := do
  let name ← match e with
    | .const c [] => pure c
    | _ => do
      addAndCompile <| .defnDecl { name := part, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }
      enableRealizationsForConst part
      pure part
  unless (← getEnv).contains (name ++ `compiled) do
    unless ← makesValue name do throwError "So far a program can only show pictures if this makes a new value or text, and it doesn't:{indentExpr e}"
    compileMaking x86 (mkIdentFrom f (`_root_ ++ name))
  return name

/-- The program that writes the file to the disk runs, too. So this makes sure that the bytes it gets are the ones that the proof is about, whatever anybody put in the place of a part of them. It gives back how long the file is. -/
def packFile (file : Name) : MetaM String := do
  let bytes ← bytesOf file
  -- Lean likes to check proofs in the background. Here we wait for it.
  try withOptions (Elab.async.set · false) <| addPacked file bytes
  catch e => discard <| provedBytes file; throw e
  return s!"{bytes.length} bytes"

/-- A claim about a whole program starts with Linux starting it, and nothing there says so far which setting for numbers with a decimal point the chip has then. -/
def notOnPoints (g : Name) : MetaM Unit := do
  let claim := (← getConstInfo (g ++ `compiled)).type
  if claim.isForall && claim.bindingDomain!.isConstOf ``RealChip then
    throwError "So far a whole program can't calculate with numbers with a decimal point. What only looks at their bits works, like -x, x.abs and x.isNaN."
  if claim.isForall then
    if let some (f, h) ← Compile.Trusts.standsIn? claim.bindingDomain! then
      throwError "So far a whole program can't go by '{f}' being the same as '{h}'. Nobody can prove that, and the claim about a program has no place for it yet."

/-- What `compile_program` does with a program that shows pictures. -/
def compilePictures (f : Ident) (name : Name) (it : Showing) (mega : Nat) : TermElabM Unit := do
  let (file, plays) := (name ++ `file, name ++ `plays)
  let first ← compilePart f (name ++ `first) it.first
  let look ← compilePart f (name ++ `look) it.look
  let next ← compilePart f (name ++ `next) it.next
  let deepest (g : Name) : MetaM Nat := do
    let says := (← getConstInfo (g ++ `compiled)).type
    forallTelescope says fun _ said => do
      unless said.isAppOf ``Makes do throwError "So far a program can only show pictures if '{g}' makes a new value or text, whatever it gets."
      let some k ← getNatValue? said.appArg! | throwError "I can't see how much of the stack '{g}' needs."
      return k
  let k := max (← deepest first) (max (← deepest look) (← deepest next))
  let nanos := it.ms * 10 ^ 6
  let pool := mega * 2 ^ 20
  let codes := [first, look, next].map fun g => mkConst (g ++ `code)
  let numbers := [k, pool, it.count, nanos].map mkNatLit
  addAndCompile <| .defnDecl { name := file, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := mkAppN (mkConst ``picturesFile) (codes ++ numbers).toArray, hints := .abbrev, safety := .safe }
  let size ← packFile file
  addDocStringCore file s!"The program file of `{name}`, for x86-64 with Linux. It has {size}, and {mega} MB of memory for the values that it makes."
  Compile.Costs.sayOnHover f name s!"For {x86.name}: a program file of {size}, with {mega} MB of memory for the values that it makes."
  -- Everything but the last condition is about numbers that we have here.
  let given (e : Expr) : Option Expr := some e
  -- If one of the three goes by a `USize` having 64 bits, then so does the program.
  let goesByWide (g : Name) : TermElabM Bool := do
    let claim := (← getConstInfo (g ++ `compiled)).type
    return claim.isForall && claim.bindingDomain! == usizeIsWide
  for g in [first, look, next] do notOnPoints g
  let wide ← [first, look, next].anyM goesByWide
  withLocalDeclsDND (if wide then #[(`usize_is_64, usizeIsWide)] else #[]) fun hs => do
  let right ← [first, look, next].mapM fun g => return if ← goesByWide g then mkAppN (mkConst (g ++ `compiled)) hs else mkConst (g ++ `compiled)
  let six : List (Option Expr) := List.replicate 6 none
  let mut proof ← mkAppOptM ``plays_pictures
    ([given it.σ, none, given it.first, given it.look, given it.next] ++ codes.map given ++ six ++ numbers.map given ++ right.map given).toArray
  for _ in List.range 5 do
    let .forallE _ easy _ _ ← whnfR (← inferType proof) | throwError "I lost track of what's left to show."
    proof := mkApp proof (← mkDecideProof easy)
  let claim ← instantiateMVars (← inferType proof)
  let .forallE _ enough _ _ := claim | throwError "I lost track of what's left to show."
  let says := mkApp2 (mkConst ``Plays) (mkConst file) (← mkAppM ``reel #[it.look, it.next, mkNatLit nanos, mkNatLit it.count, it.first])
  addDecl <| .thmDecl { name := plays, levelParams := [], type := ← mkForallFVars hs (.forallE `enough enough says .default), value := ← mkLambdaFVars hs (← instantiateMVars proof) }
  addDocStringCore plays s!"Linux starts the file of `{name}`, and it prints the text for the first value, waits, goes on to the next value, and so on, {it.count} times. Then it quits. It's Safe from the first instruction to the last.
The condition is that the values fit in the {mega} MB that the program brings along{if wide then ", and that a `USize` has 64 bits" else ""}."

/-- `compile_program f`, for a program `f : IO Unit` that's `IO.println x`, makes

- `f.answer`: the number that it prints, as a function without an argument. That's what `compile_def` compiles.
- `f.file`: the program file. `writeProgram` puts it on the disk.
- `f.prints`: the proof that the file prints that number and quits. If the number is a `Nat`, this has a condition: it has to fit in a register. For a `UInt64` there's nothing to show.

A program can also show pictures. It looks like this, for any `first`, `look` and `next` that make values:

```
def main : IO Unit := do
  let mut now := first
  for _ in [0:100] do
    IO.print (look now)
    IO.sleep 50
    now := next now

compile_program main with 64 MB
```

That makes `main.file` too, and `main.plays`: the proof that the file prints the first picture, waits, prints the next one, and so on, and quits after the last one. This has a condition as well: all the values have to fit in the
memory that the program brings along. What's after `with` says how much that is. -/
syntax "compile_program " ident (" with " num &" MB")? : command

/-- What `compile_program` does with a program that prints one number. -/
def compileNumber (f : Ident) (name : Name) : MetaM Unit := do
  let (x, α) ← printed name
  let (answer, file, prints) := (name ++ `answer, name ++ `file, name ++ `prints)
  addDecl <| .defnDecl { name := answer, levelParams := [], type := mkForall `u .default (mkConst ``Unit) α, value := mkLambda `u .default (mkConst ``Unit) x, hints := .abbrev, safety := .safe }
  addDocStringCore answer s!"The number that `{name}` prints."
  compile x86 (mkIdentFrom f (`_root_ ++ answer))
  let code := mkConst (answer ++ `code)
  -- It can go by a `USize` having 64 bits, and then the program does too.
  notOnPoints answer
  let whole := (← getConstInfo (answer ++ `compiled)).type
  withLocalDeclsDND (if whole.bindingDomain! == usizeIsWide then #[(`usize_is_64, usizeIsWide)] else #[]) fun wide => do
  let compiled := mkApp (mkAppN (mkConst (answer ++ `compiled)) wide) (mkConst ``Unit.unit)
  forallTelescope (← inferType compiled) fun fits said => do
    let stack := said.appArg!
    addAndCompile <| .defnDecl { name := file, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Byte), value := mkApp2 (mkConst ``numberFile) code stack, hints := .abbrev, safety := .safe }
    let size ← packFile file
    addDocStringCore file s!"The program file of `{name}`, for x86-64 with Linux. It has {size}, and the code that works out the number is some of them."
    Compile.Costs.sayOnHover f name s!"For {x86.name}: a program file of {size}."
    let short ← mkDecideProof (← mkAppM ``LT.lt #[← mkAppM ``List.length #[code], mkNatLit (2 ^ 26)])
    let proof := mkAppN (mkConst (if α.isConstOf ``Nat then ``prints_nat else ``prints_uint64)) #[code, mkApp (mkConst answer) (mkConst ``Unit.unit), stack, mkAppN compiled fits, short]
    let text ← mkAppM ``HAppend.hAppend #[← mkAppM ``toString #[x], mkStrLit "\n"]
    -- The condition is about the number itself, and not about a name that we made up for it.
    let conditions ← fits.mapIdxM fun i h => do
      return (if fits.size == 1 then `answer_fits else .mkSimple s!"answer_fits_{i}", (← inferType h).replace fun e => if e.isAppOfArity answer 1 then some x else none)
    let claim ← withLocalDeclsDND conditions fun hs => mkForallFVars (wide ++ hs) (mkApp2 (mkConst ``Prints) (mkConst file) text)
    addDecl <| .thmDecl { name := prints, levelParams := [], type := claim, value := ← mkLambdaFVars (wide ++ fits) proof }
    addDocStringCore prints s!"Linux starts the file of `{name}`, and it prints that number, ends the line and quits. It's Safe from the first instruction to the last."

elab_rules : command
  | `(compile_program $f $[with $mega MB]?) => liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo f
    if (← getEnv).contains (name ++ `file) then throwError "'{name}' is compiled already."
    let before ← getEnv
    try
      let info ← getConstInfo name
      let some value := info.value? | throwError "I can't look into '{name}'."
      let parts ← if ← isDefEq info.type (mkApp (mkConst ``IO) (mkConst ``Unit)) then showing? (← zetaReduce value) else pure none
      match parts, mega with
      | some parts, some mega => compilePictures f name parts mega.getNat
      | some _, none => throwError "This program makes values, so say how much memory it brings along for them, like this:\n  compile_program {f} with 64 MB"
      | none, some _ => throwError "Only a program that shows pictures brings memory along."
      | none, none => compileNumber f name
    catch e =>
      setEnv before
      throw e

/-- Put a program file on the disk, as something that can be run. -/
def writeProgram (path : System.FilePath) (file : List Byte) : IO Unit := do
  IO.FS.writeBinFile path ⟨(file.map UInt8.ofBitVec).toArray⟩
  let all : IO.AccessRight := { read := true, write := false, execution := true }
  IO.setAccessRights path { user := { all with write := true }, group := all, other := all }

end LeanLean.X86
