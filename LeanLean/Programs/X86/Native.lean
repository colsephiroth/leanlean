import LeanLean.Compiler.Compile
import LeanLean.Compiler.Trusts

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

-- No claim is built from anything in here, and `Tests/PanicClaims.lean` checks that. So a default that nobody asked for can only end in an error, because Lean checks every proof that comes out.
set_option linter.panic false

/-- The bytes of `code` as something that C can call. `type` is how C should see them.

Lean's C can go to a C compiler for any other computer. The bytes would go in there too, and be wrong: another chip reads something else in them, and Windows puts the first argument in another register. So the C
compiler looks first what it's building for, and stops with a sentence if that's not Linux on x86-64 with addresses of 64 bits. For these three, the C compiler itself decides how a call goes. Only somebody who tells
it to call by other rules on Linux too (`gcc -mabi=ms`) gets past this, and then all of Lean's own library gets called the wrong way as well.

`%:` is another way to write `#` in C. Lean would put an argument in the place of a `#`. -/
def asC (type : String) (code : Name) : CoreM String := do
  let bytes := ",".intercalate ((← provedBytes code).map fun b => toString b.toNat)
  let stop := s!"'{code}' is machine code for Linux on a 64-bit Intel or AMD chip (x86-64), and this build is for something else. There it would crash or give wrong answers. If it's in your program because of \
    use_compiled, take that line out, and Lean's own code runs instead."
  return "({ static const unsigned char code[]\n%:if defined(__linux__) && defined(__x86_64__) && defined(__LP64__)\n__attribute__((section(\".text.leanlean\"), aligned(16)))\n%:else\n%:error " ++ stop.quote ++
    "\n%:endif\n= {" ++ bytes ++ "}; (" ++ type ++ ")code; })"

/-- `run_code f.code in "type" "how" def g … := …` means that `g` runs the bytes `f.code`. The first text says how C should see the bytes, and
the second how to call them: `CODE` stands for the bytes there, and `#1` for the first argument.

A small number has to go in as a `uint64_t`. The claims want zeros in front of it, and for a `uint8_t` C may leave anything there. What comes out can be a `uint8_t`.

Lean believes this without a proof, as it does with any `@[extern]`. So say next to it why `g` is what the bytes do. -/
elab "run_code " code:ident " in " type:str c:str " def " id:ident sig:Parser.Command.optDeclSig " := " val:term : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo code
  let text := Syntax.mkStrLit <| c.getString.replace "CODE" (← liftCoreM (asC type.getString name))
  elabCommand (← `(@[extern $(mkIdent `c):ident inline $text:str] def $id:ident $sig:optDeclSig := $val))

/-- The same for code that does something in memory that Lean's own programs don't know about, like taking a block from the heap. `g` has no meaning in Lean then, so no proof can say
anything about it. It has to be in `BaseIO`, because it matters when it runs. -/
elab "run_code " code:ident " in " type:str c:str " opaque " id:ident sig:Parser.Command.declSig : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo code
  let text := Syntax.mkStrLit <| c.getString.replace "CODE" (← liftCoreM (asC type.getString name))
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

/-! ## In place of the function itself -/

/-- How C sees an argument, or an answer. For a normal Lean program that's all decided by the type.

- `UInt64` is a `uint64_t`, and so is a `USize`, because this is only for a computer with 64 bits. A `UInt8`, a `Bool` and a name out of a few are a `uint8_t`, and they go in as a `uint64_t`, because the claims want zeros in front of them.
- A `Float` is a `double`, and it goes in and comes out as its 64 bits: `lean_float_to_bits` and `lean_float_of_bits` are what Lean itself runs for `Float.toBits` and `Float.ofBits`.
- A list or a value of your own type is a `lean_object*`: that's the word that stands for it in `leanLayout`. It has to be marked `@&`, because the code doesn't clean up. -/
partial def seenByC (type : Expr) (borrowed : Bool) : MetaM (Option String) := do
  let type ← Meta.whnf type
  let some c := type.getAppFn.constName? | return none
  if c == ``UInt64 || c == ``USize then return some "uint64_t"
  if c == ``Float then return some "double"
  if c == ``UInt8 || c == ``Bool || (← isChoice c) then return some "uint8_t"
  if ← isValueType type then return if borrowed then some "lean_object*" else none
  if let some i ← onlyField? c then return ← Meta.withLocalDeclD `x type fun x => do seenByC (← Meta.inferType (.proj c i x)) borrowed
  return none

/-! ### What a claim takes for granted about a value

A claim is about a value that's in memory the way its `MadeOf` says, and about numbers that are in registers the way their `Passed` says. Lean's own program doesn't know about that. So before Lean's values
go in, it has to be true for every value of the type, and not only for some. Two things can go wrong. A `Nat` or an `Int` can be too big for a word, and `MadeOf` has no words for that. And somebody can write a
`MadeOf`, a `Choice` or a `Passed` by hand that's about something else than what Lean does.

This doesn't go through the fields of a type, because it could miss one there. It goes through what the claim itself says, down to the last part. Only what's on the list below may be in there, and what
`Compiler/Describe.lean` worked out and compared with Lean's compiler. Anything else is an error, also when nobody thought of it yet. Where a claim leaves open what's in a part, like a function or a `Thunk`, it holds for
anything that could be there. So there's nothing to check. -/

/-- These are true of every value that Lean makes. `Nat` and `Int` aren't on here, because only the small ones are in a word. -/
def alwaysTrue : List Name := [
  ``instMadeOfUInt8, ``instMadeOfUInt16, ``instMadeOfUInt32, ``instMadeOfChar, ``instMadeOfUInt64, ``instMadeOfBool, ``instMadeOfOfChoice,
  ``instMadeOfList, ``instMadeOfOption, ``instMadeOfProd, ``instMadeOfArray, ``instMadeOfByteArray, ``instMadeOfString,
  ``instMadeOfOfAlong, ``instAlongUSize, ``instAlongFloat, ``instMadeOfFloat32, ``instMadeOfFloatArray, ``instMadeOfThunk, ``instMadeOfTask, ``instMadeOfForall,
  ``instPassedUInt64, ``instPassedUInt8, ``instPassedBool, ``instPassedOfChoice, ``instPassedOfAlong, ``instPassedProd, ``instPassedAt, ``passedWithProof]

/-- Does `e` say something about how values look? -/
def saysHow (e : Expr) : MetaM Bool := do
  let c := (← Meta.whnf (← Meta.inferType e)).getAppFn
  return [``MadeOf, ``Choice, ``Along, ``Passed].any c.isConstOf

/-- Do the constructors of this type still run themselves? -/
def notSwappedSince (type : Expr) : MetaM Unit := do if let some c := (← Meta.whnf type).getAppFn.constName? then notSwapped c

mutual

/-- Is this `MadeOf`, `Choice` or `Passed` true of every value that Lean makes? If not, that's an error. `type` is only for the message. `inside` is for the parts of something that `Compiler/Describe.lean` wrote down:
there, a variable stands for what's known about a type parameter, and that gets checked where it's filled in. -/
partial def checkHow (type : Expr) (e : Expr) (inside : Bool := false) : StateRefT NameSet MetaM Unit := do
  let e := (← instantiateMVars e).consumeMData
  if inside && e.isFVar then return
  let some c := e.getAppFn.constName? | unknown
  -- `Compiler/Describe.lean` writes `id` around one when the type has two names. That changes nothing, so what counts is what's in there.
  if e.isAppOfArity ``id 2 then return ← checkHow type e.appArg! inside
  if c == ``instMadeOfNat then
    throwError "A Nat can be any size in a normal Lean program, and the code is only right if it fits in a register. Use a UInt64 in{indentExpr type}"
  if c == ``instMadeOfInt then
    throwError "An Int can be any size in a normal Lean program, and the code is only right if it fits in 32 bits. So there can't be one in{indentExpr type}"
  for a in e.getAppArgs do if ← saysHow a then checkHow type a inside
  if alwaysTrue.contains c then return
  unless (described.getState (← getEnv)).contains c do
    if [``MadeOf.mk, ``Choice.mk, ``Passed.mk].contains c || (← getEnv).getModuleIdxFor? c == (← getEnv).getModuleIdxFor? ``MadeOf then unknown
    throwError "'{c}' says what a value is made of, and somebody wrote that by hand. So I can't tell if Lean's own values look like that."
  if (← get).contains c then return
  modify (·.insert c)
  let some value := (← getConstInfo c).value? | unknown
  Meta.lambdaTelescope value fun _ body => do
    if [``MadeOf.mk, ``Choice.mk, ``Passed.mk].any body.isAppOf then
      -- `Compiler/Describe.lean` looked at the constructors when it wrote this down, and somebody can have put something else in the place of one since then.
      unless body.appArg!.isLambda && body.appArg!.bindingBody!.isConstOf ``Made.other do notSwappedSince (body.getArg! 0)
      checkParts type body
    else checkHow type body true
where unknown {α : Type} : StateRefT NameSet MetaM α := throwError "I can't tell if the claim is about all of Lean's own values of the types in{indentExpr type}"

/-- The same for everything that's used in here. -/
partial def checkParts (type : Expr) (e : Expr) : StateRefT NameSet MetaM Unit := do
  match e with
  | .app .. =>
    checkParts type e.getAppFn
    -- Types with each other in them are all described at once.
    if let .const c _ := e.getAppFn then if let .recInfo r ← getConstInfo c then
      for m in e.getAppArgs[r.numParams:r.numParams + r.numMotives].toArray do Meta.lambdaTelescope m fun xs _ => do if let some x := xs.back? then notSwappedSince (← Meta.inferType x)
    for a in e.getAppArgs do if ← saysHow a then checkHow type a true else checkParts type a
  | .lam .. => Meta.lambdaTelescope e fun xs b => do
    for x in xs do checkParts type (← Meta.inferType x)
    checkParts type b
  | .forallE .. => Meta.forallTelescope e fun xs b => do
    for x in xs do checkParts type (← Meta.inferType x)
    checkParts type b
  | .letE _ t v b _ => checkParts type t; checkParts type v; checkParts type (b.instantiate1 v)
  | .mdata _ e | .proj _ _ e => checkParts type e
  | _ => return

end

/-- Is this a `Nat`, or something with nothing but a `Nat` in it, like a `Fin`? -/
partial def isNat (type : Expr) : MetaM Bool := do
  let type ← Meta.whnf type
  let some c := type.getAppFn.constName? | return false
  if c == ``Nat then return true
  let some i ← onlyField? c | return false
  Meta.withLocalDeclD `x type fun x => do isNat (← Meta.inferType (.proj c i x))

/-- Are these the same, for Lean and for its proof checker too? -/
def agree (a b : Expr) : MetaM Bool := do
  unless ← Meta.isDefEq a b do return false
  return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) (← instantiateMVars a) (← instantiateMVars b)

/-- A claim can have the condition that the stack is less than 2 GB. Is it left out only for calls that really need more? It's fine if it's a number, and that's small enough. And it's fine if `compile_def` worked it out:
it goes by what the code really does, and the code knows nothing about 2 GB. Anybody else could write down any number, just to have nothing to prove. -/
def onlyWhenDeep (f : Name) (stack : Expr) : MetaM Bool := do
  if (x64.callee? (← getEnv) f).any (!·.isC) then return true
  let below := mkApp2 (mkConst ``Nat.blt) stack (mkRawNatLit (2 ^ 31))
  return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) below (mkConst ``true)

/-- The claim about a function that nobody proved to end is only about the calls that do, and Lean may make any call. With `f.ends`, the proof that all of them do, there's a claim about every call: `f.compiled_always`. -/
def forEveryCall (name compiled : Name) : MetaM Name := do
  let claim := (← getConstInfo compiled).type
  let always := name ++ `compiled_always
  if (← getEnv).contains always then return always
  let some (type, proof) ← Meta.forallTelescope claim fun xs said => do
      let some ends ← xs.findM? fun x => return saysItEnds name (← Meta.inferType x) | return none
      if (← Meta.inferType ends).appArg!.isAppOf ``Option.some then
        throwError "There's a partial function in '{name}'. Lean knows nothing about what that does, so no proof can say that our code gives the same answer. The claim is about '{name}.within' instead."
      let call := (← Meta.inferType ends).appFn!.appArg!.appArg!
      let k := call.getAppArgs[0]!
      let all := mkAppN (mkConst name) (call.getAppArgs[1:].toArray)
      unless (← getEnv).contains given do
        throwError "Nobody proved that every call of '{name}' ends, so the claim about its code is only about the calls that do. Lean could make one that doesn't.\n\
          If every call ends, prove that and call it '{given}', and I'll take it from there. For{indentExpr all}\nit says{indentExpr (← Meta.mkAppM ``Exists #[← Meta.mkLambdaFVars #[k] (← Meta.inferType ends)])}"
      let rest := xs.filter fun x => x != k && x != ends
      let used (e : Expr) : Bool := (e.find? fun x => x == k || x == ends).isSome
      if used said || (← rest.anyM fun x => return used (← Meta.inferType x)) then
        throwError "How much of the stack '{name}' needs depends on how many calls there are inside of each other, and a normal Lean program doesn't check that. So far I can only use it there if it's a loop:{indentExpr said}"
      let h := mkAppN (mkConst given) (call.getAppArgs[1:].toArray)
      let proof ← Meta.mkAppM ``Exists.elim #[h, ← Meta.mkLambdaFVars #[k, ends] (mkAppN (mkConst compiled) xs)]
      unless ← Meta.isDefEq (← Meta.inferType proof) said do throwError "'{given}' doesn't say that every call of '{name}' ends."
      return some (← Meta.mkForallFVars rest said, ← Meta.mkLambdaFVars rest proof)
    | return compiled
  withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := always, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars proof }
  addDocStringCore always s!"The machine code of `{name}` comes back with the same answer, for every call, because `{given}` proves that each one ends."
  return always
where given := name ++ `ends

/-- What `use_compiled` does. -/
def useCompiled (f : Ident) (trusting : Array Ident := #[]) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let trusting ← trusting.mapM fun c => liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let code := name ++ `code
  let c ← liftTermElabM <| withRef f do
    let type := (← getConstInfo name).type
    -- The types first: how does C see each one?
    let (args, answer) ← Meta.forallTelescope type fun xs result => do
      let args ← (← realArgs xs).mapM fun (x, i) => do
        let α ← Meta.inferType x
        if (← Meta.whnf α).isSort then throwError "So far this is only for functions with one fixed type, and '{name}' has type{indentExpr type}"
        if ← isNat α then checkHow type (mkConst ``instMadeOfNat) |>.run' {}
        -- The claim gets checked below. This is only here because it's a better error than the ones that would come before that.
        if ← isValueType α then if let some i ← Meta.synthInstance? (← Meta.mkAppM ``MadeOf #[α]) then checkHow type i |>.run' {}
        let some c ← seenByC α (isMarkedBorrowed (argument type i)) | throwError "So far I can't hand over something of this type:{indentExpr α}"
        return (i, c)
      if ← isNat result then throwError "A Nat isn't a plain number in a normal Lean program. So far '{name}' can't answer with one. Use a UInt64."
      let some answer ← seenByC result false | throwError "So far I can't take an answer of this type:{indentExpr result}"
      return (args, answer)
    unless (← getEnv).contains code do throwError "Compile it first, with compile_def."
    -- Then the claim: it has to be about this function and this code, for every argument.
    let compiled ← forEveryCall name (name ++ `compiled)
    let says ← getConstInfo compiled
    let claim := says.type
    let trusts := (trusted claim).toArray.map (·.getPrefix)
    let no {α : Type} : MetaM α := throwError "There's no proof that the code is right."
    if says.isUnsafe then no
    for a in ← collectAxioms compiled do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a || trusting.contains a do
        throwError "The proof that the code is right rests on '{a}', and nobody has proved that.\nTo use it anyway, say so: use_compiled {name} trusting {a}."
    Meta.forallTelescope claim fun all said => do
      let mut ys := all.toList
      let mut target := mkConst ``linux
      let real? ← match ys with
        | real :: _ => do if (← Meta.inferType real).isConstOf ``RealChip then pure (some real) else pure none
        | _ => pure none
      if let some real := real? then
        ys := ys.drop 1
        target := mkApp (mkConst ``linuxOn) real
      else unless trusts.isEmpty do no
      let mut left := trusts.toList
      repeat
        let h :: rest := ys | break
        let is ← Meta.inferType h
        -- A `USize` has 64 bits in every program that this can be in, because the C compiler stops for any other kind of computer. Lean's logic leaves that open, so here the Lean that's running right now says what it has.
        if is == usizeIsWide then
          unless System.Platform.numBits == 64 do throwError "The claim is about a Lean where a `USize` has 64 bits, and here it has {System.Platform.numBits}."
        -- Nobody can prove that Lean's own C does the same as a function in Lean. So that's somebody's word, like for any other C.
        else if let some (c, g) ← Compile.Trusts.standsIn? is then
          unless trusting.contains c do
            throwError "This is right only if '{c}' is the same as '{g}', and Lean leaves the first one to C. So nobody can prove that.\nTo use it anyway, say so: use_compiled {name} trusting {c}."
        -- Linux starts every program with the usual setting for numbers with a decimal point, and by the rules for calls, C puts it back before it calls anybody.
        else if real?.any fun real => is == mkApp (mkConst ``RealChip.Points) real then pure ()
        else
          let c :: more := left | break
          let some real := real? | no
          let some callee := x64.callee? (← getEnv) c | throwError "The claim trusts '{c}', and I don't know what that is."
          let does ← conditionAt real c callee.stack
          unless ← agree is does do no
          if let some by_ ← byHandIn? does |>.run' {} then throwError "What '{c}' should do is said with '{by_}', and somebody wrote that by hand. So I can't tell if the C could ever do it."
          left := more
        ys := rest
      unless left.isEmpty do no
      let count ← Meta.forallTelescope type fun xs _ => return xs.size
      let params := (ys.take count).toArray
      ys := ys.drop count
      let y := mkAppN (mkConst name) params
      unless ← Meta.isTypeCorrect y do no
      let mut came := #[]
      for (i, c) in args do
        let x := params[i]!
        unless c == "lean_object*" do came := came.push x; continue
        let place :: rest := ys | no
        let at_ ← Meta.inferType place
        unless at_.isAppOfArity ``At 5 do no
        unless ← agree at_ (← Meta.mkAppOptM ``At #[mkConst ``leanLayout, none, at_.getAppArgs[2]!, x, mkNatLit 64]) do no
        ys := rest
        came := came.push place
      -- The stack is the only thing that it can still ask for. Somebody can have their own idea of what `<` means, so this says which one.
      let stack := said.appArg!
      let small := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) stack (mkRawNatLit (2 ^ 31))
      for h in ys do
        unless ← agree (← Meta.inferType h) small do no
        unless ← onlyWhenDeep name stack do
          throwError "This claim says nothing about a call that needs 2 GB of stack or more:{indentExpr small}\nThat's fine if `compile_def` worked out how much it needs. Here somebody wrote it by hand, so I can't tell which calls it leaves \
            out. If '{name}' is the same as a function 'g' that you compiled, prove that, and Lean runs the code of 'g' for it:\n  @[csimp] theorem {name.getString!}_eq : @{name.getString!} = @g.native := …"
      let same ← Meta.mkAppM ``Returns #[target, mkConst code, ← together came.toList, y, stack]
      unless ← agree said same do no
      -- Lean's proof checker has the last word.
      if let .error _ := Kernel.check (← getEnv) (← getLCtx) (mkApp2 (mkConst ``id [.zero]) same (mkAppN (mkConst compiled) all)) then no
      -- What does it take for granted about the arguments and the answer, and is that true for all of Lean's own?
      for a in same.getAppArgs do if ← saysHow a then checkHow type a |>.run' {}
    -- And last, does Lean's compiler hand them over the way we think?
    let some theirs ← Compiler.LCNF.getImpureSignature? name | throwError "Lean's own compiler has no code for '{name}', so I can't tell how it hands over the arguments."
    let same (what : MessageData) (c : String) (t? : Option Expr) : MetaM Unit := do
      let is := match t? with
        | some (.const ``UInt64 _) | some (.const ``USize _) => "uint64_t"
        | some (.const ``UInt8 _) => "uint8_t"
        | some (.const ``Float _) => "double"
        | some t => if [Compiler.LCNF.ImpureType.object, Compiler.LCNF.ImpureType.tobject, Compiler.LCNF.ImpureType.tagged].contains t then "lean_object*" else toString t
        | none => "nothing"
      unless is == c do throwError "Lean's compiler hands over {what} of '{name}' as '{is}', and the code is for '{c}'."
    for (i, c) in args do same m!"argument {i + 1}" c (theirs.params[i]?.map (·.type))
    same "the answer" answer (some theirs.type)
    for c in trusts do
      unless trusting.contains c do
        throwError "This is right only if the C code of '{c}' does what it should, and nobody has proved that.\nTo use it anyway, say so: use_compiled {name} trusting {c}."
    let bits (c : String) := if c == "double" || c == "uint8_t" then "uint64_t" else c
    let types := ", ".intercalate (args.toList.map fun (_, c) => bits c)
    let given := args.toList.map fun (i, c) => if c == "double" then s!"lean_float_to_bits(#{i + 1})" else s!"#{i + 1}"
    let call := (← asC s!"{if answer == "double" then bits answer else answer} (*)({types})" code) ++ "(" ++ ", ".intercalate given ++ ")"
    return if answer == "double" then s!"lean_float_of_bits({call})" else call
  let named (n : Name) := mkIdentFrom f (`_root_ ++ n)
  let text := Syntax.mkStrLit c
  elabCommand (← `(@[extern $(mkIdent `c):ident inline $text:str] def $(named (name ++ `native)) : type_of% @$(named name) := @$(named name)))
  elabCommand (← `(@[csimp] theorem $(named (name ++ `native_eq)) : @$(named name) = @$(named (name ++ `native)) := rfl))

/-- `use_compiled f` means that every Lean program after this runs `f.code` where it says `f`. This is for functions on numbers, and on lists and values of your own types that are marked `@&`.

It takes the proof as a condition: without `f.compiled` there's an error. If that claim rests on C that nobody has proved, or on an axiom that isn't one of Lean's own three, there's an error too, unless
you say `use_compiled f trusting g`. You can also prove a claim yourself, about bytes that you got in any way you like. It only works in programs that are compiled, not with `#eval`.

Nobody checks beforehand that there's enough stack left. `f.compiled` says how much it takes. Linux stops a program that runs out.

If the claim is only about a `USize` with 64 bits, that's fine, because this looks at how many it has in the Lean that's running.

The bytes are for Linux on x86-64. If somebody builds the program for anything else, the C compiler stops and says so. -/
elab (name := useCompiledCmd) "use_compiled " f:ident : command => useCompiled f

@[inherit_doc useCompiledCmd]
elab "use_compiled " f:ident &" trusting" cs:(ppSpace ident)+ : command => useCompiled f (cs.map fun c => ⟨c.raw⟩)

end LeanLean.X86
