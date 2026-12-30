import Lean

/-! # A warning for functions that quietly use a default

In Lean, `xs[i]!`, `xs.head!`, `unreachable!` and the like don't stop a program when something is missing. They print a message, and the program carries on with a default value.
A proof about such a function is still true, because the default is part of what the function does. But nobody tells you that it's in there.

A few functions do the same without a `!` in their names. `"".front` is 'A', for example. They're in the list `madeUp`. `PanicMath.lean` has math with no answer, like `x / 0`, searches that find
nothing, and what doesn't fit, like `200 + 100` in a `UInt8`.

So this is a lint, like the ones that Lean has itself. It warns at each spot where a function can end up with such a default, and at each call to a function that can, however deep
that is. A warning stops nothing. With `linter.panic.strict` each one is an error, so then such code doesn't build. `set_option linter.panic false` switches it off, and with `in` behind it only
for one function. Then that function counts as settled, so the ones that call it don't get a warning either.

There are two ways to look:

- Only our own code, which is what happens if nobody says anything. Whatever comes from the same package is looked into. A function from anywhere else is trusted, unless there's a `!` at
  the end of its name or it's in that list. A `!` is how Lean marks the ones that do this.
- Everything, with `linter.panic.everything`. In Lean's own library, hundreds of functions have a `!` somewhere inside for something that can't happen, and `String.isPrefixOf` is one. So
  this warns about a lot that's fine.

What it goes by:

- Nearly every such function in Lean ends up in `panicCore`, or in a piece of C that does the same, like `xs[i]!` on an array. `isEnd` has the others.
- Only what runs counts. A `!` in a proof or in a type doesn't.
- A default that somebody picked is fine, as in `xs.getD i 0`.
- `compile_def f` counts too, if nobody has looked at `f` yet: it can be from a file that doesn't import this one, or from another package. The compiler itself never says no because of a default.

It isn't proved, and nothing depends on it. Only files that import it get the warnings. In our own code they're errors. The files that
only write proofs switch them off: there, a wrong default can only end in an error, because Lean checks every proof that comes out. `Tests/PanicClaims.lean` checks that no claim is built from anything in
those files. -/

namespace LeanLean.Panic
open Lean Meta Elab Command Linter

/-- Lean's own switch for a lint. -/
register_option linter.panic : Bool := {
  defValue := true
  descr := "warn about functions that can carry on with a default value when something is missing, like `xs[i]!`"
}

/-- How far it looks. -/
register_option linter.panic.everything : Bool := {
  defValue := false
  descr := "make `linter.panic` look inside functions from other packages and from Lean's own library too, and not only inside the ones of this package"
}

/-- What it means for the build. -/
register_option linter.panic.strict : Bool := {
  defValue := false
  descr := "make every warning of `linter.panic` an error, so code with a made-up answer in it doesn't build"
}

-- Lean writes down for each function if this was on.
initialize addEnvLinterOption linter.panic

/-! ## Names -/

/-- Does this come with Lean? -/
def isLeans (env : Environment) (f : Name) : Bool :=
  (env.getModuleIdxFor? f).any fun i => [`Init, `Std, `Lean, `Lake].contains ((env.header.moduleNames[i.toNat]?.map (·.getRoot)).getD .anonymous)

/-- Is this in the package that we're in now? Lake tells Lean which package a file belongs to. If there's no package, only files without one count, and never the ones that come with Lean. -/
def isOurs (env : Environment) (f : Name) : Bool := match env.getModuleIdxFor? f with
  | none => true
  | some i => env.getModulePackageByIdx? i == env.getModulePackage? && !isLeans env f

def hasMark (f : Name) : Bool := match privateToUserName f with | .str _ s => s.endsWith "!" | _ => false

/-- What `panic!`, `unreachable!` and `assert!` turn into. -/
def panics : List Name := [``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl, ``outOfBounds]

/-- This is where it happens. For most, that's `panicCore`. But in Lean's logic, `xs[i]!` on an array never says so, because only the C code behind it does. And a few never do, like the
`get!` of a `Subarray`. -/
def isEnd (env : Environment) (f : Name) : Bool :=
  f == ``panicCore || f == ``Array.get!Internal || f == `ByteSlice.get! ||
    (hasMark f && isLeans env f && (env.find? f).any fun i => i.hasValue && (isExtern env f || (i.type.find? (·.isConstOf ``Inhabited)).isSome))

/-- These give a value that nobody picked, and their names don't say so. The list was made by going through Lean's library. With each one: when that happens, and the value. -/
def madeUp : List (Name × String × String) :=
  let chars := [``String.Pos.Raw.get, ``String.front, ``String.back, ``String.Slice.front, ``String.Slice.back, ``Substring.Raw.get, ``Substring.Raw.front, ``String.Legacy.Iterator.curr]
  chars.map (·, "there's nothing there", "'A'") ++
    [(``ByteArray.Iterator.curr, "there's nothing there", "0"), (``Char.ofNat, "there's no such character", "'\\x00'"), (``Nat.digitChar, "the number is 16 or more", "'*'"),
      (``Nat.subDigitChar, "the number is 10 or more", "'*'"), (``Nat.superDigitChar, "the number is 10 or more", "'*'")]

/-- `'a'` is short for `Char.ofNat 97`, and there's nothing made up about that. -/
def isLetter (f : Name) (args : Array Lean.Expr) : Bool := f == ``Char.ofNat && args.any fun a => a.rawNatLit?.any (·.isValidChar)

/-- A piece that Lean made while it worked out another function, like `f._unary`. It counts as a part of that one. -/
def isPiece (f : Name) : Bool := match privateToUserName f with
  | .str _ s => s.startsWith "_" || s.startsWith "match_"
  | .num .. => true
  | .anonymous => false

/-! ## What a function calls when it runs -/

/-- Something that a function uses: another function, or only one field of an instance. For `xs[i]?` that's how we know that nobody touches the `xs[i]!` in the same instance. -/
structure Use where
  name  : Name
  field : List Nat := []
  deriving BEq, Hashable, Inhabited

/-- Which arguments of a function are gone when it runs, because they're types or proofs. `none` if its answer is one. -/
initialize gone : IO.Ref (NameMap (Option (Array Bool))) ← IO.mkRef {}

def goneOf (f : Name) : MetaM (Option (Array Bool)) := do
  if let some known := (← gone.get).find? f then return known
  let some info := (← getEnv).find? f | return some #[]
  let isGone (type : Lean.Expr) : MetaM Bool := isProp type <||> forallTelescopeReducing type fun _ r => return r.isSort
  let out ← if info matches .thmInfo _ then pure none else forallTelescopeReducing info.type fun xs r => do
    if r.isSort || (← isProp r) then return none
    return some (← xs.mapM fun x => do isGone (← inferType x))
  -- A name from this file can still get another meaning while somebody types.
  if ((← getEnv).getModuleIdxFor? f).isSome then gone.modify (·.insert f out)
  return out

abbrev Uses := StateRefT (Array Use) MetaM

def add (u : Use) : Uses Unit := modify fun us => if us.contains u then us else us.push u

mutual
/-- Everything that runs in `e`. -/
partial def visit (e : Lean.Expr) : Uses Unit := do
  match e with
  | .mdata _ e | .lam _ _ e _ => visit e
  | .letE _ _ v e _ => visit v; visit e
  | .proj s i e => if isClass (← getEnv) s then visitField e [i] else visit e
  | .const .. | .app .. =>
    let args := e.getAppArgs
    let .const f _ := e.getAppFn | visit e.getAppFn; args.forM visit
    let some gone ← goneOf f | return
    let env ← getEnv
    let mut skip := 0
    if let some p := env.getProjectionFnInfo? f then
      if h : p.fromClass ∧ p.numParams < args.size then
        skip := p.numParams + 1
        if hasMark f then add { name := f } else visitField args[p.numParams] [p.i]
    else
      match env.find? f with
      | some (.ctorInfo i) =>
        -- An instance with an `xs[i]!` in it is harmless until somebody says `xs[i]!`.
        let fields := if isClass env i.induct then getStructureFields env i.induct else #[]
        for h : k in [i.numParams:args.size] do
          unless gone[k]?.getD false || fields[k - i.numParams]?.any hasMark do visit args[k]
        return
      | some (.defnInfo _) | some (.opaqueInfo _) => unless isLetter f args do add { name := f }
      | _ => pure ()
    for h : k in [skip:args.size] do unless gone[k]?.getD false do visit args[k]
  | _ => return

/-- One field of an instance, or a field of a field. -/
partial def visitField (e : Lean.Expr) (field : List Nat) : Uses Unit := do
  match e with
  | .mdata _ e | .lam _ _ e _ => visitField e field
  | .letE _ _ v e _ => visit v; visitField e field
  | .proj _ i e => visitField e (i :: field)
  | _ =>
    let .const f _ := e.getAppFn | return
    let args := e.getAppArgs
    let env ← getEnv
    match env.getProjectionFnInfo? f, env.find? f, field with
    | some p, _, _ => if h : p.numParams < args.size then visitField args[p.numParams] (p.i :: field)
    | _, some (.ctorInfo c), i :: rest =>
      if let some e := args[c.numParams + i]? then if rest.isEmpty then visit e else visitField e rest
    | _, _, _ =>
      add { name := f, field }
      let gone := (← goneOf f).getD #[]
      for a in args, k in 0...* do unless gone[k]?.getD true do visit a
end

/-- What runs when `f` does: what it says, or if Lean can't look into that, what somebody put in its place. That's how `partial` works. -/
def body? (env : Environment) (f : Name) : Option Lean.Expr :=
  let value? (f : Name) := (env.find? f).bind fun | .defnInfo i => some i.value | _ => none
  value? f <|> (Compiler.getImplementedBy? env f).bind value? <|> value? (Compiler.mkUnsafeRecName f) <|> (env.find? f).bind (·.value? (allowOpaque := true))

/-- What `u` uses. The pieces that Lean made count as `u` itself. -/
partial def usesOf (u : Use) : MetaM (Array Use) := do
  let mut out := #[]
  let mut seen := #[u]
  let mut todo := #[u]
  while h : 0 < todo.size do
    let u := todo.back
    todo := todo.pop
    let some e := body? (← getEnv) u.name | continue
    let ((), us) ← (if u.field.isEmpty then visit e else visitField e u.field).run #[]
    for u in us do
      if seen.contains u then continue
      seen := seen.push u
      if isPiece u.name then todo := todo.push u else out := out.push u
  return out

/-! ## Looking for the spot -/

/-- `inside` is the function where it happens, and `what` is what that one calls, like `List.head!`. -/
structure Found where
  inside : Name
  what   : Name
  deriving Inhabited

structure State where
  known : Std.HashMap Use (Option Found) := {}
  /-- What's being looked at right now, so that two functions that call each other don't keep us here forever. -/
  busy  : Array Use := #[]
  /-- Private functions in this file that somebody switched this off for. Lean doesn't write those down. -/
  off   : NameSet := {}
  /-- Look inside everything, and not only inside our own functions. -/
  all   : Bool := false

/-- What's known about functions from other files, for each of the two ways to look. It doesn't change, so it's worked out once. -/
initialize cache : IO.Ref (Bool → Std.HashMap Use (Option Found)) ← IO.mkRef fun _ => {}

abbrev M := StateRefT State MetaM

def isOff (f : Name) : M Bool := return (← get).off.contains f || getEnvLinterSnapshotEntry? (← getEnv) f linter.panic.name == some false

/-- Do we look inside this one? -/
def looksInto (f : Name) : M Bool := return ((← get).all || isOurs (← getEnv) f) && !(← isOff f)

mutual
/-- Can this one carry on with a default, and would its name tell you? -/
partial def isMarked (u : Use) : M Bool := do
  let env ← getEnv
  if panics.contains u.name || isEnd env u.name || madeUp.any (·.1 == u.name) then return true
  unless hasMark u.name do return false
  -- `xs[i]!` for a type that isn't known yet, or that comes with its own way to do it.
  if (env.getProjectionFnInfo? u.name).any (·.fromClass) then return true
  return (← search u).isSome

/-- Where does `start` end up with a default, if it does? This finds the shortest way there. -/
partial def search (start : Use) : M (Option Found) := do
  if let some known := (← get).known[start]? then return known
  if (← get).busy.contains start then return none
  modify fun s => { s with busy := s.busy.push start }
  let env ← getEnv
  let mut todo := #[start]
  let mut seen : Std.HashSet Use := {start}
  let mut found := none
  let mut i := 0
  while h : i < todo.size do
    let at_ := todo[i]
    i := i + 1
    for u in ← usesOf at_ do
      if ← isMarked u then
        found := some { inside := at_.name, what := u.name }
        break
      if seen.contains u then continue
      if (← get).known[u]? matches some none then continue
      -- To see if somebody else's `f!` really does this, its helpers count too, like `String.toNat!.go`.
      let helps := u.name.getPrefix.components.any hasMark || (hasMark start.name && !isLeans env u.name && !(← isOff u.name))
      unless helps || (← looksInto u.name) do continue
      seen := seen.insert u
      todo := todo.push u
    if found.isSome then break
  modify fun s => { s with busy := s.busy.pop }
  -- If this gave up on a function because it was busy with it, the answer isn't final.
  if found.isSome || (← get).busy.isEmpty then
    modify fun s => { s with known := s.known.insert start found }
    if found.isNone then modify fun s => { s with known := seen.fold (·.insert · none) s.known }
  return found
end

/-! ## Telling the person -/

/-- How people write it. -/
def written (f : Name) : MessageData :=
  if f == ``GetElem?.getElem! || f == ``Array.get!Internal then m!"`xs[i]!`" else if panics.contains f then m!"`panic!`" else m!"`{.ofConstName f}`"

/-- Give the warning. In the strict mode, it's an error. -/
def tell (place : Syntax) (message : MessageData) : CommandElabM Unit := do
  if linter.panic.strict.get (← getOptions) then
    logErrorAt place m!"{message}{.note m!"`linter.panic.strict` is on, so code with a made-up answer doesn't build."}"
  else logLint linter.panic place message

/-- What to use instead of `f`. For a name like `List.head!`, that's `List.head?` and `List.head`, if they're there. -/
def instead (f : Name) : MetaM MessageData := do
  if f == ``GetElem?.getElem! || f == ``Array.get!Internal then
    return m!"Use `xs[i]`, which asks for a proof that it's there, or `xs[i]?`, which gives back an `Option`."
  if f == ``Char.ofNat then return m!"Check it first: `n.isValidChar` says if there's a character for `n`."
  if [``Nat.digitChar, ``Nat.subDigitChar, ``Nat.superDigitChar].contains f then return m!"Check the number first."
  let mut ways : Array MessageData := #[]
  if let .str p s := f then
    let name := if s.endsWith "!" then (s.dropEnd 1).copy else s
    if name != s && (← getEnv).contains (.str p name) then
      if ← forallTelescopeReducing (← getConstVal (.str p name)).type fun xs _ => xs.anyM fun x => do isProp (← inferType x) then
        ways := ways.push m!"`{.ofConstName (.str p name)}`, which asks for a proof that it's there"
    if (← getEnv).contains (.str p (name ++ "?")) then ways := ways.push m!"`{.ofConstName (.str p (name ++ "?"))}`, which gives back an `Option`"
  if ways.isEmpty then return m!"An `Option` or an error would say so. Or prove that it can't happen."
  return m!"Use {MessageData.joinSep ways.toList ", or "}."

/-- A piece of the source that stands for something that runs. -/
structure Spot where
  expr  : Lean.Expr
  range : Syntax.Range
  deriving Inhabited

/-- Every spot that's about one of these functions. For `xs[i]!` that's all of it, and for a call it's the name. What a macro like `assert!` turned into stands where the macro does. -/
partial def spots (of : NameSet) (ctx? : Option ContextInfo) : InfoTree → IO (Array Spot)
  | .context c t => spots of (c.mergeIntoOuter? ctx?) t
  | .hole _ => return #[]
  | .node info kids => do
    let mut mine? := none
    if let (some ctx, .ofTermInfo i) := (ctx?, info) then
      let (expr, gone) ← ctx.runMetaM i.lctx do
        try
          let e := (← instantiateMVars i.expr).consumeMData
          let type ← inferType e
          -- A type or a proof is gone. A statement may still run: `if xs[0]! = 0` looks at the number.
          return (e, (type.isSort && !type.isProp) || (← isProp type))
        catch _ => return (i.expr, false)
      if gone then return #[]
      if !i.isBinder && expr.getAppFn.constName?.any (fun f => of.contains f && !isLetter f expr.getAppArgs) then mine? := i.stx.getRange?.map ({ expr, range := · })
    let inner ← kids.toArray.flatMapM (spots of ctx?)
    let some mine := mine? | return inner
    -- `pick xs i` and the `pick` in it are the same spot.
    if inner.any fun s => s.expr == mine.expr || (s.expr.getAppFn == mine.expr.getAppFn && s.expr.getAppNumArgs < mine.expr.getAppNumArgs) then return inner
    return inner.push mine

/-- The functions that this command made. -/
def newFunctions : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut names : Array Name := #[]
  for tree in ← getInfoTrees do
    for f in getNewDecls tree do
      if !names.contains f && !isPiece f && (env.find? f).any (fun | .defnInfo _ | .opaqueInfo _ => true | _ => false) then names := names.push f
  return names

/-- What to say about a function that somebody uses, with the default somewhere inside of it. -/
def inThere (what : Name) (found : Found) : MessageData :=
  let there := if found.inside == what then m!"It uses {written found.what}." else m!"That happens in `{.ofConstName found.inside}`, which uses {written found.what}."
  m!"`{.ofConstName what}` can quietly carry on with a default value. {there}"

/-- The `f` in `compile_def f`, also with something like `for arm` behind it. The compiler does what Lean does, so it takes a function with a default in it like any other one. -/
def compiled? (stx : Syntax) : Option Syntax :=
  (stx.find? fun s => (s[0].isToken "compile_def" || s[0].isToken "compile_program") && s[1].isIdent).map (·[1])

/-- Does a function that gets compiled carry on with a default? One of ours got its warning where it's written, if that file imports this one. So this is about all the others, like one from Lean's own
library: this looks into it, even though it's trusted where somebody only calls it. -/
partial def lookAtCompiled (off : NameSet) (stx : Syntax) : CommandElabM Unit := do
  if let `(command| $a:command in $b:command) := stx then if a.raw.isOfKind ``Parser.Command.open then
    return ← withScope id do elabCommand a; lookAtCompiled off b
  let some place := compiled? stx | return
  unless getLinterValue linter.panic (← getLinterOptions) do return
  let some f ← (try some <$> liftCoreM (realizeGlobalConstNoOverload place) catch _ => pure none) | return
  let env ← getEnv
  if (env.getModuleIdxFor? f).isNone || (isOurs env f && getEnvLinterSnapshotEntry? env f linter.panic.name == some true) then return
  if let some (_, when_, value) := madeUp.find? (·.1 == f) then
    tell place m!"If {when_}, `{.ofConstName f}` quietly gives {value}.\n{← liftTermElabM (instead f)}"
    return
  let all := linter.panic.everything.get (← getOptions)
  let find : M (Option Found) := do if ← isOff f then return none else search { name := f }
  if let some found ← liftTermElabM <| find.run' { known := (← cache.get) all, off, all } then tell place (inThere f found)

/-- Look at the functions in one command. This gives back the private ones that it's switched off for. -/
def look (off : NameSet) : CommandElabM NameSet := do
  let env ← getEnv
  let trees ← getInfoTrees
  let names ← newFunctions
  if names.isEmpty then return off
  unless getLinterValue linter.panic (← getLinterOptions) do
    return names.foldl (init := off) fun off f => if isPrivateName f then off.insert f else off
  -- What each function uses that can carry on with a default. A function in the same command gets its own warning.
  let all := linter.panic.everything.get (← getOptions)
  let hits ← liftTermElabM do
    let find : M (Array (Name × Name × Option Found)) := do
      let mut hits := #[]
      for f in names do
        if (← goneOf f).isNone then continue
        for u in ← usesOf { name := f } do
          if names.contains u.name then continue
          if ← isMarked u then hits := hits.push (f, u.name, none)
          else if ← looksInto u.name then
            if let some found ← search u then hits := hits.push (f, u.name, some found)
      return hits
    let (hits, s) ← find.run { known := (← cache.get) all, off, all }
    let known := s.known.filter fun u _ => (env.getModuleIdxFor? u.name).isSome
    cache.modify fun old b => if b == all then known else old b
    return hits
  if hits.isEmpty then return off
  let found ← liftIO <| trees.toArray.flatMapM (spots (.ofList (hits.map (·.2.1)).toList) none)
  let map ← getFileMap
  let mut told : Array Name := #[]
  for (f, what, found?) in hits do
    if told.contains what then continue
    told := told.push what
    let mut places := (found.filter (·.expr.getAppFn.constName? == some what)).map (·.range)
    -- One warning for each `!`, but only one for each function that has it inside.
    if found?.isSome then places := places.take 1
    if places.isEmpty then
      -- It's in something that has no spot of its own, like the `+` of an instance. Then it goes to the name of the function.
      let some r ← liftCoreM (findDeclarationRanges? f) | continue
      places := #[⟨map.ofPosition r.selectionRange.pos, map.ofPosition r.selectionRange.endPos⟩]
    let mut seen : Array Syntax.Range := #[]
    for place in places do
      if seen.contains place then continue
      seen := seen.push place
      let text := (String.Pos.Raw.extract map.source place.start place.stop).trimAscii.copy
      let word := (text.splitOn " ").headD ""
      -- `assert!` stands in front of everything that comes after it, and that's too much to underline.
      let place := if panics.contains what && word.endsWith "!" then { place with stop := place.start + word } else place
      let shown := if panics.contains what && word.endsWith "!" then m!"`{word}`" else if text.endsWith "!" && text.length ≤ 40 then m!"`{text}`" else written what
      let say ← match found? with
        | none =>
          let first := if let some (_, when_, value) := madeUp.find? (·.1 == what) then m!"If {when_}, {shown} quietly gives {value}."
            else if panics.contains what then m!"{shown} doesn't stop the program. It quietly carries on with a default value."
            else if privateToUserName what matches .str _ "set!" then m!"If there's no such place, {shown} quietly changes nothing."
            else if what == ``GetElem?.getElem! then m!"If there's nothing there, {shown} quietly carries on with a default value."
            else m!"If there's no answer, {shown} quietly carries on with a default value."
          pure m!"{first}\n{← liftTermElabM (instead what)}"
        | some found => pure (inThere what found)
      tell (.ofRange place) say
  return off

/-- Lean calls this after every command, one after the other, with what it gave back the last time. -/
initialize panicLinter : StatefulLinter NameSet Unit ← registerStatefulLinter (init := {}) (post := fun stx off _ _ _ => do
  if (← read).suppressElabErrors then return off
  try withSetOptionIn (fun stx => withScope (fun s => { s with opts := maxHeartbeats.set s.opts 0 }) do lookAtCompiled off stx; look off) stx
  catch e =>
    -- This may never be the reason that something doesn't build.
    logLint linter.panic stx m!"I couldn't find out if this can quietly carry on with a default value.\n{e.toMessageData}"
    return off)

end LeanLean.Panic
