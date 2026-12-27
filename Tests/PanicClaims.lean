import LeanLean
import LeanLean.X86.MakeProgram

/-! No claim of ours is built on a made-up answer, unless somebody says why that's fine.

A proof can't help with this. If a definition that a claim is built from quietly gives a default, the claim says less than it seems to, and its proof still checks. So this goes through every
definition that a claim reaches, and through everything in there. The warning itself only looks at what runs, but here the statements count too: what `Good` says about a pool, for example.

There may be a spot where Lean can't rule out a made-up answer. Then the warning has to be off for just that definition, with a line above that says why. It's never off for a whole file with such a
definition in it. The names in `Named.lean` are left out, because they say it themselves. -/

namespace Tests.PanicClaims
open Lean Meta Elab Term Linter LeanLean LeanLean.Panic

/-- What our commands prove: `f.compiled`, and `f.prints` for a program. -/
def isClaim (f : Name) : Bool := f matches .str _ "compiled" | .str _ "prints"

/-- Every definition of ours that these mention, and every one that those mention. What a theorem says counts, but not how it's proved. -/
def reached (from_ : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := from_.toList
  repeat
    let f :: rest := todo | break
    todo := rest
    if seen.contains f then continue
    seen := seen.insert f
    let some info := env.find? f | continue
    out := out.push f
    let value := if info matches .thmInfo _ then none else info.value? (allowOpaque := true)
    let parts := if let .inductInfo i := info then i.ctors else []
    for g in info.type.getUsedConstants ++ (value.map (·.getUsedConstants)).getD #[] ++ parts.toArray do
      let isOurs := (env.getModuleIdxFor? g).any fun i => (env.header.moduleNames[i.toNat]?).any fun m => [`LeanLean, `Tests].contains m.getRoot
      if isOurs && !(env.find? g).any (· matches .thmInfo _) then todo := g :: todo
  return out

/-- Go through everything in `e`, also what only says something, and take along what's known on the way. This gives back each spot where Lean can't rule out a made-up answer. -/
partial def spots (e : Lean.Expr) : StateRefT (Array MessageData) TermElabM Unit := do
  match e with
  | .mdata _ e | .proj _ _ e => spots e
  | .lam .. => lambdaTelescope e fun xs body => do
    for x in xs do spots (← inferType x)
    spots body
  | .forallE x type body _ =>
    spots type
    withLocalDeclD x type fun x => spots (body.instantiate1 x)
  | .letE x type value body nonDep =>
    spots value
    withLetDecl x type value (nondep := nonDep) fun x => spots (body.instantiate1 x)
  | .const .. | .app .. =>
    if ← isProof e then return
    if let .const f _ := e.getAppFn then
      if hasMark f || isEnd (← getEnv) f || LeanLean.Panic.madeUp.any (·.1 == f) then modify (·.push m!"`{.ofConstName f}`")
    if let some odd ← (try odd? e catch _ => pure none) then
      unless ← holds odd.fine false do
        let shown ← addMessageContextFull m!"`{e}`"
        modify (·.push shown)
    let knowing (fact : Lean.Expr) (e : Lean.Expr) := withLocalDeclD `h fact fun h => spots (if e.isLambda then e.beta #[h] else e)
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``And, #[p, q] => spots p; knowing p q
    | some ``Or, #[p, q] => spots p; knowing (mkNot p) q
    | some ``ite, #[_, p, _, a, b] | some ``dite, #[_, p, _, a, b] => spots p; knowing p a; knowing (mkNot p) b
    | _, args =>
      unless e.getAppFn.isConst do spots e.getAppFn
      args.forM spots
  | _ => return

/-- The warning has to be off for only this definition, and a line above has to say why. `line` is where it begins, with its comment. -/
def saysWhy (file : Array String) (line : Nat) : Bool :=
  let above (n : Nat) := if n ≤ line then file[line - n]?.getD "" else ""
  above 2 == "set_option linter.panic false in" && (above 3).startsWith "-- "

/-- What's wrong with how `f` deals with made-up answers, if anything is. -/
def wrong? (f : Name) (file : Array String) (line : Nat) : TermElabM (Option MessageData) := do
  let env ← getEnv
  let some info := env.find? f | return none
  if saysWhy file line then return none
  if getEnvLinterSnapshotEntry? env f linter.panic.name == some false then
    return m!"A claim is built from `{.ofConstName f}`, and the warning is off there. Only a single definition may do that, with a line above that says why."
  let ctors := if let .inductInfo i := info then i.ctors.filterMap fun c => (env.find? c).map (·.type) else []
  let ((), found) ← ((info.type :: (written? env f).toList ++ ctors).forM spots).run #[]
  if found.isEmpty then return none
  return m!"A claim is built from `{.ofConstName f}`, and Lean can't rule out a made-up answer in there: {MessageData.joinSep found.toList ", "}"

/-! It does find something: a default in what a definition only says, and one in a file where the warning is off. If there's no reason above, `X86.field` isn't fine either. -/

def EvenPages (length page : Nat) : Prop := length % page = 0
def FullPages (length page : Nat) : Prop := page ≠ 0 ∧ length % page = 0

run_cmd Command.liftTermElabM do
  let odd (f : Name) : TermElabM Bool := return (← wrong? f #[] 1).isSome
  unless (← odd ``EvenPages) && (← odd ``Compile.Num.eval) && (← odd ``X86.field) && !(← odd ``FullPages) && !(← odd ``Returns) do throwError "this doesn't tell them apart"

/-! ## Our claims

`X86/PanicClaims.lean` and `OtherClaims.lean` do this for the claims about their functions, so that two computers can split up the work. -/

/-- `check_claims 300 200` goes through every claim that's in the files that are imported. There have to be at least 300, built from at least 200 definitions of ours, because it's easy to look in the wrong place and find nothing. -/
elab "check_claims " claimsAtLeast:num ppSpace definitionsAtLeast:num : command => Command.liftTermElabM do
  let env ← getEnv
  -- The part before the last `Tests/`.
  let root := match (← getFileName).splitOn "Tests/" |>.dropLast with | [] | [""] => "." | parts => "Tests/".intercalate parts
  let mut claims := #[``Returns, ``Makes, ``MakesNew, ``Safe, ``X86.loads, ``X86.Prints]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if module.getRoot == `Tests then claims := claims ++ data.constNames.filter isClaim
  let mut files : NameMap (Array String) := {}
  let mut looked : Nat := 0
  for f in ← reached claims do
    let some module := (env.getModuleIdxFor? f).bind (env.header.moduleNames[·.toNat]?) | continue
    let some range := (← findDeclarationRanges? f).map (·.range) | continue
    if module.getRoot != `LeanLean || module == `LeanLean.Named || (privateToUserName f).isInternalDetail || env.isProjectionFn f || (env.find? f).any (· matches .thmInfo _ | .ctorInfo _) then continue
    unless files.contains module do files := files.insert module ((← IO.FS.readFile (modToFilePath root module "lean")).splitOn "\n").toArray
    looked := looked + 1
    if let some what ← withOptions (maxHeartbeats.set · 0) <| wrong? f ((files.find? module).getD #[]) range.pos.line then logError what
  unless claims.size ≥ claimsAtLeast.getNat && looked ≥ definitionsAtLeast.getNat do logError m!"{claims.size} claims are built from {looked} definitions of ours. There should be more."

end Tests.PanicClaims
