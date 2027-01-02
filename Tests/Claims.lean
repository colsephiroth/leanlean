import Tests.Random
import LeanLean
import Tests.Functions
import Tests.Many
import Tests.New
import Tests.Points
import Tests.Values
import Tests.Handed
import Tests.Rules

/-! What `scripts/chips/CasesX86.lean` and `scripts/chips/CasesArm.lean` share: which functions they call on a chip. That's every one that has code, and Lean finds them itself. The few that nobody calls are in
`notCalled`, each with a reason. `Tests/OnChips.lean` stops the build if one is missing. -/

namespace Tests
open LeanLean LeanLean.Compile LeanLean.Compile.Command
open Lean (Name Expr)

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- Is this a function, maybe with the name of a chip or of a layout behind it? -/
def isFunctionAt (env : Lean.Environment) (n : Name) : Bool :=
  env.contains n || env.contains (n ++ `code) || env.contains n.getPrefix && n.components.getLast?.any (· ∈ [`arm, `tiny, `tinyArm, `other, `otherArm])

/-- The function in front of a part of a name that the compiler added, like the `f` in `f.making_loop`. A person can pick such a name too, like `makingTea`, `other` or `shop.other.price`, and then nobody added
anything: there's no function in front of it, or somebody wrote down the whole name. Lean itself puts something in front of the name of a `private` function, and that's no function either. -/
def addedTo? (env : Lean.Environment) (f : Name) (added : Name → Bool) : Option Name := Id.run do
  let mut front := Name.anonymous
  for part in f.components do
    if added part && isFunctionAt env front && (Lean.declRangeExt.find? (level := .server) env (front ++ part)).isNone then return front
    front := front ++ part
  return none

/-- For a function that nobody proved to end, the code is made for `f.run`, and the claim is about `f`. A loop in it has a `run` of its own. -/
def endingOf? (env : Lean.Environment) (f : Name) : Option Name :=
  let (front, rest) := f.components.span (· != `run)
  -- For Arm, both can have the name of the chip in them.
  if rest.isEmpty || !env.contains (front.foldl (· ++ ·) .anonymous ++ `within) then none else some ((front.filter (· != `arm) ++ rest.tail).foldl (· ++ ·) .anonymous)

open Lean Meta in
/-- Every function that has code, for somebody outside. For a function that makes values, the compiler writes a second one with the pool in its hands, `f.making`, and the code is for that one. -/
def forOthers : MetaM (List (Name × Compiled)) := do
  (callees.getState (← getEnv)).toList.filterMapM fun (f, c) => do
    if (addedTo? (← getEnv) f fun part => "making_".isPrefixOf part.toString).isSome then return none
    let making? := addedTo? (← getEnv) f (· == `making)
    if let some outer := endingOf? (← getEnv) (making?.getD f) then
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if let some outer := making? then
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if let some claim := (← getEnv).find? (f ++ `compiled) then
      if ← forallTelescope claim.type fun xs _ => xs.anyM fun x => return (← inferType x).isAppOf ``Erased then return none
    return some (f, c)

/-- Nobody calls these on a chip, and this is why. A name stands for everything that begins with it. If it can be any part of a name, like `tiny`, it's in the second list. -/
def notCalled : List (Name × String) :=
  let program := "it's a part of whole programs. scripts/chips/compare_linux.py runs those"
  let cheat := "it's wrong on purpose, for a theorem that nobody can pass it off as something else"
  [(`Tests.HowOften, "it's here for a theorem about what a claim doesn't say. The functions in Tests/FreshIO.lean do the same things, and those run"),
    (`Tests.Refs.giveUp, cheat), (`Tests.Refs.spoil, cheat), (`Tests.Refs.skip, cheat), (`Tests.Refs.justOnce, cheat),
    (`Tests.Refs.again, "it's here for the theorems about `skip` and `justOnce`. The one in Tests/Acting.lean does the same thing, and that one runs"),
    (`Tests.X86.makesItStay, cheat),
    (`Tests.X86.doubled, "it's C that's wrong on purpose"), (`Tests.X86.quadrupled, "it calls C that's wrong on purpose"),
    (`Tests.RefusedNative.Tally.get, "what this C should do is said wrong on purpose, so no answer would be right"),
    (`Tests.X86.Program, program), (``lengthFrom, program), (``putFrom, program), (``putLine, program)]
@[inherit_doc notCalled]
def notCalledAt : List (Name × String) :=
  let elsewhere := "it's for a made-up way to put values in memory, and the scripts only know Lean's own"
  [(`tiny, elsewhere), (`tinyArm, elsewhere), (`other, elsewhere), (`otherArm, elsewhere)]

/-- How the scripts try a function. -/
structure Called where
  /-- Which of the tests it gets. -/
  kind     : String
  /-- What the scripts call it. -/
  short    : String
  function : Name
  /-- The file that its code is from, like `Tests.X86.Rows`. So nobody has to write down which functions belong to a test. -/
  file     : Name
  code     : List Byte
  /-- The code of all the new functions that it makes while it runs. That has to lie somewhere in memory. -/
  block    : List Byte
  /-- How much of the stack its claim says that it needs. For some functions it depends on the arguments, so it's a function of those that are a `Nat`, of how long or how deep the values are that it looks at,
  and of how much it may use for the functions that it gets. For C, that's what `c_code` says. -/
  stack    : List Nat → Nat

/-- What becomes of a piece of code: the scripts call it, it's inside of others, or it stays out for a reason. -/
inductive Fate where
  | called (kind : String) (claim? : Option Expr)
  | inside
  | out (why : String)

/-- Which function this code was made for. For one that makes values, the compiler writes a second one with the pool in its hands, `f.making`. A loop in it is `f._for_1` or `f.making_loop`, and `f.making_new_1` is a function that it
makes while it runs. -/
def mainOf (env : Lean.Environment) (f : Name) : Name :=
  (addedTo? env f fun part => "making".isPrefixOf part.toString || "_".isPrefixOf part.toString).getD f

/-- The function, if this is what `compile_def f` made of it with the pool in its hands, or a part of that. -/
def makingOf? (env : Lean.Environment) (f : Name) : Option Name := addedTo? env f (· == `making)

open Lean Meta in
/-- Which of the three it is. The kind comes from what the claim is about. -/
def fateOf (f : Name) (c : Compiled) : MetaM Fate := do
  let env ← getEnv
  if let some (_, why) := notCalledAt.find? fun (layout, _) => (addedTo? env f (· == layout)).isSome then return .out why
  if let some (_, why) := notCalled.find? (·.1.isPrefixOf f) then return .out why
  -- `Float.toUInt64` and its relatives have the code of the steps that they come to.
  if let .str g "steps" := (if f matches .str _ "arm" then f.getPrefix else f) then if env.contains (g ++ `code) then return .out s!"its code is the one of {g}, and that one runs"
  if !c.isC && !env.contains (mainOf env f ++ `compiled) then return .out "compile_def says no to it, and this is what it had until then"
  -- A loop, or a new function that somebody makes.
  if mainOf env f != f then return .inside
  let of (names : List Name) := names.any (·.isPrefixOf f)
  -- Lean's own C for the numbers in its values. Every new one that a test makes has such a number in it.
  if c.isC && of [``mixHash, ``mixHash32, ``Lean.Expr.mkAppData] then return .inside
  if of [``Lean.Expr, ``Lean.Level, ``Lean.Name, `Tests.Exprs] || (f.components matches `Lean :: _ && f.components[1]?.any fun n => "mk".isPrefixOf n.toString) then return .called "kept" (← getConstInfo (f ++ `compiled)).type
  if of [`Lean] then return .called "algebra" (← getConstInfo (f ++ `compiled)).type
  if of [`LeanLean] && !of [``Heap.make, ``Heap.new, ``Heap.back, ``isLetterAt, ``Point.fromSigned, ``Point.letterOf] then return .inside
  if c.isC then return .called "code" none
  let claim := (← getConstInfo (f ++ `compiled)).type
  let kind ← forallTelescope claim fun xs said => do
    if of [`LeanLean.Heap] || said.isAppOf ``Runs then return "heap"
    if of [`Tests.Rows, ``isLetterAt] then return "row"
    if said.isAppOf ``Returns then return if of [`Tests.Values] || (← xs.anyM fun x => return (← inferType x).isAppOf ``At) then "value" else "code"
    return if of [`Tests.Refs] then "refs" else if of [`Tests.Handed] then "hand" else if of [`Tests.Fresh] then "new" else if of [`Tests.Acting] then "act" else "make"
  return .called kind claim

open Lean Meta in
/-- Every function that has code for this chip, and what becomes of it. It stops if one of them isn't called, isn't inside of one that is, and has no reason either. Then nobody would notice what its code does. With only some of the
tests here, that can't be seen, so then `everything` is false. -/
def fates (arm : Bool) (everything := true) : MetaM (List (Name × Compiled × Fate)) := do
  let env ← getEnv
  let all := (callees.getState env).toList.filter fun (f, _) => f.components.any (· ∈ [`arm, `tinyArm, `otherArm]) == arm
  -- The claim about `f.making` is the one about `f`.
  let whole (f : Name) :=
    let f := if (makingOf? env f).isSome then mainOf env f else f
    (endingOf? env f).getD f
  let fateOf (f : Name) (c : Compiled) : MetaM Fate := do
    -- A loop of its own, in one that nobody proved to end.
    if (endingOf? env f).isSome && !env.contains (whole f ++ `compiled) then return .inside
    fateOf (whole f) c
  let fates ← all.mapM fun (f, c) => return (f, c, ← fateOf (if (makingOf? env f).isSome then mainOf env f else f) c)
  -- From the ones that run to everything that they have inside.
  let news := (all.map (·.1) |>.filter fun f => f.components.any fun part => "making_new".isPrefixOf part.toString).map fun f => (mainOf env f, f)
  let mut seen : NameSet := {}
  let mut todo := fates.filterMap fun (f, _, fate) => match fate with
    | .called .. => some f
    | .inside => none
    | .out _ => if (`Tests.X86.Program).isPrefixOf f then some f else none
  while !todo.isEmpty do
    let more := todo.filter (!seen.contains ·)
    seen := more.foldl .insert seen
    -- The new functions that it makes are in its `block`.
    todo := more.flatMap fun f =>
      let main := mainOf env f
      (((parts.getState env).find? f).map (·.others.toList)).getD [] ++ if env.contains (main ++ `making ++ `block) then news.filterMap fun (of, new) => if of == main then some new else none else []
  -- The compiler can try a long function in parts, and then find a way with other parts or with none. So a part that nobody calls is left over from that, and it's in no program.
  let leftOver (f : Name) : Bool := (addedTo? env f fun part => "making_part_".isPrefixOf part.toString).isSome
  let alone := fates.filterMap fun (f, _, fate) => if fate matches .inside && !seen.contains f && !leftOver f then some f else none
  unless alone.isEmpty || !everything do
    throwError "These have code for {if arm then "Arm" else "x86-64"}, and it never runs. No test calls them, and they aren't inside of a function that gets called: {alone}. Test them, or say in `Tests/Claims.lean` why not."
  return fates.map fun (f, more) => (whole f, more)

open Lean Elab Term Meta in
/-- The term for `called_on` and `some_called_on`. -/
def calledOn (chip : Name) (everything : Bool) : TermElabM Expr := do
  let arm := chip == `arm
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let mut rows := #[]
  let mut shorts : Lean.NameMap Name := {}
  for (f, c, fate) in ← fates arm everything do
    let .called kind claim? := fate | continue
    let stack ← match claim? with
      | none => pure (.lam `l nats (toExpr c.stack) .default)
      | some claim => forallTelescope claim fun xs last => withLocalDeclD `l nats fun l => do
        let mut stack := last.appArg!
        let mut at_ := 0
        for x in xs do
          let size (e : Expr) : Bool := e == x || (e.isAppOfArity ``List.length 2 || e.isAppOfArity ``String.utf8ByteSize 1 || e.isAppOfArity ``String.Pos.Raw.byteIdx 1 || e.isAppOfArity ``Deep.deep 3 || e.isAppOfArity ``Subtype.val 3 || e.isAppOfArity ``BitVec.toNat 2) && e.appArg! == x
          if (← whnfR (← inferType x)).isConstOf ``Nat || (stack.find? size).isSome then
            let n ← mkAppM ``List.getD #[l, mkNatLit at_, mkNatLit 0]
            let short := stack.replace fun e => if size e && e != x then some n else none
            -- For a list that gets counted in some other way, like `xs.lengthTRAux 0`, any list of that length will do.
            stack ← match (← whnfR (← inferType x)).getAppFnArgs, (short.find? (· == x)).isSome with
              | (``List, #[α]), true => pure (stack.replaceFVar x (← mkAppM ``List.replicate #[n, ← mkDefault α]))
              | _, _ => pure (short.replaceFVar x n)
            at_ := at_ + 1
        mkLambdaFVars #[l] stack
    -- A `private` function goes by the name that somebody wrote.
    let plain := (Lean.privateToUserName f).components.filter (· != `arm)
    let short := plain.filter (! · ∈ [`Tests, `LeanLean, `X86, `Arm, `Heap])
    let shortName := short.foldl (· ++ ·) Name.anonymous
    if let some g := shorts.find? shortName then throwError "'{f}' and '{g}' both have the name '{shortName}' for the scripts, so only one of them would run. Give one of them another name."
    shorts := shorts.insert shortName f
    let some at_ := (← getEnv).getModuleIdxFor? (f ++ `code) | throwError "Where does '{f}.code' come from?"
    let file := (← getEnv).header.moduleNames[at_.toNat]!
    let block := f ++ `making ++ `block
    let block ← if (← getEnv).contains block then pure (.const block []) else mkListLit (mkConst ``Byte) []
    rows := rows.push (← mkAppM ``Called.mk #[toExpr kind, toExpr (".".intercalate (short.map toString)), toExpr (plain.foldl (· ++ ·) .anonymous), toExpr file, mkConst (f ++ `code), block, stack])
  mkListLit (mkConst ``Called) rows.toList

/-- All the functions that the scripts call on this chip: every one that has code, except for the ones with a reason. -/
elab "called_on " chip:ident : term => calledOn chip.getId true

/-- The same where only some of the tests are imported. `check.py test Tests/X86/Rows.lean` uses that. -/
elab "some_called_on " chip:ident : term => calledOn chip.getId false

/-- How much of the stack a function needs. For `sumTo`, `fib`, `factorial`, `deep`, `upTo`, `Many.goesDown` and `Points.steps` that depends on one number, and for `sumBoth` on two. Here it is for all the small ones. -/
def Called.stacks (c : Called) : String :=
  let small : List (List Nat) :=
    -- For one that nobody proved to end, the second number says how many calls there may be inside of each other.
    if (`Tests.Ending).isPrefixOf c.function then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, m + n + 2]
    -- And here it's the only one that matters: 0, 8, 16 and so on.
    else if (`Tests.Partly).isPrefixOf c.function || (`Tests.Mutual).isPrefixOf c.function then (List.range 24).map fun n => List.replicate 9 (8 * n)
    else if c.function ∈ [``sumTo, ``fib, ``factorial, ``deep, ``upTo, ``Many.goesDown, ``Points.steps] then (List.range 100).map fun n => [n]
    else if c.function = ``sumBoth then (List.range 100).flatMap fun m => (List.range 100).map fun n => [m, n]
    else if c.function ∈ [``Values.both, ``Values.longer] then (List.range 40).flatMap fun m => (List.range 40).map fun n => [m, n]
    else if c.kind = "value" then (List.range 40).map fun n => [n]
    else if c.kind ∈ ["make", "refs"] then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, n]
    else if c.function = ``Handed.oneEach then (List.range 24).map (List.replicate 9)
    -- With none of the stack to spare, and with enough for the functions that the scripts hand over.
    else if c.kind ∈ ["hand", "act"] then [List.replicate 9 0, List.replicate 9 1536]
    else if c.kind = "new" then (List.range 24).map (List.replicate 9)
    else if c.kind = "kept" then (List.range 24).map fun n => [n]
    else [[]]
  numbers (small.map c.stack)

/-- One line for the scripts: which test it gets, its name, how much of the stack it needs, its code, and if it makes new functions the code of those. -/
def Called.line (c : Called) : String :=
  let bytes (l : List Byte) := numbers (l.map (·.toNat))
  s!"{c.kind};{c.short};{c.stacks};{bytes c.code}{if c.kind ∈ ["new", "act"] then ";" ++ bytes c.block else ""}"

end Tests
