import LeanLean
import Tests.Functions
import Tests.New
import Tests.Values
import Tests.Handed
import Tests.Rules

/-! What `scripts/CasesX86.lean` and `scripts/CasesArm.lean` share: random numbers, and which functions they call on a chip. That's every one that has code, and Lean finds them itself. The few that nobody calls are in
`notCalled`, each with a reason. `Tests/OnChips.lean` stops the build if one is missing. -/

namespace Tests
open LeanLean LeanLean.Compile LeanLean.Compile.Command
open Lean (Name Expr)

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def below (n : Nat) : IO Nat := IO.rand 0 (n - 1)

/-- Yes, once in `n` times. -/
def oneIn (n : Nat) : IO Bool := return (← below n) = 0

/-- A random number, and often one where something special happens. -/
def number : IO Word := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 64 (← below (2 ^ 64))
  | 1 => return [0, 1, -1, 15, 16, 127, 128, 255, 256, BitVec.intMin 64, BitVec.intMax 64][← below 11]!
  | 2 => return BitVec.ofNat 64 (← below 300)
  | _ => return - BitVec.ofNat 64 (← below 300)

def numbers (l : List Nat) : String := " ".intercalate (l.map toString)

/-- For a function that nobody proved to end, the code is made for `f.run`, and the claim is about `f`. A loop in it has a `run` of its own. -/
def endingOf? (env : Lean.Environment) (f : Name) : Option Name :=
  let (front, rest) := f.components.span (· != `run)
  -- For Arm, both can have the name of the chip in them.
  if rest.isEmpty || !env.contains (front.foldl (· ++ ·) .anonymous ++ `within) then none else some ((front.filter (· != `arm) ++ rest.tail).foldl (· ++ ·) .anonymous)

open Lean Meta in
/-- Every function that has code, for somebody outside. For a function that makes values, the compiler writes a second one with the pool in its hands, `f.making`, and the code is for that one. -/
def forOthers : MetaM (List (Name × Compiled)) := do
  (callees.getState (← getEnv)).toList.filterMapM fun (f, c) => do
    if f.components.any fun part => "making_".isPrefixOf part.toString then return none
    if let some outer := endingOf? (← getEnv) ((f.components.takeWhile (· != `making)).foldl (· ++ ·) .anonymous) then
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if f.components.contains `making then
      let outer := (f.components.takeWhile (· != `making)).foldl (· ++ ·) .anonymous
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if let some claim := (← getEnv).find? (f ++ `compiled) then
      if ← forallTelescope claim.type fun xs _ => xs.anyM fun x => return (← inferType x).isAppOf ``Erased then return none
    return some (f, c)

/-- Nobody calls these on a chip, and this is why. A name stands for everything that begins with it. If it can be any part of a name, like `tiny`, it's in the second list. -/
def notCalled : List (Name × String) :=
  let program := "it's a part of whole programs. scripts/compare_linux.py runs those"
  let cheat := "it's wrong on purpose, for a theorem that nobody can pass it off as something else"
  [(`Tests.HowOften, "it's here for a theorem about what a claim doesn't say. The functions in Tests/FreshIO.lean do the same things, and those run"),
    (`Tests.Refs.giveUp, cheat), (`Tests.Refs.spoil, cheat), (`Tests.X86.makesItStay, cheat),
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
def mainOf (f : Name) : Name :=
  (f.components.takeWhile fun part => !("making".isPrefixOf part.toString || "_".isPrefixOf part.toString)).foldl (· ++ ·) .anonymous

open Lean Meta in
/-- Which of the three it is. The kind comes from what the claim is about. -/
def fateOf (f : Name) (c : Compiled) : MetaM Fate := do
  let env ← getEnv
  if let some (_, why) := notCalledAt.find? (f.components.contains ·.1) then return .out why
  if let some (_, why) := notCalled.find? (·.1.isPrefixOf f) then return .out why
  if !c.isC && !env.contains (mainOf f ++ `compiled) then return .out "compile_def says no to it, and this is what it had until then"
  -- A loop, or a new function that somebody makes.
  if mainOf f != f then return .inside
  let of (names : List Name) := names.any (·.isPrefixOf f)
  if of [`Lean] then return .called "algebra" (← getConstInfo (f ++ `compiled)).type
  if of [`LeanLean] && !of [``Heap.make, ``Heap.new, ``Heap.back, ``isLetterAt] then return .inside
  if c.isC then return .called "code" none
  let claim := (← getConstInfo (f ++ `compiled)).type
  let kind ← forallTelescope claim fun xs said => do
    if of [`LeanLean.Heap] || said.isAppOf ``Runs then return "heap"
    if of [`Tests.Rows, ``isLetterAt] then return "row"
    if said.isAppOf ``Returns then return if of [`Tests.Values] || (← xs.anyM fun x => return (← inferType x).isAppOf ``At) then "value" else "code"
    return if of [`Tests.Refs] then "refs" else if of [`Tests.Handed] then "hand" else if of [`Tests.Fresh] then "new" else "make"
  return .called kind claim

open Lean Meta in
/-- Every function that has code for this chip, and what becomes of it. It stops if one of them isn't called, isn't inside of one that is, and has no reason either. Then nobody would notice what its code does. -/
def fates (arm : Bool) : MetaM (List (Name × Compiled × Fate)) := do
  let env ← getEnv
  let all := (callees.getState env).toList.filter fun (f, _) => f.components.any (· ∈ [`arm, `tinyArm, `otherArm]) == arm
  -- The claim about `f.making` is the one about `f`.
  let whole (f : Name) :=
    let f := if f.components.contains `making then mainOf f else f
    (endingOf? env f).getD f
  let fateOf (f : Name) (c : Compiled) : MetaM Fate := do
    -- A loop of its own, in one that nobody proved to end.
    if (endingOf? env f).isSome && !env.contains (whole f ++ `compiled) then return .inside
    fateOf (whole f) c
  let fates ← all.mapM fun (f, c) => return (f, c, ← fateOf (if f.components.contains `making then mainOf f else f) c)
  -- From the ones that run to everything that they have inside.
  let news := all.map (·.1) |>.filter fun f => f.components.any fun part => "making_new".isPrefixOf part.toString
  let mut seen : NameSet := {}
  let mut todo := fates.filterMap fun (f, _, fate) => match fate with
    | .called .. => some f
    | .inside => none
    | .out _ => if (`Tests.X86.Program).isPrefixOf f then some f else none
  while !todo.isEmpty do
    let more := todo.filter (!seen.contains ·)
    seen := more.foldl .insert seen
    -- The new functions that it makes are in its `block`.
    todo := more.flatMap fun f => (((parts.getState env).find? f).map (·.others.toList)).getD [] ++ news.filter fun new => env.contains (mainOf f ++ `making ++ `block) && mainOf new == mainOf f
  let alone := fates.filterMap fun (f, _, fate) => if fate matches .inside && !seen.contains f then some f else none
  unless alone.isEmpty do
    throwError "These have code for {if arm then "Arm" else "x86-64"}, and it never runs. No test calls them, and they aren't inside of a function that gets called: {alone}. Test them, or say in `Tests/Claims.lean` why not."
  return fates.map fun (f, more) => (whole f, more)

open Lean Elab Term Meta in
/-- All the functions that the scripts call on this chip: every one that has code, except for the ones with a reason. -/
elab "called_on " chip:ident : term => do
  let arm := chip.getId == `arm
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let mut rows := #[]
  for (f, c, fate) in ← fates arm do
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
            stack := stack.replace fun e => if size e then some n else none
            at_ := at_ + 1
        mkLambdaFVars #[l] stack
    let plain := f.components.filter (· != `arm)
    let short := plain.filter (! · ∈ [`Tests, `LeanLean, `X86, `Arm, `Heap])
    let block := f ++ `making ++ `block
    let block ← if (← getEnv).contains block then pure (.const block []) else mkListLit (mkConst ``Byte) []
    rows := rows.push (← mkAppM ``Called.mk #[toExpr kind, toExpr (".".intercalate (short.map toString)), toExpr (plain.foldl (· ++ ·) .anonymous), mkConst (f ++ `code), block, stack])
  mkListLit (mkConst ``Called) rows.toList

/-- How much of the stack a function needs. For `sumTo`, `fib`, `factorial`, `deep` and `upTo` that depends on one number, and for `sumBoth` on two. Here it is for all the small ones. -/
def Called.stacks (c : Called) : String :=
  let small : List (List Nat) :=
    -- For one that nobody proved to end, the second number says how many calls there may be inside of each other.
    if (`Tests.Ending).isPrefixOf c.function then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, m + n + 2]
    else if c.function ∈ [``sumTo, ``fib, ``factorial, ``deep, ``upTo] then (List.range 100).map fun n => [n]
    else if c.function = ``sumBoth then (List.range 100).flatMap fun m => (List.range 100).map fun n => [m, n]
    else if c.function ∈ [``Values.both, ``Values.longer] then (List.range 40).flatMap fun m => (List.range 40).map fun n => [m, n]
    else if c.kind = "value" then (List.range 40).map fun n => [n]
    else if c.kind ∈ ["make", "refs"] then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, n]
    else if c.function = ``Handed.oneEach then (List.range 24).map (List.replicate 9)
    -- With none of the stack to spare, and with enough for the functions that the scripts hand over.
    else if c.kind = "hand" then [List.replicate 9 0, List.replicate 9 1536]
    else if c.kind = "new" then (List.range 24).map (List.replicate 9)
    else [[]]
  numbers (small.map c.stack)

/-- One line for the scripts: which test it gets, its name, how much of the stack it needs, its code, and if it makes new functions the code of those. -/
def Called.line (c : Called) : String :=
  let bytes (l : List Byte) := numbers (l.map (·.toNat))
  s!"{c.kind};{c.short};{c.stacks};{bytes c.code}{if c.kind = "new" then ";" ++ bytes c.block else ""}"

end Tests
