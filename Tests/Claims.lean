import Tests.Decided
import LeanLean
import Tests.Functions
import Tests.New
import Tests.Values
import Tests.Making
import Tests.Handed
import Tests.Fresh
import Tests.Ending
import Tests.Rules

/-! What `scripts/CasesX86.lean` and `scripts/CasesArm.lean` share: random numbers, and how much of the stack each claim says that its function needs. -/

namespace Tests
open LeanLean LeanLean.Compile LeanLean.Compile.Command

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

open Lean Meta in
/-- Every function that has code, for somebody outside. For a function that makes values, the compiler writes a second one with the pool in its hands, `f.making`, and the code is for that one. -/
def forOthers : MetaM (List (Name × Compiled)) := do
  (callees.getState (← getEnv)).toList.filterMapM fun (f, c) => do
    if f.components.any fun part => "making_".isPrefixOf part.toString then return none
    -- For one that nobody proved to end, the code belongs to `f.run`, and the claim is about `f`.
    if f.components.contains `run then
      let outer := ((f.components.takeWhile (· != `making)).filter (· != `run)).foldl (· ++ ·) .anonymous
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if f.components.contains `making then
      let outer := (f.components.takeWhile (· != `making)).foldl (· ++ ·) .anonymous
      return if (← getEnv).contains (outer ++ `compiled) then some (outer, c) else none
    if let some claim := (← getEnv).find? (f ++ `compiled) then
      if ← forallTelescope claim.type fun xs _ => xs.anyM fun x => return (← inferType x).isAppOf ``Erased then return none
    return some (f, c)

open Lean Elab Term Meta in
/-- For every function that has code, how much of the stack its claim says that it needs. For C, that's what the condition says. For some functions it depends on the
arguments, so it's a function of those that are a `Nat`, of how long or how deep the values are that it looks at, and of how much it may use for the functions that it gets. -/
elab "all_claims" : term => do
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let known ← (← forOthers).mapM fun (f, c) => do
    let stack ← if c.isC then pure (.lam `l nats (toExpr c.stack) .default) else
      let claim := (← getConstInfo (f ++ `compiled)).type
      forallTelescope claim fun xs last => withLocalDeclD `l nats fun l => do
        let mut stack := last.appArg!
        let mut at_ := 0
        for x in xs do
          let size (e : Expr) : Bool := e == x || (e.isAppOfArity ``List.length 2 || e.isAppOfArity ``String.utf8ByteSize 1 || e.isAppOfArity ``String.Pos.Raw.byteIdx 1 || e.isAppOfArity ``Deep.deep 3 || e.isAppOfArity ``Subtype.val 3 || e.isAppOfArity ``BitVec.toNat 2) && e.appArg! == x
          if (← whnfR (← inferType x)).isConstOf ``Nat || (stack.find? size).isSome then
            let n ← mkAppM ``List.getD #[l, mkNatLit at_, mkNatLit 0]
            stack := stack.replace fun e => if size e then some n else none
            at_ := at_ + 1
        mkLambdaFVars #[l] stack
    mkAppM ``Prod.mk #[toExpr f, stack]
  mkListLit (← mkAppM ``Prod #[mkConst ``Name, ← mkArrow nats (mkConst ``Nat)]) known

/-- How much of the stack a function needs. For `sumTo`, `fib`, `factorial`, `deep` and `upTo` that depends on one number, and for `sumBoth` on two. Here it is for all the small ones. -/
def stacks (claims : List (Lean.Name × (List Nat → Nat))) (f : Lean.Name) (names : Lean.Name := .anonymous) : IO String := do
  -- `f.arm.decided.arm` is called `f.decided` here.
  let plain (g : Lean.Name) := g.components.filter (· != `arm)
  let some stack := claims.lookup (f ++ names) <|> (claims.find? fun (g, _) => plain g == f.components && (names.isAnonymous || names.isSuffixOf g) && (names.isAnonymous → !g.components.contains `arm)).map (·.2) | throw (.userError s!"{f} has no claim")
  let small : List (List Nat) :=
    if f = ``sumTo ∨ f = ``fib ∨ f = ``factorial ∨ f = ``deep ∨ f = ``upTo then (List.range 100).map fun n => [n]
    else if f = ``sumBoth then (List.range 100).flatMap fun m => (List.range 100).map fun n => [m, n]
    else if f ∈ [``Values.total, ``Values.Shape.area, ``Values.Tree.sum, ``Values.Term.eval, ``Values.Even.sum, `Tests.Values.instDecidableEqShape.decEq.decided, ``Values.Shape.same, ``Values.Shape.which] then (List.range 40).map fun n => [n]
    else if f ∈ [``Values.both, ``Values.longer] then (List.range 40).flatMap fun m => (List.range 40).map fun n => [m, n]
    else if (`Tests.Making).isPrefixOf f || (`Tests.Refs).isPrefixOf f then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, n]
    else if f = ``Handed.oneEach then (List.range 24).map (List.replicate 9)
    else if (`Tests.Handed).isPrefixOf f then
      -- With none of the stack to spare, and with enough for the functions that the scripts hand over.
      [List.replicate 9 0, List.replicate 9 1536]
    -- For one that nobody proved to end, the second number says how many calls there may be inside of each other.
    else if (`Tests.Ending).isPrefixOf f then (List.range 24).flatMap fun m => (List.range 24).map fun n => [m, m + n + 2]
    else if (`Tests.Fresh).isPrefixOf f then (List.range 24).map (List.replicate 9)
    else [[]]
  return numbers (small.map stack)

open Lean Elab Term Meta in
/-- All the functions from this part of the tests that have code, `Tests.Values` for example: what to call them, the name, and the bytes. -/
elab "codes_of " part:ident : term => do
  let known := (← forOthers).map (·.1) |>.filter fun f => part.getId.isPrefixOf f && !f.isInternal && !f.components.contains `block
  -- Two of those in `Tests/WhichWay.lean` only use registers. They're tried with the ones for numbers.
  let known ← known.filterM fun f => do
    if part.getId != `Tests.Making then return true
    forallTelescope (← getConstInfo (f ++ `compiled)).type fun _ said => return !said.isAppOf ``Returns
  mkListLit (← mkAppM ``Prod #[mkConst ``String, ← mkAppM ``Prod #[mkConst ``Name, mkApp (mkConst ``List [0]) (mkConst ``Byte)]]) <|
    ← known.mapM fun f => do
      let short := (f.components.drop 2).filter (· != `arm)
      mkAppM ``Prod.mk #[toExpr (".".intercalate (short.map toString)), ← mkAppM ``Prod.mk #[toExpr (part.getId ++ short.foldl (· ++ ·) .anonymous), mkConst (f ++ `code)]]

open Lean Elab Term Meta in
/-- For the same functions, the code of all the new functions that they make while they run. It has to lie somewhere in memory. -/
elab "blocks_of " part:ident : term => do
  let known := (← forOthers).map (·.1) |>.filter fun f => part.getId.isPrefixOf f && !f.isInternal && !f.components.contains `block
  let bytes := mkApp (mkConst ``List [0]) (mkConst ``Byte)
  mkListLit bytes <| ← known.mapM fun f => do
    let block := f ++ `making ++ `block
    if (← getEnv).contains block then return .const block [] else mkListLit (mkConst ``Byte) []

end Tests
