import LeanLean
import Tests.Functions
import Tests.New
import Tests.Values

/-! What `scripts/CasesX86.lean` and `scripts/CasesArm.lean` share: random numbers, and how much of the stack each claim says that its function needs. -/

namespace Tests
open LeanLean LeanLean.Compile LeanLean.Compile.Command

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def below (n : Nat) : IO Nat := IO.rand 0 (n - 1)

/-- A random number, and often one where something special happens. -/
def number : IO Word := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 64 (← below (2 ^ 64))
  | 1 => return [0, 1, -1, 15, 16, 127, 128, 255, 256, BitVec.intMin 64, BitVec.intMax 64][← below 11]!
  | 2 => return BitVec.ofNat 64 (← below 300)
  | _ => return - BitVec.ofNat 64 (← below 300)

def numbers (l : List Nat) : String := " ".intercalate (l.map toString)

open Lean Elab Term Meta in
/-- For every function that has code, how much of the stack its claim says that it needs. For C, that's what the condition says. For some functions it depends on the
arguments, so it's a function of those that are a `Nat`, and of how long or how deep the values are that it looks at. -/
elab "all_claims" : term => do
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let known ← (callees.getState (← getEnv)).toList.mapM fun (f, c) => do
    let stack ← if c.isC then pure (.lam `l nats (toExpr c.stack) .default) else
      let claim := (← getConstInfo (f ++ `compiled)).type
      forallTelescope claim fun xs last => withLocalDeclD `l nats fun l => do
        let mut stack := last.appArg!
        let mut at_ := 0
        for x in xs do
          let size (e : Expr) : Bool := e == x || (e.isAppOfArity ``List.length 2 || e.isAppOfArity ``Deep.deep 3) && e.appArg! == x
          if (← inferType x).isConstOf ``Nat || (stack.find? size).isSome then
            let n ← mkAppM ``List.getD #[l, mkNatLit at_, mkNatLit 0]
            stack := stack.replace fun e => if size e then some n else none
            at_ := at_ + 1
        mkLambdaFVars #[l] stack
    mkAppM ``Prod.mk #[toExpr f, stack]
  mkListLit (← mkAppM ``Prod #[mkConst ``Name, ← mkArrow nats (mkConst ``Nat)]) known

/-- How much of the stack a function needs. For `sumTo`, `fib`, `factorial` and `deep` that depends on one number, and for `sumBoth` on two. Here it is for all the small ones. -/
def stacks (claims : List (Lean.Name × (List Nat → Nat))) (f : Lean.Name) (names : Lean.Name := .anonymous) : IO String := do
  let some stack := claims.lookup (f ++ names) | throw (.userError s!"{f} has no claim")
  let small : List (List Nat) :=
    if f = ``sumTo ∨ f = ``fib ∨ f = ``factorial ∨ f = ``deep then (List.range 100).map fun n => [n]
    else if f = ``sumBoth then (List.range 100).flatMap fun m => (List.range 100).map fun n => [m, n]
    else if f ∈ [``Values.total, ``Values.Shape.area, ``Values.Tree.sum, ``Values.Term.eval, ``Values.Even.sum] then (List.range 40).map fun n => [n]
    else if f ∈ [``Values.both, ``Values.longer] then (List.range 40).flatMap fun m => (List.range 40).map fun n => [m, n]
    else [[]]
  return numbers (small.map stack)

open Lean Elab Term Meta in
/-- All the functions from `Tests/Values.lean` that have code: what to call them, the name, and the bytes. -/
elab "codes_of_values" : term => do
  let known := (callees.getState (← getEnv)).toList.map (·.1) |>.filter fun f => (`Tests.Values).isPrefixOf f && !f.isInternal && !f.components.contains `block
  mkListLit (← mkAppM ``Prod #[mkConst ``String, ← mkAppM ``Prod #[mkConst ``Name, mkApp (mkConst ``List [0]) (mkConst ``Byte)]]) <|
    ← known.mapM fun f => do
      let short := (f.components.drop 2).filter (· != `arm)
      mkAppM ``Prod.mk #[toExpr (".".intercalate (short.map toString)), ← mkAppM ``Prod.mk #[toExpr (`Tests.Values ++ short.foldl (· ++ ·) .anonymous), mkConst (f ++ `code)]]

end Tests
