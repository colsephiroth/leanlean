import Lean

/-! # What a value says about itself

A value of the type `{n : Nat // n ≤ 100}` comes with the proof that it's at most 100. This finds those rules, for the tactic `known`, the lint and the compiler. Nobody has to trust it: what comes
out is a proof, and Lean checks it. -/

namespace LeanLean
open Lean Meta

/-- Everything that comes with a rule in its type, in these expressions and in the context: the rule for that value, and its proof. -/
def rulesIn (es : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let mut todo := #[]
  let mut texts := es
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    todo := todo.push d.toExpr
    texts := texts.push d.type
  for e in texts do
    let found ← IO.mkRef #[]
    (← instantiateMVars e).forEach fun
      | .app (.app (.app (.const ``Subtype.val _) _) _) x => unless x.hasLooseBVars do found.modify (·.push x)
      | _ => pure ()
    todo := todo ++ (← found.get)
  let mut seen : ExprSet := {}
  let mut out := #[]
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let type ← whnfR (← instantiateMVars (← inferType x))
    let .app (.app (.const ``Subtype us) α) p := type | continue
    let value := mkApp3 (mkConst ``Subtype.val us) α p x
    out := out.push (p.beta #[value], mkApp3 (mkConst ``Subtype.property us) α p x)
    -- What's inside can have a rule of its own.
    todo := todo.push value
  return out

end LeanLean
