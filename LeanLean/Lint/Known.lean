import LeanLean.Lint.Rules

/-! # Rules for values, and where Lean finds the proof

A rule says what has to hold for a value, like "the price is at most what you paid". Lean has two ways to write one, and both work here:

- **Next to the value:** `(paid price : Nat) (_ : price ≤ paid := by known)`. The price stays a plain number. Whoever calls the function writes only the two numbers, and Lean runs `known` to find
  the proof.
- **In the type:** `{n : Nat // n ≤ 100}`. That's for a rule that comes back in many places, or for an answer. `⟨n, by known⟩` is a number with that rule.

The proof is gone once the program runs, so a rule costs nothing.

This file adds one tactic, `known`, that looks for the proof. Nobody has to trust it: what it finds is an ordinary proof, and Lean checks it. It doesn't change how Lean reads anything else, so for a
proof that comes from an `if`, that has to be an `if _ : … then … else …`. That's how Lean itself keeps what an `if` found out. -/

namespace LeanLean
open Lean Meta Elab Term Tactic

/-- Put those rules in front of a goal, so that every tactic sees them. -/
def withRules (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut goal := goal
  for (rule, proof) in ← rulesIn #[← goal.getType] do
    goal := (← (← goal.assert `rule rule proof).intro1P).2
  return goal

/-- Looks for a proof in what's known at this spot: what the function asks for, an `if _ : …` around it, a `have` before it, and the rules that values have in their types.

It tries `omega`, `grind` and `decide`, one after the other, and it gets only a little time. So if it finds nothing, the goal can still be true. -/
syntax (name := known) "known" : tactic

@[tactic known, inherit_doc known] def evalKnown : Tactic := fun stx => withRef stx do
  let goal ← getMainGoal
  let before ← saveState
  let found ← tryCatchRuntimeEx (handler := fun _ => return false) <| Term.withoutErrToSorry do
    try
      let inner ← withRules goal
      let left ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
        Tactic.run inner do Tactic.withoutRecover do evalTactic (← `(tactic| first | assumption | omega | grind | decide))
      return left.isEmpty && !(← instantiateMVars (.mvar goal)).hasSorry
    catch _ => return false
  if found then
    replaceMainGoal []
    return
  before.restore
  let what ← instantiateMVars (← goal.getType)
  let message := m!"Lean can't show this here:{indentExpr what}\nPut an `if _ : …` around it that checks this, or prove it above with a `have`."
  -- If this runs because a function asks for a proof, Lean would put a line of its own in front, with a name that nobody wrote.
  let alone := match (← getThe Term.State).syntheticMVars.get? goal with
    | some { kind := .tactic code ctx why _, .. } => ctx.errToSorry && (why matches .autoParam .. | .fieldAutoParam ..) && code[1][0][0].getArgs.size == 1
    | _ => false
  unless (← read).recover || alone do throwError message
  logError message
  admitGoal goal

end LeanLean
