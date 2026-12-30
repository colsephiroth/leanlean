import Lean

/-! # What Lean carries on with when there's no answer

`xs[i]!`, `xs.head!`, `panic! "…"` and `unreachable!` all come to `default` when something is missing, and to Lean's logic that's all there is to them. The compiler does the same: it puts that value there, and Lean
checks that it's the same thing. So the claim is as strong as for any other function. The message goes away, because nothing in Lean's logic says that there is one.

If a project doesn't want such answers, that's up to the lint in `Lint/Panic.lean`. -/

namespace LeanLean.Compile
open Lean Meta

/-- Lean says what `b[i]!` does by taking `b` apart into an array, and there's no array when a program runs. This says the same without one. -/
theorem byte_or_default (b : ByteArray) (i : Nat) : b.get! i = if h : i < b.size then b.get i h else 0 := by
  obtain ⟨xs⟩ := b
  show xs[i]! = if h : i < xs.size then xs[i] else 0
  split <;> simp_all <;> rfl

/-- What `panic!`, `unreachable!`, `assert!` and `xs[i]!` turn into, and how many arguments each has. The first two are always the type and the instance with its default. -/
def giveUps : List (Name × Nat) := [(``panicCore, 3), (``panic, 3), (``panicWithPos, 6), (``panicWithPosWithDecl, 7), (``outOfBounds, 2), (``Inhabited.default, 2)]

/-- In `IO`, the default is to give up with an error. This says it the way that people write that. -/
def gaveUp? (v : Expr) : MetaM (Option Expr) := do
  let .lam _ _ b _ ← whnf v | return none
  match b.getAppFnArgs with
  | (``EST.Out.error, #[ε, σ, α, e, _]) => return if e.hasLooseBVars then none else some (mkApp4 (mkConst ``EST.throw) ε σ α e)
  | (``ST.Out.mk, #[σ, α, a, _]) => return if a.hasLooseBVars then none else some (mkApp3 (mkConst ``ST.pure) σ α a)
  | _ => return none

/-- The default itself, if that's what `e` comes to. -/
def default? (e : Expr) : MetaM (Option Expr) := do
  let some many := e.getAppFn.constName?.bind (List.lookup · giveUps) | return none
  let args := e.getAppArgs
  if args.size < many || args[1]!.hasLooseBVars then return none
  let (``Inhabited.mk, #[_, v]) := (← whnf args[1]!).getAppFnArgs | return none
  -- `Nat` has it as `Nat.zero`, and everybody else says 0.
  if v.isConstOf ``Nat.zero then return some (mkNatLit 0)
  let v ← if (← whnf args[0]!).isForall then pure ((← gaveUp? v).getD v) else pure v
  return some (v.beta args[many:])

/-- `e`, with every default in it written out. -/
def withDefaults (e : Expr) : MetaM Expr := do
  if (e.find? fun x => x.isConst && (giveUps.any (·.1 == x.constName!))).isNone then return e
  Core.transform (← instantiateMVars e) (pre := fun e => return match ← default? e with | some v => .visit v | none => .continue)

end LeanLean.Compile
