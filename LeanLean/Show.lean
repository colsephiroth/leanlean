import Lean

/-! How Lean prints a few things. A block's length is `b.size` in what you write, and without this Lean would print `b.size 64`, with the size of an address behind it. That size is
part of the type of `b`, so nothing gets lost. This changes no meaning: with `set_option pp.explicit true` you see everything. -/

namespace LeanLean
open Lean PrettyPrinter Delaborator SubExpr

-- This is only about how things look.
set_option linter.panic false

/-- Print a field of something without the size of an address. -/
def withoutSize : Delab := do
  guard (!(← getPPOption getPPExplicit))
  let e ← getExpr
  let .const f _ := e.getAppFn | failure
  let some info ← getProjectionFnInfo? f | failure
  guard (e.getAppNumArgs == info.numParams + (if info.fromClass then 2 else 1))
  let x ← withAppArg delab
  if info.fromClass then `($(mkIdent (← unresolveNameGlobal f)) $x) else `($x.$(mkIdent (.mkSimple f.getString!)))

end LeanLean
