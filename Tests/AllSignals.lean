import Tests.All
import Tests.Claims
import Tests.X86.Native
import Tests.X86.PassedCheats
import Tests.X86.Program
import Tests.Signals

/-! `Signals.lean` has a check for code that a signal could break. This goes over all the code that our compiler makes in the normal build with it: every function, for both chips, with everything that it calls and every new
function that it makes, the heap, the pool, and the whole programs. The build stops if there's something wrong with any of it.

C from `c_code` isn't ours, so the check goes around it. -/

namespace Tests.Signals
open Lean Elab Command LeanLean LeanLean.Compile LeanLean.Compile.Command

-- This only looks at code. No claim is built from it, and a wrong default could only make the check fail.
set_option linter.panic false

/-- Does this bit of code stand here? -/
def standsAt (code part : ByteArray) (at_ : Nat) : Bool := 0 < part.size && at_ + part.size ≤ code.size && (List.range part.size).all fun i => code[at_ + i]? == part[i]?

/-- All the code that we make: its name, how to go through it, the bytes, how many bytes at some place aren't ours, and what's on the stack at the first one.

That's everything called `f.code`, or `f.block` for the new functions that `f` makes, and every `f.file`. A name for the same bytes as another one doesn't count again. -/
def ours : CoreM (Array (Name × Reader × ByteArray × (Nat → Nat) × Known)) := do
  let env ← getEnv
  let known := callees.getState env
  let names := env.constants.fold (init := #[]) fun l name info => match name with
    | .str of part => if ["code", "block", "file"].contains part && info.type == mkApp (mkConst ``List [0]) (mkConst ``Byte) && !(info.value?.any fun v => v.isConst) then l.push (name, of, part) else l
    | _ => l
  let mut all := #[]
  for (name, of, part) in names do
    -- The made-up machine in `Sizes.lean` has neither of these two chips.
    if (known.find? of).any (·.isC) || name == `Tests.Sizes.code then continue
    let code := packed (← bytesOf name)
    if part == "file" then
      -- The front of a file isn't code. In a program that shows pictures, the two numbers that say how long to wait stand between the code in front and its functions.
      let waits := env.contains (of ++ `plays)
      all := all.push (name, x64, code.extract X86.front code.size, fun at_ => if waits && at_ = 277 then 16 else 0, {})
      continue
    let arm := of.components.any (["arm", "otherArm", "tinyArm"].contains ·.toString)
    let others ← ((known.find? of).map (·.trusts)).getD #[] |>.mapM fun f => return packed (← bytesOf (f ++ if arm then `arm.code else `code))
    let reader := if arm then arm64 else x64
    all := all.push (name, reader, code, fun at_ => (others.find? (standsAt code · at_)).elim 0 (·.size), reader.start)
  return all

run_cmd liftCoreM do
  let mut fine : Array Name := #[]
  for (name, reader, code, other, first) in ← ours do
    match check reader code other first with
    | .ok _ => fine := fine.push name
    | .error e => logError m!"{name}: {e}. If a signal comes in between, that goes wrong."
  -- If something isn't found any more, nothing gets checked, and nobody would notice.
  for part in ["code", "block", "file"] do
    unless fine.any fun | .str _ last => last == part | _ => false do throwError "there's no '{part}' among the {fine.size} pieces of code, so this check isn't looking in the right place"
  if fine.size < 2000 then throwError "only {fine.size} pieces of code were found, so this check isn't looking in the right place"

end Tests.Signals
