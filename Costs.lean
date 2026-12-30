import Tests.All
import Tests.Claims
import Tests.X86.Native
import Tests.X86.Program

/-! `costs.txt` says what every compiled function costs: the bytes of its code, how much of the stack it needs and how much new memory. This file stops the build if one of those numbers isn't what the claim
says any more, and it shows which ones got worse. So nothing gets bigger without somebody noticing.

If a change is on purpose, the build has already written down the new numbers, and one command puts them in place:

```sh
cp .lake/build/costs.txt costs.txt
```

Then the pull request shows what changed, one line for each function. A number that got better has to go in too. Otherwise it could get worse again later, and nobody would notice. -/

namespace CostsCheck
open Lean Elab Command LeanLean.Compile.Command

/-- One line of the file. -/
structure Row where
  function : String
  bytes    : String
  stack    : String
  room     : String
  deriving BEq

def Row.line (r : Row) : String := s!"{r.function} | {r.bytes} | {r.stack} | {r.room}"

def Row.ofLine? (s : String) : Option Row :=
  match s.splitOn " | " with
  | [function, bytes, stack, room] => some { function, bytes, stack, room }
  | _ => none

/-- What the claims say now, for every function that somebody can call and for every whole program. -/
def now : CommandElabM (Array Row) := liftTermElabM do
  let env ← getEnv
  let mut rows := #[]
  for (name, compiled) in ← Tests.forOthers do
    if compiled.isC || name.isInternal then continue
    -- `f.arm.cost` is for Arm, so with the whole name in front there's no need to know which chip it is.
    let some cost ← LeanLean.Compile.Costs.costOf? x64 name | throwError "There's no '{name}.cost'."
    let room := match cost.room with | none => "?" | some n => if cost.turns == "" then n else s!"{n}: {cost.turns}"
    let cs ← LeanLean.Compile.Costs.trustedC (name ++ `compiled)
    rows := rows.push { function := name.toString, bytes := cost.bytes, stack := cost.stack ++ (if cs.isEmpty then "" else " (C: " ++ ", ".intercalate (cs.map fun (g, n) => s!"{g} {n}") ++ ")"), room }
  -- A whole program is a file with a promise about it.
  let programs := env.constants.fold (init := #[]) fun l name _ => match name with
    | .str p "file" => if env.contains (p ++ `prints) || env.contains (p ++ `plays) then l.push name else l
    | _ => l
  for name in programs do
    rows := rows.push { function := name.toString, bytes := toString (← bytesOf name).length, stack := "-", room := "-" }
  return rows.qsort fun a b => a.function < b.function

def head : String := "What every compiled function costs. The build checks these numbers, and Costs.lean says how to change them. `gcd.arm` is `gcd` for Arm, and the others are for x86-64.
The stack and the new memory are what it needs at most, in boxes of one byte, and it can depend on the input. A ? is for something that the claim doesn't say.
`(C: mixHash 0)` says that it calls C, and that the stack is only right if `mixHash` needs at most 0 boxes of it. That's somebody's word, and nobody has proved it.

function | bytes of code | stack | new memory
"

/-- What's different between two lines, and whether something got worse. -/
def changes (old new : Row) : Bool × String := Id.run do
  let mut worse := false
  let mut said := #[]
  for (what, a, b) in [("bytes of code", old.bytes, new.bytes), ("stack", old.stack, new.stack), ("new memory", old.room, new.room)] do
    if a == b then continue
    let more := match a.toNat?, b.toNat? with | some a, some b => a < b | _, _ => true
    worse := worse || more
    said := said.push s!"{what}: {b}, and it was {a}"
  return (worse, s!"{new.function}: {"; ".intercalate said.toList}")

run_cmd do
  let root := ((System.FilePath.mk (← getFileName)).parent.getD ".")
  let rows ← now
  if rows.size < 100 then throwError "only {rows.size} compiled functions were found, so this check isn't looking in the right place"
  let text := head ++ String.join (rows.toList.map (·.line ++ "\n"))
  let old ← IO.FS.readFile (root / "costs.txt")
  if old == text then return
  IO.FS.writeFile (root / ".lake" / "build" / "costs.txt") text
  let before := (old.splitOn "\n").filterMap Row.ofLine?
  let mut (worse, better, new) := (#[], #[], #[])
  for row in rows do
    match before.find? (·.function == row.function) with
    | none => new := new.push row.line
    | some was => if was != row then
      let (bad, said) := changes was row
      if bad then worse := worse.push said else better := better.push said
  let gone := (before.filter fun row => row.function != "function" && !rows.any (·.function == row.function)).toArray.map (·.function)
  let part (title : String) (lines : Array String) : String := if lines.isEmpty then "" else s!"\n{title}\n" ++ String.join (lines.toList.map (s!"  {·}\n"))
  logError <| "costs.txt doesn't say what the compiled functions cost now.\n" ++ part "These may have got worse:" worse ++ part "These got better:" better ++ part "These are new:" new ++ part "These are gone:" gone ++
    "\nIf that's on purpose, write it down with this:\n  cp .lake/build/costs.txt costs.txt"

end CostsCheck
