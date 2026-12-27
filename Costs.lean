import Tests.Claims

/-! `costs.txt` says what every compiled function costs: the bytes of its code, how much of the stack it needs and how much new memory. The build stops if one of those numbers isn't what the claim
says any more, and it shows which ones got worse. So nothing gets bigger without somebody noticing.

If a change is on purpose, the build has already written down the new numbers, and one command puts them in place:

```sh
cp .lake/build/costs.txt costs.txt
```

Then the pull request shows what changed, one line for each function. A number that got better has to go in too. Otherwise it could get worse again later, and nobody would notice.

`Costs/X86.lean` and `Costs/Others.lean` each look at their own lines of the file, so that two computers can split up the work. How it's done is here. -/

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

/-- Which of the two files looks at a function. `gcd.arm` is for Arm, and so is what the tests in `Tests.Arm` compile. `take.other` and `take.tinyArm` are for
made-up layouts, and `Tests/Sizes.lean` has a few for both chips. -/
def partOf (function : String) : String :=
  let parts := function.splitOn "."
  if ["Tests.Sizes.", "Tests.Arm."].any (function.startsWith ·) || ["arm", "other", "otherArm", "tiny", "tinyArm"].any parts.contains then "Others" else "X86"

def Row.ofLine? (s : String) : Option Row :=
  match s.splitOn " | " with
  | [function, bytes, stack, room] => some { function, bytes, stack, room }
  | _ => none

/-- What the claims say now, for every function of this part that somebody can call and for every whole program. -/
def now (part : String) : CommandElabM (Array Row) := liftTermElabM do
  let env ← getEnv
  let mut rows := #[]
  for (name, compiled) in ← Tests.forOthers do
    if compiled.isC || name.isInternal then continue
    unless partOf name.toString == part do
      -- The others look at it, if it's in one of their files. In a file of this part, it would be easy to miss.
      let file := (env.getModuleIdxFor? (name ++ `cost)).bind (env.header.moduleNames[·.toNat]?)
      if file.any fun file => file.getRoot == `Tests && (match file.components with | _ :: `X86 :: _ => "X86" | _ => "Others") == part then
        throwError "'{name}' is compiled in a file where only {part} belongs, so nobody would look at what it costs. Move it to the tests that it belongs to."
      continue
    -- `f.arm.cost` is for Arm, so with the whole name in front there's no need to know which chip it is.
    let some cost ← LeanLean.Compile.Costs.costOf? x64 name | throwError "There's no '{name}.cost'."
    let room := match cost.room with | none => "?" | some n => if cost.turns == "" then n else s!"{n}: {cost.turns}"
    rows := rows.push { function := name.toString, bytes := cost.bytes, stack := cost.stack, room }
  -- A whole program is a file with a promise about it.
  let programs := env.constants.fold (init := #[]) fun l name _ => match name with
    | .str p "file" => if env.contains (p ++ `prints) || env.contains (p ++ `plays) then l.push name else l
    | _ => l
  for name in programs do
    unless partOf name.toString == part do continue
    rows := rows.push { function := name.toString, bytes := toString (← bytesOf name).length, stack := "-", room := "-" }
  return rows.qsort fun a b => a.function < b.function

def head : String := "What every compiled function costs. The build checks these numbers, and Costs.lean says how to change them. `gcd.arm` is `gcd` for Arm, and the others are for x86-64.
The stack and the new memory are what it needs at most, in boxes of one byte, and it can depend on the input. A ? is for something that the claim doesn't say.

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

/-- Write down what `costs.txt` should say. Each of the two files knows only its own lines, and both can be here at the same time. So each one keeps its new lines in a file of its own, or none if nothing changed, and
puts the whole text together from what's there. -/
def writeDown (folder : System.FilePath) (part : String) (old : Array Row) (new : Option (Array Row)) : IO Unit := do
  let file (part : String) := folder / s!"costs-{part}.txt"
  IO.FS.withFile (folder / "costs.lock") .write fun lock => do
    lock.lock
    match new with
    | some rows => IO.FS.writeFile (file part) (String.join (rows.toList.map (·.line ++ "\n")))
    | none => if ← (file part).pathExists then IO.FS.removeFile (file part)
    let mut all := #[]
    let mut changed := false
    for part in ["X86", "Others"] do
      if ← (file part).pathExists then
        changed := true
        all := all ++ ((← IO.FS.readFile (file part)).splitOn "\n").filterMap Row.ofLine?
      else all := all ++ old.filter (partOf ·.function == part)
    if changed then IO.FS.writeFile (folder / "costs.txt") (head ++ String.join ((all.qsort fun a b => a.function < b.function).toList.map (·.line ++ "\n")))

/-- `check_costs X86` compares the lines for x86-64 in `costs.txt` with the claims. -/
elab "check_costs " part:ident : command => do
  let part := part.getId.toString
  unless ["X86", "Others"].contains part do throwError "There's no part '{part}'."
  -- This is about a file in the folder `Costs`.
  let root := (((System.FilePath.mk (← getFileName)).parent.bind (·.parent)).getD ".")
  let build := root / ".lake" / "build"
  let rows ← now part
  if rows.size < 30 then throwError "only {rows.size} compiled functions were found, so this check isn't looking in the right place"
  let text ← IO.FS.readFile (root / "costs.txt")
  let old := ((text.splitOn "\n").filterMap Row.ofLine?).toArray.filter (·.function != "function")
  let before := old.filter (partOf ·.function == part)
  -- The order and the words at the top count too.
  if before == rows && text == head ++ String.join ((old.qsort fun a b => a.function < b.function).toList.map (·.line ++ "\n")) then
    writeDown build part old none
    return
  writeDown build part old (some rows)
  let mut (worse, better, new) := (#[], #[], #[])
  for row in rows do
    match before.find? (·.function == row.function) with
    | none => new := new.push row.line
    | some was => if was != row then
      let (bad, said) := changes was row
      if bad then worse := worse.push said else better := better.push said
  let gone := (before.filter fun row => !rows.any (·.function == row.function)).map (·.function)
  let list (title : String) (lines : Array String) : String := if lines.isEmpty then "" else s!"\n{title}\n" ++ String.join (lines.toList.map (s!"  {·}\n"))
  logError <| "costs.txt doesn't say what the compiled functions cost now.\n" ++ list "These may have got worse:" worse ++ list "These got better:" better ++ list "These are new:" new ++ list "These are gone:" gone ++
    "\nIf that's on purpose, write it down with this:\n  cp .lake/build/costs.txt costs.txt"

end CostsCheck
