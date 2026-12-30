import LeanLean.Listing
import LeanLean.X86.Spelled
import LeanLean.Arm.Spelled
import Tests.All
import Tests.App
import Tests.X86.Native
import Tests.X86.NativeRows
import Tests.X86.ProgramCheats
import Tests.PanicClaims
import Tests.Trusts
import Tests.AllSignals
import Tests.X86.Called
import Tests.Arm.Called

/-! Every function that has machine code runs on a real chip, on each kind that it has code for, or `notCalled` in `Tests/Claims.lean` says why not. This stops the build if one is left out.

The scripts call the functions from the files that `Tests/X86/Called.lean` and `Tests/Arm/Called.lean` import. Here are all files. -/

namespace Tests
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let there := env.header.moduleNames
  -- A file that isn't here could have a function in it that nobody knows about.
  let root := (((System.FilePath.mk (← getFileName)).parent.bind (·.parent)).getD ".")
  for part in ["LeanLean", "Tests"] do
    for file in ← (root / part).walkDir do
      if file.extension == some "lean" then
        let name := ((file.withExtension "").components.drop root.components.length).foldl .str .anonymous
        unless name == `Tests.OnChips || there.contains name do throwError "Tests/OnChips.lean has to import {name}, to see if there's code in it that never runs."
  for (arm, script) in [(false, `Tests.X86.Called), (true, `Tests.Arm.Called)] do
    -- Everything that the script knows: that file, what it imports, and so on.
    let mut known : NameSet := {}
    let mut todo := [script]
    while !todo.isEmpty do
      let new := todo.filter (!known.contains ·)
      known := new.foldl .insert known
      todo := new.flatMap fun m => match env.getModuleIdx? m with
        | some i => (env.header.moduleData[i.toNat]!.imports.map (·.module)).toList
        | none => []
    let mut run := 0
    let mut inside := 0
    let mut whys : Array (String × Array Name) := #[]
    for (f, _, fate) in ← liftTermElabM (fates arm) do
      match fate with
      | .inside => inside := inside + 1
      | .out why =>
        whys := match whys.findIdx? (·.1 == why) with | some i => whys.modify i fun (_, fs) => (why, fs.push f) | none => whys.push (why, #[f])
      | .called .. =>
        run := run + 1
        let some i := env.getModuleIdxFor? (f ++ `code) | throwError "Where does '{f}.code' come from?"
        let file := env.header.moduleNames[i.toNat]!
        unless known.contains file do throwError "'{f}' never runs on a chip. {script} has to import {file}, or `notCalled` in Tests/Claims.lean has to say why not."
    let out := whys.toList.map fun (why, fs) => m!"\n- {fs.size} of them, because {why}: {(fs.toList.take 5).map toString |> ", ".intercalate}{if fs.size > 5 then " and more" else ""}"
    logInfo m!"On {if arm then "Arm" else "x86-64"}, the tests call {run} functions, and {inside} more pieces of code are inside of those. {(whys.map (·.2.size)).sum} never run:{MessageData.joinSep out ""}"

/-! A new function has to be noticed, whatever its name is. These names look like something that the compiler adds by itself, and for a while such a function never ran and nobody heard of it. They come after the
check, so it doesn't ask for them. -/

def plusFiveMore (x : UInt64) : UInt64 := x.wrappingAdd 5
def makingTea (x : UInt64) : UInt64 := x.wrappingAdd 6
private def quiet (x : UInt64) : UInt64 := x.wrappingAdd 7
def Shop.other (x : UInt64) : UInt64 := x.wrappingAdd 8
def Shop.other.price (x : UInt64) : UInt64 := x.wrappingAdd 9
def plusFiveMore.tiny (x : UInt64) : UInt64 := x.wrappingAdd 10
compile_def plusFiveMore
compile_def makingTea
compile_def quiet
compile_def Shop.other
compile_def Shop.other.price
compile_def plusFiveMore.tiny

run_cmd do
  for f in [``plusFiveMore, ``makingTea, ``quiet, ``Shop.other, ``Shop.other.price, ``plusFiveMore.tiny] do
    let some c := (LeanLean.Compile.Command.callees.getState (← getEnv)).find? f | throwError "'{f}' has no code."
    unless (← liftTermElabM (fateOf f c)) matches .called "code" _ do throwError "'{f}' has code, and nobody would notice that it never runs."

end Tests
