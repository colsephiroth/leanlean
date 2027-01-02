import Explorer.Page
import LeanLean.Compiler.Listing
import LeanLean.Compiler.Trusts

/-! # Machine code in the proof explorer

The explorer is for any Lean project, and it has a repository of its own. What only LeanLean has stands here: the definitions and proofs that `compile_def` makes, and the machine code on the page of each function. What's
in `page/` shows that. -/

open Lean Meta Elab Explorer
open LeanLean.Compile

-- Nothing gets proved in here. A default that nobody asked for could only show up as a hole in a page.
set_option linter.panic false

/-- Machine code of a function, and what's proved about it. -/
structure Machine where
  chip     : String
  claim    : Name
  says     : String
  conds    : Array Condition
  /-- The words of `#trusts` about it. -/
  trusts   : String
  cost     : Option Costs.Said
  axioms   : Array Name
  programs : Array LeanLean.Listing.Program := #[]
  /-- Arguments that all conditions hold for, if Lean could find some. -/
  someCase : Option String := none

/-- What's proved about the machine code of `f`, for each chip that it has code for. -/
def machineOf (f : Name) (programs : Array LeanLean.Listing.Program) : TermElabM (Array Machine) := do
  let mut out := #[]
  for (chip, computer) in [("x86-64", Command.x64), ("Arm", Command.arm64)] do
    let claim := f ++ computer.names ++ `compiled
    let some info := (← getEnv).find? claim | continue
    let r? ← try some <$> Trusts.readClaim computer claim (some f) catch _ => pure none
    -- `a < 2 ^ 64`: `a` fits in a register
    let mut words := #[]
    let mut trusts := ""
    if let some r := r? then
      trusts ← said r.says
      for m in r.known do
        match (← said m).splitOn "`: " with
        | p :: w :: ws => words := words.push ((p.drop 1).copy, "`: ".intercalate (w :: ws))
        | _ => pure ()
    out := out.push {
      chip, claim, trusts
      says := ← signature claim
      conds := ← conditionsOf info.type words
      cost := ← Costs.costOf? computer f
      axioms := ← collectAxioms claim
      programs := programs.filter fun p => p.function == f && p.arm == (chip == "Arm")
      someCase := ← someCase? info.type }
  return out

/-- The claims that a command proved about the machine code of this function, also if it's one of the pool's, which has a name like `leanCounts.letGo.compiled`. -/
def codeClaims (env : Environment) (ours : Name → Bool) (f : Name) : Array Name :=
  env.header.moduleData.flatMap fun d => d.constNames.filter fun c =>
    (c matches .str _ "compiled" || c matches .str _ "cost_holds") && ours c && ((env.find? c).map (·.type.getUsedConstants.contains f)).getD false

/-! ## On the page -/

/-- A place in a file, as places in the text that the page shows. -/
def placeJson (lines : Array String) (i : Item) (p : Position × Position) : Json := Id.run do
  -- The text of the item begins somewhere in the file, after its comment.
  let all := "\n".intercalate lines.toList
  let parts := all.splitOn i.code
  let before := (parts.headD "").length
  if parts.length < 2 then return .null
  let to (q : Position) : Int := (((lines[:q.line - 1].toArray.foldl (fun n l => n + l.length + 1) 0) + q.column : Nat) : Int) - before
  let (a, b) := (to p.1, to p.2)
  return if a < 0 || b > i.code.length then .null else toJson #[a, b]

def programJson (lines : Array String) (i : Item) (p : LeanLean.Listing.Program) : Json := obj [
  ("name", str p.name), ("own", p.own), ("bytes", p.bytes), ("calls", toJson (p.calls.map str)), ("starts", toJson p.starts), ("args", toJson p.args),
  ("lines", Json.arr (p.lines.map fun l => Json.arr (#[toJson l.step, toJson l.at_, toJson (String.join (l.bytes.map fun b => b.toHex)), toJson l.words] ++ (l.goes.map toJson).toArray))),
  ("steps", Json.arr (p.steps.map fun s => Json.arr #[toJson s.depth, toJson s.text, toJson s.says, Json.arr ((s.places.map (placeJson lines i)).filter (· != .null))]))]

def machineJson (lines : Array String) (i : Item) (m : Machine) : Json := obj [("chip", m.chip), ("claim", str m.claim), ("says", m.says), ("conds", Json.arr (m.conds.map condJson)), ("trusts", m.trusts),
  ("cost", match m.cost with | none => .null | some c => obj [("bytes", c.bytes), ("stack", c.stack), ("room", toJson c.room), ("turns", c.turns)]),
  ("axioms", toJson (m.axioms.map str)), ("someCase", toJson m.someCase), ("programs", Json.arr (m.programs.map (programJson lines i)))]

/-- What LeanLean adds to the explorer. -/
unsafe def machineCode : AddOn where
  isMade := LeanLean.Listing.isMade
  owner := LeanLean.Listing.owner
  claims := codeClaims
  -- Wrong code for a claim is other bytes, and `compile_def` calls those `f.code`.
  swaps := fun _ _ n => n matches .str _ "code"
  start := fun s => do
    let programs ← LeanLean.Listing.programsOf (← getEnv) s.modules s.folder (← getOptions) s.wanted
    return fun i lines => do
      unless i.kind == "function" do return {}
      let all ← machineOf i.name programs
      return { claims := all.map fun m => (m.claim, m.says), list := [("chips", toJson (all.map (·.chip)))], page := .mk fun _ => [("machine", Json.arr (all.map (machineJson lines i)))] }
  files := #[("machine.js", include_str "page/machine.js"), ("machine.css", include_str "page/machine.css")]
