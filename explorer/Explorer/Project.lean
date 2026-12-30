import Explorer.Try

/-! # A whole project

This goes over all the files of a project, reads every item, looks for problems, and finds out what rests on what. -/

namespace Explorer
open Lean Meta Elab Command
open LeanLean.Listing (unmangle written)

set_option linter.panic false

/-- Something that a claim depends on, and that nobody has proved. -/
structure Trusted where
  name  : String
  /-- What it is that you trust. -/
  does  : String
  wrong : String := ""
  tested : String := ""
  /-- The definitions that say it. A claim that you can't read without one of these rests on it. -/
  defs  : Array Name := #[]
  /-- Every proof rests on it, like on Lean's own checker. -/
  always : Bool := false
  deriving FromJson, ToJson, Inhabited

/-- What's in `explorer.json`, next to the project's lakefile. -/
structure Config where
  name    : String
  /-- What all of this is for, in a sentence or two. -/
  goal    : String := ""
  repo    : String := ""
  /-- Folders of Lean files, or single ones: `LeanLean` is all of `LeanLean/`. -/
  modules : Array Name := #[]
  trusted : Array Trusted := #[]
  /-- The items that the first page shows. -/
  first   : Array Name := #[]
  deriving FromJson, ToJson, Inhabited

def rootOf (roots : Array Name) (m : Name) : Bool := roots.any (·.isPrefixOf m)

/-- Everything in these files that a person wrote and gave a name. -/
def writtenIn (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut out := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if rootOf roots m then
      -- What `deriving` makes has its place inside of the type.
      let range (n : Name) := (declRangeExt.find? (level := .server) env n).map (·.range)
      let types := d.constNames.filterMap fun c => if env.find? c matches some (.inductInfo _) then range c else none
      let derived (c : Name) : Bool := (range c).any fun r => types.any fun t => t != r && t.pos.line ≤ r.pos.line && r.endPos.line ≤ t.endPos.line
      for c in d.constNames do
        if !(env.find? c matches some (.inductInfo _)) && derived c then continue
        if written env c && !(env.find? c matches some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _)) && (env.getProjectionFnInfo? c).isNone && !isAuxRecursor env c && !isNoConfusion env c then
          out := out.push c
  return out

structure Entry where
  item     : Item
  problems : Array Problem
  tried    : Array Tried

/-- The names of what's read, what it mentions, and what mentions it. -/
structure Graph where
  names : Array Name
  says  : NameMap (Array Name) := {}
  uses  : NameMap (Array Name) := {}

/-- What a thing that a command made was made for: `gcd` for `gcd.code` and `gcd.arm.compiled`. -/
partial def madeFor (env : Environment) (n : Name) : Name := if written env n || n.isAnonymous then n else madeFor env n.getPrefix

def graphOf (env : Environment) (names : Array Name) (ours : Name → Bool) : Graph := Id.run do
  -- They don't need each other, so they can go side by side.
  let ready : NameMap (Task (Array Name × Array Name)) := names.foldl (fun m n => m.insert n (Task.spawn fun _ => mentions env ours n true)) {}
  let mut says : NameMap (Array Name) := {}
  let mut uses : NameMap (Array Name) := {}
  -- What the commands made has a place in here too, because a claim about `f.code` is about something else than one about `f`.
  let mut todo := names.toList
  let mut seen : NameSet := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let (a, b) := match ready.find? n with | some t => t.get | none => mentions env ours n true
    let (a, b) := (a.filter ours, b.filter ours)
    says := says.insert n a
    uses := uses.insert n b
    todo := a.toList ++ b.toList ++ todo
  return { names := seen.toArray, says, uses }

/-- Everything that you'd have to read to know what these say: definitions, and what those are made of, but no proofs. -/
def meaning (env : Environment) (g : Graph) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start.toList
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let theorem_ (m : Name) := env.find? m matches some (.thmInfo _)
    let next := ((g.says.find? n).getD #[]) ++ (if theorem_ n then #[] else (g.uses.find? n).getD #[])
    todo := (next.filter (!theorem_ ·)).toList ++ todo
  return seen

end Explorer
