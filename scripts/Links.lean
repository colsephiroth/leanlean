import Lean

/-! What uses what in LeanLean, read out of the compiled library. `site/make.py` runs it for the map on the site, once `lake build` is done:

    lake env lean --run scripts/Links.lean MODULE... > links.json

It goes over every constant in those modules and writes, for each one that a person wrote, what its statement and its proof mention directly. What Lean makes by itself
(helpers of a `match`, constructors, projections, parts of a proof) counts for the thing that it was made for. For everything from Lean's own library, it says only which axioms it rests on. -/

open Lean

def unmangle (n : Name) : Name := (privateToUserName? n).getD n

/-- What our own commands add next to a function `f`: the program in the middle `f._program`, the bytes `f.code` and the proof `f.compiled`, sometimes `f.keeps`, the costs `f.cost` with their proof `f.cost_holds`, the same with `arm` in between, and
`f.native` for normal Lean programs. They have no place in a file of their own. -/
def isMade (n : Name) : Bool := match n with
  | .str p "code" | .str p "compiled" | .str p "_program" | .str p "native" | .str p "keeps" | .str p "cost" | .str p "cost_holds" => !p.isAnonymous
  | _ => false

def written (env : Environment) (n : Name) : Bool := (declRangeExt.find? (level := .server) env n).isSome && !(unmangle n).isInternalDetail

/-- The thing that a person wrote and that this constant belongs to. If there's none, it's the constant itself, and whoever reads this output looks through it. -/
partial def owner (env : Environment) (ours : Name → Bool) (n : Name) : Name := Id.run do
  if let some (.ctorInfo c) := env.find? n then return owner env ours c.induct
  if let some i := env.getProjectionFnInfo? n then return owner env ours i.ctorName
  if written env n || isMade n then return n
  match n with
  | .str (.str p "_program") _ => if ours (.str p "compiled") then return .str p "compiled"
  | .str p "native_eq" => if ours (.str p "native") then return .str p "native"
  | _ => pure ()
  let mut p := (unmangle n).getPrefix
  while !p.isAnonymous do
    -- the same name, for something that only its own file can see
    let hidden := match env.getModuleIdxFor? n with | some m => mkPrivateNameCore env.header.moduleNames[m]! p | none => p
    for q in [p, hidden] do
      if env.contains q && ours q then return owner env ours q
    p := p.getPrefix
  return n

/-- Lean's own three axioms. The end of the build has checked already that there are no others, so a walk can stop when it has all of them. -/
def three : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := mods.toArray.map String.toName
  do
    let env ← importModules (names.map fun n => { module := n, importAll := true }) {} (trustLevel := 0) (loadExts := true)
    let isOurs := names.foldl (init := ({} : NameSet)) (·.insert ·)
    let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
    let ours (n : Name) : Bool := (modOf n).any isOurs.contains
    -- the axioms that something rests on, remembered for each constant
    let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
    let axiomsOf (n : Name) : IO (Array Name) := do
      if let some k := (← memo.get)[n]? then return k
      let mut todo := #[n]
      let mut seen : Std.HashSet Name := {}
      let mut out : Array Name := #[]
      while !todo.isEmpty && !three.all out.contains do
        let c := todo.back!
        todo := todo.pop
        if seen.contains c then continue
        seen := seen.insert c
        if let some k := (← memo.get)[c]? then
          for a in k do unless out.contains a do out := out.push a
          continue
        let some i := env.find? c | continue
        if i matches .axiomInfo _ then out := out.push c
        todo := todo ++ i.type.getUsedConstants
        if let some v := i.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
        if let .inductInfo v := i then todo := todo ++ v.ctors.toArray
      -- if nothing here rests on an axiom, that holds for all that was seen
      if out.isEmpty then memo.modify fun m => seen.fold (fun m c => m.insert c #[]) m
      memo.modify (·.insert n out)
      return out
    let mut says : NameMap NameSet := {}
    let mut proof : NameMap NameSet := {}
    let mut kinds : NameMap String := {}
    let mut count := 0
    for m in names do
      let some idx := env.getModuleIdx? m | throw <| .userError s!"no module {m}"
      for c in env.header.moduleData[idx]!.constNames do
        let some i := env.find? c | continue
        count := count + 1
        let o := owner env ours c
        let put (m : NameMap NameSet) (e : Expr) : NameMap NameSet := Id.run do
          let mut s := (m.find? o).getD {}
          for u in e.getUsedConstants do
            let u := if ours u then owner env ours u else u
            if u != o then s := s.insert u
          return m.insert o s
        if c == o || !(i matches .thmInfo _ | .defnInfo _ | .opaqueInfo _) then says := put says i.type else proof := put proof i.type
        if let some v := i.value? (allowOpaque := true) then proof := put proof v
        if c == o then
          kinds := kinds.insert o <| match i with
            | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => if isClass env c then "class" else if isStructure env c then "structure" else "inductive"
            | .opaqueInfo _ => "opaque" | _ => if (Lean.Meta.instanceExtension.getState env).instanceNames.contains c then "instance" else "def"
    IO.eprintln s!"{count} constants, {kinds.size} of them written by a person"
    let pretty : Options := (({} : Options).set `pp.fullNames false).set `pp.maxSteps 4000
    let mut lib : NameSet := {}
    let mut rows : Array Json := #[]
    for (o, kind) in kinds do
      let a := (says.find? o).getD {}
      let b := (proof.find? o).getD {}
      for u in a.toArray ++ b.toArray do unless ours u do lib := lib.insert u
      let r := declRangeExt.find? (level := .server) env o
      let doc ← findDocString? env o
      let shown ← if isMade o && !written env o && kind == "theorem" then
          let (f, _) ← (Meta.MetaM.run' (do return (← PrettyPrinter.ppSignature o).fmt)).toIO { fileName := "", fileMap := default, options := pretty } { env }
          pure (some (f.pretty 100))
        else pure none
      rows := rows.push <| Json.mkObj [("name", toString (unmangle o)), ("id", toString o), ("kind", kind), ("module", toString ((modOf o).getD .anonymous)), ("line", toJson (r.map (·.selectionRange.pos.line))), ("start", toJson (r.map (·.range.pos.line))), ("end", toJson (r.map (·.range.endPos.line))),
        ("made", toJson (isMade o && !written env o)),
        ("doc", toJson doc), ("shown", toJson shown), ("says", toJson (a.toArray.map toString)), ("uses", toJson ((b.toArray.filter (!a.contains ·)).map toString)),
        ("axioms", toJson ((← axiomsOf o).map toString))]
    let mut libRows : Array Json := #[]
    for u in lib do
      let some i := env.find? u | continue
      let kind := match i with | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | _ => "other"
      libRows := libRows.push <| Json.mkObj [("name", toString (unmangle u)), ("id", toString u), ("kind", kind), ("module", toString ((modOf u).getD .anonymous)), ("axioms", toJson ((← axiomsOf u).map toString))]
    IO.println <| Json.compress <| Json.mkObj [("ours", toJson rows), ("lib", toJson libRows)]
