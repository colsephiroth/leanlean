import LeanLean.Compiler.Listing

/-! What uses what in LeanLean, read out of the compiled library. `site/make.py` runs it for the map on the site, once `lake build` is done:

    lake env lean --run scripts/site/Links.lean MODULE... > links.json

It goes over every constant in those modules and writes, for each one that a person wrote, what its statement and its proof mention directly. What Lean makes by itself
(helpers of a `match`, constructors, projections, parts of a proof) counts for the thing that it was made for. For everything from Lean's own library, it says only which axioms it rests on. -/

open Lean LeanLean LeanLean.Listing

-- This only writes down what's there, and no claim is built from it.
set_option linter.panic false

/-- The code of every compiled function in these modules: its instructions with the step that each one was made for, and the steps with what the proof says about them. `folder` has the Lean files, the way they were when they were built.
`Listing.programsOf` in the library reads all of it. This only turns it into JSON. -/
unsafe def allCode (env : Environment) (modules : Array Name) (folder : System.FilePath) (options : Options) : IO (Array Json) :=
  return (← programsOf env modules folder options).map fun p => Json.mkObj [
    ("for", toString p.function), ("name", toString p.name), ("arm", toJson p.arm), ("own", toJson p.own), ("bytes", toJson p.bytes),
    ("calls", toJson (p.calls.map (·.toString))), ("starts", toJson p.starts), ("args", toJson p.args),
    ("lines", Json.arr (p.lines.map fun l => Json.arr (#[toJson l.step, toJson l.at_, toJson (String.join (l.bytes.map (·.toHex))), toJson l.words] ++ (l.goes.map toJson).toArray))),
    ("steps", Json.arr (p.steps.map fun s => Json.arr #[toJson s.depth, toJson s.text, toJson s.says, toJson (s.places.map fun (a, b) => #[a.line, a.column, b.line, b.column])]))]

unsafe def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let names := mods.toArray.map String.toName
  do
    let env ← importModules (names.map fun n => { module := n, importAll := true }) {} (trustLevel := 0) (loadExts := true)
    let isOurs := names.foldl (init := ({} : NameSet)) (·.insert ·)
    let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
    let ours (n : Name) : Bool := (modOf n).any isOurs.contains
    -- The axioms that something rests on. Each constant gets looked at once, after all that it uses. A type and its constructors name each other, so the type takes over what theirs use.
    let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
    let axiomsOf (n : Name) : IO (Array Name) := do
      let needs (c : Name) : Array Name := match env.find? c with
        | none => #[]
        | some (.inductInfo v) => (v.all.foldl (fun l t => match env.find? t with
            | some (.inductInfo t) => l ++ t.type.getUsedConstants ++ t.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
            | _ => l) #[]).filter (!v.all.contains ·)
        | some (.ctorInfo v) => #[v.induct]
        | some i => i.type.getUsedConstants ++ ((i.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let mut todo : Array (Name × Option (Array Name)) := #[(n, none)]
      -- Unsafe code can call itself in a circle. Then the second visit adds nothing.
      let mut seen : Std.HashSet Name := {}
      while !todo.isEmpty do
        let (c, uses?) := todo.back!
        todo := todo.pop
        let known ← memo.get
        if known.contains c then continue
        if let some uses := uses? then
          let start := if (env.find? c) matches some (.axiomInfo _) then #[c] else #[]
          memo.modify (·.insert c (uses.foldl (fun out u => ((known[u]?).getD #[]).foldl (fun out a => if out.contains a then out else out.push a) out) start))
        else unless seen.contains c do
          seen := seen.insert c
          let uses := needs c
          todo := todo.push (c, some uses) ++ (uses.filter (!known.contains ·)).map (·, none)
      return ((← memo.get)[n]?).getD #[]
    -- Who wrote the thing that something belongs to. The same few come up again and again.
    let owners ← IO.mkRef ({} : Std.HashMap Name Name)
    let ownerOf (n : Name) : IO Name := do
      if let some o := (← owners.get)[n]? then return o
      let o := owner env ours n
      owners.modify (·.insert n o)
      return o
    let mut says : NameMap NameSet := {}
    let mut proof : NameMap NameSet := {}
    let mut kinds : NameMap String := {}
    let mut count := 0
    for m in names do
      let some idx := env.getModuleIdx? m | throw <| .userError s!"no module {m}"
      for c in env.header.moduleData[idx]!.constNames do
        let some i := env.find? c | continue
        count := count + 1
        let o ← ownerOf c
        let of (e : Expr) : IO (Array Name) := do return (← e.getUsedConstants.mapM fun u => if ours u then ownerOf u else pure u).filter (· != o)
        let put (m : NameMap NameSet) (l : Array Name) : NameMap NameSet := m.insert o (l.foldl (·.insert ·) ((m.find? o).getD {}))
        if c == o || !(i matches .thmInfo _ | .defnInfo _ | .opaqueInfo _) then says := put says (← of i.type) else proof := put proof (← of i.type)
        if let some v := i.value? (allowOpaque := true) then proof := put proof (← of v)
        if c == o then
          kinds := kinds.insert o <| match i with
            | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => if isClass env c then "class" else if isStructure env c then "structure" else "inductive"
            | .opaqueInfo _ => "opaque" | _ => if (Lean.Meta.instanceExtension.getState env).instanceNames.contains c then "instance" else "def"
    IO.eprintln s!"{count} constants, {kinds.size} of them written by a person"
    let pretty : Options := (({} : Options).set `pp.fullNames false).set `pp.maxSteps 4000
    let mut lib : NameSet := {}
    let mut rows : Array Json := #[]
    -- What a claim says takes the longest to write down, and each one is about itself only. So a few of them go at the same time.
    let claims := (kinds.toList.toArray.filter fun (o, kind) => isMade o && !written env o && kind == "theorem").map (·.1)
    let tasks ← (Array.range (claims.size / 200 + 1)).mapM fun k => IO.asTask do
      (claims.extract (200 * k) (200 * k + 200)).mapM fun o => do
        let (f, _) ← (Meta.MetaM.run' (do return (← PrettyPrinter.ppSignature o).fmt)).toIO { fileName := "", fileMap := default, options := pretty } { env }
        return (o, f.pretty 100)
    let mut shown : NameMap String := {}
    for t in tasks do for (o, text) in ← IO.ofExcept t.get do shown := shown.insert o text
    for (o, kind) in kinds do
      let a := (says.find? o).getD {}
      let b := (proof.find? o).getD {}
      for u in a.toArray ++ b.toArray do unless ours u do lib := lib.insert u
      let r := declRangeExt.find? (level := .server) env o
      let doc ← findDocString? env o
      rows := rows.push <| Json.mkObj [("name", toString (unmangle o)), ("id", toString o), ("kind", kind), ("module", toString ((modOf o).getD .anonymous)), ("line", toJson (r.map (·.selectionRange.pos.line))), ("start", toJson (r.map (·.range.pos.line))), ("end", toJson (r.map (·.range.endPos.line))),
        ("made", toJson (isMade o && !written env o)),
        ("doc", toJson doc), ("shown", toJson (shown.find? o)), ("says", toJson (a.toArray.map toString)), ("uses", toJson ((b.toArray.filter (!a.contains ·)).map toString)),
        ("axioms", toJson ((← axiomsOf o).map toString))]
    let mut libRows : Array Json := #[]
    for u in lib do
      let some i := env.find? u | continue
      let kind := match i with | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | _ => "other"
      libRows := libRows.push <| Json.mkObj [("name", toString (unmangle u)), ("id", toString u), ("kind", kind), ("module", toString ((modOf u).getD .anonymous)), ("axioms", toJson ((← axiomsOf u).map toString))]
    let code ← allCode env names ((← IO.getEnv "SOURCES").getD ".") pretty
    IO.println <| Json.compress <| Json.mkObj [("ours", toJson rows), ("lib", toJson libRows), ("code", toJson code)]
