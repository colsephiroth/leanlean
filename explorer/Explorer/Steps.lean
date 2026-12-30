import Lean

/-! # The steps of a proof, and the ways of a function

A doc comment tells a proof step by step. Which steps there are doesn't come from the comment. It comes from here, out of the proof that Lean has checked. So a step that nobody explains gets noticed, and so
does an explanation for a step that isn't there any more.

**What counts as a step.** The proof is read from its first line to its last:

- **A fact on the way:** `have h : …`, or what `obtain ⟨x, h⟩` brings. It goes by its name.
- **A case:** when the proof looks at several possibilities, each one is a step. It goes by the name of the case, or by the question if that's a yes or a no.
- **A part:** when the claim has several parts and the proof does them one by one, each one is a step. It goes by the name of that part.
- **The end:** what's left at the bottom, after all of that. It goes by `end`.

Steps inside of a step get listed too, but only the outer ones have to be explained. What Lean finds by itself, with `omega`, `simp` or `grind`, is one step, however long it is inside.

A function has ways instead of steps: each answer to an `if` or a `match` that isn't inside of something else is one, and it goes by that answer. -/

namespace Explorer
open Lean Meta

inductive Kind where
  | fact | case | part | ending
  deriving Repr, BEq, Inhabited

def Kind.word : Kind → String
  | .fact => "fact" | .case => "case" | .part => "part" | .ending => "end"

/-- One step, as Lean has it. -/
structure Step where
  kind   : Kind
  /-- What the comment calls it. -/
  label  : String
  /-- What's true after this step. For a case, it's what's left to show there. -/
  says   : String := ""
  /-- What's new to go by: the names with what they say. -/
  brings : Array (String × String) := #[]
  /-- The theorems and definitions that it goes by. -/
  uses   : Array Name := #[]
  /-- Which of Lean's own tactics found it. -/
  found  : Array String := #[]
  inner  : Array Step := #[]
  /-- It took something apart. -/
  open_  : Option Nat := none
  deriving Repr, Inhabited

/-! ## What Lean finds by itself -/

/-- Constants that only a tactic writes down, and which one that is. -/
def finder? (n : Name) : Option String :=
  if (`Lean.Omega).isPrefixOf n then some "omega"
  else if (`Lean.Grind).isPrefixOf n then some "grind"
  else if (`Std.Tactic.BVDecide).isPrefixOf n then some "bv_decide"
  else if [``of_decide_eq_true, `Lean.ofReduceBool, ``of_decide_eq_false].contains n then some "decide"
  else if [``of_eq_true, ``eq_self, ``congrFun', ``congr, ``implies_congr, ``forall_congr, ``ite_congr, ``eq_false, ``eq_true].contains n then some "simp"
  else none

/-- Is this a rule of plain logic, or about what `=` means? Those hold the pieces of a proof together, and nobody would name one of them as a reason. -/
def isLogic (env : Environment) (n : Name) : Bool := Id.run do
  if [``rfl, ``Eq.refl, ``HEq.refl, ``Eq.trans, ``Eq.symm, ``Eq.subst, ``congrArg, ``congrFun, ``congr, ``Iff.mp, ``Iff.mpr, ``Iff.intro, ``Iff.trans, ``Iff.symm, ``Iff.rfl, ``And.left, ``And.right, ``And.intro,
      ``Or.elim, ``Or.imp, ``Or.imp_left, ``Or.imp_right, ``Or.inl, ``Or.inr, ``Or.resolve_left, ``Or.resolve_right, ``Exists.intro, ``Exists.elim, ``absurd, ``False.elim, ``not_false, ``not_false_eq_true, ``Not.intro, ``trivial, ``True.intro,
      ``funext, ``propext, ``proof_irrel, ``heq_of_eq, ``eq_of_heq, ``Ne.symm, ``ne_eq, ``eq_false, ``eq_false', ``eq_true, ``implies_congr, ``forall_congr, ``of_eq_true, ``eq_mpr_eq_cast, ``Eq.mpr, ``Eq.mp, ``cast, ``id,
      ``dite_congr, ``ite_congr, ``and_true, ``true_and, ``implies_true, ``forall_const, `if_pos, `if_neg, `dif_pos, `dif_neg, ``ite_eq_left, ``ite_eq_right, ``dite_eq_left, ``dite_eq_right, ``noConfusion_of_Nat, ``Option.some.injEq,
      ``Prod.mk.injEq, ``Subtype.property, ``Classical.byContradiction, ``Decidable.byContradiction, ``Classical.byCases, ``Decidable.byCases, ``Option.some.inj].contains n then return true
  if isAuxRecursor env n || isRecCore env n || isNoConfusion env n then return true
  let s := n.getString!
  return ["injEq", "inj", "sizeOf_spec", "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding", "eq_def"].contains s || s.startsWith "eq_" && (s.drop 3).all Char.isDigit

/-- What stands between a goal and the next one after a rewrite: where the rest of the proof is, and how many arguments there are. -/
def passes : List (Name × Nat × Nat) := [(``Eq.mpr, 3, 4), (``Eq.mp, 3, 4), (``id, 1, 2), (``cast, 3, 4), (``Eq.rec, 3, 6), (``Eq.ndrec, 3, 6), (``Eq.casesOn, 5, 6), (``Eq.symm, 3, 4), (``Iff.mpr, 3, 4),
  (``Iff.mp, 3, 4), (``Not.intro, 1, 2)]

/-- The minor premises of something that looks at cases: the number of each argument, and what it's called. And how many arguments it has in all. What comes after those is what the cases get handed. -/
def minors? (e : Expr) : MetaM (Option (Array (Nat × Name) × Nat)) := do
  let .const c us := e.getAppFn | return none
  let env ← getEnv
  if [``dite, ``ite].contains c then return some (#[(3, `yes), (4, `no)], 5)
  if c == ``Decidable.byCases then return some (#[(3, `yes), (4, `no)], 5)
  if c == ``Classical.byCases then return some (#[(2, `yes), (3, `no)], 4)
  if c == ``Or.elim then return some (#[(4, `inl), (5, `inr)], 6)
  let known := isCasesOnRecursor env c || isRecCore env c || isRecOnRecursor env c || (← getMatcherInfo? c).isSome ||
    [`induct, `induct_unfolding, `fun_cases, `fun_cases_unfolding, `splitter].any (·.isSuffixOf c) || (← isElim c)
  unless known do return none
  let info ← getConstInfo c
  let type := info.type.instantiateLevelParams info.levelParams us
  forallTelescope type fun xs _ => do
    let some motive ← xs.findM? (fun x => do
      let n ← x.fvarId!.getUserName
      return n.eraseMacroScopes.toString.startsWith "motive" || n == `P || n == `C) | return none
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let yes ← forallTelescope (← inferType x) fun _ r => return r.getAppFn == motive
      if yes && x != motive then out := out.push (i, (← x.fvarId!.getUserName).eraseMacroScopes)
    return some (out, xs.size)
where
  isElim (c : Name) : MetaM Bool := return (← getCustomEliminators).map.toList.any fun (_, n) => n == c

/-- Is there a step anywhere in this, that somebody wrote? It stops at what Lean found by itself. -/
partial def hasSteps (e : Expr) : MetaM Bool := do
  match e with
  | .mdata _ e | .lam _ _ e _ | .proj _ _ e => hasSteps e
  | .letE n _ _ b _ => if named n then return true else hasSteps b
  | .app .. =>
    let f := e.getAppFn
    if let .const c _ := f then
      if (finder? c).isSome then return false
      if ((← minorsCount c)) then return true
    if f.isLambda then return true
    e.getAppArgs.anyM fun a => if a.isLambda || a.isApp || a.isMData || a.isLet then hasSteps a else return false
  | _ => return false
where
  named (n : Name) : Bool := !n.hasMacroScopes
  minorsCount (c : Name) : MetaM Bool := do
    let env ← getEnv
    return isCasesOnRecursor env c || isRecCore env c || (← getMatcherInfo? c).isSome || [``dite, ``ite, ``Decidable.byCases, ``Classical.byCases, ``Or.elim].contains c ||
      [`induct, `induct_unfolding, `fun_cases, `fun_cases_unfolding].any (·.isSuffixOf c)

/-! ## Words for it -/

def shown (e : Expr) (width : Nat := 100) : MetaM String := do
  let s := (← withOptions (fun o => o.setBool `pp.proofs false |>.setBool `pp.fullNames false |>.set `pp.maxSteps 3000) <| ppExpr (← instantiateMVars e)).pretty width |>.replace "✝" ""
  return if s.length > 1500 then (s.take 1500).copy ++ " …" else s

/-- What this proves, if Lean can say it. When a rewrite changes a type on the way, it sometimes can't, and then the page leaves it out. -/
def proves (e : Expr) : MetaM String := do try shown (← inferType e) catch _ => return ""

def plainName (n : Name) : String := n.eraseMacroScopes.toString (escape := false)

/-- The theorems and definitions that a piece of a proof goes by, as far as a person would name them, and the tactics that found it. -/
def goesBy (e : Expr) : MetaM (Array Name × Array String) := do
  let env ← getEnv
  let mut uses := #[]
  let mut found := #[]
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if let some t := finder? c then
      unless found.contains t do found := found.push t
      continue
    let some info := env.find? c | continue
    -- A piece that Lean put aside by itself: look into it.
    if c.isInternalDetail || (privateToUserName? c).any (·.isInternalDetail) then
      if let some v := info.value? (allowOpaque := true) then if info matches .thmInfo _ then
        let l := v.getUsedConstants
        -- If one of the tactics made this piece, then what it took from Lean's library is its own business.
        let by_ := l.filterMap fun c => (finder? c).filter (· != "simp")
        if by_.isEmpty then todo := l.toList ++ todo
        else
          let by_ := by_.filter fun t => t != "decide" || by_.all (· == "decide")
          found := by_.foldl (fun f t => if f.contains t then f else f.push t) found
          todo := l.toList.filter (fun c => !(`Int).isPrefixOf c && !(`Nat).isPrefixOf c && c != ``le_of_le_of_eq) ++ todo
      continue
    if isLogic env c || info matches .ctorInfo _ then continue
    if ← isProp info.type then uses := uses.push c
  -- `omega` and `grind` end with a little `decide` of their own.
  return (uses, if found.any (· ∈ ["omega", "grind", "bv_decide"]) then found.filter (· != "decide") else found)

/-! ## The walk -/

structure Out where
  steps : Array Step := #[]

/-- Is there anything to say about this one, or is it only there so that the types fit? -/
def isPropM (e : Expr) : MetaM Bool := do try isProp e catch _ => return false

/-- Everything that comes in at the start of `e`, and then go on. -/
partial def comeIn {α : Type} (e : Expr) (extra : Array Expr) (k : Array Expr → Expr → MetaM α) (xs : Array Expr := #[]) (most : Nat := 1000) : MetaM α := do
  match e, most with
  | .mdata _ e, _ => comeIn e extra k xs most
  | .lam n t b bi, m + 1 => withLocalDecl n bi (t.consumeMData) fun x => comeIn (b.instantiate1 x) extra k (xs.push x) m
  | _, _ => k xs (e.beta extra)

def bringing (xs : Array Expr) : MetaM (Array (String × String)) := do
  let mut out := #[]
  for x in xs do
    let n ← x.fvarId!.getUserName
    if (← x.fvarId!.getBinderInfo).isInstImplicit then continue
    if n.hasMacroScopes && !(← isPropM (← inferType x)) then continue
    out := out.push (if n.hasMacroScopes then "" else plainName n, ← shown (← inferType x))
  return out

/-- Two steps with the same name get numbers, so that a comment can say which one it's about. -/
def numbered (l : Array Step) : Array Step := Id.run do
  let mut out := #[]
  let l := l.map fun s => { s with label := (s.label.splitOn " (again").headD "" }
  let mut count : Std.HashMap String Nat := {}
  for s in l do
    let k := (count.getD s.label 0) + 1
    count := count.insert s.label k
    out := out.push (if k == 1 then s else { s with label := s!"{s.label} (again{if k == 2 then "" else s!", {k}"})" })
  return out

partial def walk (e : Expr) (depth : Nat := 0) : MetaM (Array Step) := do
  -- Nobody reads on that far in.
  if 3 < depth then return #[]
  match e with
  | .mdata _ e => walk e depth
  | .lam .. => comeIn e #[] fun _ e => walk e depth
  | .letE n t v b _ => fact n t v b
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .lam n t b _ := f then
      if let some v := args[0]? then return ← fact n t v (mkAppN b args[1:].toArray)
    let .const c _ := f | return ← through e args none
    if (finder? c).isSome then return ← ending e
    if let some (_, i, n) := passes.find? (·.1 == c) then
      -- What comes after those is for what comes out. Only where the rest is the same function can it go along.
      if args.size > n && ![``Eq.rec, ``Eq.ndrec, ``Eq.casesOn, ``id].contains c then return ← ending e
      if h : i < args.size then
        let l ← walk (args[i].beta args[n:].toArray) depth
        -- What it rewrites with is a reason of whatever comes next.
        let (uses, found) ← goesBy (mkAppN f ((args[:n].toArray.zipIdx.filter (·.2 != i)).map (·.1)))
        return l.mapIdx fun k s => if k == 0 then { s with uses := uses.filter (!s.uses.contains ·) ++ s.uses, found := found.filter (fun t => !s.found.contains t && t != "simp") ++ s.found } else s
    if let some (l, n) ← minors? e then
      let extra := args[n:].toArray
      let l := l.filter (·.1 < args.size)
      if l.isEmpty then return ← ending e
      -- One that can't happen isn't a case.
      let live ← l.filterM fun (i, _) => return !(← impossible args[i]!)
      if let #[(i, _)] := live then
        -- Only one way to go on: that's what `obtain` does.
        return ← comeInFor c args[i]! extra fun xs rest => do
          let props ← xs.filterM fun x => do isPropM (← inferType x)
          let names := (← bringing xs).filter (·.1 != "")
          let rest ← walk rest depth
          if names.isEmpty || props.isEmpty then return rest
          let (uses, found) ← goesBy (mkAppN f (args[:i].toArray))
          let step : Step := { kind := .fact, label := ", ".intercalate (names.map (·.1)).toList, brings := ← bringing xs, uses, found, open_ := some (← bringing xs).size }
          -- `obtain ⟨x, y, h⟩` takes one apart after the other. That's one step.
          if let some next := rest[0]? then
            if next.open_.isSome && step.brings.any (·.1 == "") && next.uses.isEmpty && next.found.isEmpty then
              let both := { next with label := step.label ++ ", " ++ next.label, brings := step.brings.filter (·.1 != "") ++ next.brings, uses, found }
              return #[both] ++ rest[1:].toArray
          return #[step] ++ rest
      let mut out := #[]
      for (i, n) in live do
        let step ← comeInFor c args[i]! extra fun xs rest => do
          let brings ← bringing xs
          let inner ← walk rest (depth + 1)
          let inner := if inner.size == 1 then inner[0]!.inner else inner
          let (uses, found) ← goesBy rest
          let label ← labelOf c args n xs
          return ({ kind := .case, label, says := ← proves rest, brings, uses, found, inner } : Step)
        out := out.push step
      return numbered out
    -- Several parts of one claim, done one by one.
    if let some (.ctorInfo info) := (← getEnv).find? c then
      if isStructure (← getEnv) info.induct || c == ``Exists.intro then
        let parts ← flat e
        if let #[(_, p)] := parts then return ← walk p depth
        unless parts.isEmpty do
          return numbered (← parts.mapM fun (n, p) => part n p)
    through e args (some c)
where
  comeInFor {α : Type} (c : Name) (m : Expr) (extra : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
    if c == ``ite then return ← k #[] (m.beta extra)
    -- What was there before and only came along gets put back.
    comeIn m extra k #[] (if extra.isEmpty then 1000 else (count m) - extra.size)
  count : Expr → Nat | .lam _ _ b _ => count b + 1 | .mdata _ e => count e | _ => 0
  impossible (m : Expr) : MetaM Bool := do
    let rec body : Expr → Expr | .lam _ _ b _ => body b | .mdata _ e => body e | e => e
    let b := body m
    return [``absurd, ``False.elim, ``Empty.elim, ``False.casesOn].any b.isAppOf || (b.getAppFn.constName?.any fun n => (`noConfusion).isSuffixOf n)
  labelOf (c : Name) (args : Array Expr) (n : Name) (xs : Array Expr) : MetaM String := do
    if [``dite, ``ite, ``Decidable.byCases, ``Classical.byCases].contains c then
      let p := if [``dite, ``ite].contains c then args[1]! else args[0]!
      let _ := xs
      return ← if n == `yes then shown p else shown (mkNot p)
    if [``Or.elim, ``Or.casesOn, ``Or.rec].contains c then if let some x := xs[0]? then
      let s ← shown (← inferType x)
      return if s.length ≤ 60 && !s.contains '\n' then s else if n == `inl then "the first" else "the second"
    return plainName n
  fact (n : Name) (t v b : Expr) : MetaM (Array Step) := do
    if !(← isPropM t) then return ← withLetDecl n t v fun x => walk (b.instantiate1 x) depth
    let (uses, found) ← goesBy v
    let inner ← walk v (depth + 1)
    let inner := if inner.size == 1 then inner[0]!.inner else inner
    let step : Step := { kind := .fact, label := if n.hasMacroScopes then "fact" else plainName n, says := ← shown t, uses, found, inner }
    let rest ← withLocalDeclD n t fun x => walk (b.instantiate1 x) depth
    return numbered (#[step] ++ rest)
  part (n : Name) (p : Expr) : MetaM Step := do
    let (uses, found) ← goesBy p
    comeIn p #[] fun xs rest => do
      let inner ← walk rest (depth + 1)
      let inner := if inner.size == 1 then inner[0]!.inner else inner
      return { kind := .part, label := plainName n, says := ← proves rest, brings := ← bringing xs, uses, found, inner }
  /-- The proofs that a constructor gets. A pair in a pair is one longer row. -/
  flat (e : Expr) : MetaM (Array (Name × Expr)) := do
    let e := e.consumeMData
    let .const c _ := e.getAppFn | return #[(.mkSimple "it", e)]
    let args := e.getAppArgs
    if c == ``And.intro && args.size == 4 then
      let l ← flatAnd e
      return l.mapIdx fun i p => (.mkSimple s!"part {i + 1}", p)
    if c == ``Exists.intro && args.size == 4 then return #[(`it, args[3]!)]
    let info ← getConstInfo c
    forallBoundedTelescope info.type args.size fun xs _ => do
      let mut out := #[]
      for x in xs, a in args do
        if ← (do isPropM (← inferType a)) then out := out.push ((← x.fvarId!.getUserName).eraseMacroScopes, a)
      return out
  flatAnd (e : Expr) : MetaM (Array Expr) := do
    let e := e.consumeMData
    if e.isAppOfArity ``And.intro 4 then return (← flatAnd (e.getArg! 2)) ++ (← flatAnd (e.getArg! 3)) else return #[e]
  ending (e : Expr) : MetaM (Array Step) := do
    let (uses, found) ← goesBy e
    return #[{ kind := .ending, label := "end", says := ← proves e, uses, found }]
  /-- A theorem that gets proofs with steps of their own. With one of those, the proof goes on in there. With more, each is a part. -/
  through (e : Expr) (args : Array Expr) (c? : Option Name) : MetaM (Array Step) := do
    let big ← args.mapIdxM fun i a => do return (i, a, (← isProofM a) && (← hasSteps a))
    let big := big.filter (·.2.2)
    if big.isEmpty then return ← ending e
    if let #[(_, a, _)] := big then
      -- A rule of logic only stands in between. Any other theorem is a reason, so the rest is a part of the step that goes by it.
      if c?.all (isLogic (← getEnv)) then return ← walk a depth
      let #[last] ← ending e | return #[]
      return #[{ last with inner := ← walk a (depth + 1) }]
    let some c := c? | return ← ending e
    let info ← getConstInfo c
    forallBoundedTelescope info.type args.size fun xs _ => do
      let mut out := #[]
      for (i, a, _) in big do
        let n ← if let some x := xs[i]? then pure (← x.fvarId!.getUserName).eraseMacroScopes else pure `it
        out := out.push (← part n a)
      return numbered out
  isProofM (e : Expr) : MetaM Bool := do try isProof e catch _ => return false

/-- Does this need words? If it follows from what's there by plain logic, there's nothing to say. -/
partial def Step.needs (s : Step) : Bool := !s.uses.isEmpty || !s.found.isEmpty

/-- Inside of a case there can be a proof with steps of its own, and then those need words too. A case with one step inside is that step. -/
def Step.opens (s : Step) : Bool := s.kind == .case && 2 ≤ (s.inner.filter (·.needs)).size

/-- The steps of a proof. -/
def stepsOf (n : Name) : MetaM (Array Step) := do
  let some v := (← getConstInfo n).value? (allowOpaque := true) | return #[]
  walk v

/-- A text to look at. -/
partial def Step.text (s : Step) (indent : String := "") : String :=
  let uses := if s.uses.isEmpty then "" else s!"  [{", ".intercalate (s.uses.toList.map toString)}]"
  let found := if s.found.isEmpty then "" else s!"  ({", ".intercalate s.found.toList})"
  let brings := String.join (s.brings.toList.map fun (a, b) => s!"\n{indent}      {a} : {b.replace "\n" " "}")
  s!"{indent}- {s.kind.word} `{s.label}`: {s.says.replace "\n" " "}{found}{uses}{brings}\n" ++ String.join (s.inner.toList.map (·.text (indent ++ "    ")))

end Explorer
