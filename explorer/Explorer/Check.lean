import Explorer.Items

/-! # Do the words fit what Lean has?

Lean can't tell if a sentence is true. But it knows which steps a proof has, which ways a function can go, what a claim asks for and what every name means. So these can be checked:

- **Nothing without words:** each function, claim and definition says what it is and what it's for. Each step and each way has what's true there, and why. Each condition is explained.
- **No words about nothing:** an explanation belongs to a step that the proof really has, under the same name and in the same order.
- **Names that exist:** a name in backticks that looks like Lean's has to be there.
- **Examples:** the Lean in a comment runs, and what should be refused gets refused. `Try.lean` does that.
- **Wrong code:** a theorem under **Refuses** has to say the very claim, about other code, with a "not" in front.

If the words are about the right step and still say something wrong about it, nothing here notices. So the page shows the words next to what Lean says, and marks which is which. -/

namespace Explorer
open Lean Meta
open LeanLean.Listing (unmangle)

set_option linter.panic false

inductive Weight where
  /-- Something says what isn't so. -/
  | wrong
  /-- Something is missing. -/
  | missing
  deriving BEq, Repr, Inhabited

structure Problem where
  weight : Weight
  /-- Which part: `Proof`, `Ways`, `English`, … -/
  part   : String
  /-- Which step, if it's about one. -/
  label  : String := ""
  text   : String
  deriving Inhabited, Repr

/-! ## Lining up the words with the steps -/

/-- What there has to be words for: a step, a way or a condition, and what's inside of it. -/
structure Place where
  label : String
  /-- What Lean says there. -/
  says  : String
  needs : Bool := true
  /-- It doesn't need a reason: that's for conditions. -/
  bare  : Bool := false
  inner : Array Place := #[]
  deriving Inhabited

partial def Step.place (s : Step) : Place :=
  { label := s.label, says := s.says, needs := s.needs, inner := s.inner.map fun t => { t.place with needs := s.opens && t.needs } }

def tight (s : String) : String := String.ofList (s.toList.filter (!·.isWhitespace))

/-- Go through the words and the places side by side. -/
partial def lineUp (part what : String) (places : Array Place) (entries : Array Words.Entry) (strict : Bool) (goes : Array Goes := #[]) (under : String := "") : Array Problem := Id.run do
  let mut out := #[]
  let full (l : String) := if under == "" then l else s!"{under} / {l}"
  let mut last := 0
  let mut seen : Std.HashSet String := {}
  for e in entries do
    let mut first := true
    for l in e.labels do
      let some k := places.findIdx? (·.label == l) |
        -- It can also be a theorem that the proof goes by.
        if let some g := goes.find? (·.label == l) then
          if !g.used then out := out.push ⟨.wrong, part, full l, s!"The proof doesn't go by `{l}` any more."⟩
          else if first then
            if e.says == "" then out := out.push ⟨.missing, part, full l, s!"`{l}` has no explanation: what does it say here?"⟩
            if e.why == "" then out := out.push ⟨.missing, part, full l, s!"`{l}` has no reason: a line with \"Why:\" says what makes it true."⟩
          if first && !e.inner.isEmpty then out := out ++ lineUp part what (g.steps.map Step.place) e.inner false goes (full l)
          first := false
          continue
        let near := places.filter fun p => !entries.any (·.about p.label)
        out := out.push ⟨.wrong, part, full l, s!"There's no {what} `{l}` {if under == "" then "" else s!"in `{under}` "}any more.{if near.isEmpty then "" else s!" These have no words yet: {", ".intercalate (near.toList.map fun p => s!"`{p.label}`")}"}"⟩
        continue
      if seen.contains l then out := out.push ⟨.wrong, part, full l, s!"`{l}` is there twice."⟩
      seen := seen.insert l
      let p := places[k]!
      if first then
        if k < last then out := out.push ⟨.wrong, part, full l, s!"`{l}` comes earlier in the Lean than in the words."⟩
        last := max last k
        if let some t := e.lean then unless tight t == tight p.says do
          out := out.push ⟨.wrong, part, full l, s!"The words are about `{l} : {t}`, and Lean has `{l} : {p.says}` now."⟩
        if e.says == "" then out := out.push ⟨.missing, part, full l, s!"`{l}` has no explanation: what's true there?"⟩
        if e.why == "" && !p.bare then out := out.push ⟨.missing, part, full l, s!"`{l}` has no reason: a line with \"Why:\" says what makes it true."⟩
      -- Words inside of an entry are about the first of its steps, and the others go the same way. What's further in than that shows on the page, and nobody has to explain it.
      out := out ++ lineUp part what p.inner (if first then e.inner else #[]) (strict && first && under == "" && p.inner.any (·.needs)) goes (full l)
      first := false
  if strict || !entries.isEmpty then
    for p in places do
      if p.needs && !entries.any (·.about p.label) then out := out.push ⟨.missing, part, full p.label, s!"The {what} `{full p.label}` has no words. Lean says: {p.says}"⟩
  return out

/-! ## Names in the text -/

/-- What stands in backticks. -/
def quotes (s : String) : List String := ((s.splitOn "`").zipIdx.filter fun (_, i) => i % 2 == 1).map (·.1)

/-- Does this look like the name of something in Lean, and not like a word or a letter? -/
def isLongName (s : String) : Bool := s.length > 3 && (s.contains '.' || s.contains '_') && !s.startsWith "." && !s.startsWith "_" && s.all (fun c : Char => c.isAlphanum || "._'?!₀₁₂₃₄₅₆₇₈₉".contains c) && (s.toList.head?.any (·.isAlpha)) &&
  !["lean", "py", "md", "txt", "json", "c", "sh", "toml", "yml"].contains ((s.splitOn ".").getLast!)

def allWords (d : Words.Doc) : String := Id.run do
  let entry (e : Words.Entry) := s!"{e.says} {e.why} {" ".intercalate (e.inner.toList.map fun i => s!"{i.says} {i.why}")}"
  return d.first ++ " " ++ " ".intercalate (d.parts.toList.map fun p => s!"{p.text} {" ".intercalate (p.entries.toList.map entry)} {p.last}")

/-- The places where the names in a comment can come from: every namespace that the thing stands in, and those that its file opens. -/
def resolves (opened : List Name) (self : Name) (s : String) : MetaM Bool := do
  let env ← getEnv
  let n := s.toName
  let mut spaces := opened
  let mut p := unmangle self
  while !p.isAnonymous do
    spaces := p :: spaces
    p := p.getPrefix
  if env.contains n || spaces.any fun q => env.contains (q ++ n) || env.contains (mkPrivateName env (q ++ n)) then return true
  -- A word of the language, like `compile_def`.
  if ((Parser.getTokenTable env).find? s).isSome then return true
  -- `f.code` or `xs.size`: if nothing is called `f`, it stands for any of them.
  let first := n.getRoot
  if first != n then
    let known (q : Name) := env.contains q || env.isNamespace q
    if first.toString.all (fun c => c.isLower || c.isDigit) && !known first && !spaces.any (known <| · ++ first) then return true
  -- A theorem that only its own file can see.
  return ((env.getModuleIdxFor? self).any fun i => spaces.any fun q => env.contains (mkPrivateNameCore env.header.moduleNames[i]! (q ++ n)))

/-! ## Claims about wrong code -/

/-- **Math:** is `t` the sentence ¬ C[c] for some other code c, if the claim is C[f.code]?

**English:** then the wrong code isn't turned down for some other reason, like a claim that nobody can have. -/
def isAboutOtherCode (claim : Expr) (t : Name) : MetaM (Option Expr) := do
  let some code := claim.find? fun e => e.isConst && (match e.constName! with | .str _ "code" => true | _ => false) | return none
  let type := (← getConstInfo t).type
  forallTelescope type fun _ said => do
    let said ← whnfR said
    let p ← match said with
      | .app (.const ``Not _) p => pure p
      | .forallE _ p (.const ``False _) _ => pure p
      | _ => return none
    let c ← mkFreshExprMVar (← inferType code)
    let same ← mkLambdaFVars #[] (claim.replace fun e => if e == code then some c else none)
    if ← isDefEq same p then return some (← instantiateMVars c) else return none

/-! ## All of it -/

/-- What an item needs words for. `everybody` is for parts that stand in every kind of item. -/
def problemsOf (opened : List Name) (i : Item) : MetaM (Array Problem) := do
  let mut out : Array Problem := i.doc.wrong.map fun w => ⟨.wrong, "", "", w⟩
  if !i.docs then return out.push ⟨.missing, "", "", "It has no words at all."⟩
  let missing (part text : String) : Problem := ⟨.missing, part, "", text⟩
  if i.doc.text? "English" |>.isNone then
    out := out.push (missing "English" "It doesn't say in plain words what it is: a paragraph that begins with \"**English:**\".")
  if (i.doc.text? "Math").isNone && i.kind != "instance" then out := out.push (missing "Math" "It has no math: a paragraph that begins with \"**Math:**\".")
  match i.doc.text? "Goal", i.doc.text? "Extra" with
  | none, none => out := out.push (missing "Goal" "It doesn't say what it's for: \"**Goal:**\" says how the goal needs it, and \"**Extra:**\" what it's for if the goal doesn't.")
  | some _, some _ => out := out.push ⟨.wrong, "Goal", "", "It has both **Goal** and **Extra**, and only one can be true."⟩
  | _, _ => pure ()
  -- The conditions of a claim that a person wrote.
  if i.kind == "theorem" then
    let entries := ((i.doc.part? "If").map (·.entries)).getD #[]
    out := out ++ lineUp "If" "condition" (i.conds.map fun c => { label := c.name, says := c.says, bare := true }) entries true
    let proof := i.doc.part? "Proof"
    let entries := (proof.map (·.entries)).getD #[]
    -- One that Lean closes in one go has nothing to line up. Then a sentence about the whole proof does it.
    if let #[_] := i.steps then
      if entries.isEmpty then
        if (proof.map (·.text)).getD "" == "" then out := out.push (missing "Proof" "It doesn't say why it's true: a paragraph that begins with \"**Proof:**\".")
      else
        -- If the words go through the theorems that it goes by, then that's the step.
        let by_ := entries.all fun e => e.labels.all fun l => i.goes.any (·.label == l)
        out := out ++ lineUp "Proof" "step" (i.steps.map fun s => if by_ then { s.place with needs := false } else s.place) entries true i.goes
    else out := out ++ lineUp "Proof" "step" (i.steps.map Step.place) entries true i.goes
  else if let some p := i.doc.part? "Proof" then
    -- A command made the proof about the code of a function. Its steps are the instructions, so the words go by the theorems behind it.
    if i.goes.isEmpty && !p.entries.isEmpty || i.kind != "function" then out := out.push ⟨.wrong, "Proof", "", "Nothing is proved about its machine code, and it isn't a theorem. So there's no proof to tell."⟩
    else out := out ++ lineUp "Proof" "step" #[] p.entries true i.goes
  if i.kind == "function" then
    out := out ++ lineUp "Ways" "way" (i.ways.map fun w => { label := w.label, says := w.gives }) (((i.doc.part? "Ways").map (·.entries)).getD #[]) true
  else if (i.doc.part? "Ways").isSome then out := out.push ⟨.wrong, "Ways", "", "It isn't a function, so there are no ways to tell."⟩
  if let some p := i.doc.part? "Refuses" then
    let claim := (← getConstInfo i.name).type
    for e in p.entries do
      let some t ← findTheorem e.label | out := out.push ⟨.wrong, "Refuses", e.label, s!"There's no theorem `{e.label}`."⟩
      if e.says == "" then out := out.push ⟨.missing, "Refuses", e.label, s!"`{e.label}` doesn't say what's wrong with that code."⟩
      if (← isAboutOtherCode claim t).isNone then
        out := out.push ⟨.wrong, "Refuses", e.label, s!"`{e.label}` doesn't say \"not\" to this same claim about other code."⟩
  for q in (quotes (allWords i.doc)).eraseDups do
    if isLongName q && !(← resolves opened i.name q) && !(tight (i.code ++ i.proof)).contains q then
      out := out.push ⟨if i.doc.isOld then .missing else .wrong, "", "", s!"The words say `{q}`, and nothing has that name."⟩
  return out
where
  findTheorem (s : String) : MetaM (Option Name) := do
    let env ← getEnv
    let mut spaces := opened
    let mut p := unmangle i.name
    while !p.isAnonymous do
      spaces := p :: spaces
      p := p.getPrefix
    return (s.toName :: spaces.map (· ++ s.toName)).find? env.contains

end Explorer
