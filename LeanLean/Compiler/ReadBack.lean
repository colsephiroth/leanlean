import LeanLean.Lint.Panic

/-! # Does a text say what it seems to say?

Whoever reads a claim reads a text, and the proof is about a term. Lean leaves things out when it turns one into the other. `toString n` doesn't show which way of writing a number is meant, and a file can bring its own. `5 + 5` doesn't show what kind of
numbers these are. Something that's too deep turns into `⋯`.

So `clearly` has Lean read the text again, and Lean has to come back to the same term. Lean goes by its own ways of doing things then, and by those of LeanLean, but not by any that come from somebody's file, as long as whoever calls this has none of that file's
instances and notations here. If the short text doesn't lead back, a longer one gets its turn, and if none of them does, there's an error.

**What that can't tell** is what a name means that comes from the file. `fromFile` finds those, so that whoever shows the text can say which ones they are. -/

namespace LeanLean.ReadBack
open Lean Meta Elab

-- No claim is built from anything in here. A default that nobody asked for can only end in an error, or in a worse message.
set_option linter.panic false

/-! ## What nobody can see -/

/-- These don't show on a screen, or they change what stands around them. A few turn a text around, so that `12` looks like `21`. -/
def unseen (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || [0xad, 0x34f, 0x61c, 0x115f, 0x1160, 0x17b4, 0x17b5, 0x3164, 0xfeff, 0xffa0].contains n ||
    [(0x7f, 0xa0), (0x180b, 0x180f), (0x2000, 0x200f), (0x2028, 0x202f), (0x205f, 0x206f), (0xfe00, 0xfe0f), (0xfff0, 0xfffb), (0x1d173, 0x1d17a), (0xe0000, 0xe0fff)].any fun (a, b) => a ≤ n && n ≤ b

/-- Write those down as numbers, the way Lean does in a text: `\u202e`. The ends of lines stay. -/
def visible (text : String) : String :=
  let hex (n k : Nat) := let ds := Nat.toDigits 16 n; String.ofList (List.replicate (k - ds.length) '0' ++ ds)
  text.foldl (init := "") fun said c => if c != '\n' && unseen c then said ++ (if c.toNat < 0x10000 then s!"\\u{hex c.toNat 4}" else s!"\\U{hex c.toNat 8}") else said.push c

/-! ## There and back -/

/-- Can somebody read this name and nothing else into it? With `«»` around it, a name can have spaces in it and whole lines, so it could look like a text of ours. -/
def plain (n : Name) : Bool := n.components.all fun
  | .str _ part => part.toList.all fun c => !unseen c && !['«', '»', '`'].contains c
  | _ => true

/-- A term without notes for whoever shows it, because such a note could say to leave something out. What a `fun` calls its argument doesn't matter to what it means, so an odd name for that gets another one. -/
def bare (e : Expr) : CoreM Expr := Core.transform e (pre := fun
  | .mdata _ e => return .visit e
  | .lam n t b i => return .continue <| if plain n then none else some (.lam `x t b i)
  | .forallE n t b i => return .continue <| if plain n then none else some (.forallE `x t b i)
  | .letE n t v b i => return .continue <| if plain n then none else some (.letE `x t v b i)
  | _ => return .continue)

/-- Where Lean would find another instance by itself, or none, this has a note that everything at that place should be written out. So a way to write a number that comes from the file shows up by name. -/
def marked (e : Expr) : MetaM Expr := do
  let full (e : Expr) : Expr := .mdata (KVMap.empty.setBool `pp.explicit true) e
  Meta.transform e (post := fun e => do
    unless e.isApp && !(← isProof e) do return .done e
    let args := e.getAppArgs
    let infos := (← getFunInfoNArgs e.getAppFn args.size).paramInfo
    for a in args, i in infos do
      unless i.isInstImplicit do continue
      let a ← bare a
      let usual ← try synthInstance? (← inferType a) catch _ => pure none
      unless ← (usual.map fun u => withReducibleAndInstances <| isDefEq u a).getD (pure false) do return .done (full e)
    return .done e)

/-- Does Lean come back to `e` when it reads this text? `e` has nothing in it that's still open. -/
def leadsBack (text : String) (e : Expr) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return false
  let before ← saveState
  let same ← tryCatchRuntimeEx (withoutModifyingEnv <| withNewMCtxDepth do
    Core.resetMessageLog
    let read ← Term.TermElabM.run' <| Term.withoutErrToSorry <| do
      let read ← Term.elabTermEnsuringType stx (← inferType e)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars read
    if (← Core.getMessageLog).hasErrors || read.hasMVar || read.hasSorry then return false
    let read ← bare read
    return read == e || (← withReducibleAndInstances <| isDefEq read e)) fun _ => pure false
  before.restore
  return same

/-- The ways to write something down. The shortest one comes first. -/
def ways : List (Options → Options) :=
  let whole (o : Options) : Options := pp.maxSteps.set ((o.setBool `pp.deepTerms true).setBool `pp.proofs true) 1000000
  let numbers (o : Options) : Options := o.setBool `pp.numericTypes true
  let all (o : Options) : Options := o.setBool `pp.explicit true
  [id, numbers, whole, whole ∘ numbers, whole ∘ all]

/-- A text that says `e`, and that Lean reads as `e`. `lines` is how it should stand there: that's the text that Lean gets to read. -/
def clearly (e : Expr) (lines : Format → String) : MetaM String := do
  let e ← bare (← instantiateMVars e)
  let marks ← marked e
  for way in ways do
    let text := visible (lines (← withOptions way <| ppExpr marks))
    if ← leadsBack text e then return text
  throwError "I can't write this down so that it can only mean one thing. It's something like this:\n{visible (toString (← ppExpr e))}"

/-- Is there a place in `e` where Lean would take something else by itself? `clearly` puts an `@` there. -/
def odd (e : Expr) : MetaM Bool := do
  let e ← bare (← instantiateMVars e)
  return (← marked e) != e

/-- The names in `e` that aren't from any file that this has imported. -/
def fromFile (env : Environment) (e : Expr) : Array Name := e.getUsedConstants.filter fun n => (env.getModuleIdxFor? n).isNone

end LeanLean.ReadBack
