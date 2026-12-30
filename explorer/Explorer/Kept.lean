import Explorer.Page

/-! # What was true the last time

`explained.txt` stands next to the project's lakefile and has every function and claim in it that has all its words, as Lean writes it, with its conditions and the steps of its proof. It's made by this tool and goes into the repository. It does
three things:

- **A pull request shows what changed.** If one of these says something else now, or has one more condition, that's a line in the changes, and nobody has to find it in a proof.
- **Words get read again.** If a claim or a step changed and its words didn't, the tool stops and says so. If the words still fit, `--keep` puts the new lines in place.
- **What's explained stays explained.** If something in there gets a new step without words, the tool stops too.

Things without all their words aren't in there. So a pull request that has nothing to do with these changes nothing in this file. -/

namespace Explorer
open Lean

set_option linter.panic false

/-- A short number for some words, so that a change shows without the words being in there. -/
def mark (s : String) : String := if (Words.one s) == "" then "-" else String.ofList (Nat.toDigits 16 ((hash (Words.one s)).toNat % 2 ^ 32))

structure Line where
  /-- `Tests.gcd_eq` or `Tests.gcd_eq / case1`. -/
  at_   : String
  lean  : String
  words : String
  deriving BEq, Inhabited

def Line.text (l : Line) : String := s!"{l.at_} | {l.words} | {l.lean}"
def Line.ofText? (s : String) : Option Line := match s.splitOn " | " with
  | a :: w :: l :: ls => some { at_ := a, words := w, lean := " | ".intercalate (l :: ls) }
  | _ => none

partial def stepLines (under : String) (steps : Array Step) (entries : Array Words.Entry) : Array Line := steps.flatMap fun s =>
  match entries.find? (·.about s.label) with
  | none => #[]
  | some e => #[{ at_ := s!"{under} / {s.label}", lean := Words.one s.says, words := mark (e.says ++ e.why) }] ++ stepLines s!"{under} / {s.label}" s.inner (if e.label == s.label then e.inner else #[])

def linesFor (e : Entry) : Array Line := Id.run do
  let i := e.item
  let n := str i.name
  if !i.docs then return #[]
  let part (p : String) := ((i.doc.part? p).map (·.entries)).getD #[]
  let text (p : String) := (i.doc.text? p).getD ""
  let mut out := #[{ at_ := n, lean := Words.one i.code, words := mark (text "Math" ++ text "English") }]
  for c in i.conds do if let some w := (part "If").find? (·.about c.name) then out := out.push { at_ := s!"{n} / {c.name}", lean := Words.one c.says, words := mark w.says }
  for w in i.ways do if let some x := (part "Ways").find? (·.about w.label) then out := out.push { at_ := s!"{n} / {w.label}", lean := Words.one w.gives, words := mark (x.says ++ x.why) }
  out := out ++ stepLines n i.steps (part "Proof")
  for g in i.goes do if let some e := (all (part "Proof")).find? (·.about g.label) then out := out ++ #[{ at_ := s!"{n} / {g.label}", lean := Words.one g.says, words := mark (e.says ++ e.why) }] ++ stepLines s!"{n} / {g.label}" g.steps (if e.label == g.label then e.inner else #[])
  for m in i.machine do out := out.push { at_ := str m.claim, lean := Words.one m.says, words := "-" }
  return out
where
  all (l : Array Words.Entry) : Array Words.Entry := l.flatMap fun e => #[e] ++ e.inner

/-- What stays in memory about a thing after its page is written. A page can have thousands of lines of Lean on it. -/
structure Read where
  name      : Name
  module    : Name
  line      : Nat
  kind      : String
  docs      : Bool
  isPrivate : Bool
  /-- How many steps its proof has, or how many ways it can go. -/
  steps     : Nat
  chips     : Array String
  /-- Problems, a line for each. -/
  wrong     : Array String
  missing   : Array String
  kept      : Array Line

/-- One line for a problem, with the place in the file, the way that a compiler says it. -/
def lineOf (e : Entry) (p : Problem) : String :=
  s!"{"/".intercalate (e.item.module.components.map toString)}.lean:{e.item.line}: {str e.item.name}: {if p.part == "" then "" else p.part ++ ": "}{Words.one p.text}"

def Read.of (e : Entry) : Read :=
  let i := e.item
  let lines (w : Weight) := (e.problems.filter (·.weight == w)).map (lineOf e)
  { name := i.name, module := i.module, line := i.line, kind := i.kind, docs := i.docs, isPrivate := i.isPrivate, steps := if i.kind == "function" then i.ways.size else i.steps.size,
    chips := i.machine.map (·.chip), wrong := lines .wrong, missing := lines .missing, kept := linesFor e }

/-- Does it have all its words, and do they fit? A helper that only its own file can use doesn't need any, so it isn't counted. -/
def Read.isWhole (e : Read) : Bool := !e.isPrivate && e.docs && e.wrong.isEmpty && e.missing.isEmpty

def head : String := "The functions and claims that have all their words, as Lean has them, with their conditions and the steps of their proofs. The explorer writes this file, and `lake exe explorer --keep` brings it up to date.
In the middle is a short number for the words, so a change to them shows."

def textOf (entries : Array Read) : String :=
  let lines := ((entries.filter (·.isWhole)).flatMap (·.kept)).map (·.text) |>.qsort (· < ·)
  s!"{head}\n\n{"\n".intercalate lines.toList}\n"

/-- Compare with what was kept, and give back what doesn't fit. Without such a file there's nothing to compare. -/
def compare (old : String) (entries : Array Read) : Array String := Id.run do
  let now := textOf entries
  if old == now then return #[]
  -- Lean can give several conditions the same name, like `inst`. So there can be more than one line for a place.
  let was : Std.HashMap String (Array Line) := (old.splitOn "\n").foldl (fun m l => match Line.ofText? l with | some l => m.insert l.at_ ((m.getD l.at_ #[]).push l) | none => m) {}
  let mut out := #[]
  for e in entries do
    if was.contains (str e.name) && !e.isWhole && e.wrong.isEmpty then
      out := out.push s!"explained.txt: {str e.name} had all its words, and now some are missing."
      out := out ++ e.missing
    for l in e.kept do
      let before := was.getD l.at_ #[]
      if let some o := before.find? (·.words == l.words) then
        if !before.any (·.lean == l.lean) && l.words != "-" then
          out := out.push s!"explained.txt: {l.at_} says something else now, and its words are the same as before. It said: {o.lean} -- Now it says: {l.lean} -- Read the words again. If they still fit, `--keep` it."
  if out.isEmpty then out := #["explained.txt isn't up to date. `--keep` brings it there, and then the pull request shows what changed."]
  return out

def keepUp (project : System.FilePath) (entries : Array Read) (keep : Bool) : IO (Array String) := do
  let path := project / "explained.txt"
  if keep then
    IO.FS.writeFile path (textOf entries)
    return #[]
  unless ← path.pathExists do return #[]
  return compare (← IO.FS.readFile path) entries

end Explorer
