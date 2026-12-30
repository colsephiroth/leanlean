import Explorer.Check

/-! # The examples in a comment

A block that's marked `lean` runs after the thing that it belongs to, with the same namespaces open. If Lean has an error for it, that's a mistake in the words. A block that's marked `lean refused: …` has to fail, and Lean has to say
just that: code that fails for another reason, like a typing mistake, would look like a good example and be none. -/

namespace Explorer
open Lean Elab Command

set_option linter.panic false

/-- The lines of a file that say how to read what comes after them: which namespaces are open, and which options and variables there are. -/
def around (lines : Array String) (upTo : Nat) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  for l in lines[:upTo] do
    -- A line in a comment doesn't count.
    let opens := (l.splitOn "/-").length - 1
    let closes := (l.splitOn "-/").length - 1
    if depth == 0 && opens == 0 then
      if ["namespace ", "section", "end ", "open ", "variable ", "universe ", "set_option "].any (l.startsWith ·) && !(l.splitOn " in").any (·.trimAscii.isEmpty) || l == "end" then
        unless l.startsWith "set_option " && l.endsWith " in" do out := out ++ l ++ "\n"
    depth := depth + opens - closes
  return out

/-- Run some commands in this place, and give back what Lean says. -/
def answers (before code : String) (options : Options := {}) : CommandElabM (Array (MessageSeverity × String)) := do
  let env ← getEnv
  let input := Parser.mkInputContext (before ++ code) "example"
  let start : String.Pos.Raw := ⟨before.utf8ByteSize⟩
  let state := Command.mkState env {} (options.set `autoImplicit false)
  let mut s := state
  let mut p : Parser.ModuleParserState := {}
  let mut out := #[]
  let ctx : Command.Context := { fileName := "example", fileMap := input.fileMap, snap? := none, cancelTk? := none }
  while true do
    let scope := s.scopes.head!
    let (c, p', msgs) := Parser.parseCommand input { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } p {}
    let own := start ≤ p.pos || start < p'.pos
    p := p'
    for m in msgs.toList do if own then out := out.push (m.severity, ← m.data.toString)
    if Parser.isTerminalCommand c then break
    s := { s with messages := {}, infoState.enabled := false }
    match ← ((elabCommandTopLevel c).run ctx |>.run s).toBaseIO with
    | .ok (_, s') =>
      s := s'
      if own then for m in s.messages.toList do out := out.push (m.severity, ← m.data.toString)
    | .error e => if own then out := out.push (.error, ← e.toMessageData.toString)
  return out

/-- What became of one block. -/
structure Tried where
  ok   : Bool
  said : String
  deriving Inhabited

def tryBlock (before : String) (b : Words.Block) : CommandElabM Tried := do
  let all ← answers before b.code
  let errors := all.filter (·.1 == .error)
  let said := "\n".intercalate (all.toList.map (Words.trim ·.2))
  match b.refused with
  | none => return { ok := errors.isEmpty, said }
  | some why => return { ok := errors.any fun e => ((Words.one e.2).splitOn (Words.one why)).length > 1, said }

def tryAll (files : Files) (folder : System.FilePath) (i : Item) : CommandElabM (Array Tried × Array Problem) := do
  if i.doc.blocks.isEmpty then return (#[], #[])
  let before := around (← linesOf files folder i.module) (i.line)
  let mut out := #[]
  let mut bad := #[]
  for b in i.doc.blocks do
    if b.plain then out := out.push { ok := true, said := "" }; continue
    let t ← tryBlock before b
    out := out.push t
    unless t.ok do
      bad := bad.push { weight := if i.doc.isOld then .missing else .wrong, part := "Examples", text := match b.refused with
        | none => s!"This example doesn't hold: {Words.one b.code}\nLean says: {t.said}"
        | some why => if t.said == "" then s!"Lean takes this, and it should be refused: {Words.one b.code}" else s!"Lean should refuse this with \"{why}\", and it says: {t.said}" }
  return (out, bad)

end Explorer
