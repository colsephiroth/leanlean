import Explorer.Project

/-! # The pages

The explorer is a folder of plain files that open without a server: one page, the list of everything in `list.js`, and a file for each item. This turns what `Project.lean` found into those. -/

namespace Explorer
open Lean
open LeanLean.Listing (unmangle written)

set_option linter.panic false

/-- What the pages call it. Two files can each have a private helper with the same name, so those have the name of their file in front: `LeanLean.LetGo:LeanLean.word_small`. -/
def str (n : Name) : String :=
  let s := (unmangle n).toString (escape := false)
  match privatePrefix? n with
  | some (.num p _) => s!"{p.replacePrefix `_private .anonymous}:{s}"
  | _ => s

/-- A name for the file of each page. Letters that a file system may not like become a `-`. Some file systems don't tell `Row` from `row`, so if two names come out the same, a number keeps them apart. -/
def keysOf (names : Array Name) : NameMap String := Id.run do
  let mut out := {}
  let mut taken : Std.HashSet String := {}
  for n in names do
    let s := str n
    let t := String.ofList (s.toList.map fun c : Char => if c.isAlphanum || "._-".contains c then c else '-')
    let t := if taken.contains t.toLower then s!"{t}-{(hash s).toNat % 1000000}" else t
    taken := taken.insert t.toLower
    out := out.insert n t
  return out

/-- Leave out what there's nothing to say about. -/
def obj (l : List (String × Json)) : Json := Json.mkObj (l.filter fun (_, j) => !(j matches .null | .str "" | .bool false) && !(match j with | .arr a => a.isEmpty | _ => false))

partial def entryJson (e : Words.Entry) : Json := obj [("label", e.label), ("also", toJson e.also), ("says", e.says), ("why", e.why), ("math", e.math), ("code", e.code), ("inner", Json.arr (e.inner.map entryJson))]

def docJson (d : Words.Doc) (tried : Array Tried) : Json := obj [
  ("first", d.first),
  ("parts", Json.arr (d.parts.map fun p => obj [("name", p.name), ("text", p.text), ("last", p.last), ("entries", Json.arr (p.entries.map entryJson))])),
  ("blocks", Json.arr (d.blocks.mapIdx fun i b => obj [("code", b.code), ("plain", b.plain), ("refused", toJson b.refused), ("ok", (tried[i]?.map (·.ok)).getD false), ("said", (tried[i]?.map (·.said)).getD "")]))]

partial def stepJson (s : Step) : Json := obj [("kind", s.kind.word), ("label", s.label), ("says", s.says), ("brings", toJson (s.brings.map fun (a, b) => #[a, b])),
  ("uses", toJson (s.uses.map str)), ("found", toJson s.found), ("needs", s.needs), ("opens", s.opens), ("inner", Json.arr (s.inner.map stepJson))]

def condJson (c : Condition) : Json := obj [("name", c.name), ("says", c.says), ("words", toJson c.words)]

open LeanLean.Listing in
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

def problemJson (p : Problem) : Json := obj [("wrong", p.weight == .wrong), ("part", p.part), ("label", p.label), ("text", p.text)]

/-- Everything that the page of one item needs. -/
def itemJson (env : Environment) (g : Graph) (config : Config) (lines : Array String) (e : Entry) (about : Array Name) : Json :=
  let i := e.item
  -- For a compiled function, what its claims mean counts too.
  let start := #[i.name] ++ i.machine.map (·.claim)
  let read := meaning env g start
  let trusted := (config.trusted.mapIdx fun k t => (k, t.always || t.defs.any read.contains)).filterMap fun (k, yes) => if yes then some k else none
  let shows (l : Array Name) := (l.map (madeFor env)).toList.eraseDups.toArray.filter (· != i.name)
  let outside := (i.says ++ i.uses).filter fun n => (g.says.find? n).isNone && (env.find? n matches some (.thmInfo _)) && !isLogic env n && (finder? n).isNone && !n.isInternalDetail
  obj [("name", str i.name), ("kind", i.kind), ("private", i.isPrivate), ("module", i.module.toString), ("line", i.line), ("last", i.last), ("code", i.code), ("proof", i.proof), ("docs", i.docs), ("goes", Json.arr (i.goes.map fun g => obj [("label", g.label), ("name", str (madeFor env g.name)), ("says", g.says), ("used", g.used), ("steps", Json.arr (g.steps.map stepJson))])), ("claims", toJson (i.claims.map fun (c, says) => #[str c, says])), ("doc", docJson i.doc e.tried),
    ("conds", Json.arr (i.conds.map condJson)), ("someCase", toJson i.someCase), ("axioms", toJson (i.axioms.map str)),
    ("steps", Json.arr (i.steps.map stepJson)), ("ways", Json.arr (i.ways.map fun w => obj [("label", w.label), ("asks", toJson w.asks), ("gives", w.gives), ("again", w.again)])),
    ("machine", Json.arr (i.machine.map (machineJson lines i))), ("problems", Json.arr (e.problems.map problemJson)),
    ("says", toJson ((shows ((g.says.find? i.name).getD #[])).map str)), ("uses", toJson ((shows ((g.uses.find? i.name).getD #[])).map str)), ("outside", toJson (outside.map str)),
    ("read", toJson (read.size - 1)), ("trusted", toJson trusted), ("about", toJson (about.map str))]

end Explorer
