/-! # The words above a definition, a function or a proof

This reads a doc comment by its parts. It's ordinary text that also reads well in an editor, and each part begins with its name:

```
/-- What it is, in a sentence. (You can leave this out.)

**Math:** gcd(a, b) = …

**English:** the same in plain words.

**Goal:** how what we're building needs this. Or **Extra:** what it's for, if nothing needs it.

**If:**
- `h`: a condition of the claim, in words.

**Proof:** how it goes, in a sentence or two.
- `case1`: what's true after this step.
  Why: what makes it true.
  Math: `a + b < c` is a + b < c
- `Nat.add_comm`: what a theorem says that the proof goes by.
  Why: what makes that true.

Where all of this ends, if there's more to say.

**Refuses:**
- `forgets_the_zero`: what's wrong with the code that this theorem turns down.
-/
```

A function has **Ways:** in place of **Proof:**. They look the same. If a command proved something about its machine code, it can have both. A block that's marked `lean` gets run.

What this file does is only cut the text into pieces. `Check.lean` says if they fit. -/

namespace Explorer.Words

/-- What somebody wrote about one step, one way, one condition or one piece of wrong code. -/
structure Entry where
  label : String
  /-- More of them that these words are about, "- `a`, `b`: says". Several small steps can be one thing to a reader. -/
  also  : Array String := #[]
  /-- Behind the label, if it's there: what the step says in Lean, `h : a < b`. -/
  lean  : Option String := none
  says  : String := ""
  why   : String := ""
  /-- What it says in math, and the same in Lean: a line "Math: `a <<< k = a * v` is a · 2ᵏ = a · v". -/
  math  : String := ""
  code  : String := ""
  inner : Array Entry := #[]
  deriving Repr, Inhabited, BEq

/-- A piece of Lean in the comment. -/
structure Block where
  code    : String
  /-- What Lean has to say when it refuses this. If there's something here, it has to be refused. -/
  refused : Option String := none
  /-- It has no mark, so nobody runs it. It can leave things out. -/
  plain   : Bool := false
  deriving Repr, Inhabited

structure Part where
  name    : String
  text    : String := ""
  /-- What comes after the entries: where it all ends. -/
  last    : String := ""
  entries : Array Entry := #[]
  deriving Repr, Inhabited

structure Doc where
  /-- What stands before the first part. -/
  first  : String := ""
  parts  : Array Part := #[]
  blocks : Array Block := #[]
  /-- What this couldn't read. -/
  wrong  : Array String := #[]
  deriving Repr, Inhabited

/-- Is this a comment without the parts that a page needs? Then nobody has gone over it for this yet, and what's off in it counts as words that are missing. -/
def Doc.isOld (d : Doc) : Bool := d.parts.all fun p => p.name == "Math" || p.name == "English"
def Doc.part? (d : Doc) (n : String) : Option Part := d.parts.find? (·.name == n)
def Doc.text? (d : Doc) (n : String) : Option String := (d.part? n).bind fun p => if p.text.isEmpty then none else some p.text

/-- The parts that there are. -/
def names : List String := ["Math", "English", "Goal", "Extra", "If", "Proof", "Ways", "Refuses", "Trusted"]

def trim (s : String) : String := s.trimAscii.copy
def one (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· ≠ ""))
def spaces (s : String) : Nat := (s.takeWhile (· == ' ')).copy.length

/-- `**Math:** and so on` is the part Math with the text `and so on`. -/
def part? (line : String) : Option (String × String) :=
  match (line.dropPrefix? "**").map (·.copy.splitOn ":**") with
  | some (name :: text :: more) => if name.length ≤ 12 && name.all (·.isAlpha) then some (name, trim (":**".intercalate (text :: more))) else none
  | _ => none

/-- "- `label`: says". The label can have what the step says in Lean behind it, "- `h : a < b`: says". -/
def entry? (s : String) : Option Entry :=
  match (s.dropPrefix? "- `").map (·.copy.splitOn "`:") with
  | some (label :: says :: more) =>
    let says := trim ("`:".intercalate (says :: more))
    match label.splitOn "`, `" with
    | l :: m :: ms => some { label := l, also := (m :: ms).toArray, says }
    | _ => match label.splitOn " : " with
      | l :: t :: ts => some { label := l, lean := some (" : ".intercalate (t :: ts)), says }
      | _ => some { label, says }
  | _ => none

def Entry.labels (e : Entry) : Array String := #[e.label] ++ e.also
def Entry.about (e : Entry) (label : String) : Bool := e.labels.contains label

/-- Put more text behind an entry: behind its reason if it has one by now. -/
def Entry.more (e : Entry) (s : String) : Entry :=
  if let some w := s.dropPrefix? "Why:" then { e with why := trim w.copy }
  else if let some m := s.dropPrefix? "Math:" then
    match (trim m.copy).splitOn "` is " with
    | c :: r :: rs => if c.startsWith "`" then { e with code := (c.drop 1).copy, math := "` is ".intercalate (r :: rs) } else { e with math := trim m.copy }
    | _ => { e with math := trim m.copy }
  else if e.why ≠ "" then { e with why := e.why ++ " " ++ s } else { e with says := trim (e.says ++ " " ++ s) }

/-- `says` may have the reason on the same line, "says. Why: reason". -/
def Entry.split (e : Entry) : Entry :=
  let l := match e.says.splitOn " Why: " with
    | a :: b :: bs => { e with says := trim a, why := trim (" Why: ".intercalate (b :: bs) ++ " " ++ e.why) }
    | _ => e
  { l with inner := l.inner.attach.map fun ⟨x, _⟩ => match x.says.splitOn " Why: " with
    | a :: b :: bs => { x with says := trim a, why := trim (" Why: ".intercalate (b :: bs) ++ " " ++ x.why) }
    | _ => x }

def read (doc : String) : Doc := Id.run do
  let mut d : Doc := {}
  let mut now : Option Part := none
  let mut code : Option (Block × Nat) := none
  let mut gap := false
  -- Whatever comes next belongs to the text in front, unless a new part begins.
  let mut apart := false
  for line in doc.splitOn "\n" do
    let s := trim line
    if let some (b, n) := code then
      if s == "```" then
        d := { d with blocks := d.blocks.push { b with code := (b.code.dropSuffix "\n").copy } }
        code := none
      else code := some ({ b with code := b.code ++ (if spaces line < n then line.trimAsciiStart.copy else (line.drop n).copy) ++ "\n" }, n)
      continue
    if let some kind := s.dropPrefix? "```" then
      let kind := trim kind.copy
      if kind == "lean" then code := some ({ code := "" }, spaces line)
      else if let some why := kind.dropPrefix? "lean refused:" then code := some ({ code := "", refused := some (trim why.copy) }, spaces line)
      else
        if kind.startsWith "lean" then d := { d with wrong := d.wrong.push s!"I can't read \"```{kind}\". It's \"```lean\", or \"```lean refused: \" and what Lean says to it" }
        code := some ({ code := "", plain := true }, spaces line)
      continue
    if s == "" then gap := true; continue
    if let some (name, text) := part? s then if names.contains name then
      if let some p := now then d := { d with parts := d.parts.push p }
      if (d.part? name).isSome || now.any (·.name == name) then d := { d with wrong := d.wrong.push s!"there are two parts called {name}" }
      now := some { name, text }
      apart := false
      gap := false
      continue
    match now with
    | none => d := { d with first := if d.first == "" then s else d.first ++ (if gap then "\n\n" else " ") ++ s }
    | some p =>
      if let some e := entry? s then
        if 2 ≤ spaces line && !p.entries.isEmpty then
          let last := p.entries.back!
          now := some { p with entries := p.entries.pop.push { last with inner := last.inner.push e } }
        else now := some { p with entries := p.entries.push e }
        apart := false
      else if !p.entries.isEmpty && (!gap || spaces line ≥ 2) && !apart then
        let last := p.entries.back!
        let last := if 4 ≤ spaces line && !last.inner.isEmpty then { last with inner := last.inner.pop.push (last.inner.back!.more s) } else last.more s
        now := some { p with entries := p.entries.pop.push last }
      else if gap && !p.text.startsWith "\n" && p.entries.isEmpty && p.text ≠ "" then
        -- A new paragraph that belongs to no part: more words about the whole thing.
        d := { d with parts := d.parts.push p, first := if d.first == "" then s else d.first ++ "\n\n" ++ s }
        now := none
      else if p.entries.isEmpty then now := some { p with text := trim (p.text ++ (if s.startsWith "- " then "\n" else " ") ++ s) }
      else now := some { p with last := trim (p.last ++ (if gap && p.last != "" then "\n\n" else " ") ++ s) }
    gap := false
  if let some p := now then d := { d with parts := d.parts.push p }
  if code.isSome then d := { d with wrong := d.wrong.push "a block of Lean doesn't end" }
  return { d with parts := d.parts.map fun p => { p with entries := p.entries.map (·.split) } }

end Explorer.Words
