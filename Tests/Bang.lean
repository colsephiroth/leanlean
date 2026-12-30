import Tests.Making
import Tests.Rows
import Lean.Data.Json

/-! Functions where Lean carries on with a default when something is missing. In Lean's logic that's an answer like any other one, so the machine code gives the same one. `Tests/X86/Bang.lean` and `Tests/Arm/Bang.lean`
compile them. -/

-- The lint warns about every one of these, and that's what this file is about.
set_option linter.panic false

/-! ## Functions that only look -/

namespace Tests.Rows.Bang

def at_ (xs : @& Array UInt64) (i : UInt64) : UInt64 := xs[i.toNat]!
def last (xs : @& Array UInt64) : UInt64 := xs.back!
def byte (b : @& ByteArray) (i : UInt64) : UInt8 := b[i.toNat]!
/-- Another name for the same thing. -/
def byteToo (b : @& ByteArray) (i : UInt64) : UInt8 := b.get! i.toNat

/-- **Math:** Σ xs[i], for each i < n that's a place in xs -/
def sum (xs : @& Array UInt64) (n : UInt64) : UInt64 := Id.run do
  let mut sum := 0
  for i in [0:n.toNat] do sum := sum.wrappingAdd xs[i]!
  return sum

end Tests.Rows.Bang

/-! ## Functions that make values -/

namespace Tests.Making.Bang

def at_ (xs : Array Nat) (i : Nat) : Array Nat := #[xs[i]!]
def name (xs : Array String) (i : Nat) : String := "Happy " ++ xs[i]!
def last (xs : Array String) : String := xs.back!
def head (xs : List String) : String := xs.head!
def rest (xs : List Nat) : List Nat := xs.tail!
def nth (xs : List Nat) (i : Nat) : Nat := xs[i]!
def inside (x : Option (List Nat)) : List Nat := x.get!
/-- If there's no such row, it's `#[]`, and then there's nothing at `j` either. -/
def cell (rows : Array (Array Nat)) (i j : Nat) : Nat := rows[i]![j]!
def set (xs : Array Nat) (i x : Nat) : Array Nat := xs.set! i x
def never (n : Nat) : List Nat := match n with | 0 => [1] | 1 => [2, 2] | _ => unreachable!
/-- The message has `n` in it, and nobody has to work that out. -/
def says (n : Nat) : String := if n = 0 then panic! s!"it's {n}" else "fine"
def more (n : Nat) : Nat := assert! n > 3; n + 1
/-- The default is a function here. -/
def function (n x : Nat) : Nat := (if n = 0 then unreachable! else fun x => x + n : Nat → Nat) x

/-- Lean works out the default of a type like this one from the defaults of its fields. -/
structure Entry where
  name : String
  numbers : List Nat
  size : Nat
  deriving Inhabited

def entry (xs : Array Entry) (i : Nat) : Entry := xs[i]!

/-- Somebody picked this one. -/
structure Grade where
  points : Nat
  text   : String
instance : Inhabited Grade := ⟨⟨6, "none"⟩⟩

def grade (xs : List Grade) : Grade := xs.head!

/-- In `IO`, the default is an error. -/
def orFail (xs : Array Nat) (i : Nat) : IO Nat := do
  if i = 5 then panic! "five"
  return xs[i]!

end Tests.Making.Bang

/-! ## What Lean's own code answers

The scripts call the machine code with a lot of numbers and know by hand what's right. So that nobody only trusts that, this runs the functions the way that Lean compiles them, and the scripts have to agree with it. -/

namespace Tests.Bang
open Lean (Json ToJson toJson)

instance : ToJson UInt8 := ⟨fun x => toJson x.toNat⟩
instance : ToJson UInt64 := ⟨fun x => toJson x.toNat⟩
instance : ToJson ByteArray := ⟨fun b => toJson b.toList⟩
instance : ToJson Making.Bang.Entry := ⟨fun x => .arr #[toJson x.name, toJson x.numbers, toJson x.size]⟩
instance : ToJson Making.Bang.Grade := ⟨fun x => .arr #[toJson x.points, toJson x.text]⟩

/-- One line for each call: the function, its arguments and the answer. An `Option` is a list with nothing or one thing in it. Lean's own code also prints a message each time, and that isn't shown here. -/
def answers : IO (Array String) := do
  let mut out := #[]
  let say {α : Type} [ToJson α] (f : String) (args : Array Json) (answer : α) : String := s!"lean;{f};{(Json.arr args).compress};{(toJson answer).compress}"
  let words : Array UInt64 := #[7, 0, 18446744073709551615]
  let bytes : ByteArray := ⟨#[7, 0, 255]⟩
  let nats : Array Nat := #[7, 0, 2 ^ 70]
  let texts : Array String := #["a", "", "∀b"]
  for n in [0:4] do
    let (xs, b, ns, ts) := (words.extract 0 n, bytes.extract 0 n, nats.extract 0 n, texts.extract 0 n)
    out := out ++ #[say "Rows.Bang.last" #[toJson xs] (Rows.Bang.last xs), say "Making.Bang.last" #[toJson ts] (Making.Bang.last ts), say "Making.Bang.head" #[toJson ts] (Making.Bang.head ts.toList),
      say "Making.Bang.rest" #[toJson ns] (Making.Bang.rest ns.toList), say "Making.Bang.never" #[toJson n] (Making.Bang.never n), say "Making.Bang.says" #[toJson n] (Making.Bang.says n),
      say "Making.Bang.inside" #[if n = 0 then .arr #[] else .arr #[toJson ns]] (Making.Bang.inside (if n = 0 then none else some ns.toList)),
      say "Making.Bang.more" #[toJson (n + 2)] (Making.Bang.more (n + 2)), say "Making.Bang.function" #[toJson n, toJson 9] (Making.Bang.function n 9)]
    let grades := ts.toList.map fun t => (⟨n, t⟩ : Making.Bang.Grade)
    let entries := ts.map fun t => (⟨t, [n], 2⟩ : Making.Bang.Entry)
    out := out.push (say "Making.Bang.grade" #[toJson grades] (Making.Bang.grade grades))
    for i in [0:5] do
      let k := toJson i
      out := out ++ #[say "Rows.Bang.at_" #[toJson xs, k] (Rows.Bang.at_ xs (.ofNat i)), say "Rows.Bang.byte" #[toJson b, k] (Rows.Bang.byte b (.ofNat i)), say "Rows.Bang.byteToo" #[toJson b, k] (Rows.Bang.byteToo b (.ofNat i)),
        say "Rows.Bang.sum" #[toJson xs, k] (Rows.Bang.sum xs (.ofNat i)), say "Making.Bang.at_" #[toJson ns, k] (Making.Bang.at_ ns i), say "Making.Bang.name" #[toJson ts, k] (Making.Bang.name ts i),
        say "Making.Bang.nth" #[toJson ns, k] (Making.Bang.nth ns.toList i), say "Making.Bang.set" #[toJson ns, k, toJson 5] (Making.Bang.set ns i 5), say "Making.Bang.entry" #[toJson entries, k] (Making.Bang.entry entries i),
        say "Making.Bang.cell" #[toJson #[ns, #[1]], k, toJson n] (Making.Bang.cell #[ns, #[1]] i n)]
  for i in [0:7] do
    let answer ← try pure (toJson (← Making.Bang.orFail nats i)) catch | .userError e => pure (toJson ["error", e]) | e => throw e
    out := out.push (say "Making.Bang.orFail" #[toJson nats, toJson i] answer)
  return out

/-- The same without the messages, and how many calls had one. -/
def quietly : IO (Array String × Nat) := do
  let (messages, out) ← IO.FS.withIsolatedStreams answers
  return (out, (messages.splitOn "PANIC").length - 1)

end Tests.Bang
