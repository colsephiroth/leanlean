import LeanLean
import Tests.PanicElsewhere

/-! The warning for functions that quietly use a default. `#underlines "a" "b" in` stops the build unless `a` and `b` are exactly what gets a yellow line, from top to bottom. With nothing in
front of `in`, there may be no warning at all.

The warning is off here for everything else, or the build would show all of them again. -/

-- Our own code is in the strict mode, and here it's about the warnings.
set_option linter.panic.strict false

namespace Tests
open Lean Elab Command LeanLean

namespace Panic

set_option linter.panic false

elab tk:"#underlines" want:(ppSpace str)* " in" ppLine c:command : command => do
  let map ← getFileMap
  let mut found := #[]
  let said ← withScope (fun s => { s with opts := LeanLean.Panic.linter.panic.set s.opts true }) (Tactic.GuardMsgs.runAndCollectMessages c)
  for m in said.toList do
    if m.severity matches .error || m.data.hasTag (· == `linter.panic) then
      found := found.push (map.ofPosition m.pos, String.Pos.Raw.extract map.source (map.ofPosition m.pos) (map.ofPosition (m.endPos.getD m.pos)))
  let texts := (found.qsort (·.1 < ·.1)).map (·.2)
  unless texts = want.map (·.getString) do logErrorAt tk m!"This is what's underlined: {texts}"

/-! ## Which functions, and where -/

#underlines "xs[i]!" in
def third (xs : Array UInt64) (i : Nat) : UInt64 := xs[i]!

#underlines "xs[xs[i]!]!" "xs[i]!" in
def inside (xs : Array Nat) (i : Nat) : Nat := xs[xs[i]!]!

#underlines "head!" "List.getLast!" "get!" "toNat!" in
def names (xs : List Nat) (x : Option Nat) (s : String) : Nat := xs.head! + List.getLast! xs + x.get! + s.toNat!

#underlines "unreachable!" in
def never (n : Nat) : Nat := match n with | 0 => 1 | _ => unreachable!

#underlines "panic!" in
def says (n : Nat) : Nat := if n = 0 then panic! "no" else n

#underlines "assert!" "xs[i]!" in
def loop (xs : Array Nat) (n : Nat) : Nat := Id.run do
  assert! n > 0
  let mut s := 0
  for i in [0:n] do s := s + xs[i]!
  return s

/-! These never get to `panicCore` in Lean's logic. For the first five, only the C code behind them says that something was missing, and the last two never say it. -/

#underlines "set!" "set!" "get!" "get!" "String.Pos.Raw.get!" in
def inC (xs : Array Nat) (b : ByteArray) (f : FloatArray) (s : String) : Array Nat × ByteArray × UInt8 × Float × Char :=
  (xs.set! 0 1, b.set! 0 1, b.get! 0, f.get! 0, String.Pos.Raw.get! s 0)

#underlines "get!" "get!" in
def neverSaid (xs : Subarray Nat) (b : ByteSlice) : Nat × UInt8 := (xs.get! 0, b.get! 0)

/-! For a type that isn't known yet, and for a type that comes with its own `xs[i]!`. -/

#underlines "xs[0]!" in
def any {c v : Type} {ok : c → Nat → Prop} [Inhabited v] [GetElem? c Nat v ok] (xs : c) : v := xs[0]!

#underlines "b[0]!" in
def block (b : @& Buf) : UInt8 := b[0]!

#underlines "xs[0]!" in
partial def goesOn (xs : Array Nat) : Nat := if xs[0]! = 0 then 0 else goesOn xs

#underlines "xs[n]!" in
def getsSmaller (xs : Array Nat) (n : Nat) : Nat := if h : n = 0 then xs[n]! else getsSmaller xs (n / 2)
termination_by n

#underlines "xs[0]!" in
def helper (xs : Array Nat) (n : Nat) : Nat := go n
where go : Nat → Nat | 0 => xs[0]! | n + 1 => go n

/-! ## Values that nobody picked

These have no `!` in their names, and they give a letter that isn't in the text. -/

example : "".front = 'A' ∧ String.Pos.Raw.get "" ⟨5⟩ = 'A' ∧ Char.ofNat 0xD800 = '\x00' ∧ Nat.digitChar 16 = '*' := by decide

#underlines "front" "back" "String.Pos.Raw.get" in
def letters (s : String) (i : String.Pos.Raw) : Char × Char × Char := (s.front, s.back, String.Pos.Raw.get s i)

#underlines "Char.ofNat" "digitChar" in
def fromNumber (n : Nat) : Char × Char := (Char.ofNat n, n.digitChar)

/-! `'a'` is short for `Char.ofNat 97`, and `front?` says if there's nothing. -/

#underlines in
def fineLetters (s : String) : Char × Option Char := ('a', s.front?)

#underlines "letters" in
def callsLetters (s : String) : Char := (letters s 0).1

/-! ## Calls -/

#underlines "third" in
def callsIt (xs : Array UInt64) : UInt64 := third xs 0 ||| third xs 1

#underlines "callsIt" in
def callsThat (xs : Array UInt64) : UInt64 := callsIt xs

#underlines "third" in
def handsItOver (xs : List (Array UInt64)) : List UInt64 := xs.map (third · 0)

#underlines "goesOn" in
def waits (xs : Array Nat) : Nat := goesOn xs

#underlines "Elsewhere.pickTwice" in
def fromElsewhere (xs : Array UInt64) : UInt64 := Elsewhere.pickTwice xs 0 ||| Elsewhere.fine xs 0

structure Pair where
  x : Nat
  y : Nat
  deriving Repr, BEq, Hashable, Inhabited, Ord, DecidableEq

#underlines "#[a.x, b.x][2]!" in
instance add : Add Pair where add a b := ⟨#[a.x, b.x][2]!, 0⟩

/-! There's no name to underline for the `+` here, so it's the name of the function. -/

#underlines "plus" in
def plus (a b : Pair) : Pair := a + b

/-! ## No warning -/

#underlines in
def careful (xs : Array Nat) (i : Nat) (h : 0 < xs.size) : Nat := xs[i]?.getD 0 + xs.getD i 1 + xs.toList.headD 2 + xs[0]

#underlines in
def onlyInProofs (xs : Array Nat) (i : Nat) (h : i < xs.size) : {n : Nat // n = xs[i]!} :=
  have same : xs[i]! = xs[i] := by simp [h]
  ⟨xs[i], same.symm⟩

#underlines in
def claim (xs : Array Nat) : Prop := xs[0]! = 3

#underlines in
theorem claimed (xs : Array Nat) : xs[0]! = xs[0]! := rfl

/-! ## Only our code, or everything

`String.isPrefixOf` has a `!` somewhere inside, for something that can't happen. -/

#underlines in
def starts (s t : String) : Bool := s.isPrefixOf t

#underlines "isPrefixOf" in
set_option linter.panic.everything true in
def startsToo (s t : String) : Bool := s.isPrefixOf t

section
set_option linter.panic.everything true

#underlines "xs[0]!" "isPrefixOf" in
def both (xs : Array String) (t : String) : Bool := xs[0]!.isPrefixOf t

#underlines in
def nothingInThere (xs : Array Nat) (n : Nat) : Array Nat := (xs.push n).map (· + 1)
end

/-! What counts as our code comes from Lake, which knows the package of every file. -/

run_cmd
  let env ← getEnv
  unless [`LeanLean.Buf.set, `Tests.Elsewhere.pick, `Tests.Panic.third].all (LeanLean.Panic.isOurs env) do throwError "These are ours."
  if [`List.map, `Lean.Name.append, `Std.HashMap.insert].any (LeanLean.Panic.isOurs env) then throwError "These aren't ours."

/-! ## Switching it off

A function that it's switched off for counts as settled, so the ones that call it are quiet as well. That also goes if it looks at everything, and for a private one in the same file. -/

#underlines in
set_option linter.panic false in
def settled (xs : Array UInt64) : UInt64 := xs[0]!

set_option linter.panic false in
private def hidden (xs : Array UInt64) : UInt64 := xs[0]!

#underlines in
def callsSettled (xs : Array UInt64) : UInt64 := settled xs ||| hidden xs

#underlines in
set_option linter.panic.everything true in
def callsSettledToo (xs : Array UInt64) : UInt64 := settled xs

/-! But a `!` at the end of a name still says what it says. -/

set_option linter.panic false in
def first! (xs : Array UInt64) : UInt64 := xs[0]!

#underlines "first!" in
def callsFirst (xs : Array UInt64) : UInt64 := first! xs

/-! ## Functions that get compiled

The compiler does what Lean does, so it never says no because of a default. If nobody was warned about the function yet, because it's from a file without this lint or from another package, the warning is at `compile_def`. The code itself doesn't matter here, so nothing keeps it. -/

elab "#forget " c:command : command => do
  let env ← getEnv
  elabCommand c
  setEnv env

#forget #underlines "Elsewhere.pick" in
compile_def Elsewhere.pick

#forget #underlines "Elsewhere.pickTwice" in
compile_def Elsewhere.pickTwice for arm

#forget #underlines in
compile_def Elsewhere.fine

/-! For one in Lean's own library, this looks into the function itself, even though it's trusted where somebody only calls it. -/

#forget #underlines "Nat.digitChar" in
compile_def Nat.digitChar

#forget #underlines in
compile_def Char.isDigit

#forget #underlines "pick" in
open Elsewhere in
compile_def pick for arm

/-! One of ours got its warning where it's written, and that's enough. And here somebody said that it's fine. -/

#forget #underlines in
compile_def third

#forget #underlines in
set_option linter.panic false in
compile_def Elsewhere.pickTwice

end Panic

/-! ## What it says

The first two are the example in `Snippets/Safe.md`. -/

/--
warning: If there's nothing there, `names[day]!` quietly carries on with a default value.
Use `xs[i]`, which asks for a proof that it's there, or `xs[i]?`, which gives back an `Option`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def weekday (names : Array String) (day : Nat) : String := names[day]!

/--
warning: `weekday` can quietly carry on with a default value. It uses `xs[i]!`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def greeting (names : Array String) (day : Nat) : String := "Happy " ++ weekday names day

namespace Panic

/--
warning: If there's no answer, `head!` quietly carries on with a default value.
Use `List.head`, which asks for a proof that it's there, or `List.head?`, which gives back an `Option`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def one (xs : List UInt64) : UInt64 := xs.head!

/--
warning: If there's no such place, `set!` quietly changes nothing.
Use `Array.set`, which asks for a proof that it's there.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def put (xs : Array UInt64) : Array UInt64 := xs.set! 2 0

/--
warning: `unreachable!` doesn't stop the program. It quietly carries on with a default value.
An `Option` or an error would say so. Or prove that it can't happen.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def small (n : UInt64) : UInt64 := if n < 10 then n else unreachable!

/--
warning: `greeting` can quietly carry on with a default value. That happens in `weekday`, which uses `xs[i]!`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def further (names : Array String) : String := greeting names 0

/--
warning: If there's nothing there, `String.front` quietly gives 'A'.
Use `String.front?`, which gives back an `Option`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def initial (name : String) : Char := name.front

/--
warning: `initial` can quietly carry on with a default value. It uses `String.front`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
def initials (first last : String) : String := s!"{initial first}{initial last}"

/--
warning: `Elsewhere.pick` can quietly carry on with a default value. It uses `xs[i]!`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
#forget compile_def Elsewhere.pick

/-- error: `Elsewhere.pick` can quietly carry on with a default value. It uses `xs[i]!`.

Note: `linter.panic.strict` is on, so code with a made-up answer doesn't build. -/
#guard_msgs in
set_option linter.panic.strict true in
#forget compile_def Elsewhere.pick

/-! `warningAsError` is Lean's own way to make it strict, for a file or a whole project. -/

/--
error: `weekday` can quietly carry on with a default value. It uses `xs[i]!`.

Note: This linter can be disabled with `set_option linter.panic false`
-/
#guard_msgs in
set_option warningAsError true in
def strict (names : Array String) : String := weekday names 0

/-! ## Lean's own names

Every function in Lean's library with a `!` at the end of its name gets a warning, apart from these. They're parts of commands and tactics, or they give a real error, wait, or have the `!` for another reason. -/

run_meta
  let env ← getEnv
  let known := ["«term__[_]_!»", "unexpandGetElem!", "Array.reduceGetElem!", "IO.Promise.result!", "Lean.Doc.kw!", "Lean.UnionFind.checkEquiv!", "Lean.UnionFind.find!", "Lean.UnionFind.root!",
    "Lean.UnionFind.union!", "Std.Iter.finitelyManySkips!", "Std.Iter.finitelyManySteps!", "Std.IterM.finitelyManySkips!", "Std.IterM.finitelyManySteps!", "Lean.Parser.Attr.grind!",
    "Lean.Parser.Attr.lia!", "Std.Async.ETask.ofPromise!", "Std.Internal.Parsec.peek!", "Lean.Elab.Tactic.Do.ProofMode.SPred.mkAnd!"]
  let mut warned := 0
  for (f, info) in env.constants.toList do
    unless LeanLean.Panic.hasMark f && LeanLean.Panic.isLeans env f && !isPrivateName f && (info matches .defnInfo _ | .opaqueInfo _) do continue
    if (← LeanLean.Panic.goneOf f).isNone then continue
    if ← (LeanLean.Panic.isMarked { name := f }).run' {} then warned := warned + 1
    else unless known.contains (toString f) do logError m!"There's no warning for {f}."
  if warned < 300 then logError m!"Only {warned} of Lean's functions get a warning, so this test isn't looking in the right place."

end Panic
end Tests
