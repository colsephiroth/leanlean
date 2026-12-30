import Explorer.Make
import Explorer.Tests.Wrong

/-! Does the explorer find what's wrong in `Wrong.lean`? If one of these stops showing up, the build stops. -/

namespace Explorer.Tests
open Lean Elab Command

/-- Say all that the explorer finds about one item. -/
def look (n : Name) : CommandElabM Unit := do
  let files ← IO.mkRef {}
  let env ← getEnv
  let n := `Explorer.Tests.Wrong ++ n
  let ours (c : Name) : Bool := (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i]? == some `Explorer.Tests.Wrong
  let i ← liftTermElabM <| itemOf files "." ours #[] n
  let problems := (← liftTermElabM <| problemsOf [] i) ++ (← tryAll files "." i).2
  let lines := problems.toList.map fun p => s!"{if p.weight == .wrong then "wrong" else "missing"}: {p.text}"
  logInfo (if lines.isEmpty then "All of it fits." else "\n".intercalate lines)

/-- info: All of it fits. -/
#guard_msgs in
run_cmd look `twice

/-- info: missing: The way `else` has no words. Lean says: a - b -/
#guard_msgs in
run_cmd look `apart

/-- info: wrong: There's no way `a ≤ b` any more. These have no words yet: `a < b`
missing: The way `a < b` has no words. Lean says: b -/
#guard_msgs in
run_cmd look `larger

/-- info: missing: It has no words at all. -/
#guard_msgs in
run_cmd look `noWords

/-- info: missing: It doesn't say in plain words what it is: a paragraph that begins with "**English:**".
missing: It has no math: a paragraph that begins with "**Math:**".
missing: It doesn't say what it's for: "**Goal:**" says how the goal needs it, and "**Extra:**" what it's for if the goal doesn't. -/
#guard_msgs in
run_cmd look `fewWords

/-- info: wrong: There's no step `small` any more. These have no words yet: `¬a < b`
missing: `a < b` has no reason: a line with "Why:" says what makes it true.
missing: The step `¬a < b` has no words. Lean says: (if a < b then b - a else a - b) = if b < a then a - b else b - a -/
#guard_msgs in
run_cmd look `apart_comm

/-- info: missing: The condition `positive` has no words. Lean says: 0 < n
wrong: This example doesn't hold: example : 3 < twice 3 := twice_larger 3 (by decide) example : 0 < twice 0 := by decide
Lean says: Tactic `decide` proved that the proposition
  0 < twice 0
is false
wrong: Lean takes this, and it should be refused: example : 3 < twice 3 := by decide -/
#guard_msgs in
run_cmd look `twice_larger

/-- info: wrong: The words say `twice_is_double`, and nothing has that name. -/
#guard_msgs in
run_cmd look `twice_eq

/-- info: wrong: There's no step `third` any more. These have no words yet: `added`
missing: The step `added` has no words. Lean says: 0 ≤ a -/
#guard_msgs in
run_cmd look `apart_le

/-- info: missing: The step `apart_le / ¬a < b` has no words. Lean says: (if a < b then b - a else a - b) ≤ a + b
wrong: The proof doesn't go by `twice_eq` any more. -/
#guard_msgs in
run_cmd look `apart_self

/-- info: `apart a b ≤ a + b` is |a − b| ≤ a + b
So the two numbers don't have to be different. -/
#guard_msgs in
run_cmd do
  let some doc ← findDocString? (← getEnv) ``Explorer.Tests.Wrong.apart_self | return
  let some p := (Words.read doc).part? "Proof" | return
  logInfo s!"`{p.entries[0]!.code}` is {p.entries[0]!.math}\n{p.last}"

/-! And does it notice when something in `explained.txt` changes? -/

/-- What's kept about one item, and what the explorer says if it was kept that way and `change` happened since. -/
def keep (n : Name) (change : String → String) (now : Read → Read := id) : CommandElabM Unit := do
  let files ← IO.mkRef {}
  let env ← getEnv
  let ours (c : Name) : Bool := (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i]? == some `Explorer.Tests.Wrong
  let i ← liftTermElabM <| itemOf files "." ours #[] (`Explorer.Tests.Wrong ++ n)
  let e := Read.of { item := i, problems := ← liftTermElabM <| problemsOf [] i, tried := #[] }
  let lines := compare (change (textOf #[e])) #[now e]
  logInfo (if lines.isEmpty then "Nothing changed." else "\n".intercalate lines.toList)

/-- info: Nothing changed. -/
#guard_msgs in
run_cmd keep `twice id

/-- info: explained.txt: Explorer.Tests.Wrong.twice says something else now, and its words are the same as before. It said: def twice (n : Nat) : Nat := n * 2 -- Now it says: def twice (n : Nat) : Nat := n + n -- Read the words again. If they still fit, `--keep` it. -/
#guard_msgs in
run_cmd keep `twice (·.replace "n + n" "n * 2")

/-- info: explained.txt: Explorer.Tests.Wrong.twice had all its words, and now some are missing.
A step has no words. -/
#guard_msgs in
run_cmd keep `twice id fun e => { e with missing := #["A step has no words."] }

-- Two conditions with the same name. Each one is still there, so only the rest of the file is old.
/-- info: explained.txt isn't up to date. `--keep` brings it there, and then the pull request shows what changed. -/
#guard_msgs in
run_cmd keep `twice (· ++ "\nit / inst | 1 | A\nit / inst | 1 | B\nold | 1 | C") fun e => { e with kept := e.kept ++ #[⟨"it / inst", "A", "1"⟩, ⟨"it / inst", "B", "1"⟩] }

end Explorer.Tests
