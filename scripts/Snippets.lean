import Tests.All
import Tests.Trusts
import Tests.X86.Native
import Tests.X86.ProgramCheats

/-! README.md is the design, and it and the files in the folder `Snippets` show a lot of Lean. This finds out if that Lean is what's in the code. It goes through every block that's marked `lean`:

- A definition, a theorem or a command has to stand in the code word for word. Only the attribute in front may be missing, and a theorem or a definition may stop where the proof or the
  body begins. How the lines are broken makes no difference.
- If there's a comment behind it, Lean runs it, and the comment has to be a part of what Lean says. So a comment in those blocks is only for that.
- After each block there has to be a line with the math and one with the English.

It compares texts, so it isn't a proof. What stands around the blocks is for people to check.

`lake build` doesn't do any of this. `check.py test` does, if something in here or in those files has changed since the last time. To do it by hand after `lake build`:

    printf 'import Snippets\nrun_cmd Snippets.check' | lake env lean --stdin
-/

namespace Snippets
open Lean Elab Command

/-- A command from a text: the first line isn't indented, and the rest is. -/
structure Item where
  text    : String
  comment : String := ""
  /-- The namespace that it stands in. -/
  inside  : String := ""

/-- One space between words, and none around them. -/
def tidy (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· ≠ ""))

-- With a `-/` too many, `depth` just stays at 0.
set_option linter.panic false in
/-- The text without its `/- … -/`. -/
def noComments (s : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  for part in s.splitOn "/-", i in 0...* do
    if 0 < i then depth := depth + 1
    for piece in part.splitOn "-/", j in 0...* do
      if 0 < j then depth := depth - 1
      if depth = 0 then out := out ++ piece
  return out

/-- Cut a text into its commands. -/
def items (s : String) : Array Item := Id.run do
  let mut out : Array Item := #[]
  let mut inside : List String := []
  for line in (noComments s).splitOn "\n" do
    let (code, comment) := match line.splitOn "--" with
      | code :: c :: cs => if code = "" || code.endsWith " " then (code, "--".intercalate (c :: cs)) else (line, "")
      | _ => (line, "")
    let words := tidy code
    -- An attribute on a line of its own belongs to what comes after it.
    let open_ := out.back?.any fun i => i.text.startsWith "@[" && i.text.endsWith "]"
    if words = "" || code.startsWith " " || code.startsWith "termination_by" || code.startsWith "decreasing_by" || open_ then
      if let some last := out.back? then
        out := out.pop.push { last with text := tidy (last.text ++ " " ++ words), comment := tidy (last.comment ++ " " ++ comment) }
    else
      if let some name := words.dropPrefix? "namespace " then inside := inside ++ name.copy.splitOn "."
      if let some name := words.dropPrefix? "end " then
        let name := name.copy.splitOn "."
        if name.isSuffixOf inside then inside := inside.take (inside.length - name.length)
      out := out.push { text := words.replace "_root_.LeanLean." "", comment := tidy comment, inside := ".".intercalate inside }
  return out

/-- The ways to write a command: `def A.b …` is also `def b …` in the namespace `A`. -/
def ways (text : String) : List (String × String) := Id.run do
  let words := text.splitOn " "
  let some k := words.findIdx? (["def", "theorem", "structure", "abbrev", "inductive", "class"].contains ·) | return [("", text)]
  let name := (words[k + 1]?.getD "").splitOn "."
  return (List.range name.length).map fun n =>
    (".".intercalate (name.takeAtMost n), " ".intercalate (words.takeAtMost (k + 1) ++ [".".intercalate (name.dropAtMost n)] ++ words.dropAtMost (k + 2)))

/-- Is that what the code says here? -/
def Item.says (code : Item) (inside text : String) : Bool :=
  let bare := if code.text.startsWith "@[" then "] ".intercalate ((code.text.splitOn "] ").dropAtMost 1) else code.text
  -- Nothing may be missing at the end of these.
  let whole := ["structure ", "class ", "inductive "].any (text.startsWith ·)
  (inside = "" || code.inside = inside || code.inside.endsWith ("." ++ inside)) &&
    [code.text, bare].any fun t => t = text || !whole && (t.startsWith (text ++ " :=") || t.startsWith (text ++ " where"))

/-- A command from a text. -/
def command (text : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok c => return c
  | .error e => throwError "Lean can't read this:\n{text}\n{e}"

/-- What Lean says to a command, without the names of our namespaces for tests. -/
def answer (text : String) : CommandElabM String := do
  let command ← command text
  let before ← get
  -- With its own text as the file, so that Lean finds the piece that a message is about.
  let said ← withReader ({ · with fileMap := text.toFileMap }) (Tactic.GuardMsgs.runAndCollectMessages command)
  set before
  let said ← said.toList.mapM fun m => do return (if m.severity matches .error then "error: " else "") ++ (← m.data.toString)
  return tidy ((" ".intercalate said).replace "Tests." "")

/-- Every file that shows Lean: README.md, and those in the folder `Snippets`. -/
def shown : IO (Array System.FilePath) := do
  let folder : System.FilePath := "Snippets"
  let files ← if ← folder.isDir then folder.readDir else pure #[]
  return #[("README.md" : System.FilePath)] ++ ((files.map (·.path)).filter (·.extension == some "md")).qsort (·.toString < ·.toString)

/-- Go over all of it, with this folder as the repository. Whatever isn't right is an error. -/
def check : CommandElabM Unit := do
  -- Lake tells Lean which package a file is from, and the warnings about made-up answers go by that. Nobody says it for the few words that start this, so they count as part of this file here.
  let env ← getEnv
  setEnv (env.setModulePackage ((env.getModuleIdxFor? ``answer).bind env.getModulePackageByIdx?))
  -- What the blocks take for granted. The options are the ones that lakefile.toml sets for the build.
  for text in ["set_option autoImplicit false", "set_option linter.panic.strict true", "open LeanLean LeanLean.X86 Tests", "variable {bits : Nat}"] do elabCommand (← command text)
  let mut code : Array Item := #[]
  for file in (← getEnv).header.moduleNames do
    if [`LeanLean, `Tests].contains file.getRoot then code := code ++ items (← IO.FS.readFile (modToFilePath "." file "lean"))
  -- The demo isn't built here. It has a check of its own, `DemoChecks.lean`.
  for file in ← System.FilePath.readDir "Demo" do
    if file.path.extension == some "lean" then code := code ++ items (← IO.FS.readFile file.path)
  let mut seen := 0
  for file in (← shown) do
    for part in ((← IO.FS.readFile file).splitOn "\n```lean\n").dropAtMost 1 do
      let block :: rest := part.splitOn "\n```\n" | continue   -- there's always a first part
      for item in items block do
        seen := seen + 1
        if item.comment = "" then
          unless (ways item.text).any fun (inside, text) => code.any (·.says inside text) do
            logError m!"{file} shows this, and the code doesn't have it, or not like this:\n{item.text}"
        else
          let said ← answer item.text
          unless said.contains item.comment do
            logError m!"{file} shows this:\n{item.text}\nand says that Lean answers:\n{item.comment}\nbut Lean answers:\n{said}"
      unless ("\n```\n".intercalate rest).startsWith "\n- **Math:** " && ((rest.headD "").splitOn "\n").any (·.startsWith "- **English:** ") do
        logError m!"In {file} there's no math or no English under this:\n{block}"
  if seen < 50 then logError m!"There are only {seen} pieces of Lean in all, so this check isn't looking in the right place."
  unless ← MonadLog.hasErrors do logInfo m!"All {seen} pieces of Lean are what's in the code, and Lean says what they say it does."

end Snippets
