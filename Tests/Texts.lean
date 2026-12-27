import Tests.Making

/-! Functions that make and change strings, the way anybody would write them in Lean. `Tests/X86/Texts.lean` and `Tests/Arm/Texts.lean` compile them. -/

namespace Tests.Making

/-! ## One step -/

/-- The same text each time, with letters that take one, two, three and four bytes. -/
def greeting (_ : UInt64) : String := "hi, é ∀ 🎉"
def nothing (_ : UInt64) : String := ""
def together (s t : String) : String := s ++ t
/-- The same string twice, so the first one can't be changed where it is. -/
def repeated (s : String) : String := s ++ s
def shout (s : String) : String := s ++ "!"
def endLine (s : String) : String := s.push '\n'
def numberText (n : Nat) : String := toString n
def wordText (n : UInt64) : String := toString (n / 4)
def hello (name : String) : String := s!"Hello, {name}!"
def answer (s : String) (n : Nat) : String := s!"{s} = {n}\n"

/-! ## Questions -/

def orNobody (s : String) : String := if s = "" then "nobody" else s
def longer (s t : String) : String := if s.length < t.length then t else s
def sameOr (s t : String) : String := if s == t then s else s ++ "/" ++ t

/-! ## Loops -/

/-- Everything in one string, with a line for each. -/
def lines (xs : List String) : String := match xs with
  | [] => ""
  | x :: xs => x ++ "\n" ++ lines xs
def joined (xs : Array String) : String := Id.run do
  let mut s := ""
  for x in xs do s := s ++ x
  return s
/-- Numbers with commas between them. -/
def commas (xs : List Nat) : String := match xs with
  | [] => "."
  | x :: xs => toString x ++ ", " ++ commas xs
def stars (n : Nat) : String := Id.run do
  let mut s := ""
  for _ in [0:n] do s := s.push '*'
  return s

/-! ## Strings in other values -/

def withName (xs : Array String) (s : String) : Array String := xs.push (s ++ ".")
def without (xs : List String) (s : String) : List String := xs.filter (· ≠ s)
def names (n : Nat) : List String := [toString n, "and", toString (n / 2)]

end Tests.Making
