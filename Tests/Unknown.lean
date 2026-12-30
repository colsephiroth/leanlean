import LeanLean.Lint.Named
import Lean.CoreM

/-! Functions that get values that nobody here can describe, like a `Float32` in a list, or a `Task`. They can keep one, hand it on, or let go of it.
`Tests/X86/Unknown.lean` and `Tests/Arm/Unknown.lean` compile them. -/

namespace Tests.Making

/-- The same as for any other list. What's in it only gets moved. -/
def joinFloats (xs ys : List Float32) : List Float32 := xs ++ ys

/-- One of these two goes, and the other one stays. -/
def pick (first : Bool) (a b : Thunk Nat) : Option (Thunk Nat) := if first then some a else some b

/-- Settings with a function in `IO`, something that only gets worked out when somebody asks, and two parts that are easy. -/
structure Settings where
  deep  : Nat
  say   : String → IO Unit
  later : Thunk Nat
  extra : USize
structure Job where
  name  : String
  how   : Settings
  steps : List Nat
/-- It takes the job apart and puts it together again. -/
def Job.add (j : Job) (n : Nat) : Job := { j with steps := n :: j.steps }
/-- Only the name is left, and the rest gets cleaned up. -/
def Job.title (j : Job) : String := j.name

/-- **`CoreM`:** the monad that most of Lean's own compiler is in. Its settings and its state come along as arguments. -/
def nameOr (s : Option String) : Lean.CoreM String := match s with | some s => return s | none => return "nobody"

end Tests.Making
