import LeanLean.Named
import Lean.CoreM

/-! Functions that get values that nobody here can describe, like a number with a decimal point in a list, or a function in `IO`. They can keep one, hand it on, or let go of it.
`Tests/X86/Unknown.lean` and `Tests/Arm/Unknown.lean` compile them. -/

namespace Tests.Unknown

/-- The same as for any other list. What's in it only gets moved. -/
def joinFloats (xs ys : List Float) : List Float := xs ++ ys

/-- One of these two goes, and the other one stays. -/
def pick (first : Bool) (a b : Thunk Nat) : Option (Thunk Nat) := if first then some a else some b

/-- Settings with a function in `IO`, a number that Lean's compiler keeps in a way of its own, and two parts that are easy. -/
structure Settings where
  deep  : Nat
  say   : String → IO Unit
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
def nameOr (n : Option Lean.Name) : Lean.CoreM Lean.Name := match n with | some n => return n | none => return .anonymous

end Tests.Unknown
