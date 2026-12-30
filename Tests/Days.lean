import LeanLean.Lint.Named

/-! Functions that make values and work with a type that's only a choice between names, or with a structure that has a `Bool` in it. `Tests/X86/Days.lean` and `Tests/Arm/Days.lean` compile them. -/

namespace Tests.Making

/-- A program only has the number of a day, from 0 to 6. -/
inductive Day where
  | mon | tue | wed | thu | fri | sat | sun
  deriving DecidableEq

/-- Each name leads to a text of its own. A lot of Lean's own code is like this. -/
def Day.name (d : Day) : String := match d with
  | .mon => "Mon"
  | .tue => "Tue"
  | .wed => "Wed"
  | .thu => "Thu"
  | .fri => "Fri"
  | _ => "weekend"

/-- **Math:** [d : d ∈ ds, d ∈ {sat, sun}] -/
def freeDays (ds : List Day) : List Day := ds.filter fun d => d = .sat ∨ d = .sun
/-- A day that's known from the start, behind one that isn't. -/
def orFriday (d : Day) (free : Bool) : List Day := if free then [d] else [d, .fri]

structure Task where
  day  : Day
  done : Bool
  what : String
/-- Something new to do. The day and the `Bool` each take one box in the cell. -/
def newTask (d : Day) (s : String) : Task := ⟨d, false, s⟩
/-- The first one takes what's done and what isn't, and changes it. The second one looks at both. -/
def Task.turn (t : Task) : Task := { t with done := !t.done }
def Task.late (t : Task) (d : Day) : Option String := if t.done ∨ t.day ≠ d then none else some t.what

/-- Another name for a type is the same type. -/
def Mark := Day × Bool
def Mark.day (m : Mark) : List Day := [m.1]

end Tests.Making
