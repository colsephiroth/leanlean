import LeanLean

/-! Values with many answers in them, like the settings of a program. To change one part, the compiler copies all the others from one cell to the next. `X86/Settings.lean` and `Arm/Settings.lean` compile these. -/

namespace Tests.Settings

/-- With `deriving BEq`, Lean compares the numbers of the two names. Nobody has said in Lean yet that this is the same as `=`. -/
inductive Mode where
  | off | low | middle | high | full | most | auto
  deriving BEq

/-- One answer in a structure of its own. In memory that's only the answer. -/
structure Asked where
  on : Bool

/-- As many answers as in Lean's own `Meta.Config`, and a bit more. -/
structure Many where
  depth : Nat
  names : List Nat
  (a b c d e f g h i j k l m n o p q : Bool)

/-- Some of each kind. -/
structure Few where
  depth : Nat
  mode  : Mode
  asked : Asked
  loud  : Bool
  key   : UInt64
  names : List Nat

/-- Only two answers, and nothing else. -/
structure Both where
  asked : Asked
  loud  : Bool

/-- Two kinds, and only one of them has the answers. -/
inductive Rule where
  | never (times : Nat)
  | sometimes (times : Nat) (a b c d e f g h i j k l : Bool)

/-! ## Copy it, with one part changed -/

def deeper (s : Many) : Many := { s with depth := s.depth + 1 }
def noNames (s : Many) : Many := { s with names := [] }
/-- Two of them change places, and one turns around. -/
def turned (s : Many) : Many := { s with a := s.q, q := s.a, i := !s.i }

def ask (s : Few) : Few := { s with asked := ⟨!s.asked.on⟩, loud := s.asked.on }
def withKey (s : Few) (key : UInt64) (asked : Asked) : Few := { s with key, asked }
/-- If it's that one already, nothing gets copied. Lean's own `withReducible` does the same. -/
def inMode (s : Few) (mode : Mode) : Few := if s.mode == mode then s else { s with mode }
def switchOff (s : Few) : Few := if s.mode != .off then { s with mode := .off } else s

/-- With nobody else around, it's the same cell too. -/
def swapped (b : Both) : Both := ⟨⟨b.loud⟩, b.asked.on⟩

def later (r : Rule) : Rule := match r with
  | .never n => .never n
  | .sometimes n a b c d e f g h i j k l => .sometimes (n + 1) a b c d e f g h i j k l

/-! ## Make one, and look into it -/

def fresh (asked : Asked) (loud : Bool) (names : List Nat) : Few := ⟨1, .auto, asked, loud, 7, names⟩
def answers (s : Few) : List Asked := [s.asked, ⟨s.loud⟩, ⟨s.asked.on && s.loud⟩]
def which (s : Many) : List Nat := if s.a then s.names else if s.q then [] else [s.depth]

end Tests.Settings
