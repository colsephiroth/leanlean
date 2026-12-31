import Tests.Values
import LeanLean.Compiler.Making

/-! Functions on values that have a `UInt16`, a `UInt32` or a `Char` next to other things. They look at such a number, make a value with one in it, and hand it on. `Tests/X86/SmallWords.lean` and
`Tests/Arm/SmallWords.lean` compile them.

Our chips load and store one byte or eight. So the code goes through these numbers byte by byte, and each byte has to end up in its own place. The functions add with factors, so two parts in each other's place give
another answer, and `Making.lean` has the same for new values. -/

namespace Tests.Values

/-! ## Functions that only look -/

/-- One of each size, in an order that's a different one in memory. There it's the name, then `big`, then `letter` and `half` with four boxes each, then `few` with two, and `on` with one. -/
structure Key where
  on     : Bool
  few    : UInt16
  letter : Char
  name   : String
  half   : UInt32
  big    : UInt64

def Key.sum (k : @& Key) : UInt64 :=
  ((k.big.wrappingAdd (.wrappingMul 3 k.few.toUInt64)).wrappingAdd (.wrappingMul 5 k.half.toUInt64)).wrappingAdd (.wrappingMul 7 k.letter.val.toUInt64)
def Key.isStop (k : @& Key) : Bool := k.letter == '.' || k.letter == '…'
def Key.which (k : @& Key) : Char := if k.on then k.letter else 'x'
def Key.less (k l : @& Key) : Bool := k.few < l.few || k.half < l.half
def Key.high (k : @& Key) : UInt16 := (k.half >>> 16).toUInt16

/-- Text, one letter after the other, with the place of each one. -/
inductive Marks where
  | done
  | letter (c : Char) (at_ : UInt32) (rest : Marks)
  | gap (width : UInt16) (rest : Marks)

/-- How many times does this letter come up? -/
def Marks.count (c : Char) (n : UInt64) : (ms : @& Marks) → UInt64
  | .done => n
  | .letter d _ rest => rest.count c (if d == c then n.wrappingAdd 1 else n)
  | .gap _ rest => rest.count c n
def Marks.width (n : UInt64) : (ms : @& Marks) → UInt64
  | .done => n
  | .letter _ at_ rest => rest.width (n ^^^ at_.toUInt64)
  | .gap w rest => rest.width (n.wrappingAdd w.toUInt64)

/-- With only numbers in it, so its cell links to nothing. `Tests/X86/SmallCheats.lean` has code that cheats with it. -/
structure Small where
  half : UInt32
  on   : Bool

def Small.orElse (s : @& Small) (other : UInt64) : UInt64 := if s.on then other else s.half.toUInt64

end Tests.Values

namespace Tests.Making

/-! ## Functions that make values -/

structure Dot where
  x    : UInt32
  y    : UInt32
  tags : List Nat

def Dot.both (p : Dot) : List UInt32 := [p.x, p.y]
def corner (x : UInt32) : Dot := ⟨x, x, []⟩
def Dot.turned (p : Dot) : Dot := { p with x := p.y, y := p.x }

/-- It has a `Nat` in it, and that's a link. -/
structure Stroke where
  letter : Char
  times  : UInt16
  shift  : Bool
  count  : Nat
  color  : UInt32

def stroke (c : Char) (times : UInt16) (color : UInt32) : Stroke := { letter := c, times, shift := c == 'A', count := 0, color }
def Stroke.again (s : Stroke) : Stroke := { s with times := s.times.wrappingAdd 1, count := s.count + 1 }
def Stroke.as (s : Stroke) (c : Char) : Stroke := { s with letter := c }
/-- The old one stays, so the new one needs a cell of its own. -/
def Stroke.beside (s : Stroke) (color : UInt32) : List Stroke := [s, { s with color }]
def Stroke.apart (s : Stroke) : Char × UInt16 × UInt32 := (s.letter, s.times, s.color)
def letters (ss : List Stroke) : List Char := match ss with | [] => [] | s :: ss => s.letter :: letters ss
/-- Everything in it is a default. -/
def noStroke (more : List Nat) : Stroke × List Nat := ({ letter := default, times := default, shift := default, count := default, color := default }, more)

end Tests.Making
