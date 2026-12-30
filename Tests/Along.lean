import Tests.Values
import LeanLean.Compiler.Making

/-! Functions on values with a `USize` or a `Float` in them. They look at such a number, make a value with one in it, and hand it on. `Tests/X86/Along.lean` and `Tests/Arm/Along.lean` compile them.

What matters here is where such a number is, and Lean's own compiler has a rule for that. If ours had another one, these functions would give the wrong number, and nobody would notice. -/

namespace Tests.Values

/-! ## Functions that only look -/

/-- Every size that there is, in an order that's a different one in memory. There, both `USize` come first, right behind the name. Then `x`, `weight` and `y`, in the order that they're written in, and then the small ones. -/
structure Mixed where
  bright : Bool
  x      : UInt64
  weight : Float
  name   : String
  room   : USize
  half   : UInt32
  y      : UInt64
  more   : USize

def Mixed.sum (m : @& Mixed) : UInt64 :=
  ((m.x.wrappingAdd (.wrappingMul 3 m.y)).wrappingAdd (.wrappingMul 5 m.room.toUInt64)).wrappingAdd (.wrappingMul 7 m.more.toUInt64)
/-- There are many ways to write down "not a number", and a cell can have any of them. Lean gives the same answer for each. -/
def Mixed.bits (m : @& Mixed) : UInt64 := m.weight.toBits
def Mixed.pick (m : @& Mixed) : USize := if m.bright then m.room else m.more
def Mixed.heavy (m : @& Mixed) : Float := if m.bright then m.weight else 2.5

/-- Lean writes down a default in its own way, and that's a 0 too. -/
def roomOr (xs : @& List Mixed) (big : Bool) : USize := match xs with | [] => if big then 70000 else default | m :: _ => m.room

/-! In a list, such a number has a cell of its own. -/

def firstRoom (xs : @& List USize) (y : USize) : USize := match xs with | [] => y | x :: _ => x
def firstWeight (xs : @& List Float) (y : Float) : Float := match xs with | [] => y | x :: _ => x
def secondBits (xs : @& List Float) : UInt64 := match xs with | _ :: x :: _ => x.toBits | _ => 9

end Tests.Values

namespace Tests.Making

/-! ## Functions that make values -/

/-- It has a `Nat` in it too, and that's a link. -/
structure Reading where
  value : Float
  count : Nat
  place : USize
  warm  : Bool
  size  : UInt64

/-- Only one part is another one, and all of the rest gets copied, or stays where it is. -/
def Reading.next (r : Reading) : Reading := { r with count := r.count + 1 }
def Reading.moved (r : Reading) (place : USize) : Reading := { r with place, warm := true }
def Reading.weighed (r : Reading) (value : Float) : Reading := { r with value }
/-- Out of the cell and into cells of their own, next to numbers from the program. -/
def Reading.apart (r : Reading) : List Float × List USize := ([r.value, 0.5], [r.place, 7])
/-- The other way around. -/
def reading (xs : List Float) (place : USize) : Option Reading :=
  match xs with
  | [] => none
  | value :: _ => some { value, count := 0, place, warm := false, size := value.toBits }
/-- Everything in it is a default. -/
def noReading (more : List Nat) : Reading × List Nat := ({ value := default, count := default, place := default, warm := default, size := default }, more)
def places (rs : List Reading) : List USize := match rs with | [] => [] | r :: rs => r.place :: places rs
def lastPlace (xs : List USize) (y : USize) : USize := match xs with | [] => y | x :: xs => lastPlace xs x
def lastValue (xs : List Float) (y : Float) : Float := match xs with | [] => y | x :: xs => lastValue xs x

end Tests.Making
