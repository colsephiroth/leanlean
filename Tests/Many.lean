import LeanLean.Runtime.Alloc.New
import LeanLean.Lint.Named

/-! Functions with many arguments, and functions that have to remember a lot. The rules for calls put six numbers in registers on x86-64 and eight on Arm, and the others go on the stack. `Tests/X86/Many.lean` and
`Tests/Arm/Many.lean` compile them.

A wrong answer should show which number went astray. So they all count differently. -/

namespace Tests.Many
open LeanLean

/-- One more than fits on x86-64. -/
@[noinline] def weighSeven (a b c d e f g : UInt64) : UInt64 :=
  a.wrappingAdd (.wrappingMul 3 b) |>.wrappingAdd (.wrappingMul 5 c) |>.wrappingAdd (.wrappingMul 7 d) |>.wrappingAdd (.wrappingMul 11 e) |>.wrappingAdd (.wrappingMul 13 f) |>.wrappingAdd (.wrappingMul 17 g)

/-- One more than fits on Arm. -/
@[noinline] def weighNine (a b c d e f g h i : UInt64) : UInt64 :=
  (weighSeven a b c d e f g).wrappingAdd (.wrappingMul 19 h) |>.wrappingAdd (.wrappingMul 23 i)

/-- As many as any function in Lean itself has. -/
@[noinline] def weighMost (a b c d e f g h i j k l m n o p q r s t u : UInt64) : UInt64 :=
  (weighSeven a b c d e f g).wrappingAdd (.wrappingMul 29 (weighSeven h i j k l m n)) |>.wrappingAdd (.wrappingMul 31 (weighSeven o p q r s t u))

/-- `with_many f n := v`: a function with so many numbers, `x0`, `x1` and so on. Nobody wants to write them all down. -/
macro "with_many " f:ident n:num " := " v:term : command => do
  let xs := (Array.range n.getNat).map fun i => Lean.mkIdent (.mkSimple s!"x{i}")
  `(def $f ($xs* : UInt64) : UInt64 := $v)

-- That's how many there can be.
set_option linter.unusedVariables false in
with_many lastOfMany 128 := .wrappingSub (.wrappingMul 3 x127) x64 ^^^ x0

/-- It hands its own numbers on, in another order, and some numbers that it has to work out first. -/
def handsOn (a b c d e f g h i : UInt64) : UInt64 :=
  (weighNine i h g f e d c b a).wrappingSub (weighMost a a b (a.wrappingAdd b) c 7 (c ^^^ d) d e e f (f >>> 3) g g h h i i 0 (a.wrappingMul i) b)

/-- A loop where every number goes somewhere else each time around. -/
def goRound (a b c d e f g h i j : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then weighNine a b c d e f g h (i ^^^ j) else goRound b a d (c.wrappingAdd e) (f ^^^ a) g h j i (.wrappingMul 3 e) (n - 1)

/-- One where most of them stay where they are. -/
def mostStay (a b c d e f g h i : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then weighNine a b c d e f g h i else mostStay a (b.wrappingAdd h) c d e f g (i.wrappingAdd 1) i (n - 1)

/-- It calls itself, and has something left to do after that. So all of its numbers have to be there still. -/
def goesDown (a b c d e f g h : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then weighSeven a b c d e f (g ^^^ h) else
    let x := goesDown b c d e f g h a (n - 1)
    (goesDown h (x.wrappingAdd b) a c g e d f (n / 2)).wrappingAdd (.wrappingMul x h) ^^^ g.wrappingSub a
termination_by n

set_option linter.panic false in
/-- Six numbers fit in registers, but there's hardly any room left to work this out. -/
def busy (a b c d e f : UInt64) : UInt64 := a / b.wrappingAdd (c.wrappingMul d) |>.wrappingAdd (e % f.wrappingAdd 1)

@[noinline] def mixed (a b : UInt64) : UInt64 := (.wrappingMul 31 a : UInt64).wrappingAdd b ^^^ (a >>> 7)

/-- Only two numbers come in, but at the end it needs ten that it worked out on the way. -/
def remembers (a b : UInt64) : UInt64 :=
  let c := mixed a b; let d := mixed b c; let e := mixed c d; let f := mixed d e; let g := mixed e f
  let h := mixed f g; let i := mixed g h; let j := mixed h i; let k := mixed i j; let l := mixed j k
  weighNine c d e f g h i j (k ^^^ l)

/-- The same in a loop, and what it has to remember depends on the numbers. -/
def remembersSome (a b c d e : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then weighSeven a b c d e a b else
    let f := mixed a b; let g := mixed c d; let h := mixed e f; let i := mixed g h
    if f < g then
      let j := mixed i a; let k := mixed j b
      remembersSome (f.wrappingAdd k) g (h ^^^ i) j (k.wrappingMul c) (n - 1)
    else remembersSome g f e (i.wrappingAdd h) (d ^^^ b) (n - 1)

/-- For this one there's C. -/
@[noinline] def inC (a b c d e f g h i j : UInt64) : UInt64 := weighSeven a b c d e f g ^^^ .wrappingSub (.wrappingMul h i) j
/-- What it needs after a call to C has to be there still, wherever it was. -/
def usesC (a b c d e f g h : UInt64) : UInt64 :=
  let x := inC a b c d e f g h (a ^^^ c) 9
  weighNine a b c d e f g h (inC x h g f e d c b a x)

/-- Four blocks are eight numbers, and it looks into all of them. -/
def fourBytes (a b c d : @& Buf) (i : Nat) : UInt64 :=
  let at_ (x : @& Buf) : UInt64 := if h : i < x.size then x[i].toUInt64 else 1000
  weighSeven (at_ a) (at_ b) (at_ c) (at_ d) (.ofNatWrapping i) 0 1

end Tests.Many
