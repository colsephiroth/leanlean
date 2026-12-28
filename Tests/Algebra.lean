import Tests.Making
import Init.Grind

/-! One whole part of Lean itself: the algebra behind `grind`. `Lean.Grind.CommRing.Expr.toPoly` takes a formula like (x + y)³ − 2x, multiplies it out and puts it in order. That's 36 functions, and
it's Lean's own code, as it is. `X86/Algebra.lean` and `Arm/Algebra.lean` compile it.

This file has a few small functions that need some of the same, and formulas to try it on. -/

namespace Tests.Making
open Values

/-- A function that calls itself twice, and then one whose stack could depend on what comes of that. -/
def flattened (t : Tree UInt64) : List UInt64 := match t with | .leaf => [] | .node l x r => flattened l ++ x :: flattened r
/-- Going through a tree takes stack for every level, and here that happens again and again in a loop. So it looks how much is left. -/
def build (xs : List UInt64) (t : Tree UInt64) : Tree UInt64 := match xs with | [] => t | x :: xs => build xs (insert t x)
/-- **Math:** nᵏ -/
def raised (n : Int) (k : Nat) : Int := n ^ k

end Tests.Making

namespace Tests.Algebra
open Lean.Grind.CommRing

/-! The formulas and the answers, in brackets: which constructor it is, and then what's in it. -/

def sayFormula : Expr → String
  | .num k => s!"[0,{k}]"
  | .natCast k => s!"[1,{k}]"
  | .intCast k => s!"[2,{k}]"
  | .var i => s!"[3,{i}]"
  | .neg a => s!"[4,{sayFormula a}]"
  | .add a b => s!"[5,{sayFormula a},{sayFormula b}]"
  | .sub a b => s!"[6,{sayFormula a},{sayFormula b}]"
  | .mul a b => s!"[7,{sayFormula a},{sayFormula b}]"
  | .pow a k => s!"[8,{sayFormula a},{k}]"
def sayMon : Mon → String
  | .unit => "[0]"
  | .mult p m => s!"[1,[0,{p.x},{p.k}],{sayMon m}]"
def sayPoly : Poly → String
  | .num k => s!"[0,{k}]"
  | .add k m p => s!"[1,{k},{sayMon m},{sayPoly p}]"

/-- A number, now and then a big one or one right where it stops to fit in a register. -/
def someInt : IO Int := do
  let n ← match ← IO.rand 0 11 with
    | 0 => IO.rand 0 (2 ^ 200)
    | 1 => IO.rand (2 ^ 31 - 2) (2 ^ 31 + 1)
    | _ => IO.rand 0 9
  return if (← IO.rand 0 1) = 0 then - (n : Int) else n

/-- A random formula with up to four variables. With each step into it, `size` gets smaller. -/
def someFormula (size : Nat) : IO Expr := do
  match size with
  | 0 => match ← IO.rand 0 7 with
    | 0 => return .num (← someInt)
    | 1 => return .natCast (← someInt).natAbs
    | 2 => return .intCast (← someInt)
    | _ => return .var (← IO.rand 0 3)
  | size + 1 => match ← IO.rand 0 9 with
    | 0 => return .neg (← someFormula size)
    | 1 | 2 => return .add (← someFormula size) (← someFormula size)
    | 3 | 4 => return .sub (← someFormula size) (← someFormula size)
    | 5 | 6 => return .mul (← someFormula size) (← someFormula size)
    | 7 => return .pow (← someFormula size) (← IO.rand 0 3)
    | _ => someFormula size

/-- (x + y + z)⁸, something that comes out as 0, and many random ones. -/
def formulas : IO (List Expr) := do
  let x : Expr := .var 0
  let y : Expr := .var 1
  let first : List Expr := [.pow (.add (.add x y) (.var 2)) 8, .sub (.mul (.add x y) (.sub x y)) (.sub (.pow x 2) (.pow y 2))]
  return first ++ (← (List.range 400).mapM fun i => someFormula (1 + i % 4))

end Tests.Algebra
