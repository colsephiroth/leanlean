import LeanLean

/-! Functions with more numbers than there are registers for, and they make new values. One register holds on to the memory for those, so here five arguments are enough to fill them all on x86-64. -/

namespace Tests.Making

/-- One list out of eight numbers. Two of the numbers in it are new. -/
def eightNumbers (a b c d e f g h : Nat) : List Nat := [h, a + b, c, d * e, f, g]

/-- Seven texts, one after the other, and the last one goes first. -/
def joinSeven (a b c d e f g : String) : String := g ++ a ++ b ++ c ++ d ++ e ++ f

/-- One from each list in turn. It calls itself, and each time all seven move on by one place. -/
def weave (n : Nat) (a b c d e f g : List Nat) : List Nat := match n with
  | 0 => a
  | n + 1 => match a with
    | [] => b ++ c
    | x :: a => x :: weave n b c d e f g a

/-- It has to remember seven numbers for as long as the list goes on. -/
def keepsMany (a b c d e f g : UInt64) (xs : List UInt64) : List UInt64 :=
  xs.map fun x => ((a ^^^ x) &&& b ||| c) ^^^ (d &&& (e ||| (f ^^^ g)))

/-- With nine things in it. -/
structure Big where
  (a b c d e f g h : Nat)
  text : String

/-- Look at all nine, and make a new one. -/
def Big.turn (x : Big) : Big := ⟨x.b, x.c, x.d, x.e, x.f, x.g, x.h, x.a, x.text⟩

/-- Make one out of nine arguments. -/
def nineIn (a b c d e f g h : Nat) (text : String) : Big := ⟨b, a, c, d, e, f, g, h, text⟩

end Tests.Making

namespace Tests.Fresh

/-- A new function that remembers three numbers. Whoever calls it has to get them out of its cell, let go of all that, and only then work out the answer. -/
def threeKept (a b c : UInt64) : Option (UInt64 → UInt64) := some fun x => ((a ^^^ x) &&& b) ||| c

end Tests.Fresh
