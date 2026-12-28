import LeanLean.Trusts
import Tests.All
import Tests.Claims
import Tests.Elsewhere

/-! `#trusts` has to say everything that a claim leaves to somebody else. "Proved all the way down" is only for a claim with nothing in front of it. -/

namespace Tests.Trusts
open LeanLean LeanLean.X86 LeanLean.Compile

/-! ## A condition that can never hold

Anything follows from a condition that never holds. So here's a "proof" that no bytes at all add 1. Lean accepts it, and rightly: the claim is true, and it says nothing. `#trusts` once said that this one is proved all the way down. -/

def next (x : UInt64) : UInt64 := x.wrappingAdd 1
def next.code : List Byte := []
theorem next.compiled (h : (1 : Nat) < 0) (x : UInt64) : Returns linux next.code x (next x) := absurd h (by decide)
/--
warning: The claim about 'Tests.Trusts.next' is worth nothing, because this can never hold:
- `1 < 0`
-/
#guard_msgs in
#trusts next

/-! No program can always find out. This condition holds only if the claim is right, so it never holds. It looks like a number that has to fit somewhere. `#trusts` can't tell, so it shows the condition and says that. -/

def hidden (x : UInt64) : UInt64 := x.wrappingAdd 1
def hidden.code : List Byte := []
open Classical in
theorem hidden.compiled (h : (if ∀ x : UInt64, Returns linux hidden.code x (hidden x) then 0 else 1) < 1) (x : UInt64) : Returns linux hidden.code x (hidden x) := by
  split at h
  · rename_i all; exact all x
  · omega
/--
info: The claim about 'Tests.Trusts.hidden' has a condition that I don't know. If it can never hold, then the claim is worth nothing:
- `(if ∀ (x : UInt64), Returns linux hidden.code x (hidden x) then 0 else 1) < 1`
I couldn't prove that it never holds. That doesn't mean that it ever does.
-/
#guard_msgs in
#trusts hidden

/-! Two conditions can each be fine, and never hold together. -/

def same (n : Nat) : Nat := n
def same.code : List Byte := []
theorem same.compiled (n : Nat) (h : n < 2 ^ 64) (h' : 2 ^ 64 < n + 1) : Returns linux same.code n (same n) := by omega
/--
warning: The claim about 'Tests.Trusts.same' is worth nothing, because all of this together can never hold:
- `n < 2 ^ 64`
- `2 ^ 64 < n + 1`
-/
#guard_msgs in
#trusts same

/-! It can hide behind a name, and it doesn't have to be a condition: nobody has an `Empty`. -/

def Never : Prop := False
def named (n : Nat) : Nat := n
def named.code : List Byte := []
theorem named.compiled : ∀ (n : Nat) (_ : Never), Returns linux named.code n (named n) := fun _ h => h.elim
/--
warning: The claim about 'Tests.Trusts.named' is worth nothing, because this can never hold:
- `Never`
-/
#guard_msgs in
#trusts named

def empty (n : Nat) : Nat := n
def empty.code : List Byte := []
theorem empty.compiled (e : Empty) (n : Nat) : Returns linux empty.code n (empty n) := e.elim
/--
warning: The claim about 'Tests.Trusts.empty' is worth nothing, because this can never hold:
- there has to be something like this: `e : Empty`
-/
#guard_msgs in
#trusts empty

/-! A number has to fit in a register. That's an ordinary condition, but this answer never does. -/

def large (n : Nat) : Nat := n + 2 ^ 64
def large.code : List Byte := []
theorem large.compiled (n : Nat) (h : large n < 2 ^ 64) : Returns linux large.code n (large n) := by unfold large at h; omega
/--
warning: The claim about 'Tests.Trusts.large' is worth nothing, because this can never hold:
- `large n < 2 ^ 64`
-/
#guard_msgs in
#trusts large

/-! And this looks like one too, but somebody has their own idea of what `<` means. -/

def odd (n : Nat) : Nat := n
def odd.code : List Byte := []
section
local instance noLess : LT Nat := ⟨fun _ _ => False⟩
theorem odd.compiled (n : Nat) (h : n < 2 ^ 64) : Returns linux odd.code n (odd n) := h.elim
end
/--
warning: The claim about 'Tests.Trusts.odd' is worth nothing, because this can never hold:
- `n < 2 ^ 64`
About the claim itself:
- It goes by 'noLess', and somebody wrote that by hand: what a value looks like, how it gets handed over, or what a sign like `<` means
-/
#guard_msgs in
#trusts odd

/-! ## Claims that say something else

These aren't about conditions. But nobody should read "all the way down" there either. -/

/-! It's only about one argument. The proof is the one of `Tests.double`. -/

def always (x : UInt64) : UInt64 := double x
def always.code : List Byte := double.code
theorem always.compiled : Returns linux always.code (3 : UInt64) (always 3) := double.compiled 3
/--
info: 'Tests.Trusts.always' trusts no other code.
About the claim itself:
- It's not about every argument, but about this one: `3`
-/
#guard_msgs in
#trusts always

/-! It's about another answer. -/

def other (x : UInt64) : UInt64 := x.wrappingAdd 1
def other.code : List Byte := double.code
theorem other.compiled (x : UInt64) : Returns linux other.code x (double x) := double.compiled x
/--
info: 'Tests.Trusts.other' trusts no other code.
About the claim itself:
- It doesn't say that the answer is the one of 'Tests.Trusts.other'. It says that it's this one: `double x`
-/
#guard_msgs in
#trusts other

/-! It's about another call. The code gets a 3, whatever `x` is. -/

def six (_x : UInt64) : UInt64 := double 3
def six.code : List Byte := double.code
theorem six.compiled (x : UInt64) : Returns linux six.code (3 : UInt64) (six x) := double.compiled 3
/--
info: 'Tests.Trusts.six' trusts no other code.
About the claim itself:
- It doesn't say how the code gets `x`
-/
#guard_msgs in
#trusts six

/-! It's about another computer. -/

def twice (x : UInt64) : UInt64 := double x
def twice.code : List Byte := double.arm.code
theorem twice.compiled (x : UInt64) : Returns Arm.bare twice.code x (twice x) := double.arm.compiled x
/--
info: 'Tests.Trusts.twice' trusts no other code.
About the claim itself:
- It's about another computer than x86-64: `Arm.bare`
-/
#guard_msgs in
#trusts twice

/-! Somebody wrote down by hand what a value looks like. Nothing looks like that, so nobody can ever call this. -/

structure Odd where
  x : UInt64
instance looks : MadeOf Odd where made _ := .cell 300 []
theorem nobody {c : Piece 64} {w : Word} : ¬ Stands leanLayout c w (.cell 300 []) := by
  intro h
  cases h with
  | bare _ small => exact absurd small (by decide)
  | cell some_ => exact absurd rfl some_
def Odd.get (o : @& Odd) : UInt64 := o.x
def Odd.get.code : List Byte := []
theorem Odd.get.compiled (o : Odd) (at_ : At leanLayout o) : Returns linux Odd.get.code at_ o.get := (nobody at_.is).elim
/--
info: 'Tests.Trusts.Odd.get' trusts no other code.
The proof is about calls where this holds:
- `o` is in memory where `at_` says, the way `leanLayout` puts it there
About the claim itself:
- It goes by 'looks', and somebody wrote that by hand: what a value looks like, how it gets handed over, or what a sign like `<` means
-/
#guard_msgs in
#trusts Odd.get

/-! The proof isn't there. No file of ours may keep something like that, not even here. -/

open Lean Elab Command in
elab "and_forget " cs:command+ " that's_all" : command => do
  let env ← getEnv
  try for c in cs do elabCommand c finally setEnv env

def open_ (x : UInt64) : UInt64 := x
def open_.code : List Byte := []
/-- warning: 'Tests.Trusts.open_' isn't proved: somebody left the proof unfinished. -/
#guard_msgs (warning, substring := true) in
and_forget
  theorem open_.compiled (x : UInt64) : Returns linux open_.code x (open_ x) := sorry
  #trusts open_
that's_all
/-- info: The proof about 'Tests.Trusts.open_' rests on this, and nobody has proved it: believe -/
#guard_msgs in
and_forget
  axiom believe (x : UInt64) : Returns linux open_.code x (open_ x)
  theorem open_.compiled (x : UInt64) : Returns linux open_.code x (open_ x) := believe x
  #trusts open_
that's_all

/-! ## Every kind of claim that we have -/

/-! Nothing in front: this one is proved all the way down. -/
#trusts Tests.double
#trusts Tests.double for arm

/-! A function on numbers, and one that asks for memory. -/
#trusts Tests.gcd
#trusts Tests.copy
#trusts Tests.copy for arm

/-! One that looks at a value. -/
#trusts Tests.Values.total

/-! One that makes values, one that catches it when there's no room, one that gets a function, and one that makes functions. -/
#trusts Tests.Making.half
#trusts Tests.Making.orNothing
#trusts Tests.Handed.twice
#trusts Tests.Fresh.adders
#trusts Tests.Fresh.adders for arm

/-! One that works with references. -/
#trusts Tests.Refs.push

/-! Whole programs. -/
#trusts Tests.X86.Program.main
#trusts Tests.X86.Program.countdown

/-! A theorem of our own, about a computer that has its code outside of memory. -/
#trusts Tests.Elsewhere.mark_returns

/-! ## It knows them all

This goes over every function here that has a claim, for both kinds of computer. If there's a condition that `#trusts` has no words for, or if it finds something odd, the build stops here. So a new kind of claim can't come in before
`#trusts` can say what it leaves to you. -/

open Lean Elab Command Compile.Command Compile.Trusts in
run_cmd liftTermElabM do
  let mut count := 0
  for (f, c) in ← forOthers do
    if c.isC then continue
    let computer := if (`arm).isSuffixOf f then arm64 else x64
    let g := if computer.names.isAnonymous then f else f.getPrefix
    -- `Layouts.lean` and `OtherCounts.lean` compile some for a made-up layout too. Nobody can ask for those by name.
    unless (← getEnv).contains g do continue
    let r ← readClaim computer (f ++ `compiled) g
    unless r.unknown.isEmpty && r.notes.isEmpty && r.axioms.isEmpty && !r.bad do logError r.says
    count := count + 1
  if count < 600 then throwError "There should be more than {count} claims here."

end Tests.Trusts
