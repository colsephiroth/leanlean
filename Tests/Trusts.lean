import LeanLean.Compiler.Trusts
import Tests.All
import Tests.Claims
import Tests.Elsewhere
import Tests.X86.Program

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

/-! `#cost` says "proved" too, so it looks at the same things. -/

run_cmd Lean.Elab.Command.liftTermElabM <| Costs.addCost Command.x64 ``next
/--
warning: 'Tests.Trusts.next' costs 0 bytes of code, no stack, no new memory. The claim that says so is worth nothing, because it has a condition that can never hold. `#trusts` shows it.
-/
#guard_msgs in
#cost next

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

/-! Somebody wrote the `within` of a function that nobody proved to end by hand, and this one never gives an answer. `compile_def` had nothing to do with it. -/

def down (n : UInt64) : UInt64 := n
def down.within (_k : Nat) (_n : UInt64) : Option UInt64 := none
def down.code : List Byte := []
theorem down.compiled (n : UInt64) (k : Nat) (y : UInt64) (ends : down.within k n = some y) : Returns linux down.code n y := nomatch ends
/--
warning: The claim about 'Tests.Trusts.down' is worth nothing, because this can never hold:
- `down.within k n = some y`
About the claim itself:
- It doesn't say that the answer is the one of 'Tests.Trusts.down'. It says that it's this one: `y`
-/
#guard_msgs in
#trusts down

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
/-- warning: 'Tests.Trusts.open_' costs 0 bytes of code, no stack, no new memory. That isn't proved: somebody left the proof unfinished. -/
#guard_msgs (warning, substring := true) in
and_forget
  theorem open_.compiled (x : UInt64) : Returns linux open_.code x (open_ x) := sorry
  run_cmd Lean.Elab.Command.liftTermElabM <| Costs.addCost Command.x64 ``open_
  #cost open_
that's_all
/-- warning: 'Tests.Trusts.open_' costs 0 bytes of code, no stack, no new memory. The proof rests on this, and nobody has proved it: believe -/
#guard_msgs in
and_forget
  axiom believe (x : UInt64) : Returns linux open_.code x (open_ x)
  theorem open_.compiled (x : UInt64) : Returns linux open_.code x (open_ x) := believe x
  run_cmd Lean.Elab.Command.liftTermElabM <| Costs.addCost Command.x64 ``open_
  #cost open_
that's_all

/-! The same with an unfinished proof in the function itself. Then the words that people see when they hover say it too. -/

/-- warning: 'Tests.Trusts.first' costs 15 bytes of code, no stack, no new memory. That isn't proved: somebody left the proof unfinished. -/
#guard_msgs (warning, substring := true) in
and_forget
  def first (b : @& Buf) (i : Nat) : UInt8 := b.get i sorry
  compile_def first
  #cost first
  run_cmd do
    let some words ← Lean.findDocString? (← Lean.getEnv) ``first.compiled | throwError "no words"
    unless words.contains "That isn't proved, because somebody left a proof in `Tests.Trusts.first` unfinished" do throwError words
that's_all

/-! ## Every kind of claim that we have -/

/-! Nothing in front: this one is proved all the way down. -/
/-- info: 'Tests.double' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts Tests.double
/-- info: 'Tests.double' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts Tests.double for arm

/-! A function on numbers, and one that asks for memory. -/
/--
info: 'Tests.gcd' trusts no other code.
The proof is about calls where this holds:
- `a < 2 ^ 64`: `a` fits in a register
- `b < 2 ^ 64`: `b` fits in a register
-/
#guard_msgs in
#trusts Tests.gcd
/--
info: 'Tests.copy' trusts no other code.
The proof is about calls where this holds:
- `b.size < 2 ^ 64`: `b.size` fits in a register
-/
#guard_msgs in
#trusts Tests.copy
/--
info: 'Tests.copy' trusts no other code.
The proof is about calls where this holds:
- `b.size < 2 ^ 64`: `b.size` fits in a register
-/
#guard_msgs in
#trusts Tests.copy for arm

/-! One that looks at a value. -/
/--
info: 'Tests.Values.total' trusts no other code.
The proof is about calls where this holds:
- `xs` is in memory where `xs_at` says, the way `leanLayout` puts it there
- `48 * xs.length < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts Tests.Values.total

/-! One that makes values, one that catches it when there's no room, one that gets a function, and one that makes functions. -/
/--
info: 'Tests.Making.half' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `xs_word` stands for `xs`, and everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Tests.Making.half
/--
info: 'Tests.Making.orNothing' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `xs_word` stands for `xs`, and everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Tests.Making.orNothing
/--
info: 'Tests.Handed.twice' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `f_word` stands for `f`, `xs_word` stands for `xs`, `spare` is the note on the desk about how much of the stack is left for functions that it gets, and everybody else in `others` has what they should
- `BitVec.toNat spare < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts Tests.Handed.twice
/--
info: 'Tests.Fresh.adders' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `ks_word` stands for `ks`, and everybody else in `others` has what they should
- `Fresh.adders.making.kept lib home`: the code of the functions that it makes is in memory, and ends at `home`
- `64 * ks.length + 240 < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts Tests.Fresh.adders
/--
info: 'Tests.Fresh.adders' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `ks_word` stands for `ks`, and everybody else in `others` has what they should
- `Fresh.adders.arm.making.kept lib home`: the code of the functions that it makes is in memory, and ends at `home`
- `80 * ks.length + 256 < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts Tests.Fresh.adders for arm

/-! Functions that go by a `USize` having 64 bits. Nobody can prove that in Lean, so it's there for everyone to see. Where the answer is the same for 32 bits, there's nothing. -/
/--
info: 'Tests.mapPlace' trusts no other code.
The proof is about calls where this holds:
- `System.Platform.numBits = 64`: a `USize` has 64 bits, as in every Lean program on a computer like this one. Lean's logic leaves open if it's 32 or 64, so nobody can prove it, and with 32 bits the claim would say nothing
- `size < 2 ^ 64`: `size` fits in a register
-/
#guard_msgs in
#trusts Tests.mapPlace
/--
info: 'Tests.mapPlace' trusts no other code.
The proof is about calls where this holds:
- `System.Platform.numBits = 64`: a `USize` has 64 bits, as in every Lean program on a computer like this one. Lean's logic leaves open if it's 32 or 64, so nobody can prove it, and with 32 bits the claim would say nothing
- `size < 2 ^ 64`: `size` fits in a register
-/
#guard_msgs in
#trusts Tests.mapPlace for arm
/--
info: 'Tests.Making.putIn' trusts no other code.
The proof is about calls where this holds:
- `System.Platform.numBits = 64`: a `USize` has 64 bits, as in every Lean program on a computer like this one. Lean's logic leaves open if it's 32 or 64, so nobody can prove it, and with 32 bits the claim would say nothing
- the pool at `desk` is in order, the way `leanCounts` says: `m_word` stands for `m`, `k_word` stands for `k`, `v_word` stands for `v`, and everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Tests.Making.putIn
/-- info: 'Tests.eitherWay' trusts no other code. It's proved all the way down. -/
#guard_msgs in
#trusts Tests.eitherWay

/-! Here it's the function that somebody makes that goes by it. Its claim is about code in memory, and that has to say so too. -/
/--
info: 'Tests.Trusts.askers' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `ms_word` stands for `ms`, and everybody else in `others` has what they should
- `askers.making.kept lib home`: the code of the functions that it makes is in memory, and ends at `home`. The proofs about that code are for a `USize` with 64 bits, and Lean's logic leaves open if it's 32 or 64
-/
#guard_msgs in
and_forget
  def askers (ms : List (Std.HashMap Nat Nat)) : List (Nat → Bool) := ms.map fun m k => m.contains k
  compile_def askers
  #trusts askers
that's_all

/-! Lean's own functions for new expressions. They need the C that works out the hash, and all of it is named here. -/
/--
info: 'Lean.mkApp' trusts this code to do what it should, without a proof: Lean.Expr.mkAppData
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `f_word` stands for `f`, `a_word` stands for `a`, and everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Lean.mkApp
/--
info: 'Lean.mkConst' trusts this code to do what it should, without a proof: LeanLean.levelData, mixHash, LeanLean.exprData
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `declName_word` stands for `declName`, `us_word` stands for `us`, and everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Lean.mkConst for arm

/-! One that works with references. -/
/--
info: 'Tests.Refs.push' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `r_word` stands for `r`, `x_word` stands for `x`, `S` is what's in all the references that this pool has, which no other thread can get to, and everybody else in `others` has what they should
- with `S` in the references, it answers `answer` and leaves `S'` there, by the rules in `Doing.on`
-/
#guard_msgs in
#trusts Tests.Refs.push

/-! And one in `CoreM`. -/
/--
info: 'Tests.Refs.ask' trusts no other code.
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: `r_word` stands for `r`, `x_2_word` stands for `x_2`, `x_3_word` stands for `x_3`, `S` is what's in all the references that this pool has, which no other thread can get to, and everybody else in `others` has what they should
- with `S` in the references, it answers `answer` and leaves `S'` there, by the rules in `Doing.on`
-/
#guard_msgs in
#trusts Tests.Refs.ask

/-! One that nobody proved to end. For Arm, `within` has the name of the chip in it. -/
/--
info: 'Tests.Ending.gcd' trusts no other code.
The proof is about calls where this holds:
- this call of 'Tests.Ending.gcd' ends. Nobody proved that every call does, and the claim says nothing about one that goes on forever
-/
#guard_msgs in
#trusts Tests.Ending.gcd for arm

/-! Whole programs. -/
/--
info: 'Tests.X86.Program.main' trusts no other code.
The proof needs this:
- `gcd 1071 462 < 2 ^ 64`: the number that it prints fits in a register
About the claim itself:
- It says that the file shows this: `toString (gcd 1071 462) ++ "\n"`. Lean doesn't say in any proof what 'Tests.X86.Program.main' itself shows, so look if that's the same
-/
#guard_msgs in
#trusts Tests.X86.Program.main
/--
info: 'Tests.X86.Program.countdown' trusts no other code.
The proof needs this:
- all the values that it makes fit in the 1 MB of memory that it brings along
About the claim itself:
- It says that the file shows this: `reel X86.Program.top X86.Program.rest 100000000 4 [3, 2, 1]`. Lean doesn't say in any proof what 'Tests.X86.Program.countdown' itself shows, so look if that's the same
-/
#guard_msgs in
#trusts Tests.X86.Program.countdown

/-! A theorem of our own, about a computer that has its code outside of memory. -/
/--
info: 'Tests.Elsewhere.mark_returns' trusts no other code.
About the claim itself:
- It's about a computer that isn't one of ours: `Elsewhere.machine bits`
- On that computer, code lies outside of memory, and nobody can write to it
-/
#guard_msgs in
#trusts Tests.Elsewhere.mark_returns

/-! ## It knows them all

This goes over every function here that has a claim, for both kinds of computer. If there's a condition that `#trusts` has no words for, or if it finds something odd, the build stops here. So a new kind of claim can't come in before
`#trusts` can say what it leaves to you. -/

open Lean Elab Command Compile.Command Compile.Trusts in
run_cmd liftTermElabM do
  let mut count : Nat := 0
  for (f, c) in ← forOthers do
    if c.isC then continue
    let computer := if (`arm).isSuffixOf f then arm64 else x64
    let g := if computer.names.isAnonymous then f else f.getPrefix
    -- `Layouts.lean` and `OtherCounts.lean` compile some for a made-up layout too. Nobody can ask for those by name.
    unless (← getEnv).contains g do continue
    -- `Flag` has a `Passed` that somebody wrote by hand, and that's right to say.
    if (`Tests.Flag).isPrefixOf g then continue
    let r ← Core.withCurrHeartbeats <| readClaim computer (f ++ `compiled) g
    unless r.unknown.isEmpty && r.notes.isEmpty && r.axioms.isEmpty && !r.bad do logError r.says
    count := count + 1
  if count < 600 then throwError "There should be more than {count} claims here."

end Tests.Trusts
