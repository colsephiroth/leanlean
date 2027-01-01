import Tests.X86.Ending
import Tests.X86.EndingMore
import LeanLean.Programs.X86.Native
import LeanLean.Compiler.Trusts

/-! What a claim about a function that nobody proved to end looks like, what comes of one, and what the compiler says no to. -/

namespace Tests.Ending
open LeanLean Compile LeanLean.X86

/-! ## A loop -/

theorem gcd_loop : gcd.loop.once = fun again a b => if (b != 0) = true then again b (a % b) else some a := rfl
theorem gcd_loop_within (k : Nat) : gcd.loop.within k = Nat.repeat gcd.loop.once k fun _ _ => none := rfl

theorem gcd_compiled (a b : UInt64) (k : Nat) (ends : (gcd.within k a b).isSome) : Returns linux gcd.code (a, b) (gcd a b) 32 := gcd.compiled a b k ends

/-- What `gcd.within` says is what `gcd` says. -/
theorem gcd_is (a b r : UInt64) (k : Nat) (h : gcd.within k a b = some r) : gcd a b = r := gcd.within_is k a b r h

/-- info: (none, some 6) -/
#guard_msgs in
#eval (gcd.within 3 48 18, gcd.within 4 48 18)
/--
info: 'Tests.Ending.gcd' trusts no other code.
The proof is about calls where this holds:
- this call of 'Tests.Ending.gcd' ends. Nobody proved that every call does, and the claim says nothing about one that goes on forever
-/
#guard_msgs in
#trusts gcd

/-! Lean may call it with any numbers, so that takes a proof that every call ends. -/

/--
error: Nobody proved that every call of 'Tests.Ending.gcd' ends, so the claim about its code is only about the calls that do. Lean could make one that doesn't.
If every call ends, prove that and call it 'Tests.Ending.gcd.ends', and I'll take it from there. For
  gcd a b
it says
  ∃ k, (gcd.within k a b).isSome = true
-/
#guard_msgs in
use_compiled gcd

theorem gcd_within (k : Nat) : ∀ a b : UInt64, b.toNat < k → (gcd.within k a b).isSome := by
  induction k with
  | zero => intro a b h; omega
  | succ k more =>
    intro a b h
    show (gcd.loop.once (gcd.within k) a b).isSome
    rw [gcd_loop]
    by_cases b0 : b = 0
    · simp [b0]
    · have := Nat.mod_lt a.toNat (Nat.pos_of_ne_zero fun e => b0 (UInt64.toNat_inj.mp e))
      simpa [b0] using more b (a % b) (by rw [UInt64.toNat_mod]; omega)
theorem gcd.ends (a b : UInt64) : ∃ k, (gcd.within k a b).isSome := ⟨_, gcd_within _ a b (Nat.lt_succ_self _)⟩
use_compiled gcd

/-- **Math:** for all a and b, the code always comes back from (a, b) with gcd(a, b) -/
theorem gcd_always (a b : UInt64) : Returns linux gcd.code (a, b) (gcd a b) 32 := gcd.compiled_always a b

/-! ## A `return` in a loop inside of another one

The compiler once went round in a circle there, until Lean ran out of stack and quit. -/

/-- What one turn of the outer loop does: first the inner loop, with what's left of `k`, and then either the end of everything or the next turn. -/
theorem outOfBoth_loop : outOfBoth.loop.once = fun k again i s =>
    if i > 0 then (outOfBoth.loop_2.within k s i).bind fun r => match r.1 with | some r => some r | none => again (i - 1) r.2.1 else some s := by
  funext k again i s; simp only [outOfBoth.loop.once]; split
  · congr 1; funext r; rcases r with ⟨_ | _, _, _⟩ <;> rfl
  · rfl

theorem outOfBoth_compiled (n : UInt64) (k : Nat) (ends : (outOfBoth.within k n).isSome) (desk : Word) (others : List Holder) (P : Pool) (h : LeanLean.Fine leanCounts desk P.bytes.out others) :
    Makes linux outOfBoth.code leanCounts desk (desk, n, P) (outOfBoth n) others P (outOfBoth.room n k ends) 320 := outOfBoth.compiled n k ends desk others P h

/-- info: (true, true) -/
#guard_msgs in
#eval ((List.range 14).all fun n => outOfBoth.within 60 n.toUInt64 == some (outOfBoth n.toUInt64), (List.range 14).all fun n => outOfThree.within 60 n.toUInt64 == some (outOfThree n.toUInt64))

/-! ## A function that calls itself -/

theorem halfOfEven_once : halfOfEven.once = fun halfOfEven n =>
    if n = 0 then some (some 0) else if n = 1 then halfOfEven 1 else (halfOfEven (n - 2)).bind fun r => match r with | none => some none | some a => some (some (1 + a)) := by
  funext f n; simp only [halfOfEven.once]; repeat' split
  all_goals first | rfl | (congr 1; funext r; cases r <;> rfl)

/-- A call with an odd number never ends, whatever `k` is. So the claim about it has a condition that's never true, and says nothing. -/
theorem halfOfEven_odd (k : Nat) : ∀ n, n % 2 = 1 → halfOfEven.within k n = none := by
  induction k with
  | zero => intro n _; rfl
  | succ k more =>
    intro n odd
    show halfOfEven.once (halfOfEven.within k) n = none
    rw [halfOfEven_once]
    by_cases n1 : n = 1
    · simp [n1, more 1 rfl]
    · simp [show n ≠ 0 by omega, n1, more (n - 2) (by omega)]

/-! ## What it says no to -/

def forever (n : UInt64) : UInt64 := Id.run do
  let mut i := n
  while true do i := i / 2
  return i
/--
error: There's a loop in 'Tests.Ending.forever' that never stops, whatever happens. So no call that gets there ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def forever

/-! Another loop in there is no way out. Each turn ends, and then comes the next one. -/

def foreverWithLoop (n : UInt64) : UInt64 := Id.run do
  let mut i := n
  while true do
    let mut j := i
    while j > 3 do j := j / 2
    i := i.wrappingAdd j
  return i
/--
error: There's a loop in 'Tests.Ending.foreverWithLoop' that never stops, whatever happens. So no call that gets there ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def foreverWithLoop

/-- There's a `some` in every turn, and it's only something that the loop keeps. -/
def foreverWithSome (n : Nat) : List Nat := Id.run do
  let mut xs : List Nat := []
  let mut last : Option Nat := none
  repeat
    xs := n :: xs
    last := some (xs.length + last.getD 0)
  return xs
/--
error: There's a loop in 'Tests.Ending.foreverWithSome' that never stops, whatever happens. So no call that gets there ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def foreverWithSome

/-! But with a `return` in the inner loop there is one, like in `untilInside`. -/

/-- info: (some 30, none) -/
#guard_msgs in
#eval (untilInside.within 50 1, untilInside.within 2 1)

def aroundAndAround (n : UInt64) : UInt64 := aroundAndAround (n / 2)
partial_fixpoint
/--
error: 'Tests.Ending.aroundAndAround' calls itself on every way through, so no call of it ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def aroundAndAround

end Tests.Ending
