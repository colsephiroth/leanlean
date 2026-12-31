import Tests.X86.Partly
import LeanLean.Programs.X86.Native
import LeanLean.Compiler.Trusts

/-! What the claim about a `partial` function looks like, and what comes of one. Lean knows nothing about what such a function does, so the claim is about its text. -/

namespace Tests.Partly
open LeanLean Compile LeanLean.X86

/-- If any function at all is what the inner calls give, then `once` gives what somebody wrote, with that function in it. This holds without any condition. -/
theorem gcd_once (g : UInt64 → UInt64 → UInt64) (again : UInt64 → UInt64 → Option UInt64) (inner : ∀ a b, again a b = some (g a b)) (a b : UInt64) :
    gcd.once again a b = some (if b == 0 then a else g b (a % b)) := gcd.once_is g again inner a b
theorem gcd_within (k : Nat) : gcd.within k = Nat.repeat gcd.once k fun _ _ => none := rfl
/-- And if `gcd` is what somebody wrote, then `gcd.within` gives what `gcd` does. Lean can't say whether it is. -/
theorem gcd_is (as_written : ∀ a b, gcd a b = if b == 0 then a else gcd b (a % b)) (k : Nat) (a b y : UInt64) (h : gcd.within k a b = some y) : gcd a b = y :=
  gcd.within_is as_written k a b y h

/-- **Math:** for all a, b, k and y: if within(k)(a, b) = y, the code always comes back from (a, b) with y -/
theorem gcd_compiled (a b : UInt64) (k : Nat) (y : UInt64) (ends : gcd.within k a b = some y) : Returns linux gcd.code (a, b) y := gcd.compiled a b k y ends

/-- info: (none, some 6) -/
#guard_msgs in
#eval (gcd.within 3 48 18, gcd.within 4 48 18)
/--
info: 'Tests.Partly.gcd' trusts no other code.
The proof is about calls where this holds:
- this call of 'Tests.Partly.gcd' ends, and `y` is what comes of it. Nobody proved that every call does, and the claim says nothing about one that goes on forever. There's a partial function in it, and Lean knows nothing about what that does. So the answer is the one of 'Tests.Partly.gcd.within', which is written from the same text, and not the one of 'Tests.Partly.gcd'
-/
#guard_msgs in
#trusts gcd

/-- Whoever calls one gets a claim of the same kind. -/
theorem gcds_is (as_written : ∀ a b, gcd a b = if b == 0 then a else gcd b (a % b)) (k : Nat) (a b y : UInt64) (h : gcds.within k a b = some y) : gcds a b = y :=
  gcds.within_is as_written k a b y h

/-! ## With numbers of any size, and something left to do after the inner call -/

/-- info: some 111 -/
#guard_msgs in
#eval steps.within 112 27

theorem steps_compiled (n k y : Nat) (ends : steps.within k n = some y) (desk w : Word) (others : List Holder) (P : Pool)
    (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) (small : 32 * k + 624 < 2 ^ 31) :
    Makes linux steps.code leanCounts desk (desk, w, P) y others P (steps.room n k (by simp [ends])) (32 * k + 624) :=
  steps.compiled n k y ends desk w others P h small

/--
info: 'Tests.Partly.steps' trusts no other code.
The proof is about calls where this holds:
- this call of 'Tests.Partly.steps' ends, and `y` is what comes of it. Nobody proved that every call does, and the claim says nothing about one that goes on forever. There's a partial function in it, and Lean knows nothing about what that does. So the answer is the one of 'Tests.Partly.steps.within', which is written from the same text, and not the one of 'Tests.Partly.steps'
- the pool at `desk` is in order, the way `leanCounts` says: `n_word` stands for `n`, and everybody else in `others` has what they should
- `32 * k + 624 < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts steps

theorem steps_once (g : Nat → Nat) (again : Nat → Option Nat) (inner : ∀ n, again n = some (g n)) (n : Nat) :
    steps.once again n = some (if n ≤ 1 then 0 else 1 + g (if n % 2 = 0 then n / 2 else 3 * n + 1)) := steps.once_is g again inner n

theorem steps_is (as_written : ∀ n, steps n = if n ≤ 1 then 0 else 1 + steps (if n % 2 = 0 then n / 2 else 3 * n + 1))
    (k n y : Nat) (h : steps.within k n = some y) : steps n = y := steps.within_is as_written k n y h

/-! ## What can be proved about the answer

With a proof about `gcd.within`, the claim says what the code gives without any `gcd` in it. -/

theorem gcd_same (k : Nat) : ∀ a b : UInt64, b.toNat < k → ∃ y, gcd.within k a b = some y ∧ y.toNat = Nat.gcd a.toNat b.toNat := by
  induction k with
  | zero => intro a b h; omega
  | succ k more =>
    intro a b h
    show ∃ y, gcd.once (gcd.within k) a b = some y ∧ _
    by_cases b0 : b = 0
    · subst b0; exact ⟨a, by simp [gcd.once]⟩
    · have := Nat.mod_lt a.toNat (Nat.pos_of_ne_zero fun e => b0 (UInt64.toNat_inj.mp e))
      obtain ⟨y, is, same⟩ := more b (a % b) (by rw [UInt64.toNat_mod]; omega)
      refine ⟨y, by simpa [gcd.once, b0] using is, ?_⟩
      rw [same, UInt64.toNat_mod, Nat.gcd_comm b.toNat, ← Nat.gcd_rec, Nat.gcd_comm]

/-- **Math:** for all a and b, the code always comes back from (a, b) with the greatest number that divides both -/
theorem gcd_right (a b : UInt64) : ∃ y : UInt64, y.toNat = Nat.gcd a.toNat b.toNat ∧ Returns linux gcd.code (a, b) y :=
  let ⟨y, is, same⟩ := gcd_same _ a b (Nat.lt_succ_self _)
  ⟨y, same, gcd.compiled a b _ y is⟩

/-! ## What it says no to -/

/--
error: There's a partial function in 'Tests.Partly.gcd'. Lean knows nothing about what that does, so no proof can say that our code gives the same answer. The claim is about 'Tests.Partly.gcd.within' instead.
-/
#guard_msgs in
use_compiled gcd

partial def never (n : UInt64) : UInt64 := never (n / 2)
/--
error: 'Tests.Partly.never' calls itself on every way through, so no call of it ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def never

mutual
partial def even (n : UInt64) : Bool := if n ≤ 1 then n == 0 else odd (n / 2)
partial def odd (n : UInt64) : Bool := if n ≤ 1 then n == 1 else even (n / 2)
end
/--
error: 'Tests.Partly.even' calls itself through something else, like through a loop in it, or through another function that calls it back. So far I can't say what that comes to if nobody proved that it ends.
-/
#guard_msgs in
compile_def even

end Tests.Partly
