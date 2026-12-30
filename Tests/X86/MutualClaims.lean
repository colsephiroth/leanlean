import Tests.X86.Mutual
import Tests.X86.MutualMore
import LeanLean.Programs.X86.Native
import LeanLean.Compiler.Trusts

/-! What the claims about functions that call each other look like. Each function has its own, and it says the same as for a function by itself. -/

namespace Tests.Mutual
open LeanLean Compile LeanLean.X86

/-- **Math:** for every n below 2⁶⁴ with 32n < 2³¹, the code always comes back from n with 1 if n is even, and else with 0 -/
theorem even_compiled (n : Nat) (n_fits : n < 2 ^ 64) (small : 32 * n < 2 ^ 31) : Returns linux even.code n (even n) (32 * n) := even.compiled n n_fits small
theorem odd_compiled (n : Nat) (n_fits : n < 2 ^ 64) (small : 32 * n < 2 ^ 31) : Returns linux odd.code n (odd n) (32 * n) := odd.compiled n n_fits small

/-- Both programs are made of the same two pieces, and each of them starts with the function that it's for. So they're equally long. -/
example : even.code.length = odd.code.length ∧ even.code ≠ odd.code := by decide +kernel

/--
info: 'Tests.Mutual.even' trusts no other code.
The proof is about calls where this holds:
- `n < 2 ^ 64`: `n` fits in a register
- `32 * n < 2 ^ 31`: it needs less than 2 GB of stack
-/
#guard_msgs in
#trusts even

/-- A tree and a list of trees: `deep` counts one step for each branch, and one for each item of a list. -/
theorem turned_compiled (t : Rose) (desk w : Word) (others : List Holder) (P : Pool) (h : LeanLean.Fine leanCounts desk P.bytes.out (.value w (made t) :: others))
    (small : 48 * deep t + 480 < 2 ^ 31) : Makes linux Rose.turned.code leanCounts desk (desk, w, P) t.turned others P (Rose.turned.room t) (48 * deep t + 480) :=
  Rose.turned.compiled t desk w others P h small

/-- Asking for memory works as well. If there's no room for one of the blocks, all of them go back, and the answer is the error. -/
theorem holdSmall_compiled (n : Nat) (heap : Heap) (n_fits : n < 2 ^ 64) (small : 48 * n + 136 < 2 ^ 31) : Runs linux holdSmall.code n (holdSmall n) heap (48 * n + 136) := holdSmall.compiled n heap n_fits small

/-! ## If nobody proved that they end

`once` gets all of them, and `together k` has all of them side by side. -/

theorem female_once (female' male' : UInt64 → Option UInt64) (n : UInt64) :
    female.once female' male' n = if n == 0 then some 1 else (female' (n.wrappingSub 1)).bind fun r => (male' r).bind fun r => some (n.wrappingSub r) := rfl
theorem female_together (k : Nat) : female.together k = Nat.repeat (fun w => (female.once w.1 w.2, male.once w.1 w.2)) k (fun _ => none, fun _ => none) := rfl
theorem female_within (k : Nat) : female.within k = (female.together k).1 := rfl
theorem male_within (k : Nat) : male.within k = (female.together k).2 := rfl

/-- If these two functions are what somebody wrote, then what comes of `female.within` is what `female` gives. It takes both, because each of them calls the other one. -/
theorem female_is (female_written : ∀ n, female n = if n == 0 then 1 else n.wrappingSub (male (female (n.wrappingSub 1))))
    (male_written : ∀ n, male n = if n == 0 then 0 else n.wrappingSub (female (male (n.wrappingSub 1)))) (k : Nat) (n y : UInt64) (h : female.within k n = some y) : female n = y :=
  female.within_is female_written male_written k n y h

/-- For any two functions at all: if the inner calls give what those give, then `once` gives what somebody wrote, with those in it. -/
theorem male_once_is (f g : UInt64 → UInt64) (female' male' : UInt64 → Option UInt64) (hf : ∀ n, female' n = some (f n)) (hg : ∀ n, male' n = some (g n)) (n : UInt64) :
    male.once female' male' n = some (if n == 0 then 0 else n.wrappingSub (f (g (n.wrappingSub 1)))) := male.once_is f g female' male' hf hg n

/-- info: (none, some 6, some 6) -/
#guard_msgs in
#eval (female.within 11 10, female.within 12 10, male.within 11 10)

theorem female_compiled (n : UInt64) (k : Nat) (y : UInt64) (ends : female.within k n = some y) (small : 32 * k < 2 ^ 31) : Returns linux female.code n y (32 * k) := female.compiled n k y ends small

/-- A turn of the loop counts as a call too, and it's written next to the function, under a name of its own. -/
example (k : Nat) (n m : UInt64) : nested.within k n m = (nested.together k).1 n m := rfl

/-! ## What it says no to -/

mutual
partial def here (n : UInt64) : UInt64 := there (n / 2)
partial def there (n : UInt64) : UInt64 := here (n.wrappingAdd 1)
end
/--
error: 'Tests.Mutual.here' and 'Tests.Mutual.there' call each other on every way through, so no call of them ever ends, and a claim about the calls that end would say nothing.
-/
#guard_msgs in
compile_def here

end Tests.Mutual
