import Tests.X86.Arrays
import Tests.X86.ArrayLoops

/-! What the claims about functions that make and change arrays look like, how much memory they need, and what `compile_def` says no to. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- However long the array is, sorting it needs the same stack. -/
theorem sort_compiled (xs : Array Nat) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux sort.code leanCounts desk (desk, w, P) (sort xs) others P (sort.room xs) 368 := sort.compiled xs desk w others P h

/-! ## How much memory -/

/-- A push may need one new block. -/
theorem oneMore_room (xs : Array Nat) (x : Nat) : oneMore.room xs x = rowNeed 24 (xs.size + 1) := rfl

/-- That's at most twice as much as the array takes, and at least 32. -/
theorem rowNeed_most (k : Nat) : rowNeed 24 k ≤ 32 + 2 * (24 + 8 * k) := by
  obtain ⟨j, j5, e, least⟩ := rowRoom_power (24 + 8 * k)
  rw [rowNeed, e]
  by_cases big : j = 5
  · subst big; omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := least i (by omega) (by omega); rw [Nat.pow_succ]; omega

/-! ## The sort is right

The compiler says that the machine code gives back `sort xs`. That `sort xs` has the same things in it is ordinary math about an ordinary function. -/

theorem sink_same (xs : Array Nat) (i : Nat) : (sink xs i).Perm xs := by
  fun_induction sink xs i with
  | case1 xs i h less ih => exact ih.trans (Array.swap_perm ..)
  | case2 | case3 => exact .refl _
theorem sort_same (xs : Array Nat) : (sort xs).Perm xs := by
  unfold sort
  suffices ∀ n i (ys : Array Nat), (sortFrom ys n i).Perm ys from this ..
  intro n i ys
  fun_induction sortFrom ys n i with
  | case1 ys i h ih => exact ih.trans (sink_same ..)
  | case2 => exact .refl _

/-! ## What it says no to -/

-- It's refused, and that's what this is about.
set_option linter.panic false in
def madeUp (xs : Array Nat) (i : Nat) : Array Nat := #[xs[i]!]
/--
error: This makes up an answer if there's nothing at that place:
  xs[i]!
Show Lean that there is something, and write xs[i]. Or say what should happen when there isn't, with xs[i]? or xs.getD i v.
-/
#guard_msgs in
compile_-- It's refused, and that's what this is about.
set_option linter.panic false in
def madeUp

def shout (s : String) : String := s ++ "!"
/--
error: So far I can't do this with a value of this type:
  String
-/
#guard_msgs in
compile_def shout

def setHere (xs : Array Nat) (i x : Nat) (h : i < xs.size) : Array Nat := xs.set i x
/--
error: So far a function that makes values can't ask for a proof:
  i < xs.size
-/
#guard_msgs in
compile_def setHere

def evens (n : Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for i in [0:n:2] do ys := ys.push i
  return ys
/--
error: So far a loop can only count up by one.
-/
#guard_msgs in
compile_def evens

end Tests.Making
