import Tests.X86.Making
import Tests.X86.Catching
import Tests.X86.MakingMore

/-! What the claims about functions that make values look like, and how much memory some of them need. `half.room` and the like are functions that `compile_def` writes, so here are proofs that they're
something simple. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86 Tests.Values

/-! ## How much memory

`xs.map` is a loop in Lean's library: it makes the new list back to front, and then turns it around. That counts 40 boxes for each number, 24 for the cell and 16 for the box around the number, and
then 24 more for turning it around. In truth that second part always uses the first one's cells again. `compile_def` counts it anyway. -/

theorem half_turn (xs out : List UInt64) : half.making_reverseAux.room xs out = 24 * xs.length := by
  induction xs generalizing out with
  | nil => exact half.making_reverseAux.room.does [] out
  | cons x xs ih => rw [half.making_reverseAux.room.does]; simp only [ih, List.length_cons]; omega
theorem half_loop (xs out : List UInt64) : half.making_loop.room xs out = 64 * xs.length + 24 * out.length := by
  induction xs generalizing out with
  | nil => exact (half.making_loop.room.does [] out).trans ((half_turn out []).trans (by simp))
  | cons x xs ih => rw [half.making_loop.room.does]; simp only [ih, List.length_cons]; omega
theorem half_room (xs : List UInt64) : half.room xs = 64 * xs.length := half_loop xs []

/-- Written as a function that calls itself, it's 40 for each number. But then it needs stack for each one too. -/
theorem halve_room (xs : List UInt64) : halve.room xs = 40 * xs.length := by
  induction xs with
  | nil => exact halve.room.does []
  | cons x xs ih => rw [halve.room.does]; simp only [ih, List.length_cons]; omega

/-- **Math:** let n = |xs|. Then stack(half, xs) = 304 and room(half, xs) = 64n, while stack(halve, xs) = 48n + 240 and room(halve, xs) = 40n.

**English:** two ways to halve every number in a list. Neither is simply the better one: `halve` needs less new memory, and `half` needs the same bit of stack however long the list is. Proofs can use these numbers. -/
theorem half_or_halve (xs : List UInt64) :
    (half.cost xs).stack = 304 ∧ (half.cost xs).room = some (64 * xs.length) ∧
    (halve.cost xs).stack = 48 * xs.length + 240 ∧ (halve.cost xs).room = some (40 * xs.length) :=
  ⟨rfl, congrArg some (half_room xs), rfl, congrArg some (halve_room xs)⟩

def size : Tree UInt64 → Nat
  | .leaf => 0
  | .node l _ r => size l + 1 + size r
/-- This one uses the tree's own cells, so it needs no new ones if nobody else has them. It counts them all the same. -/
theorem mirror_room (t : Tree UInt64) : mirror.room t ≤ 32 * size t := by
  induction t with
  | leaf => exact Nat.le_of_eq (mirror.room.does .leaf)
  | node l x r hl hr => rw [mirror.room.does]; simp only [size]; omega

/-! ## The claims -/

theorem half_compiled (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    Makes linux half.code leanCounts desk (desk, w, P) (half xs) others P (64 * xs.length) 304 := by
  rw [← half_room]; exact half.compiled xs desk w others P h

/-- **Math:** if the pool has at most 2³³ boxes, and only cells in K stay for good, then that's still so after the call, whether it worked or not

**English:** nothing gets lost. Every cell that's left is held by somebody, or it stayed for good before. -/
theorem half_loses_nothing (xs : List UInt64) (desk w : Word) (K : Word → Prop) (n : Nat) (P : Pool) (small : n ≤ 2 ^ 33) (h : Fine leanCounts desk P.bytes.out [.value w (made xs), .forGood K n]) :
    ∃ r : Word × Pool, Returns linux half.code (desk, w, P) r 304 ∧ (r.1 ≠ 0 → Fine leanCounts desk r.2.bytes.out [.value r.1 (made (half xs)), .forGood K n]) ∧ (r.1 = 0 → Fine leanCounts desk r.2.bytes.out [.forGood K n]) := by
  obtain ⟨r, runs, gives, -⟩ := half_compiled xs desk w [.forGood K n] P h
  rw [still_all fun _ _ m => by cases List.mem_singleton.1 m; show n + 8 * (0 + 304 + 1024) ≤ 8 * (2 ^ 31 - 1); omega] at gives
  exact ⟨r, runs, fun z => (gives.found z).1, fun z => (gives.none z).1⟩

example (xs ys : List UInt64) (desk v w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value v (made xs) :: .value w (made ys) :: others)) :
    Makes linux join.code leanCounts desk (desk, v, w, P) (xs ++ ys) others P (join.room xs ys) 288 := join.compiled xs ys desk v w others P h

/-- Two calls, one after the other. What the first one leaves is what the second one wants, and nobody has to think about the counts. -/
example (xs : List UInt64) (desk w : Word) (P : Pool) (h : Fine leanCounts desk P.bytes.out [.value w (made xs)]) (enough : 64 * xs.length ≤ P.bytes.out.left desk) :
    ∃ r : Word × Pool, Returns linux half.code (desk, w, P) r 304 ∧ Makes linux half.code leanCounts desk (desk, r.1, r.2) (half (half xs)) [] r.2 (64 * (half xs).length) 304 := by
  obtain ⟨r, runs, gives, -⟩ := half_compiled xs desk w [] P h
  have : r.1 ≠ 0 := fun z => by have := (gives.none z).2; omega
  exact ⟨r, runs, half_compiled _ desk r.1 [] r.2 (gives.found this).1⟩

/-! ## With an error that you can catch -/

-- It has its own copy of the loop.
theorem orNothing_turn (xs out : List UInt64) : orNothing.making_reverseAux.room xs out = 24 * xs.length := by
  induction xs generalizing out with
  | nil => exact orNothing.making_reverseAux.room.does [] out
  | cons x xs ih => rw [orNothing.making_reverseAux.room.does]; simp only [ih, List.length_cons]; omega
theorem orNothing_loop (xs out : List UInt64) : orNothing.making_loop.room xs out = 64 * xs.length + 24 * out.length := by
  induction xs generalizing out with
  | nil => exact (orNothing.making_loop.room.does [] out).trans ((orNothing_turn out []).trans (by simp))
  | cons x xs ih => rw [orNothing.making_loop.room.does]; simp only [ih, List.length_cons]; omega
theorem orNothing_room (xs : List UInt64) : orNothing.room xs = 64 * xs.length := orNothing_loop xs []

theorem orNothing_compiled (xs : List UInt64) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made xs) :: others)) :
    MakesNew linux orNothing.code leanCounts desk (desk, w, P) (orNothing xs) others P (64 * xs.length) 304 := by
  rw [← orNothing_room]; exact orNothing.compiled xs desk w others P h

/-- What can come of it, whatever the pool looks like. -/
theorem orNothing_says (xs : List UInt64) (enough : Prop) (r : Except OutOfMemory (List UInt64)) :
    (orNothing xs).Comes enough r ↔ r = .ok (half xs) ∨ ¬ enough ∧ r = .ok [] := by
  constructor
  · intro c
    cases c with
    | yes c => cases c; exact .inl rfl
    | no few c => cases c; exact .inr ⟨few, rfl⟩
  · rintro (rfl | ⟨few, rfl⟩)
    · exact .yes .done
    · exact .no few .done

/-- The usual ways to write a `do` block, and one `catch` inside of another. -/
def halfAndOne (o : Option (List UInt64)) (zs : List UInt64) : New (List UInt64) := do
  let some xs := o | return zs
  let mut ys := xs
  try
    ys ← make (half ys) <|> make (ys ++ ys)
  catch e => if zs.isEmpty then throw e else return zs
  unless ys.isEmpty do ys ← make (1 :: ys)
  return ys
compile_def halfAndOne

/-- The code of a function has in it what it calls, and here that's a lot: two loops, and what they need. -/
def bothMaps (xs : List UInt64) : List UInt64 := (xs.map (· / 2)).map (·.wrappingAdd 1)
compile_def bothMaps

end Tests.Making
