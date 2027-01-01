import Std

/-! # Layer 5: keeping a tree map in balance

Lean's `TreeMap` is a tree where each cell says how many things are in it. After `insert` and `erase`, one side can be too large, and then a few cells change places. Lean has four functions for that: `balanceL` and `balanceR` for after an
`insert`, `balanceLErase` and `balanceRErase` for after an `erase`. Each one only asks what can be wrong at that point, and has every case written out. That's quick, and it's a lot of code: ten ways or more to go on, four times.

Here's one short function for all four of them. It asks which side is too large, turns the tree there, and counts again what's in the new cells. Those are three at most, so counting costs little. Lean's own proofs about tree maps go by way
of a function like that too, `balanceₘ`, and it says there that the four are the same as that one. So that's most of the proof. Each of these is marked `@[noinline]`, so a program has its code only once for each type of tree. -/

open Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

namespace LeanLean

section
variable {α : Type} {β : α → Type}

/-- **Math:** node(k, v, l, r) = inner(|l| + 1 + |r|, k, v, l, r)

**English:** a new cell with two trees below it, and how many things that is together. -/
@[noinline] def node (k : α) (v : β k) (l r : Impl α β) : Impl α β := .inner (l.size + 1 + r.size) k v l r

/-- **Math:** with r = (rl, rk, rr), turnLeft(l, k, r) = ((l, k, rl), rk, rr) if |rl| < 2 · |rr|, and ((l, k, a), b, (c, rk, rr)) if not, where rl = (a, b, c). If |l| + |r| ≤ 1, it's (l, k, r)

**English:** the right side is too large, so its first cell goes to the top. If most of what's too much is in the middle, then it's the first cell from there. With only one thing in both of them, there's nothing to turn. -/
@[noinline] def turnLeft (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if l.size + r.size ≤ 1 then node k v l r else
  match r with
  | .leaf => node k v l .leaf
  | .inner _ rk rv rl rr =>
    if rl.size < 2 * rr.size then node rk rv (node k v l rl) rr else
    match rl with
    | .leaf => node rk rv (node k v l .leaf) rr
    | .inner _ mk mv ml mr => node mk mv (node k v l ml) (node rk rv mr rr)

/-- The same when the left side is too large. -/
@[noinline] def turnRight (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if l.size + r.size ≤ 1 then node k v l r else
  match l with
  | .leaf => node k v .leaf r
  | .inner _ lk lv ll lr =>
    if lr.size < 2 * ll.size then node lk lv ll (node k v lr r) else
    match lr with
    | .leaf => node lk lv ll (node k v .leaf r)
    | .inner _ mk mv ml mr => node mk mv (node lk lv ll ml) (node k v mr r)

/-- **Math:** evenly(l, k, r) = turnLeft(l, k, r) if 3 · |l| < |r|, turnRight(l, k, r) if 3 · |r| < |l|, and (l, k, r) if neither

**English:** put `k` and `v` between two trees, so that neither side gets to have more than three times as much in it as the other. -/
@[noinline] def evenly (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if 3 * l.size < r.size then turnLeft k v l r
  else if 3 * r.size < l.size then turnRight k v l r
  else node k v l r

theorem evenly_is (k : α) (v : β k) (l r : Impl α β) : balanceₘ k v l r = evenly k v l r := by
  have left (l : Impl α β) (s rk rv rl rr) (h : ¬l.size + (Impl.inner s rk rv rl rr).size ≤ 1) : rotateL k v l rk rv rl rr = turnLeft k v l (.inner s rk rv rl rr) := by
    rw [turnLeft.eq_def, ite_eq_right h, rotateL.eq_def]; simp only [ratio]; by_cases h : rl.size < 2 * rr.size
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; cases rl <;> rfl
  have right (r : Impl α β) (s lk lv ll lr) (h : ¬(Impl.inner s lk lv ll lr).size + r.size ≤ 1) : rotateR k v lk lv ll lr r = turnRight k v (.inner s lk lv ll lr) r := by
    rw [turnRight.eq_def, ite_eq_right h, rotateR.eq_def]; simp only [ratio]; by_cases h : lr.size < 2 * ll.size
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; cases lr <;> rfl
  rw [balanceₘ, evenly]
  by_cases h : l.size + r.size ≤ 1
  · rw [ite_eq_left h, turnLeft.eq_def, turnRight.eq_def, ite_eq_left h, ite_eq_left h]; simp only [ite_self]; rfl
  · rw [ite_eq_right h]
    by_cases h₁ : 3 * l.size < r.size
    · rw [dite_eq_left (show r.size > delta * l.size from h₁), ite_eq_left h₁]
      cases r with
      | leaf => simp [size] at h₁
      | inner s rk rv rl rr => exact left _ _ _ _ _ _ h
    · rw [dite_eq_right (show ¬r.size > delta * l.size from h₁), ite_eq_right h₁]
      by_cases h₂ : 3 * r.size < l.size
      · rw [dite_eq_left (show l.size > delta * r.size from h₂), ite_eq_left h₂]
        cases l with
        | leaf => simp [size] at h₂
        | inner s lk lv ll lr => exact right _ _ _ _ _ _ h
      · rw [dite_eq_right (show ¬l.size > delta * r.size from h₂), ite_eq_right h₂]; rfl

variable (k : α) (v : β k) (l r : Impl α β) (hl : l.Balanced) (hr : r.Balanced)

/-- **Math:** balance(l, k, r) = evenly(l, k, r), if l and r are in balance, and one of them has at most one thing too many or too few in it

**English:** the version with every case written out gives the same tree as the short one. -/
theorem balance_way (h) : balance k v l r hl hr h = evenly k v l r := by rw [balance_eq_balance!, balance!_eq_balanceₘ hl hr h, evenly_is]
/-- The same after something new went into the left side. -/
theorem balanceL_way (h) : balanceL k v l r hl hr h = evenly k v l r := by rw [balanceL_eq_balance, balance_way]
/-- The same after something new went into the right side. -/
theorem balanceR_way (h) : balanceR k v l r hl hr h = evenly k v l r := by rw [balanceR_eq_balance, balance_way]
/-- The same after something went away from the right side. -/
theorem balanceLErase_way (h) : balanceLErase k v l r hl hr h = evenly k v l r := by rw [balanceLErase_eq_balance, balance_way]
/-- The same after something went away from the left side. -/
theorem balanceRErase_way (h) : balanceRErase k v l r hl hr h = evenly k v l r := by rw [balanceRErase_eq_balance, balance_way]
end

end LeanLean
