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

/-- **Math:** left((l, k, r)) = l

**English:** what's on the left. With nothing in the tree, that's nothing. -/
@[noinline] def leftOf (t : Impl α β) : Impl α β := match t with | .leaf => .leaf | .inner _ _ _ l _ => l
/-- **Math:** right((l, k, r)) = r

**English:** what's on the right. -/
@[noinline] def rightOf (t : Impl α β) : Impl α β := match t with | .leaf => .leaf | .inner _ _ _ _ r => r
/-- **Math:** withLeft((l, k, r), a) = (a, k, r)

**English:** the same tree with something else on its left. -/
@[noinline] def withLeft (t a : Impl α β) : Impl α β := match t with | .leaf => a | .inner _ k v _ r => node k v a r
/-- **Math:** withRight((l, k, r), b) = (l, k, b)

**English:** the same tree with something else on its right. -/
@[noinline] def withRight (t b : Impl α β) : Impl α β := match t with | .leaf => b | .inner _ k v l _ => node k v l b
/-- **Math:** withBoth((l, k, r), a, b) = (a, k, b)

**English:** only what's at the top stays. -/
@[noinline] def withBoth (t a b : Impl α β) : Impl α β := match t with | .leaf => a | .inner _ k v _ _ => node k v a b

/-- **Math:** few(a, b) ⟺ |a| + |b| ≤ 1 -/
@[noinline] def few (a b : Impl α β) : Bool := decide (a.size + b.size ≤ 1)
/-- **Math:** under2(a, b) ⟺ |a| < 2 · |b| -/
@[noinline] def under2 (a b : Impl α β) : Bool := decide (a.size < 2 * b.size)
/-- **Math:** over3(a, b) ⟺ 3 · |a| < |b| -/
@[noinline] def over3 (a b : Impl α β) : Bool := decide (3 * a.size < b.size)

/-- **Math:** with r = (rl, rk, rr), turnLeft(l, k, r) = ((l, k, rl), rk, rr) if |rl| < 2 · |rr|, and ((l, k, a), b, (c, rk, rr)) if not, where rl = (a, b, c). If |l| + |r| ≤ 1, it's (l, k, r)

**English:** the right side is too large, so its first cell goes to the top. If most of what's too much is in the middle, then it's the first cell from there. With only one thing in both of them, there's nothing to turn. -/
@[noinline] def turnLeft (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if few l r then node k v l r else
  let m := leftOf r
  if under2 m (rightOf r) then withLeft r (node k v l m) else
  match m with
  | .leaf => withLeft r (node k v l .leaf)
  | .inner .. => withBoth m (node k v l (leftOf m)) (withLeft r (rightOf m))

/-- The same when the left side is too large. -/
@[noinline] def turnRight (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if few l r then node k v l r else
  let m := rightOf l
  if under2 m (leftOf l) then withRight l (node k v m r) else
  match m with
  | .leaf => withRight l (node k v .leaf r)
  | .inner .. => withBoth m (withRight l (leftOf m)) (node k v (rightOf m) r)

/-- **Math:** evenly(l, k, r) = turnLeft(l, k, r) if 3 · |l| < |r|, turnRight(l, k, r) if 3 · |r| < |l|, and (l, k, r) if neither

**English:** put `k` and `v` between two trees, so that neither side gets to have more than three times as much in it as the other. -/
@[noinline] def evenly (k : α) (v : β k) (l r : Impl α β) : Impl α β :=
  if over3 l r then turnLeft k v l r
  else if over3 r l then turnRight k v l r
  else node k v l r

theorem evenly_is (k : α) (v : β k) (l r : Impl α β) : balanceₘ k v l r = evenly k v l r := by
  have left (l : Impl α β) (s rk rv rl rr) (h : ¬few l (Impl.inner s rk rv rl rr)) : rotateL k v l rk rv rl rr = turnLeft k v l (.inner s rk rv rl rr) := by
    rw [turnLeft.eq_def, ite_eq_right h, rotateL.eq_def]; simp only [ratio, leftOf, rightOf, under2]; by_cases h : rl.size < 2 * rr.size
    · rw [ite_eq_left h]; exact (ite_eq_left (decide_eq_true h)).symm
    · rw [ite_eq_right h]; refine .trans ?_ (ite_eq_right fun is => h (of_decide_eq_true is)).symm; cases rl <;> rfl
  have right (r : Impl α β) (s lk lv ll lr) (h : ¬few (Impl.inner s lk lv ll lr) r) : rotateR k v lk lv ll lr r = turnRight k v (.inner s lk lv ll lr) r := by
    rw [turnRight.eq_def, ite_eq_right h, rotateR.eq_def]; simp only [ratio, leftOf, rightOf, under2]; by_cases h : lr.size < 2 * ll.size
    · rw [ite_eq_left h]; exact (ite_eq_left (decide_eq_true h)).symm
    · rw [ite_eq_right h]; refine .trans ?_ (ite_eq_right fun is => h (of_decide_eq_true is)).symm; cases lr <;> rfl
  rw [balanceₘ, evenly]
  by_cases h : l.size + r.size ≤ 1
  · have h' : few l r = true := decide_eq_true h
    rw [ite_eq_left h, turnLeft.eq_def, turnRight.eq_def, ite_eq_left h', ite_eq_left h']; simp only [ite_self]; rfl
  · have h' : ¬few l r = true := fun is => h (of_decide_eq_true is)
    rw [ite_eq_right h]
    by_cases h₁ : 3 * l.size < r.size
    · rw [dite_eq_left (show r.size > delta * l.size from h₁), ite_eq_left (show over3 l r = true from decide_eq_true h₁)]
      cases r with
      | leaf => simp [size] at h₁
      | inner s rk rv rl rr => exact left _ _ _ _ _ _ h'
    · rw [dite_eq_right (show ¬r.size > delta * l.size from h₁), ite_eq_right (show ¬over3 l r = true from fun is => h₁ (of_decide_eq_true is))]
      by_cases h₂ : 3 * r.size < l.size
      · rw [dite_eq_left (show l.size > delta * r.size from h₂), ite_eq_left (show over3 r l = true from decide_eq_true h₂)]
        cases l with
        | leaf => simp [size] at h₂
        | inner s lk lv ll lr => exact right _ _ _ _ _ _ h'
      · rw [dite_eq_right (show ¬l.size > delta * r.size from h₂), ite_eq_right (show ¬over3 r l = true from fun is => h₂ (of_decide_eq_true is))]; rfl

/-- **Math:** the tree without the first thing in it

**English:** it goes down on the left until there's nothing more on the left. What's there goes, and on the way back the trees get turned if that made one side too large. -/
@[noinline] def withoutFirst (t : Impl α β) : Impl α β := match t with
  | .leaf => .leaf
  | .inner _ k v l r => match l with
    | .leaf => r
    | .inner .. => evenly k v (withoutFirst l) r
/-- The same for the last thing in it. -/
@[noinline] def withoutLast (t : Impl α β) : Impl α β := match t with
  | .leaf => .leaf
  | .inner _ k v l r => match r with
    | .leaf => l
    | .inner .. => evenly k v l (withoutLast r)
/-- **Math:** underFirst(t, a, b) = evenly(a, k, b), where k is the first key in t

**English:** it takes the first thing from `t` and puts that between `a` and `b`. -/
@[noinline] def underFirst (t a b : Impl α β) : Impl α β := match t with
  | .leaf => a
  | .inner _ k v l _ => match l with
    | .leaf => evenly k v a b
    | .inner .. => underFirst l a b
/-- The same with the last thing from `t`. -/
@[noinline] def underLast (t a b : Impl α β) : Impl α β := match t with
  | .leaf => a
  | .inner _ k v _ r => match r with
    | .leaf => evenly k v a b
    | .inner .. => underLast r a b

/-- **Math:** joined(l, r) = evenly(l, k, r ∖ {k}) with the first k in r, if |l| < |r|, and evenly(l ∖ {k}, k, r) with the last k in l if not

**English:** one tree from two, after what was between them is gone. Something from the larger one goes to the top. Lean's own version goes down the tree once and answers with three things, and this one goes down twice and answers with a tree. -/
@[noinline] def joined (l r : Impl α β) : Impl α β := match l with
  | .leaf => r
  | .inner .. => match r with
    | .leaf => l
    | .inner .. => if l.size < r.size then underFirst r l (withoutFirst r) else underLast l (withoutLast l) r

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

theorem first_way (k : α) (v : β k) (l r : Impl α β) (hl hr hlr) (s : Nat) :
    withoutFirst (.inner s k v l r) = (minView k v l r hl hr hlr).tree.impl ∧ ∀ a b, underFirst (.inner s k v l r) a b = evenly (minView k v l r hl hr hlr).k (minView k v l r hl hr hlr).v a b := by
  induction l generalizing k v r s with
  | leaf => exact ⟨rfl, fun _ _ => rfl⟩
  | inner s' k' v' l' r' ih _ =>
    obtain ⟨h, h'⟩ := ih k' v' r' hl.left hl.right hl.at_root s'
    constructor
    · rw [withoutFirst.eq_def]; dsimp only; rw [h, minView]; exact (balanceRErase_way ..).symm
    · intro a b; rw [underFirst.eq_def]; dsimp only; rw [h', minView]
theorem last_way (k : α) (v : β k) (l r : Impl α β) (hl hr hlr) (s : Nat) :
    withoutLast (.inner s k v l r) = (maxView k v l r hl hr hlr).tree.impl ∧ ∀ a b, underLast (.inner s k v l r) a b = evenly (maxView k v l r hl hr hlr).k (maxView k v l r hl hr hlr).v a b := by
  induction r generalizing k v l s with
  | leaf => exact ⟨rfl, fun _ _ => rfl⟩
  | inner s' k' v' l' r' _ ih =>
    obtain ⟨h, h'⟩ := ih k' v' l' hr.left hr.right hr.at_root s'
    constructor
    · rw [withoutLast.eq_def]; dsimp only; rw [h, maxView]; exact (balanceLErase_way ..).symm
    · intro a b; rw [underLast.eq_def]; dsimp only; rw [h', maxView]

/-- **Math:** glue(l, r) = joined(l, r), if l and r are in balance, and both together would be too

**English:** Lean's way to make one tree from two gives the same tree as this one. -/
theorem glue_way (h) : glue l r hl hr h = joined l r := by
  cases l with
  | leaf => rfl
  | inner s k v l₁ l₂ => cases r with
    | leaf => rfl
    | inner s' k' v' r₁ r₂ =>
      rw [glue, joined]; dsimp only
      split
      · rename_i h; refine .trans ?_ (ite_eq_left h).symm; rw [(first_way k' v' r₁ r₂ hr.left hr.right hr.at_root s').1, (first_way k' v' r₁ r₂ hr.left hr.right hr.at_root s').2]; exact balanceLErase_way ..
      · rename_i h; refine .trans ?_ (ite_eq_right h).symm; rw [(last_way k v l₁ l₂ hl.left hl.right hl.at_root s).1, (last_way k v l₁ l₂ hl.left hl.right hl.at_root s).2]; exact balanceRErase_way ..
end

end LeanLean
