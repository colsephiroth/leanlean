import LeanLean.Runtime.Core.PieceWays
import LeanLean.Runtime.Alloc.RowFill

/-! # Layer 5: everything that an iterator gives, in an array or a list

`IterWays.lean` has the loop that goes through an iterator one step after the other. Here's what Lean has for putting all of it into a new array or a new list. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean

section
variable {σ β : Type} [OneByOne σ β]

/-- Everything from the state `s` on, behind `ys`. -/
def pushWalk (s : σ) (ys : Array β) : Array β :=
  match _h : OneByOne.step s with
  | .yield s' x => pushWalk s' (ys.push x)
  | .skip s' => pushWalk s' ys
  | .done => ys
termination_by OneByOne.left (β := β) s
decreasing_by all_goals first | exact OneByOne.yields ‹_› | exact OneByOne.skips ‹_›

theorem pushWalk_turn (s : σ) (ys : Array β) : pushWalk s ys = match (OneByOne.step s : IterStep σ β) with
    | .yield s' x => pushWalk s' (ys.push x)
    | .skip s' => pushWalk s' ys
    | .done => ys := by
  rw [pushWalk]; split <;> simp only [*]

theorem pushWalk_is (s : σ) (ys : Array β) : pushWalk s ys = overWalk (n := Id) (fun x ys => pure (.yield (ys.push x))) s ys := by
  fun_induction pushWalk s ys with
  | case1 s ys s' x e ih => rw [ih]; conv => rhs; rw [overWalk_turn, e]
                            rfl
  | case2 s ys s' e ih => rw [ih]; conv => rhs; rw [overWalk_turn, e]
  | case3 s ys e => rw [overWalk_turn, e]; rfl

/-- Everything from the state `s` on, the last one first, in front of `ys`. -/
def consWalk (s : σ) (ys : List β) : List β :=
  match _h : OneByOne.step s with
  | .yield s' x => consWalk s' (x :: ys)
  | .skip s' => consWalk s' ys
  | .done => ys
termination_by OneByOne.left (β := β) s
decreasing_by all_goals first | exact OneByOne.yields ‹_› | exact OneByOne.skips ‹_›

theorem consWalk_turn (s : σ) (ys : List β) : consWalk s ys = match (OneByOne.step s : IterStep σ β) with
    | .yield s' x => consWalk s' (x :: ys)
    | .skip s' => consWalk s' ys
    | .done => ys := by
  rw [consWalk]; split <;> simp only [*]
end

section
variable {α β : Type} [Iterator α Id β] [Finite α Id]

theorem push_way [p : Walks α] (it : IterM (α := α) Id β) (ys : Array β) : IterM.toArray.go it ys = @pushWalk _ _ p.steps (p.enter it) ys := by
  suffices ∀ (k : Nat) (it : IterM (α := α) Id β) (ys : Array β), p.steps.left (p.enter it) = k → IterM.toArray.go it ys = @pushWalk _ _ p.steps (p.enter it) ys from this _ it ys rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro it ys e
  have same := p.same it
  rw [@pushWalk_turn _ _ p.steps, IterM.toArray.go]
  refine (WellFounded.extrinsicFix₂_eq_apply (InvImage.wf _ WellFoundedRelation.wf)).trans ?_
  dsimp only [bind, Id.run] at same ⊢
  generalize Shrink.inflate it.step = s at same ⊢
  match s with
  | .yield it' x h =>
    have same : p.steps.step (p.enter it) = .yield (p.enter it') x := same
    rw [same]
    exact ih _ (e ▸ p.steps.yields same) it' _ rfl
  | .skip it' h =>
    have same : p.steps.step (p.enter it) = .skip (p.enter it') := same
    rw [same]
    exact ih _ (e ▸ p.steps.skips same) it' _ rfl
  | .done h =>
    have same : p.steps.step (p.enter it) = .done := same
    rw [same]; rfl

theorem cons_way [p : Walks α] (it : IterM (α := α) Id β) (ys : List β) : IterM.toListRev.go it ys = @consWalk _ _ p.steps (p.enter it) ys := by
  suffices ∀ (k : Nat) (it : IterM (α := α) Id β) (ys : List β), p.steps.left (p.enter it) = k → IterM.toListRev.go it ys = @consWalk _ _ p.steps (p.enter it) ys from this _ it ys rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro it ys e
  have same := p.same it
  rw [@consWalk_turn _ _ p.steps, IterM.toListRev.go]
  refine (WellFounded.extrinsicFix₂_eq_apply (InvImage.wf _ WellFoundedRelation.wf)).trans ?_
  dsimp only [bind, Id.run] at same ⊢
  generalize Shrink.inflate it.step = s at same ⊢
  match s with
  | .yield it' x h =>
    have same : p.steps.step (p.enter it) = .yield (p.enter it') x := same
    rw [same]
    exact ih _ (e ▸ p.steps.yields same) it' _ rfl
  | .skip it' h =>
    have same : p.steps.step (p.enter it) = .skip (p.enter it') := same
    rw [same]
    exact ih _ (e ▸ p.steps.skips same) it' _ rfl
  | .done h =>
    have same : p.steps.step (p.enter it) = .done := same
    rw [same]; rfl

omit [Finite α Id] in
/-- A list gets made from its end, so everything goes into an array first. -/
theorem collect_way (it : IterM (α := α) Id β) : IterM.toList it = have xs := IterM.toArray.go it #[]; goBack List.cons xs xs.size [] := by
  show Array.toList _ = goBack List.cons _ _ []
  rw [← toList_way]; rfl

end

section
variable {α β : Type} [Iterator α Id β] [p : Walks α] [Finite α Id]

/-- Everything into an array is a loop too, and so is everything into a list, the last one first. -/
theorem push_each_way (it : IterM (α := α) Id β) (ys : Array β) : IterM.toArray.go it ys = (anyLoop (n := Id) it ys fun x ys => pure (.yield (ys.push x))) := by
  rw [push_way, anyLoop, iter_way (i := IteratorLoop.defaultImplementation)]; exact @pushWalk_is _ _ p.steps _ _
theorem cons_each_way (it : IterM (α := α) Id β) (ys : List β) : IterM.toListRev.go it ys = (anyLoop (n := Id) it ys fun x ys => pure (.yield (x :: ys))) := by
  rw [cons_way, anyLoop, iter_way (i := IteratorLoop.defaultImplementation)]
  generalize p.enter it = s
  fun_induction @consWalk _ _ p.steps s ys with
  | case1 s ys s' x e ih => rw [ih]; conv => rhs; rw [@overWalk_turn _ _ _ p.steps, e]
                            rfl
  | case2 s ys s' e ih => rw [ih]; conv => rhs; rw [@overWalk_turn _ _ _ p.steps, e]
  | case3 s ys e => rw [@overWalk_turn _ _ _ p.steps, e]; rfl
end

/-! ## Numbers -/

theorem push_upTo (start stop : Nat) (ys : Array Nat) : @pushWalk _ _ upTo (start, stop) ys = pushRange stop start ys := by
  fun_induction pushRange stop start ys with
  | case1 i ys h ih => rw [@pushWalk_turn _ _ upTo, upTo_step, ite_eq_left h]; exact ih
  | case2 i ys h => rw [@pushWalk_turn _ _ upTo, upTo_step, ite_eq_right h]

theorem push_closed_way (start stop : Nat) (ys : Array Nat) : IterM.toArray.go (⟨⟨some start, stop⟩⟩ : IterM (α := Rxc.Iterator Nat) Id Nat) ys = pushRange (stop + 1) start ys := (push_way ..).trans (push_upTo ..)

theorem push_open_way (start stop : Nat) (ys : Array Nat) : IterM.toArray.go (⟨⟨some start, stop⟩⟩ : IterM (α := Rxo.Iterator Nat) Id Nat) ys = pushRange stop start ys := (push_way ..).trans (push_upTo ..)

end LeanLean
