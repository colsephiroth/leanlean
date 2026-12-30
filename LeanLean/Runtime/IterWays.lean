import LeanLean.Runtime.RowWays
import Std

/-! # Layer 5: loops over iterators

`for c in s`, `for i in a...=b` and `for x in xs.iter.filter p` all go through an iterator, and Lean writes them all with one loop: take a step, do something, go on from there. Whether that ever ends is a proof for
later, so the loop itself asks `Classical` about it, and nobody can turn that into machine code. Here's the same loop again for an iterator that counts its steps, with a proof that it's the same function.

An iterator's own `step` comes with a proof in its type that speaks of the iterator. So each kind of iterator gets a plain way to say what it is and what it does next. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean

/-! ## One step after the other -/

/-- What an iterator is when the program runs, and what it does next. `left` is a number that gets smaller with each step. -/
class OneByOne (σ β : Type) where
  step   : σ → IterStep σ β
  left   : σ → Nat
  yields : ∀ {s s' x}, step s = .yield s' x → left s' < left s
  skips  : ∀ {s s'}, step s = .skip s' → left s' < left s

section
variable {σ β γ : Type} [OneByOne σ β] {n : Type → Type} [Monad n]

/-- **Math:** over(f, s, a) = a if s is done; over(f, s', a) if s skips to s'; and if s gives x and goes on with s', then f(x, a) >>= (yield(b) ↦ over(f, s', b), done(b) ↦ pure(b))

**English:** `for x in it do …`, from the state `s` on. -/
def overWalk (f : β → γ → n (ForInStep γ)) (s : σ) (a : γ) : n γ :=
  match _h : OneByOne.step s with
  | .yield s' x => f x a >>= fun | .yield a => overWalk f s' a | .done a => pure a
  | .skip s' => overWalk f s' a
  | .done => pure a
termination_by OneByOne.left (β := β) s
decreasing_by all_goals first | exact OneByOne.yields ‹_› | exact OneByOne.skips ‹_›

theorem overWalk_turn (f : β → γ → n (ForInStep γ)) (s : σ) (a : γ) : overWalk f s a = match (OneByOne.step s : IterStep σ β) with
    | .yield s' x => f x a >>= fun | .yield a => overWalk f s' a | .done a => pure a
    | .skip s' => overWalk f s' a
    | .done => pure a := by
  rw [overWalk]; split <;> simp only [*]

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

/-! ## Which iterators can do that -/

/-- An iterator of Lean's that takes the same steps as a plain one. -/
class Walks (α : Type) {β : Type} [Iterator α Id β] where
  {State : Type}
  steps  : OneByOne State β
  enter  : IterM (α := α) Id β → State
  same   : ∀ it : IterM (α := α) Id β, steps.step (enter it) = it.step.run.inflate.val.mapIterator enter

section
variable {α β γ : Type} [Iterator α Id β] {n : Type → Type} [Monad n] [Finite α Id]

theorem default_step [LawfulMonad n] (f : β → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ)
    (P : β → Prop) (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b) (r : n γ)
    (h : r = match it.step.run.inflate with
      | .yield it' x h => f x a >>= fun
        | .yield a => IterM.DefaultConsumers.forIn' (n := n) (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it' a P (fun _ h' => hP _ <| .indirect ⟨_, rfl, h⟩ h') (fun b _ c => do return ⟨← f b c, trivial⟩)
        | .done a => pure a
      | .skip it' h => IterM.DefaultConsumers.forIn' (n := n) (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it' a P (fun _ h' => hP _ <| .indirect ⟨_, rfl, h⟩ h') (fun b _ c => do return ⟨← f b c, trivial⟩)
      | .done _ => pure a) :
    IterM.DefaultConsumers.forIn' (n := n) (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a P hP (fun b _ c => do return ⟨← f b c, trivial⟩) = r := by
  haveI : Nonempty γ := ⟨a⟩
  haveI (x : γ) : Nonempty (n γ) := ⟨pure x⟩
  have wf : IteratorLoop.WellFounded α Id (fun (_ : β) (_ : γ) (_ : ForInStep γ) => True) := IteratorLoop.wellFounded_of_finite
  subst h
  refine (WellFounded.extrinsicFix₃_eq_apply (InvImage.wf _ wf)).trans ?_
  dsimp only
  generalize it.step.run.inflate = s
  match s with
  | .yield it' x h =>
    refine (bind_assoc (f x a) _ _).trans ?_
    refine bind_congr fun s => ?_
    refine (pure_bind _ _).trans ?_
    cases s <;> rfl
  | .skip it' h => rfl
  | .done h => rfl

theorem default_way [LawfulMonad n] [p : Walks α] (f : β → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ) (P : β → Prop) (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b) :
    IterM.DefaultConsumers.forIn' (n := n) (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a P hP (fun b _ c => do return ⟨← f b c, trivial⟩) = @overWalk _ _ _ p.steps n _ f (p.enter it) a := by
  suffices ∀ (k : Nat) (it : IterM (α := α) Id β) (a : γ) (hP : ∀ b, it.IsPlausibleIndirectOutput b → P b), p.steps.left (p.enter it) = k →
      IterM.DefaultConsumers.forIn' (n := n) (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a P hP (fun b _ c => do return ⟨← f b c, trivial⟩) = @overWalk _ _ _ p.steps n _ f (p.enter it) a from this _ it a hP rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro it a hP e
  have same := p.same it
  refine default_step f it a P hP _ ?_
  rw [@overWalk_turn _ _ _ p.steps]
  generalize it.step.run.inflate = s at same
  match s with
  | .yield it' x h =>
    have same : p.steps.step (p.enter it) = .yield (p.enter it') x := same
    rw [same]
    show (f x a >>= _) = (f x a >>= _)
    refine bind_congr fun s => ?_
    cases s with
    | done => rfl
    | yield c => exact (ih _ (e ▸ p.steps.yields same) it' c _ rfl).symm
  | .skip it' h =>
    have same : p.steps.step (p.enter it) = .skip (p.enter it') := same
    rw [same]
    exact (ih _ (e ▸ p.steps.skips same) it' a _ rfl).symm
  | .done h =>
    have same : p.steps.step (p.enter it) = .done := same
    rw [same]

/-- `for x in it do …`, whichever loop the iterator brings along.

**Math:** for x in it, starting with a = overWalk(f, it, a), for every iterator that can say how many steps are left

**English:** `for x in it do …` gives the same as `overWalk`, our own function that calls itself, for every iterator that can say how many steps are left.

**Goal:** Lean's source goes through lists, strings and maps with iterators. This turns such a loop into a function that calls itself, and those we can compile.

**If:**
- `inst`: the iterator ends, `n` is a kind of program where steps go together the usual way, and the iterator brings along Lean's
  own loop or one that does the same.

**Proof:** Lean's loop, which says what one turn does if there's a proof that it ends. And for this kind of iterator, a plain way to say where it is and what it does next, with a number that gets
smaller.
- `default_step`: the iterator ends, so Lean's loop is what one turn of it does.
  Why: the number of steps that are left gets smaller each time. That's the proof that Lean's loop asks for.
- `Walks`: both do the same step.
  Why: that's shown once for each kind of iterator: where Lean's one goes, the plain one goes too, and they give the same thing.
- `end`, `default_way`: from there on, both do the same again.
  Why: there are fewer steps left, and for that many we know it already.

So nothing changes for whoever wrote the function. The claim is about their loop, and it holds for `IO` and everything else that a loop can run in. -/
theorem iter_way [LawfulMonad n] [p : Walks α] [i : IteratorLoop α Id n] [LawfulIteratorLoop α Id n] (f : β → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a (fun b _ c => do return ⟨← f b c, trivial⟩) = @overWalk _ _ _ p.steps n _ f (p.enter it) a := by
  haveI : Internal.LawfulMonadLiftBindFunction (m := Id) (n := n) (fun _ _ g x => g x.run) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [LawfulIteratorLoop.lawful (fun _ _ g x => g x.run) γ it a _ IteratorLoop.wellFounded_of_finite]
  exact default_way f it a _ _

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

/-! ## The producers -/

/-- What goes into a step also comes out. -/
theorem inflated {α β : Type} [i : Iterator α Id β] {it : IterM (α := α) Id β} {x : it.Step} (h : i.step it = pure (.deflate x)) : it.step.run.inflate = x := by
  show Shrink.inflate (i.step it) = x
  rw [h]; exact Shrink.inflate_deflate

section
variable {α : Type}

instance : Walks (ListIterator α) where
  State := List α
  steps := { step := fun | [] => .done | x :: xs => .yield xs x
             left := List.length
             yields := fun {s _ _} h => by cases s <;> cases h; exact Nat.lt_succ_self _
             skips := fun {s _} h => by cases s <;> cases h }
  enter it := it.internalState.list
  same it := by obtain ⟨⟨l⟩⟩ := it; cases l <;> (rw [inflated rfl]; rfl)

instance : Walks (ArrayIterator α) where
  State := Array α × Nat
  steps := { step := fun (xs, i) => if h : i < xs.size then .yield (xs, i + 1) xs[i] else .done
             left := fun (xs, i) => xs.size - i
             yields := fun {s _ _} h => by dsimp only at h; split at h <;> cases h; dsimp only; omega
             skips := fun {s _} h => by dsimp only at h; split at h <;> cases h }
  enter it := (it.internalState.array, it.internalState.pos)
  same it := by rw [inflated rfl]; dsimp only; split <;> rfl

/-- A part of an array: all of it, where the part ends, and where the loop is. -/
instance partOf : OneByOne (Array α × Nat × Nat) α where
  step   := fun (xs, stop, i) => if h : i < stop ∧ i < xs.size then .yield (xs, stop, i + 1) xs[i] else .done
  left   := fun s => s.2.1 - s.2.2
  yields := fun {s _ _} h => by dsimp only at h; split at h <;> cases h; rename_i k; exact Nat.sub_succ_lt_self _ _ k.1
  skips  := fun {s _} h => by dsimp only at h; split at h <;> cases h
theorem part_step (xs : Array α) (stop i : Nat) : partOf.step (xs, stop, i) = if h : i < stop ∧ i < xs.size then .yield (xs, stop, i + 1) xs[i] else .done := rfl
instance : Walks (SubarrayIterator α) where
  State := Array α × Nat × Nat
  steps := partOf
  enter it := (it.internalState.xs.array, it.internalState.xs.stop, it.internalState.xs.start)
  same it := by
    obtain ⟨⟨xs⟩⟩ := it
    have := xs.stop_le_array_size
    rw [inflated rfl, part_step]; dsimp only [SubarrayIterator.step]
    by_cases h : xs.start < xs.stop
    · rw [dite_eq_left h, dite_eq_left ⟨h, by omega⟩]; rfl
    · rw [dite_eq_right h, dite_eq_right (fun k => h k.1)]; rfl

open Std.PRange in
instance [LE α] [DecidableLE α] [UpwardEnumerable α] [Rxc.HasSize α] [Rxc.LawfulHasSize α] : Walks (Rxc.Iterator α) where
  State := Option α × α
  steps := { step := fun | (none, _) => .done | (some a, b) => if a ≤ b then .yield (UpwardEnumerable.succ? a, b) a else .done
             left := fun | (none, _) => 0 | (some a, b) => Rxc.HasSize.size a b
             yields := fun {s s' x} h => by
               obtain ⟨_ | a, b⟩ := s
               · cases h
               · dsimp only at h; split at h
                 · rename_i le; cases h
                   cases e : UpwardEnumerable.succ? x with
                   | none => simp [Rxc.LawfulHasSize.size_eq_one_of_succ?_eq_none _ _ le e]
                   | some b => simp [Rxc.LawfulHasSize.size_eq_succ_of_succ?_eq_some _ _ _ le e]
                 · cases h
             skips := fun {s _} h => by obtain ⟨_ | a, b⟩ := s <;> dsimp only at h <;> (try split at h) <;> cases h }
  enter it := (it.internalState.next, it.internalState.upperBound)
  same it := by
    obtain ⟨⟨_ | a, b⟩⟩ := it <;> rw [inflated rfl]
    · rfl
    · dsimp only [Rxc.Iterator.Monadic.step]; split <;> rfl

open Std.PRange in
instance [LT α] [DecidableLT α] [UpwardEnumerable α] [Rxo.HasSize α] [Rxo.LawfulHasSize α] : Walks (Rxo.Iterator α) where
  State := Option α × α
  steps := { step := fun | (none, _) => .done | (some a, b) => if a < b then .yield (UpwardEnumerable.succ? a, b) a else .done
             left := fun | (none, _) => 0 | (some a, b) => Rxo.HasSize.size a b
             yields := fun {s s' x} h => by
               obtain ⟨_ | a, b⟩ := s
               · cases h
               · dsimp only at h; split at h
                 · rename_i le; cases h
                   cases e : UpwardEnumerable.succ? x with
                   | none => simp [Rxo.LawfulHasSize.size_eq_one_of_succ?_eq_none _ _ le e]
                   | some b => simp [Rxo.LawfulHasSize.size_eq_succ_of_succ?_eq_some _ _ _ le e]
                 · cases h
             skips := fun {s _} h => by obtain ⟨_ | a, b⟩ := s <;> dsimp only at h <;> (try split at h) <;> cases h }
  enter it := (it.internalState.next, it.internalState.upperBound)
  same it := by
    obtain ⟨⟨_ | a, b⟩⟩ := it <;> rw [inflated rfl]
    · rfl
    · dsimp only [Rxo.Iterator.Monadic.step]; split <;> rfl

/-- The numbers from `i` up to `n`, without `n`. -/
@[reducible] def upTo : OneByOne (Nat × Nat) Nat where
  step := fun (i, n) => if i < n then .yield (i + 1, n) i else .done
  left := fun (i, n) => n - i
  yields := fun {s _ _} h => by dsimp only at h; split at h <;> cases h; dsimp only; omega
  skips := fun {s _} h => by dsimp only at h; split at h <;> cases h

theorem upTo_step (i n : Nat) : @OneByOne.step _ _ upTo (i, n) = if i < n then .yield (i + 1, n) i else .done := rfl

/-- For the numbers from 0 on there's always a next one, so nobody has to look whether there is. -/
instance (priority := high) : Walks (Rxc.Iterator Nat) where
  State := Nat × Nat
  steps := upTo
  enter it := match it.internalState.next with | some a => (a, it.internalState.upperBound + 1) | none => (0, 0)
  same it := by
    obtain ⟨⟨_ | a, b⟩⟩ := it <;> rw [inflated rfl]
    · rfl
    · refine (upTo_step ..).trans ?_
      dsimp only [Rxc.Iterator.Monadic.step]
      by_cases h : a ≤ b
      · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
instance (priority := high) : Walks (Rxo.Iterator Nat) where
  State := Nat × Nat
  steps := upTo
  enter it := match it.internalState.next with | some a => (a, it.internalState.upperBound) | none => (0, 0)
  same it := by
    obtain ⟨⟨_ | a, b⟩⟩ := it <;> rw [inflated rfl]
    · rfl
    · refine (upTo_step ..).trans ?_
      dsimp only [Rxo.Iterator.Monadic.step]; split <;> rfl

/-- One place in a string after the other. -/
@[reducible] def places (s : String.Slice) : OneByOne s.Pos { p : s.Pos // p ≠ s.endPos } where
  step := fun p => if h : p = s.endPos then .done else .yield (p.next h) ⟨p, h⟩
  left := fun p => s.utf8ByteSize - p.offset.byteIdx
  yields := fun {p _ _} h => by
    split at h <;> cases h
    rename_i h1
    have h3 := Char.utf8Size_pos (p.get h1)
    have h4 := p.isValidForSlice.le_utf8ByteSize
    simp [String.Slice.Pos.ext_iff, String.Pos.Raw.ext_iff] at h1 ⊢
    omega
  skips := fun {s _} h => by split at h <;> cases h
theorem places_step (s : String.Slice) (p : s.Pos) : @OneByOne.step _ _ (places s) p = if h : p = s.endPos then .done else .yield (p.next h) ⟨p, h⟩ := rfl

open String.Slice in
instance {s : String.Slice} : Walks (PosIterator s) where
  State := s.Pos
  steps := places s
  enter it := it.internalState.currPos
  same it := by
    obtain ⟨⟨p⟩⟩ := it
    rw [places_step]
    show _ = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (if h : p = s.endPos then pure (Shrink.deflate _) else pure (Shrink.deflate _) : Id _)))
    split <;> (dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl)
end

/-! ## What turns one iterator into another -/

/-- What such a function gives, without the promise that comes with it. -/
@[reducible] def outcome {α : Type} (x : PostconditionT Id α) : α := x.operation.run.val

section
variable {α β γ : Type} [Iterator α Id β] [p : Walks α] {l : ⦃α : Type⦄ → Id α → Id α}

@[reducible] def filterMapped {σ : Type} (S : OneByOne σ β) (f : β → Option γ) : OneByOne σ γ where
  step s := match S.step s with
    | .yield s x => (match f x with | none => .skip s | some y => .yield s y)
    | .skip s => .skip s
    | .done => .done
  left := S.left
  yields h := by
    split at h
    · split at h <;> cases h
      exact S.yields ‹_›
    · cases h
    · cases h
  skips h := by
    split at h
    · split at h <;> cases h
      exact S.yields ‹_›
    · cases h; exact S.skips ‹_›
    · cases h

@[reducible] def mapped {σ : Type} (S : OneByOne σ β) (f : β → γ) : OneByOne σ γ where
  step s := match S.step s with
    | .yield s x => .yield s (f x)
    | .skip s => .skip s
    | .done => .done
  left := S.left
  yields h := by split at h <;> cases h; exact S.yields ‹_›
  skips h := by split at h <;> cases h; exact S.skips ‹_›

theorem filterMapped_step {σ : Type} (S : OneByOne σ β) (f : β → Option γ) (s : σ) :
    @OneByOne.step σ γ (filterMapped S f) s = match S.step s with | .yield s x => (match f x with | none => .skip s | some y => .yield s y) | .skip s => .skip s | .done => .done := rfl
theorem mapped_step {σ : Type} (S : OneByOne σ β) (f : β → γ) (s : σ) :
    @OneByOne.step σ γ (mapped S f) s = match S.step s with | .yield s x => .yield s (f x) | .skip s => .skip s | .done => .done := rfl

instance {f : β → PostconditionT Id (Option γ)} : Walks (FilterMap α Id Id (fun ⦃_⦄ => monadLift) f) where
  State := p.State
  steps := filterMapped p.steps fun x => outcome (f x)
  enter it := p.enter it.internalState.inner
  same it := by
    obtain ⟨⟨it⟩⟩ := it
    have same := p.same it
    show (filterMapped p.steps _).step (p.enter it) = IterStep.mapIterator (fun it => p.enter it.internalState.inner) (Subtype.val (Shrink.inflate (Id.run (IterM.step (it.filterMapWithPostcondition f)))))
    rw [filterMapped_step]
    rw [same, IterM.step_filterMapWithPostcondition, show (liftM it.step : Id _) = it.step from rfl]
    dsimp only [bind, Id.run]
    generalize Shrink.inflate it.step = s
    match s with
    | .yield it' x h =>
      dsimp +instances only [IterStep.mapIterator, outcome]
      generalize (f x).operation = y
      match y with
      | ⟨none, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | ⟨some y, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .skip it' h => dsimp only [pure, IterStep.mapIterator]; rw [Shrink.inflate_deflate]; rfl
    | .done h => dsimp only [pure, IterStep.mapIterator]; rw [Shrink.inflate_deflate]

instance {f : β → PostconditionT Id γ} : Walks (Map α Id Id (fun ⦃_⦄ => monadLift) f) where
  State := p.State
  steps := mapped p.steps fun x => outcome (f x)
  enter it := p.enter it.internalState.inner
  same it := by
    obtain ⟨⟨it⟩⟩ := it
    have same := p.same it
    show (mapped p.steps _).step (p.enter it) = IterStep.mapIterator (fun it => p.enter it.internalState.inner) (Subtype.val (Shrink.inflate (Id.run (IterM.step (it.mapWithPostcondition f)))))
    rw [mapped_step]
    rw [same, IterM.step_mapWithPostcondition, show (liftM it.step : Id _) = it.step from rfl]
    dsimp only [bind, Id.run]
    generalize Shrink.inflate it.step = s
    match s with
    | .yield it' x h => dsimp only [pure, IterStep.mapIterator]; rw [Shrink.inflate_deflate]; rfl
    | .skip it' h => dsimp only [pure, IterStep.mapIterator]; rw [Shrink.inflate_deflate]; rfl
    | .done h => dsimp only [pure, IterStep.mapIterator]; rw [Shrink.inflate_deflate]
end

end LeanLean
