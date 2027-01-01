import LeanLean.Runtime.Core.IterWays
import LeanLean.Lint.Panic

/-! # Layer 5: more kinds of iterators

What each of Lean's other iterators does next, written plainly: the first few, everything after the first few, two side by side, the letters from the back, and the pieces between the places where a letter fits. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean

section
variable {α β γ : Type} [Iterator α Id β] [p : Walks α]

/-! ## The first ones, and the rest -/

-- At 0, `k - 1` stays 0, and that's meant: then it's all of them. Lean's own iterator does the same.
set_option linter.panic false in
/-- `it.take n`. Lean counts from `n + 1` down to 1, and 0 means all of them. -/
@[reducible] def taking {σ : Type} (S : OneByOne σ β) : OneByOne (Nat × σ) β where
  step := fun (k, s) => if k = 1 then .done else match S.step s with
    | .yield s x => .yield (k - 1, s) x
    | .skip s => .skip (k, s)
    | .done => .done
  left := fun (_, s) => S.left s
  yields h := by dsimp only at h; split at h <;> (try split at h) <;> cases h; exact S.yields ‹_›
  skips h := by dsimp only at h; split at h <;> (try split at h) <;> cases h; exact S.skips ‹_›

theorem taking_step {σ : Type} (S : OneByOne σ β) (k : Nat) (s : σ) : @OneByOne.step _ _ (taking S) (k, s) = if k = 1 then .done else match S.step s with
    | .yield s x => .yield (k - 1, s) x
    | .skip s => .skip (k, s)
    | .done => .done := rfl

instance : Walks (Take α Id) where
  State := Nat × p.State
  steps := taking p.steps
  enter it := (it.internalState.countdown, p.enter it.internalState.inner)
  same it := by
    obtain ⟨⟨k, it, fin⟩⟩ := it
    have same := p.same it
    show (taking p.steps).step (k, p.enter it) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run (Take.instIterator.step ⟨⟨k, it, fin⟩⟩))))
    rw [taking_step]
    dsimp +instances only [Take.instIterator, Id.run]
    split
    · dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    · rw [same]
      dsimp only [bind, Id.run]
      generalize Shrink.inflate it.step = s
      match s with
      | .yield it' x h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .skip it' h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .done h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl

/-- `it.drop n` -/
@[reducible] def dropping {σ : Type} (S : OneByOne σ β) : OneByOne (Nat × σ) β where
  step := fun (k, s) => match S.step s with
    | .yield s x => if k = 0 then .yield (0, s) x else .skip (k - 1, s)
    | .skip s => .skip (k, s)
    | .done => .done
  left := fun (_, s) => S.left s
  yields h := by dsimp only at h; split at h <;> (try split at h) <;> cases h; exact S.yields ‹_›
  skips h := by dsimp only at h; split at h <;> (try split at h) <;> cases h <;> first | exact S.skips ‹_› | exact S.yields ‹_›

theorem dropping_step {σ : Type} (S : OneByOne σ β) (k : Nat) (s : σ) : @OneByOne.step _ _ (dropping S) (k, s) = match S.step s with
    | .yield s x => if k = 0 then .yield (0, s) x else .skip (k - 1, s)
    | .skip s => .skip (k, s)
    | .done => .done := rfl

instance : Walks (Drop α Id β) where
  State := Nat × p.State
  steps := dropping p.steps
  enter it := (it.internalState.remaining, p.enter it.internalState.inner)
  same it := by
    obtain ⟨⟨k, it⟩⟩ := it
    have same := p.same it
    show (dropping p.steps).step (k, p.enter it) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run (Drop.instIterator.step ⟨⟨k, it⟩⟩))))
    rw [dropping_step, same]
    dsimp +instances only [Drop.instIterator, bind, Id.run]
    generalize Shrink.inflate it.step = s
    match s, k with
    | .yield it' x h, 0 => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .yield it' x h, k + 1 => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .skip it' h, k => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .done h, k => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl

/-- `it.takeWhile f` -/
@[reducible] def takingWhile {σ : Type} (S : OneByOne σ β) (f : β → Bool) : OneByOne σ β where
  step := fun s => match S.step s with
    | .yield s x => if f x then .yield s x else .done
    | .skip s => .skip s
    | .done => .done
  left := S.left
  yields h := by split at h <;> (try split at h) <;> cases h; exact S.yields ‹_›
  skips h := by split at h <;> (try split at h) <;> cases h; exact S.skips ‹_›

theorem takingWhile_step {σ : Type} (S : OneByOne σ β) (f : β → Bool) (s : σ) : @OneByOne.step _ _ (takingWhile S f) s = match S.step s with
    | .yield s x => if f x then .yield s x else .done
    | .skip s => .skip s
    | .done => .done := rfl

instance {f : β → PostconditionT Id (ULift Bool)} : Walks (TakeWhile α Id β f) where
  State := p.State
  steps := takingWhile p.steps fun x => (outcome (f x)).down
  enter it := p.enter it.internalState.inner
  same it := by
    obtain ⟨⟨it⟩⟩ := it
    have same := p.same it
    show (takingWhile p.steps _).step (p.enter it) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run (TakeWhile.instIterator.step ⟨⟨it⟩⟩))))
    rw [takingWhile_step, same]
    dsimp +instances only [TakeWhile.instIterator, bind, Id.run]
    generalize Shrink.inflate it.step = s
    match s with
    | .yield it' x h =>
      dsimp +instances only [IterStep.mapIterator, outcome]
      generalize (f x).operation = y
      match y with
      | ⟨.up true, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | ⟨.up false, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .skip it' h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .done h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl

/-- `it.dropWhile f` -/
@[reducible] def droppingWhile {σ : Type} (S : OneByOne σ β) (f : β → Bool) : OneByOne (Bool × σ) β where
  step := fun (d, s) => match S.step s with
    | .yield s x => if d = true then (if f x then .skip (true, s) else .yield (false, s) x) else .yield (false, s) x
    | .skip s => .skip (d, s)
    | .done => .done
  left := fun (_, s) => S.left s
  yields h := by dsimp only at h; split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> exact S.yields ‹_›
  skips h := by dsimp only at h; split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> first | exact S.skips ‹_› | exact S.yields ‹_›

theorem droppingWhile_step {σ : Type} (S : OneByOne σ β) (f : β → Bool) (d : Bool) (s : σ) : @OneByOne.step _ _ (droppingWhile S f) (d, s) = match S.step s with
    | .yield s x => if d = true then (if f x then .skip (true, s) else .yield (false, s) x) else .yield (false, s) x
    | .skip s => .skip (d, s)
    | .done => .done := rfl

instance {f : β → PostconditionT Id (ULift Bool)} : Walks (DropWhile α Id β f) where
  State := Bool × p.State
  steps := droppingWhile p.steps fun x => (outcome (f x)).down
  enter it := (it.internalState.dropping, p.enter it.internalState.inner)
  same it := by
    obtain ⟨⟨d, it⟩⟩ := it
    have same := p.same it
    show (droppingWhile p.steps _).step (d, p.enter it) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run (DropWhile.instIterator.step ⟨⟨d, it⟩⟩))))
    rw [droppingWhile_step, same]
    dsimp +instances only [DropWhile.instIterator, bind, Id.run]
    generalize Shrink.inflate it.step = s
    match s, d with
    | .yield it' x h, true =>
      dsimp only [IterStep.mapIterator]
      rw [dite_eq_left rfl]
      dsimp +instances only [outcome]
      generalize (f x).operation = y
      match y with
      | ⟨.up true, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | ⟨.up false, h'⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .yield it' x h, false => dsimp only [pure]; rw [dite_eq_right (by simp), Shrink.inflate_deflate]; rfl
    | .skip it' h, d => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | .done h, d => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
end

/-! ## Two side by side -/

section
variable {α₁ α₂ β₁ β₂ : Type} [Iterator α₁ Id β₁] [Iterator α₂ Id β₂] [p : Walks α₁] [q : Walks α₂]

/-- `a.zip b`: first one from `a`, which waits there until `b` has one too. -/
@[reducible] def zipping {σ τ : Type} (S : OneByOne σ β₁) (T : OneByOne τ β₂) : OneByOne (σ × Option β₁ × τ) (β₁ × β₂) where
  step := fun
    | (s, none, t) => (match S.step s with
      | .yield s x => .skip (s, some x, t)
      | .skip s => .skip (s, none, t)
      | .done => .done)
    | (s, some x, t) => (match T.step t with
      | .yield t y => .yield (s, none, t) (x, y)
      | .skip t => .skip (s, some x, t)
      | .done => .done)
  left := fun (s, _, t) => S.left s + T.left t
  yields h := by
    split at h <;> split at h <;> cases h
    exact Nat.add_lt_add_left (T.yields ‹_›) _
  skips h := by
    split at h <;> split at h <;> cases h
    · exact Nat.add_lt_add_right (S.yields ‹_›) _
    · exact Nat.add_lt_add_right (S.skips ‹_›) _
    · exact Nat.add_lt_add_left (T.skips ‹_›) _

theorem zipping_none {σ τ : Type} (S : OneByOne σ β₁) (T : OneByOne τ β₂) (s : σ) (t : τ) : @OneByOne.step _ _ (zipping S T) (s, none, t) = match S.step s with
    | .yield s x => .skip (s, some x, t)
    | .skip s => .skip (s, none, t)
    | .done => .done := rfl
theorem zipping_some {σ τ : Type} (S : OneByOne σ β₁) (T : OneByOne τ β₂) (s : σ) (x : β₁) (t : τ) : @OneByOne.step _ _ (zipping S T) (s, some x, t) = match T.step t with
    | .yield t y => .yield (s, none, t) (x, y)
    | .skip t => .skip (s, some x, t)
    | .done => .done := rfl

instance : Walks (Zip α₁ Id α₂ β₂) where
  State := p.State × Option β₁ × q.State
  steps := zipping p.steps q.steps
  enter it := (p.enter it.internalState.left, (match it.internalState.memoizedLeft with | none => none | some x => some x.val), q.enter it.internalState.right)
  same it := by
    obtain ⟨⟨a, m, b⟩⟩ := it
    show _ = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run (Zip.instIterator.step ⟨⟨a, m, b⟩⟩))))
    match m with
    | none =>
      have same := p.same a
      show (zipping p.steps q.steps).step (p.enter a, none, q.enter b) = _
      rw [zipping_none, same]
      dsimp +instances only [Zip.instIterator, bind, Id.run]
      generalize Shrink.inflate a.step = s
      match s with
      | .yield it' x h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .skip it' h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .done h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    | some x =>
      have same := q.same b
      show (zipping p.steps q.steps).step (p.enter a, some x.val, q.enter b) = _
      rw [zipping_some, same]
      dsimp +instances only [Zip.instIterator, bind, Id.run]
      generalize Shrink.inflate b.step = s
      match s with
      | .yield it' x h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .skip it' h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | .done h => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
end

/-! ## Strings from the back, and their bytes -/

section
open String.Slice

theorem before_lt {s : String.Slice} (p : s.Pos) (h : p ≠ s.startPos) : (p.prev h).offset.byteIdx < p.offset.byteIdx := by
  have := Pos.prev_lt (h := h)
  simpa [Pos.lt_iff, String.Pos.Raw.lt_iff] using this

/-- One place in a string before the other. -/
@[reducible] def placesBack (s : String.Slice) : OneByOne s.Pos { p : s.Pos // p ≠ s.endPos } where
  step := fun p => if h : p = s.startPos then .done else .yield (p.prev h) ⟨p.prev h, Pos.prev_ne_endPos⟩
  left := fun p => p.offset.byteIdx
  yields := fun {p _ _} h => by split at h <;> cases h; exact before_lt p ‹_›
  skips := fun {s _} h => by split at h <;> cases h
theorem placesBack_step (s : String.Slice) (p : s.Pos) :
    @OneByOne.step _ _ (placesBack s) p = if h : p = s.startPos then .done else .yield (p.prev h) ⟨p.prev h, Pos.prev_ne_endPos⟩ := rfl

instance {s : String.Slice} : Walks (RevPosIterator s) where
  State := s.Pos
  steps := placesBack s
  enter it := it.internalState.currPos
  same it := by
    obtain ⟨⟨p⟩⟩ := it
    rw [placesBack_step]
    show _ = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (if h : p = s.startPos then pure (Shrink.deflate _) else pure (Shrink.deflate _) : Id _)))
    split <;> (dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl)

/-- `s.bytes` -/
instance : Walks ByteIterator where
  State := String.Slice × Nat
  steps := { step := fun (s, i) => if h : i < s.utf8ByteSize then .yield (s, i + 1) (s.getUTF8Byte ⟨i⟩ h) else .done
             left := fun (s, i) => s.utf8ByteSize - i
             yields := fun {s _ _} h => by dsimp only at h; split at h <;> cases h; dsimp only; omega
             skips := fun {s _} h => by dsimp only at h; split at h <;> cases h }
  enter it := (it.internalState.s, it.internalState.offset.byteIdx)
  same it := by
    obtain ⟨⟨s, ⟨i⟩⟩⟩ := it
    show (if h : i < s.utf8ByteSize then _ else _) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then pure (Shrink.deflate _) else pure (Shrink.deflate _) : Id _)))
    by_cases h : i < s.utf8ByteSize
    · rw [dite_eq_left h, dite_eq_left (by simpa [String.Pos.Raw.lt_iff] using h)]; dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    · rw [dite_eq_right h, dite_eq_right (by simpa [String.Pos.Raw.lt_iff] using h)]; dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl

/-! ## Looking for a letter that fits -/

open String.Slice.Pattern ToForwardSearcher

/-- Each letter from the front on, and whether it fits. -/
@[reducible] def fits (s : String.Slice) (f : Char → Bool) : OneByOne s.Pos (SearchStep s) where
  step := fun p => if h : p = s.endPos then .done else .yield (p.next h) (if f (p.get h) then .matched p (p.next h) else .rejected p (p.next h))
  left := (places s).left
  yields := fun {p p' x} h => by
    split at h <;> cases h
    exact (places s).yields (s := p) (x := ⟨p, ‹_›⟩) (dite_eq_right ‹_›)
  skips := fun {s _} h => by split at h <;> cases h
theorem fits_step (s : String.Slice) (f : Char → Bool) (p : s.Pos) :
    @OneByOne.step _ _ (fits s f) p = if h : p = s.endPos then .done else .yield (p.next h) (if f (p.get h) then .matched p (p.next h) else .rejected p (p.next h)) := rfl

theorem fits_first (s : String.Slice) (f : Char → Bool) (p : s.Pos) (h : p ≠ s.endPos) (h' : (s.sliceFrom p).startPos ≠ (s.sliceFrom p).endPos) :
    f ((s.sliceFrom p).startPos.get h') = f (p.get h) ∧ Pos.ofSliceFrom ((s.sliceFrom p).startPos.next h') = p.next h := by
  constructor
  · simp [Pos.get_eq_get_ofSliceFrom]
  · simp [Pos.ofSliceFrom_next]

instance {s : String.Slice} {f : Char → Bool} : Walks (DefaultForwardSearcher f s) where
  State := s.Pos
  steps := fits s f
  enter it := it.internalState.currPos
  same it := by
    obtain ⟨⟨p⟩⟩ := it
    rw [fits_step]
    show _ = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run ((DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern f s).step ⟨⟨p⟩⟩))))
    dsimp +instances only [DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern, Id.run]
    split
    · dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
    · rename_i h
      have k : ∀ h', ForwardPattern.skipPrefixOfNonempty? f (s.sliceFrom p) h' = if f (p.get h) then some ((s.sliceFrom p).startPos.next (String.Slice.startPos_ne_endPos h')) else none := by
        intro h'
        show (if f _ then _ else _) = _
        rw [(fits_first s f p h _).1]
      by_cases t : f (p.get h)
      · rw [ite_eq_left t]
        split
        · rename_i e; rw [k, ite_eq_left t] at e; cases e
          dsimp only [pure]; rw [Shrink.inflate_deflate]
          show _ = IterStep.yield _ _
          rw [(fits_first s f p h _).2]
        · rename_i e; rw [k, ite_eq_left t] at e; cases e
      · rw [ite_eq_right t]
        split
        · rename_i e; rw [k, ite_eq_right t] at e; cases e
        · dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl

/-! ## The pieces in between -/

variable {ρ : Type} {pat : ρ} {ω : String.Slice → Type} [∀ s, Iterator (ω s) Id (SearchStep s)] [ToForwardSearcher pat ω]

/-- A piece of a string, between two places. If the second one comes first, Lean says the piece at the end, and that never happens here. -/
def between (s : String.Slice) (a b : s.Pos) : s.Subslice := if h : a ≤ b then ⟨a, b, h⟩ else ⟨s.endPos, s.endPos, Pos.le_refl _⟩
theorem between_is (s : String.Slice) (a b : s.Pos) : s.subslice! a b = between s a b := by
  unfold subslice! between; split <;> rfl

/-- `s.split`: where the piece starts that's being looked at, and the search. `none` once the last piece is out. -/
@[reducible] def splitting {s : String.Slice} {σ : Type} (S : OneByOne σ (SearchStep s)) : OneByOne (Option (s.Pos × σ)) s.Subslice where
  step := fun
    | some (a, q) => (match S.step q with
      | .yield q x => (match x with
        | .matched b c => .yield (some (c, q)) (between s a b)
        | .rejected _ _ => .skip (some (a, q)))
      | .skip q => .skip (some (a, q))
      | .done => .yield none ⟨a, s.endPos, Pos.le_endPos _⟩)
    | none => .done
  left := fun | some (_, q) => S.left q + 1 | none => 0
  yields h := by
    split at h
    · split at h
      · split at h <;> cases h; exact Nat.succ_lt_succ (S.yields ‹_›)
      · cases h
      · cases h; exact Nat.succ_pos _
    · cases h
  skips h := by
    split at h
    · split at h
      · split at h <;> cases h; exact Nat.succ_lt_succ (S.yields ‹_›)
      · cases h; exact Nat.succ_lt_succ (S.skips ‹_›)
      · cases h
    · cases h

theorem splitting_step {s : String.Slice} {σ : Type} (S : OneByOne σ (SearchStep s)) (a : s.Pos) (q : σ) : @OneByOne.step _ _ (splitting S) (some (a, q)) = match S.step q with
    | .yield q x => (match x with
      | .matched b c => .yield (some (c, q)) (between s a b)
      | .rejected _ _ => .skip (some (a, q)))
    | .skip q => .skip (some (a, q))
    | .done => .yield none ⟨a, s.endPos, Pos.le_endPos _⟩ := rfl

instance {s : String.Slice} [p : Walks (ω s)] : Walks (SplitIterator pat s) where
  State := Option (s.Pos × p.State)
  steps := splitting p.steps
  enter it := match it.internalState with | .operating a q => some (a, p.enter q.toIterM) | .atEnd => none
  same it := by
    match it with
    | ⟨.atEnd⟩ => rw [inflated rfl]; rfl
    | ⟨.operating a q⟩ =>
      have same := p.same q.toIterM
      show (splitting p.steps).step (some (a, p.enter q.toIterM)) = IterStep.mapIterator _ (Subtype.val (Shrink.inflate (Id.run ((SplitIterator.instIteratorIdSubslice (pat := pat)).step ⟨.operating a q⟩))))
      rw [splitting_step, same]
      have e : q.toIterM.step.run.inflate.val.mapIterator p.enter = q.step.val.mapIterator fun q => p.enter q.toIterM := by
        rw [Iter.step]; generalize q.toIterM.step.run.inflate = z; obtain ⟨_ | _ | _, _⟩ := z <;> rfl
      rw [e]
      dsimp +instances only [SplitIterator.instIteratorIdSubslice, Id.run]
      generalize q.step = z
      match z with
      | ⟨.yield q' (.matched b c), h⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; simp only [between_is]; rfl
      | ⟨.yield q' (.rejected b c), h⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | ⟨.skip q', h⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
      | ⟨.done, h⟩ => dsimp only [pure]; rw [Shrink.inflate_deflate]; rfl
end

end LeanLean
