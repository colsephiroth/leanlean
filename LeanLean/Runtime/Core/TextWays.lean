import LeanLean.Runtime.IterWays
import LeanLean.Runtime.LetterMade
import LeanLean.Runtime.RowWays

/-! # Layer 5: loops over the letters of a string, and over numbers

`for c in s do …` goes through the places of a string and takes the letter at each one. Here that's a loop over a number: where the next letter begins. The same for `for i in a...=b do …` and its relatives.
Then nobody has to make a value for where the loop is. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean
section
variable {γ : Type} {n : Type → Type} [Monad n]

/-- **Math:** each(f, t, e, i, a) = a if i ≥ e, and otherwise f(t[i], a) >>= (yield(b) ↦ each(f, t, e, next(i), b), done(b) ↦ pure(b))

**English:** `for c in t do …`, from the letter that begins at byte `i` up to byte `e`. -/
def eachLetter (f : Char → γ → n (ForInStep γ)) (t : String) (stop i : Nat) (a : γ) : n γ :=
  if i < stop then f (letterAt t i) a >>= fun | .yield a => eachLetter f t stop (afterAt t i) a | .done a => pure a else pure a
termination_by stop - i
decreasing_by have := after_near t i; omega

open String.Slice in
theorem letter_there {s : String.Slice} (p : s.Pos) (h : p ≠ s.endPos) : p.get h = letterAt s.str (s.startInclusive.offset.byteIdx + p.offset.byteIdx) := by
  rw [← letterAt_decodes]; rfl

open String.Slice in
theorem place_after {s : String.Slice} (p : s.Pos) (h : p ≠ s.endPos) : s.startInclusive.offset.byteIdx + (p.next h).offset.byteIdx = afterAt s.str (s.startInclusive.offset.byteIdx + p.offset.byteIdx) := by
  rw [String.Slice.Pos.byteIdx_offset_next, afterAt, ← letter_there p h, Nat.add_assoc]

open String.Slice in
theorem more_left {s : String.Slice} (p : s.Pos) : p ≠ s.endPos ↔ s.startInclusive.offset.byteIdx + p.offset.byteIdx < s.endExclusive.offset.byteIdx := by
  have h1 := p.isValidForSlice.le_utf8ByteSize
  have h2 := s.startInclusive_le_endExclusive
  simp only [ne_eq, String.Slice.Pos.ext_iff, String.Pos.Raw.ext_iff, String.Slice.offset_endPos, String.Slice.byteIdx_rawEndPos, String.Slice.utf8ByteSize_eq, String.Pos.le_iff, String.Pos.Raw.le_iff] at *
  omega

/-- What Lean goes through for the letters of `s`: its places, each turned into the letter there. -/
abbrev Letters (s : String.Slice) : Type :=
  Map (String.Slice.PosIterator s) Id Id (fun ⦃_⦄ => monadLift) fun b => (pure ((fun ⟨pos, h⟩ => pos.get h : { p : s.Pos // p ≠ s.endPos } → Char) b) : PostconditionT Id Char)

/-- `for c in s do …` -/
theorem letters_way {s : String.Slice} [LawfulMonad n] [i : IteratorLoop (Letters s) Id n] [LawfulIteratorLoop (Letters s) Id n]
    (f : Char → γ → n (ForInStep γ)) (it : IterM (α := Letters s) Id Char) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a (fun b _ c => do return ⟨← f b c, trivial⟩) =
      eachLetter f s.str s.endExclusive.offset.byteIdx (s.startInclusive.offset.byteIdx + it.internalState.inner.internalState.currPos.offset.byteIdx) a := by
  rw [iter_way]
  show @overWalk _ _ _ (mapped (places s) _) n _ f it.internalState.inner.internalState.currPos a = _
  generalize it.internalState.inner.internalState.currPos = p
  generalize e : s.endExclusive.offset.byteIdx - (s.startInclusive.offset.byteIdx + p.offset.byteIdx) = k
  induction k using Nat.strongRecOn generalizing p a with
  | ind k ih =>
  subst e
  rw [@overWalk_turn _ _ _ (mapped (places s) _), mapped_step, places_step, eachLetter]
  by_cases h : p = s.endPos
  · rw [ite_eq_right (fun k => (more_left p).2 k h)]
    rw [dite_eq_left h]
  · have less := (more_left p).1 h
    rw [ite_eq_left less]
    rw [dite_eq_right h, ← letter_there p h]
    refine bind_congr fun s => ?_
    cases s with
    | done => rfl
    | yield b => 
      dsimp only
      rw [← place_after p h]
      exact ih _ (by rw [place_after p h]; have := after_near s.str (s.startInclusive.offset.byteIdx + p.offset.byteIdx); omega) _ _ rfl

/-- **Math:** the letters of t from byte i up to byte e, behind cs -/
def pushLetters (t : String) (stop i : Nat) (cs : Array Char) : Array Char := if i < stop then pushLetters t stop (afterAt t i) (cs.push (letterAt t i)) else cs
termination_by stop - i
decreasing_by have := after_near t i; omega

theorem pushLetters_is (t : String) (stop i : Nat) (cs : Array Char) : pushLetters t stop i cs = eachLetter (n := Id) (fun c cs => pure (.yield (cs.push c))) t stop i cs := by
  fun_induction pushLetters t stop i cs with
  | case1 i cs h ih => rw [ih]; conv => rhs; rw [eachLetter, ite_eq_left h]
                       rfl
  | case2 i cs h => rw [eachLetter, ite_eq_right h]; rfl

/-- `s.toList`: first all the letters in an array, and then a list, from the last one on. -/
theorem toList_letters (s : String) : s.toList = have cs := pushLetters s s.utf8ByteSize 0 #[]; goBack List.cons cs cs.size [] := by
  show _ = goBack List.cons _ _ []
  rw [← toList_way, pushLetters_is]
  have h := letters_way (n := Id) (s := s.toSlice) (fun c cs => pure (.yield (cs.push c))) s.toSlice.chars.toIterM #[]
  have k : s.toSlice.chars.fold (fun (cs : Array Char) c => cs.push c) #[] = eachLetter (n := Id) (fun c cs => pure (.yield (cs.push c))) s s.utf8ByteSize 0 #[] := h
  rw [← k, ← Iter.toArray_eq_fold, Iter.toList_toArray]
  simp

/-- Everything that an iterator over letters gives, behind `cs`. -/
theorem push_letters_way {s : String.Slice} (it : IterM (α := Letters s) Id Char) (cs : Array Char) :
    IterM.toArray.go it cs = pushLetters s.str s.endExclusive.offset.byteIdx (s.startInclusive.offset.byteIdx + it.internalState.inner.internalState.currPos.offset.byteIdx) cs := by
  rw [pushLetters_is, push_way]
  refine (@pushWalk_is _ _ Walks.steps _ _).trans ?_
  exact (iter_way (n := Id) (fun c cs => pure (.yield (cs.push c))) it cs).symm.trans (letters_way ..)

/-- **Math:** add(s, []) = s, and add(s, c :: cs) = add(s ++ c, cs) -/
def addLetters (s : String) (cs : List Char) : String := match cs with
  | [] => s
  | c :: cs => addLetters (s.push c) cs

theorem addLetters_is (s : String) (cs : List Char) : addLetters s cs = s ++ String.ofList cs := by
  induction cs generalizing s with
  | nil => simp [addLetters]
  | cons c cs ih => rw [addLetters, ih, ← String.append_singleton, String.append_assoc, ← List.singleton_append, String.ofList_append, String.singleton_eq_ofList]

/-- `String.ofList cs`: one letter after the other, behind an empty string. -/
theorem ofList_way (cs : List Char) : String.ofList cs = addLetters "" cs := by rw [addLetters_is, String.empty_append]

/-! ## Numbers -/

theorem upTo_way (f : Nat → γ → n (ForInStep γ)) (i stop : Nat) (a : γ) : @overWalk _ _ _ upTo n _ f (i, stop) a = eachNumber f stop i a := by
  fun_induction eachNumber f stop i a with
  | case1 i a h ih =>
    rw [@overWalk_turn _ _ _ upTo, upTo_step, ite_eq_left h]
    refine bind_congr fun s => ?_
    cases s with
    | done => rfl
    | yield b => exact ih b
  | case2 i a h => rw [@overWalk_turn _ _ _ upTo, upTo_step, ite_eq_right h]

theorem push_upTo (start stop : Nat) (ys : Array Nat) : @pushWalk _ _ upTo (start, stop) ys = pushRange stop start ys := by
  fun_induction pushRange stop start ys with
  | case1 i ys h ih => rw [@pushWalk_turn _ _ upTo, upTo_step, ite_eq_left h]; exact ih
  | case2 i ys h => rw [@pushWalk_turn _ _ upTo, upTo_step, ite_eq_right h]

/-- `for i in a...=b do …`, and with `a<...=b` or `*...=b` it only starts somewhere else. -/
theorem closed_way [LawfulMonad n] [i : IteratorLoop (Rxc.Iterator Nat) Id n] [LawfulIteratorLoop (Rxc.Iterator Nat) Id n] (f : Nat → γ → n (ForInStep γ)) (start stop : Nat) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨some start, stop⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = eachNumber f (stop + 1) start a := (iter_way ..).trans (upTo_way ..)
/-- `for i in a...b do …` -/
theorem open_way [LawfulMonad n] [i : IteratorLoop (Rxo.Iterator Nat) Id n] [LawfulIteratorLoop (Rxo.Iterator Nat) Id n] (f : Nat → γ → n (ForInStep γ)) (start stop : Nat) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨some start, stop⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = eachNumber f stop start a := (iter_way ..).trans (upTo_way ..)

/-- **Math:** part(f, x, e, i, a) = a if i ≥ min(e, |x|), and otherwise f(xᵢ, a) >>= (yield(b) ↦ part(f, x, e, i + 1, b), done(b) ↦ pure(b))

**English:** `for x in xs[i...stop] do …` -/
def eachPart {α : Type} (f : α → γ → n (ForInStep γ)) (xs : Array α) (stop i : Nat) (a : γ) : n γ :=
  if h : i < stop ∧ i < xs.size then have x := xs[i]; f x a >>= fun | .yield a => eachPart f xs stop (i + 1) a | .done a => pure a else pure a
termination_by stop - i
decreasing_by exact Nat.sub_succ_lt_self _ _ h.1

open Std.Slice.Internal in
theorem part_way {α : Type} [LawfulMonad n] [i : IteratorLoop (SubarrayIterator α) Id n] [LawfulIteratorLoop (SubarrayIterator α) Id n] (f : α → γ → n (ForInStep γ)) (xs : Subarray α) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨xs⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = eachPart f xs.array xs.stop xs.start a := by
  refine (iter_way ..).trans ?_
  show overWalk f (xs.array, xs.stop, xs.start) a = _
  generalize xs.array = l, xs.stop = stop, xs.start = i
  fun_induction eachPart f l stop i a with
  | case1 i a h x ih =>
    rw [overWalk_turn, part_step, dite_eq_left h]
    refine bind_congr fun s => ?_
    cases s with
    | done => rfl
    | yield b => exact ih b
  | case2 i a h => rw [overWalk_turn, part_step, dite_eq_right h]

theorem part_over {α : Type} (f : α → γ → n (ForInStep γ)) (xs : Array α) {stop i : Nat} (a : γ) (h : stop ≤ i ∨ xs.size ≤ i) : eachPart f xs stop i a = pure a := by
  rw [eachPart, dite_eq_right (by omega)]
theorem part_all {α : Type} (f : α → γ → n (ForInStep γ)) (xs : Array α) (stop i : Nat) (a : γ) (more : xs.size ≤ stop) : eachPart f xs xs.size i a = eachPart f xs stop i a := by
  fun_induction eachPart f xs stop i a with
  | case1 i a h x ih =>
    rw [eachPart, dite_eq_left ⟨h.2, h.2⟩]
    refine bind_congr fun s => ?_
    cases s with
    | done => rfl
    | yield b => exact ih b
  | case2 i a h => exact part_over _ _ _ (by omega)

/-- With `xs[i...j]` itself, nobody has to find out first where the array ends: the loop looks anyway. -/
theorem cut_way {α : Type} [LawfulMonad n] [i : IteratorLoop (SubarrayIterator α) Id n] [LawfulIteratorLoop (SubarrayIterator α) Id n] (f : α → γ → n (ForInStep γ)) (xs : Array α) (start stop : Nat) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨xs.toSubarray start stop⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = eachPart f xs stop start a := by
  rw [part_way, Array.toSubarray]
  by_cases h₂ : stop ≤ xs.size
  · rw [dite_eq_left h₂]
    by_cases h₁ : start ≤ stop
    · rw [dite_eq_left h₁]; rfl
    · rw [dite_eq_right h₁]; exact (part_over f xs a (.inl (Nat.le_refl _))).trans (part_over f xs a (.inl (by omega))).symm
  · rw [dite_eq_right h₂]
    by_cases h₁ : start ≤ xs.size
    · rw [dite_eq_left h₁]; exact part_all f xs _ _ a (by omega)
    · rw [dite_eq_right h₁]; exact (part_over f xs a (.inl (Nat.le_refl _))).trans (part_over f xs a (.inr (by omega))).symm

theorem push_closed_way (start stop : Nat) (ys : Array Nat) : IterM.toArray.go (⟨⟨some start, stop⟩⟩ : IterM (α := Rxc.Iterator Nat) Id Nat) ys = pushRange (stop + 1) start ys := (push_way ..).trans (push_upTo ..)
theorem push_open_way (start stop : Nat) (ys : Array Nat) : IterM.toArray.go (⟨⟨some start, stop⟩⟩ : IterM (α := Rxo.Iterator Nat) Id Nat) ys = pushRange stop start ys := (push_way ..).trans (push_upTo ..)
end
end LeanLean
