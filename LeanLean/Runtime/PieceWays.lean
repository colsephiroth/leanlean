import LeanLean.Runtime.TextWays
import LeanLean.Runtime.MoreIters

/-! # Layer 5: looking for a letter, and what's between two of them

`s.contains p`, `s.all p` and `s.split p` all look for the next letter that fits. Lean goes from place to place for that, with a search that has a value of its own. Here it's one small loop over numbers, and it says where
the next one is. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean
open String.Slice

/-- **Math:** next(p, t, e, i) = i if i ≥ e or p(t[i]), and otherwise next(p, t, e, after(i))

**English:** where the first letter begins that fits, from byte `i` on. If there's none before `stop`, then it's `stop`. -/
def nextFit (p : Char → Bool) (t : String) (stop i : Nat) : Nat := if i < stop then if p (letterAt t i) then i else nextFit p t stop (afterAt t i) else i
termination_by stop - i
decreasing_by have := after_near t i; omega

/-- The byte in the whole string where this place is. -/
abbrev byteOf {s : String.Slice} (p : s.Pos) : Nat := s.startInclusive.offset.byteIdx + p.offset.byteIdx
abbrev endOf (s : String.Slice) : Nat := s.endExclusive.offset.byteIdx

theorem byteOf_end (s : String.Slice) : byteOf s.endPos = endOf s := by
  have h2 := s.startInclusive_le_endExclusive
  show s.startInclusive.offset.byteIdx + _ = s.endExclusive.offset.byteIdx
  simp only [String.Slice.offset_endPos, String.Slice.byteIdx_rawEndPos, String.Slice.utf8ByteSize_eq, String.Pos.le_iff, String.Pos.Raw.le_iff] at *
  omega
theorem byteOf_start (s : String.Slice) : byteOf s.startPos = s.startInclusive.offset.byteIdx := Nat.add_zero _
theorem before_end {s : String.Slice} (p : s.Pos) (h : p ≠ s.endPos) : byteOf p < endOf s := (more_left p).1 h
theorem byteOf_le {s : String.Slice} (p : s.Pos) : byteOf p ≤ endOf s := by
  by_cases h : p = s.endPos
  · rw [h, byteOf_end]; exact Nat.le_refl _
  · exact Nat.le_of_lt ((more_left p).1 h)

theorem nextFit_end (p : Char → Bool) (s : String.Slice) : nextFit p s.str (endOf s) (byteOf s.endPos) = endOf s := by
  rw [byteOf_end, nextFit, ite_eq_right (Nat.lt_irrefl _)]
theorem nextFit_here (p : Char → Bool) {s : String.Slice} (q : s.Pos) (h : q ≠ s.endPos) (fits : p (q.get h) = true) : nextFit p s.str (endOf s) (byteOf q) = byteOf q := by
  rw [nextFit, ite_eq_left ((more_left q).1 h), ← letter_there q h, ite_eq_left fits]
theorem nextFit_on (p : Char → Bool) {s : String.Slice} (q : s.Pos) (h : q ≠ s.endPos) (fits : ¬ p (q.get h) = true) : nextFit p s.str (endOf s) (byteOf q) = nextFit p s.str (endOf s) (byteOf (q.next h)) := by
  rw [nextFit, ite_eq_left ((more_left q).1 h), ← letter_there q h, ite_eq_right fits]
  show _ = nextFit _ _ _ (s.startInclusive.offset.byteIdx + (q.next h).offset.byteIdx)
  rw [place_after q h]

/-- It goes on from place to place, so it ends at one, and no earlier than it began. -/
theorem nextFit_place (p : Char → Bool) {s : String.Slice} (q : s.Pos) : ∃ r : s.Pos, nextFit p s.str (endOf s) (byteOf q) = byteOf r ∧ byteOf q ≤ byteOf r := by
  generalize e : endOf s - byteOf q = k
  induction k using Nat.strongRecOn generalizing q with
  | ind k ih =>
  by_cases h : q = s.endPos
  · subst h; exact ⟨s.endPos, by rw [nextFit_end, byteOf_end], Nat.le_refl _⟩
  · have less := before_end q h
    have near := after_near s.str (byteOf q)
    have next : byteOf (q.next h) = afterAt s.str (byteOf q) := place_after q h
    by_cases f : p (q.get h) = true
    · exact ⟨q, nextFit_here p q h f, Nat.le_refl _⟩
    · obtain ⟨r, h1, h2⟩ := ih _ (by rw [next, ← e]; omega) (q.next h) rfl
      exact ⟨r, (nextFit_on p q h f).trans h1, by omega⟩

/-! ## Is there one, and are all of them like that? -/

theorem nextFit_none (p : Char → Bool) {s : String.Slice} (q : s.Pos) :
    decide (nextFit p s.str (endOf s) (byteOf q) < endOf s) = eachLetter (n := Id) (fun c _ => pure (if p c then .done true else .yield false)) s.str (endOf s) (byteOf q) false := by
  generalize e : endOf s - byteOf q = k
  induction k using Nat.strongRecOn generalizing q with
  | ind k ih =>
  by_cases h : q = s.endPos
  · subst h; rw [nextFit_end, eachLetter, ite_eq_right (by rw [byteOf_end]; exact Nat.lt_irrefl _)]; simp; rfl
  · have less := before_end q h
    have near := after_near s.str (byteOf q)
    have next : byteOf (q.next h) = afterAt s.str (byteOf q) := place_after q h
    rw [eachLetter, ite_eq_left less, ← letter_there q h]
    by_cases f : p (q.get h) = true
    · rw [nextFit_here p q h f, ite_eq_left f]; exact decide_eq_true less
    · rw [nextFit_on p q h f, ite_eq_right f, ih _ (by rw [next, ← e]; omega) (q.next h) rfl, next]; rfl

theorem any_letters (p : Char → Bool) (s : String.Slice) : eachLetter (n := Id) (fun c _ => pure (if p c then .done true else .yield false)) s.str (endOf s) (byteOf s.startPos) false = s.copy.toList.any p := by
  have h := letters_way (n := Id) (s := s) (fun c _ => pure (if p c then .done true else .yield false)) s.chars.toIterM false
  refine Eq.trans h.symm ?_
  show (ForIn.forIn (m := Id) s.chars false fun c _ => pure (if p c then .done true else .yield false)) = _
  rw [← Iter.forIn_toList, toList_chars]
  generalize s.copy.toList = l
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.forIn_cons]
    by_cases f : p c = true
    · simp [f]; rfl
    · simp only [f]; simp [f]; exact ih

/-- `s.contains p` -/
theorem contains_way (s : String.Slice) (p : Char → Bool) : s.contains p = decide (nextFit p s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← byteOf_start, nextFit_none, any_letters, contains_bool_eq]
/-- `s.contains 'a'` -/
theorem contains_letter_way (s : String.Slice) (c : Char) : s.contains c = decide (nextFit (· == c) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← contains_way]; exact contains_char_eq_contains_beq
/-- `s.all p` -/
theorem all_fit_way (s : String.Slice) (p : Char → Bool) : s.all p = !decide (nextFit (fun c => !p c) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← byteOf_start, nextFit_none, any_letters, all_bool_eq, List.all_eq_not_any_not]
/-- `s.all 'a'` -/
theorem all_letter_way (s : String.Slice) (c : Char) : s.all c = !decide (nextFit (fun c' => !(c' == c)) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← all_fit_way]; exact all_char_eq_all_beq

/-- `s.contains (· = 'a')` and the like, where `p` is a question that somebody can decide. -/
theorem contains_ask_way (s : String.Slice) (p : Char → Prop) [DecidablePred p] : s.contains p = decide (nextFit (fun c => decide (p c)) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← contains_way]; exact contains_prop_eq_contains_decide
theorem all_ask_way (s : String.Slice) (p : Char → Prop) [DecidablePred p] : s.all p = !decide (nextFit (fun c => !decide (p c)) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx < s.endExclusive.offset.byteIdx) := by
  rw [← all_fit_way]; exact all_prop_eq_all_decide

/-! ## The pieces in between -/

/-- A piece of `t`: from byte `i` up to byte `j`, where letters begin. -/
def piece (t : String) (i j : Nat) (hi : String.Pos.Raw.IsValid t ⟨i⟩) (hj : String.Pos.Raw.IsValid t ⟨j⟩) (h : i ≤ j) : String.Slice := ⟨t, ⟨⟨i⟩, hi⟩, ⟨⟨j⟩, hj⟩, h⟩

/-- Byte `i` is where a place in a piece of `t` is, and that piece ends at `stop`. -/
def Placed (t : String) (stop i : Nat) : Prop := ∃ s : String.Slice, ∃ p : s.Pos, s.str = t ∧ endOf s = stop ∧ byteOf p = i

theorem byteOf_valid {s : String.Slice} (p : s.Pos) : String.Pos.Raw.IsValid s.str ⟨byteOf p⟩ := p.str.isValid

theorem Placed.valid {t : String} {stop i : Nat} (h : Placed t stop i) : String.Pos.Raw.IsValid t ⟨i⟩ := by
  obtain ⟨s, p, rfl, rfl, rfl⟩ := h; exact byteOf_valid p
theorem Placed.fit {t : String} {stop i : Nat} (h : Placed t stop i) (p : Char → Bool) : Placed t stop (nextFit p t stop i) := by
  obtain ⟨s, q, rfl, rfl, rfl⟩ := h
  obtain ⟨r, h, _⟩ := nextFit_place p q
  exact ⟨s, r, rfl, rfl, h.symm⟩
theorem Placed.fit_after {t : String} {stop i : Nat} (h : Placed t stop i) (p : Char → Bool) : i ≤ nextFit p t stop i := by
  obtain ⟨s, q, rfl, rfl, rfl⟩ := h
  obtain ⟨r, h, h'⟩ := nextFit_place p q
  rw [h]; exact h'
set_option linter.panic false in
theorem Placed.up_to {t : String} {stop i : Nat} (h : Placed t stop i) (p : Char → Bool) : i + (nextFit p t stop i - i) = nextFit p t stop i := Nat.add_sub_cancel' (h.fit_after p)
set_option linter.panic false in
theorem Placed.fit' {t : String} {stop i : Nat} (h : Placed t stop i) (p : Char → Bool) : Placed t stop (i + (nextFit p t stop i - i)) := by
  rw [h.up_to p]; exact h.fit p
theorem placed_start (s : String.Slice) : Placed s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx := ⟨s, s.startPos, rfl, rfl, byteOf_start s⟩
theorem Placed.next {t : String} {stop i : Nat} (h : Placed t stop i) (less : i < stop) : Placed t stop (afterAt t i) := by
  obtain ⟨s, q, rfl, rfl, rfl⟩ := h
  exact ⟨s, q.next ((more_left q).2 less), rfl, rfl, place_after q _⟩

section
variable {γ : Type} {n : Type → Type} [Monad n]

-- `nextFit` never gives a place before `i`, and `nextFit_place` proves that. So nothing gets lost in `j - i`.
set_option linter.panic false in
/-- **Math:** pieces(p, f, t, e, i, a), with j = next(p, t, e, i): f(t[i..j], a) >>= (yield(b) ↦ pieces(p, f, t, e, after(j), b) if j < e, and otherwise pure(b), done(b) ↦ pure(b))

**English:** `for x in t.split p do …`, where the next piece starts at byte `i`.

`j` is written as `i + (j - i)`, so that anyone can see that it isn't before `i`. -/
def eachPiece (p : Char → Bool) (f : String.Slice → γ → n (ForInStep γ)) (t : String) (stop i : Nat) (h : Placed t stop i) (a : γ) : n γ :=
  f (piece t i (i + (nextFit p t stop i - i)) h.valid (h.fit' p).valid (Nat.le_add_right _ _)) a >>= fun
    | .yield a => if less : i + (nextFit p t stop i - i) < stop then eachPiece p f t stop (afterAt t (i + (nextFit p t stop i - i))) ((h.fit' p).next less) a else pure a
    | .done a => pure a
termination_by stop - i
decreasing_by have := after_near t (i + (nextFit p t stop i - i)); omega

/-- What Lean goes through for the pieces of `s`: where they begin and end, each turned into the piece there. -/
abbrev Pieces {ρ : Type} (pat : ρ) (p : Char → Bool) (s : String.Slice) [String.Slice.Pattern.ToForwardSearcher pat (String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher p)] : Type :=
  Map (β := s.Subslice) (SplitIterator pat s) Id Id (fun ⦃_⦄ => monadLift) fun b => (pure (Subslice.toSlice b) : PostconditionT Id String.Slice)

theorem piece_is {s : String.Slice} (a b : s.Pos) (h : a ≤ b) {i j : Nat} (hi : byteOf a = i) (hj : byteOf b = j) (h1 : String.Pos.Raw.IsValid s.str ⟨i⟩) (h2 : String.Pos.Raw.IsValid s.str ⟨j⟩) (h3 : i ≤ j) :
    Subslice.toSlice ⟨a, b, h⟩ = piece s.str i j h1 h2 h3 := by
  subst hi hj; rfl

theorem pos_le {s : String.Slice} {a b : s.Pos} : a ≤ b ↔ byteOf a ≤ byteOf b := by
  simp only [Pos.le_iff, String.Pos.Raw.le_iff]; exact (Nat.add_le_add_iff_left ..).symm

/-- From the state in the middle of a piece: it began at `a`, and nothing fits before `q`. -/
theorem split_from {s : String.Slice} (p : Char → Bool) [LawfulMonad n] (f : String.Slice → γ → n (ForInStep γ)) (k : Nat) :
    ∀ (a q : s.Pos) (_ : a ≤ q) (c : γ), endOf s - byteOf q = k → nextFit p s.str (endOf s) (byteOf a) = nextFit p s.str (endOf s) (byteOf q) →
      @overWalk _ _ _ (mapped (splitting (fits s p)) Subslice.toSlice) n _ f (some (a, q)) c = eachPiece p f s.str (endOf s) (byteOf a) ⟨s, a, rfl, rfl, rfl⟩ c := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro a q le c e same
  rw [@overWalk_turn _ _ _ (mapped (splitting (fits s p)) Subslice.toSlice), mapped_step, splitting_step, fits_step]
  by_cases h : q = s.endPos
  · subst h
    rw [dite_eq_left rfl]; refine Eq.trans ?_ (eachPiece.eq_1 ..).symm
    have last := (Placed.up_to ⟨s, a, rfl, rfl, rfl⟩ p).trans (same.trans (nextFit_end p s))
    simp only [last, Nat.lt_irrefl, dite_false]
    rw [piece_is a s.endPos _ rfl (byteOf_end s) (byteOf_valid a) (byteOf_end s ▸ byteOf_valid s.endPos) (byteOf_le a)]
    refine bind_congr fun x => ?_
    cases x with
    | done => rfl
    | yield b => dsimp only; rw [@overWalk_turn _ _ _ (mapped (splitting (fits s p)) Subslice.toSlice)]; rfl
  · have less := before_end q h
    have near := after_near s.str (byteOf q)
    have next : byteOf (q.next h) = afterAt s.str (byteOf q) := place_after q h
    rw [dite_eq_right h]
    by_cases fit : p (q.get h) = true
    · rw [ite_eq_left fit]; refine Eq.trans ?_ (eachPiece.eq_1 ..).symm
      have here := (Placed.up_to ⟨s, a, rfl, rfl, rfl⟩ p).trans (same.trans (nextFit_here p q h fit))
      simp only [here, less, dite_true]
      show (f (Subslice.toSlice (between s a q)) c >>= _) = _
      rw [between, dite_eq_left le, piece_is a q _ rfl rfl (byteOf_valid a) (byteOf_valid q) (pos_le.1 le)]
      refine bind_congr fun x => ?_
      cases x with
      | done => rfl
      | yield b =>
        refine (ih _ (by rw [next, ← e]; omega) (q.next h) (q.next h) (Pos.le_refl _) b rfl rfl).trans ?_
        simp only [next]
    · rw [ite_eq_right fit]
      have le' : a ≤ q.next h := pos_le.2 (by have := pos_le.1 le; omega)
      exact ih _ (by rw [next, ← e]; omega) a (q.next h) le' c rfl (same.trans (nextFit_on p q h fit))

/-- `for x in s.split p do …`, whatever says which letters fit. -/
theorem pieces_way {ρ : Type} {pat : ρ} {p : Char → Bool} {s : String.Slice} [String.Slice.Pattern.ToForwardSearcher pat (String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher p)]
    [LawfulMonad n] [i : IteratorLoop (Pieces pat p s) Id n] [LawfulIteratorLoop (Pieces pat p s) Id n] (f : String.Slice → γ → n (ForInStep γ)) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) (⟨⟨⟨SplitIterator.operating s.startPos ⟨⟨s.startPos⟩⟩⟩⟩⟩ : IterM (α := Pieces pat p s) Id String.Slice) a (fun b _ c => do return ⟨← f b c, trivial⟩) =
      eachPiece p f s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx (placed_start s) a := by
  rw [iter_way]
  exact split_from p f _ s.startPos s.startPos (Pos.le_refl _) a rfl rfl

/-- `s.copy` for a piece: its letters, one after the other. -/
theorem copy_way (s : String.Slice) : s.copy = eachLetter (n := Id) (fun c t => pure (.yield (t.push c))) s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx "" := by
  have h := letters_way (n := Id) (s := s) (fun c t => pure (.yield (t.push c))) s.chars.toIterM ""
  rw [← byteOf_start]
  refine Eq.trans ?_ h
  show _ = (ForIn.forIn (m := Id) s.chars "" fun c t => pure (.yield (t.push c)))
  rw [← Iter.forIn_toList, toList_chars]
  have all (l : List Char) (t : String) : ForIn.forIn (m := Id) l t (fun c t => pure (.yield (t.push c))) = t ++ String.ofList l := by
    induction l generalizing t with
    | nil => exact (String.append_empty).symm
    | cons c l ih =>
      rw [List.forIn_cons]
      refine (ih (t.push c)).trans ?_
      apply String.ext; simp
  rw [all]; simp

/-! ## What comes out of a piece, as a list

The proofs about the two loops below go over this list. No program makes it. -/

/-- **Math:** letters(t, e, i) = t[i] :: letters(t, e, after(i)) if i < e, and otherwise []

**English:** the letters of `t` from byte `i` up to byte `stop`. -/
def lettersOf (t : String) (stop i : Nat) : List Char := if i < stop then letterAt t i :: lettersOf t stop (afterAt t i) else []
termination_by stop - i
decreasing_by have := after_near t i; omega

theorem pushed_letters (t : String) (stop i : Nat) (a : String) : (eachLetter (n := Id) (fun c t => pure (.yield (t.push c))) t stop i a : String).toList = a.toList ++ lettersOf t stop i := by
  fun_induction lettersOf t stop i generalizing a with
  | case1 i h ih => rw [eachLetter, ite_eq_left h]; exact (ih _).trans (by simp)
  | case2 i h => rw [eachLetter, ite_eq_right h]; exact (List.append_nil _).symm

/-- A piece has just these letters. -/
theorem letters_are (s : String.Slice) : s.copy.toList = lettersOf s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx := by
  rw [copy_way, pushed_letters]; rfl

/-- `s.map f`: each letter goes through `f` and then behind what's there already. Lean puts the new letters in the place of the old ones, and when one has a different length, everything behind it moves. -/
theorem map_letters_way (f : Char → Char) (s : String) : s.map f = eachLetter (n := Id) (fun c t => pure (.yield (t.push (f c)))) s s.utf8ByteSize 0 "" := by
  have all (t : String) (stop i : Nat) (a : String) : (eachLetter (n := Id) (fun c t => pure (.yield (t.push (f c)))) t stop i a : String).toList = a.toList ++ (lettersOf t stop i).map f := by
    fun_induction lettersOf t stop i generalizing a with
    | case1 i h ih => rw [eachLetter, ite_eq_left h]; exact (ih _).trans (by simp)
    | case2 i h => rw [eachLetter, ite_eq_right h]; exact (List.append_nil _).symm
  apply String.toList_injective
  have h := letters_are s.toSlice
  rw [String.copy_toSlice] at h
  rw [all, String.toList_map, h]; simp

/-- **Math:** begins(t, p, e, e', i, j) ⟺ p[j, e') is at the front of t[i, e)

**English:** do the letters of `p` from byte `j` on stand at the front of the ones of `t` from byte `i` on? -/
def beginsWith (t p : String) (stop stop' i j : Nat) : Bool :=
  if j < stop' then if i < stop then if letterAt t i = letterAt p j then beginsWith t p stop stop' (afterAt t i) (afterAt p j) else false else false else true
termination_by stop' - j
decreasing_by have := after_near p j; omega

theorem beginsWith_is (t p : String) (stop stop' i j : Nat) : beginsWith t p stop stop' i j = true ↔ lettersOf p stop' j <+: lettersOf t stop i := by
  fun_induction beginsWith t p stop stop' i j with
  | case1 i j h h' e ih => rw [ih, lettersOf.eq_def p _ j, ite_eq_left h, lettersOf.eq_def t _ i, ite_eq_left h', List.cons_prefix_cons, and_iff_right e.symm]
  | case2 i j h h' e => rw [lettersOf.eq_def p _ j, ite_eq_left h, lettersOf.eq_def t _ i, ite_eq_left h', List.cons_prefix_cons]; exact ⟨nofun, fun k => absurd k.1.symm e⟩
  | case3 i j h h' => rw [lettersOf.eq_def p _ j, ite_eq_left h, lettersOf.eq_def t _ i, ite_eq_right h', List.prefix_nil]; exact ⟨nofun, nofun⟩
  | case4 i j h => rw [lettersOf, ite_eq_right h]; exact ⟨fun _ => List.nil_prefix, fun _ => rfl⟩

/-- `s.startsWith p`, where `p` is a string or a piece of one. Lean compares the bytes, and letters that are the same have the same bytes. -/
theorem startsWith_way (p s : String.Slice) :
    Pattern.ForwardSliceSearcher.startsWith p s = beginsWith s.str p.str s.endExclusive.offset.byteIdx p.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx p.startInclusive.offset.byteIdx := by
  show s.startsWith p = _
  rw [Bool.eq_iff_iff, String.Slice.startsWith_slice_iff, beginsWith_is, letters_are, letters_are]

/-! ## From the last letter to the first -/

/-- Lean's loop over an iterator is the loop over the list of everything that it gives. -/
theorem list_way {α β : Type} [Iterator α Id β] [Finite α Id] [LawfulMonad n] [i : IteratorLoop α Id n] [LawfulIteratorLoop α Id n] (it : Iter (α := α) β) (f : β → γ → n (ForInStep γ)) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it.toIterM a (fun b _ c => do return ⟨← f b c, trivial⟩) = eachIn f it.toList a := by
  haveI : Internal.LawfulMonadLiftBindFunction (m := Id) (n := n) (fun _ _ g x => g x.run) := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine (LawfulIteratorLoop.lawful (m := Id) (n := n) (fun _ _ g (x : Id _) => g x.run) γ it.toIterM a _ IteratorLoop.wellFounded_of_finite _).trans ?_
  refine (Iter.forIn_eq (it := it) (init := a) (f := f)).symm.trans ?_
  rw [← Iter.forIn_toList]
  exact each_way f _ a

theorem pushLetters_list (t : String) (stop i : Nat) (cs : Array Char) : (pushLetters t stop i cs).toList = cs.toList ++ lettersOf t stop i := by
  fun_induction pushLetters t stop i cs with
  | case1 i cs h ih => rw [ih, lettersOf.eq_def t _ i, ite_eq_left h]; simp
  | case2 i cs h => rw [lettersOf, ite_eq_right h, List.append_nil]

/-- What Lean goes through for the letters of `s` from the last one on. -/
abbrev Backwards (s : String.Slice) : Type :=
  Map (String.Slice.RevPosIterator s) Id Id (fun ⦃_⦄ => monadLift) fun b => (pure ((fun ⟨pos, h⟩ => pos.get h : { p : s.Pos // p ≠ s.endPos } → Char) b) : PostconditionT Id Char)

/-- `for c in s.revChars do …`: all the letters go in an array first, and then it's a loop over that, the other way around. Lean finds the letter before by looking at single bytes. -/
theorem backwards_way {s : String.Slice} [LawfulMonad n] (f : Char → γ → n (ForInStep γ)) (a : γ) :
    (IteratorLoop.defaultImplementation : IteratorLoop (Backwards s) Id n).forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) (⟨⟨⟨⟨s.endPos⟩⟩⟩⟩ : IterM (α := Backwards s) Id Char) a (fun b _ c => do return ⟨← f b c, trivial⟩) =
      eachItem f (pushLetters s.str s.endExclusive.offset.byteIdx s.startInclusive.offset.byteIdx #[]).reverse 0 a := by
  refine (list_way (i := IteratorLoop.defaultImplementation) s.revChars f a).trans ?_
  rw [String.Slice.toList_revChars, eachItem_is, List.drop_zero, Array.toList_reverse, pushLetters_list, letters_are]; rfl

/-! ## One loop in place of two

`for y in it.map g do …` is `for x in it do …` with `g x` in place of `y`. So what turns one iterator into another doesn't have to be there when the program runs. -/

variable {α β δ : Type} [Iterator α Id β] [p : Walks α] [Finite α Id]

theorem over_mapped {σ : Type} (S : OneByOne σ β) (g : β → δ) (f : δ → γ → n (ForInStep γ)) (s : σ) (a : γ) :
    @overWalk _ _ _ (mapped S g) n _ f s a = @overWalk _ _ _ S n _ (fun x a => f (g x) a) s a := by
  fun_induction @overWalk _ _ _ S n _ (fun x a => f (g x) a) s a with
  | case1 s a s' x e ih =>
    rw [@overWalk_turn _ _ _ (mapped S g), mapped_step, e]
    refine bind_congr fun x => ?_
    cases x with
    | done => rfl
    | yield b => exact ih b
  | case2 s a s' e ih => rw [@overWalk_turn _ _ _ (mapped S g), mapped_step, e]; exact ih
  | case3 s a e => rw [@overWalk_turn _ _ _ (mapped S g), mapped_step, e]

theorem over_filterMapped [LawfulMonad n] {σ : Type} (S : OneByOne σ β) (g : β → Option δ) (f : δ → γ → n (ForInStep γ)) (s : σ) (a : γ) :
    @overWalk _ _ _ (filterMapped S g) n _ f s a = @overWalk _ _ _ S n _ (fun x a => match g x with | none => pure (.yield a) | some y => f y a) s a := by
  fun_induction @overWalk _ _ _ S n _ (fun x a => match g x with | none => pure (.yield a) | some y => f y a) s a with
  | case1 s a s' x e ih =>
    rw [@overWalk_turn _ _ _ (filterMapped S g), filterMapped_step, e]
    dsimp only
    cases g x with
    | none => rw [pure_bind]; exact ih a
    | some y =>
      refine bind_congr fun x => ?_
      cases x with
      | done => rfl
      | yield b => exact ih b
  | case2 s a s' e ih => rw [@overWalk_turn _ _ _ (filterMapped S g), filterMapped_step, e]; exact ih
  | case3 s a e => rw [@overWalk_turn _ _ _ (filterMapped S g), filterMapped_step, e]

theorem over_takingWhile [LawfulMonad n] {σ : Type} (S : OneByOne σ β) (g : β → Bool) (f : β → γ → n (ForInStep γ)) (s : σ) (a : γ) :
    @overWalk _ _ _ (takingWhile S g) n _ f s a = @overWalk _ _ _ S n _ (fun x a => if g x then f x a else pure (.done a)) s a := by
  fun_induction @overWalk _ _ _ S n _ (fun x a => if g x then f x a else pure (.done a)) s a with
  | case1 s a s' x e ih =>
    rw [@overWalk_turn _ _ _ (takingWhile S g), takingWhile_step, e]
    dsimp only
    by_cases h : g x = true
    · simp only [h, ite_true]
      refine bind_congr fun x => ?_
      cases x with
      | done => rfl
      | yield b => exact ih b
    · simp only [h]; simp
  | case2 s a s' e ih => rw [@overWalk_turn _ _ _ (takingWhile S g), takingWhile_step, e]; exact ih
  | case3 s a e => rw [@overWalk_turn _ _ _ (takingWhile S g), takingWhile_step, e]

/-- `for x in it do …`, the way that Lean writes it for any iterator. -/
@[inline, reducible] def anyLoop (it : IterM (α := α) Id β) (a : γ) (f : β → γ → n (ForInStep γ)) : n γ :=
  (IteratorLoop.defaultImplementation : IteratorLoop α Id n).forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) it a (fun b _ c => do return ⟨← f b c, trivial⟩)

theorem mapped_way {g : β → PostconditionT Id δ} [LawfulMonad n] [i : IteratorLoop (Map α Id Id (fun ⦃_⦄ => monadLift) g) Id n] [LawfulIteratorLoop (Map α Id Id (fun ⦃_⦄ => monadLift) g) Id n]
    (f : δ → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨it⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = anyLoop it a fun x c => f (outcome (g x)) c := by
  rw [iter_way, anyLoop, iter_way (i := IteratorLoop.defaultImplementation)]; exact over_mapped p.steps _ f _ a
theorem filtered_way {g : β → PostconditionT Id (Option δ)} [LawfulMonad n] [i : IteratorLoop (FilterMap α Id Id (fun ⦃_⦄ => monadLift) g) Id n] [LawfulIteratorLoop (FilterMap α Id Id (fun ⦃_⦄ => monadLift) g) Id n]
    (f : δ → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨it⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) =
      anyLoop it a fun x c => match outcome (g x) with | none => pure (.yield c) | some y => f y c := by
  rw [iter_way, anyLoop, iter_way (i := IteratorLoop.defaultImplementation)]; exact over_filterMapped p.steps _ f _ a
theorem takeWhile_way {g : β → PostconditionT Id (ULift Bool)} [LawfulMonad n] [i : IteratorLoop (TakeWhile α Id β g) Id n] [LawfulIteratorLoop (TakeWhile α Id β g) Id n]
    (f : β → γ → n (ForInStep γ)) (it : IterM (α := α) Id β) (a : γ) :
    i.forIn (fun _ _ g x => g x.run) γ (fun _ _ _ => True) ⟨⟨it⟩⟩ a (fun b _ c => do return ⟨← f b c, trivial⟩) = anyLoop it a fun x c => if (outcome (g x)).down then f x c else pure (.done c) := by
  rw [iter_way, anyLoop, iter_way (i := IteratorLoop.defaultImplementation)]; exact over_takingWhile p.steps _ f _ a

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
end LeanLean
