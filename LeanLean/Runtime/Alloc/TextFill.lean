import LeanLean.Runtime.Alloc.IterFill

/-! # Layer 5: loops that make a string, or a list out of its letters

`TextWays.lean` has the loop over the letters of a string. These here put the letters somewhere new: into an array, a list or another string. -/

open Std Std.Iterators Std.Iterators.Types

namespace LeanLean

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

open String.Slice in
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

end LeanLean
