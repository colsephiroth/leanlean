/-! # Are two strings the same?

Lean compares two strings with a piece of C. This is the same question as a plain function that looks at one byte after the other, with the proof that it answers right. When a function asks `s = t`, the reader calls
this one. `LeanLean/Programs/Rows.lean` has the machine code for it. -/

namespace LeanLean

/-- Are the bytes the same from place `i` on? -/
def equalTextFrom (s t : @& String) (h : s.toByteArray.size = t.toByteArray.size) (i : Nat) : Bool :=
  if there : i < s.toByteArray.size then
    if s.toByteArray[i] = t.toByteArray[i]'(h ▸ there) then equalTextFrom s t h (i + 1) else false
  else true
termination_by s.toByteArray.size - i
decreasing_by exact Nat.sub_succ_lt_self _ _ there

@[noinline] def equalText (s t : @& String) : Bool := if h : s.toByteArray.size = t.toByteArray.size then equalTextFrom s t h 0 else false

/-- The same for bytes. -/
def equalBytesFrom (s t : @& ByteArray) (h : s.size = t.size) (i : Nat) : Bool :=
  if there : i < s.size then
    if s[i] = t[i]'(h ▸ there) then equalBytesFrom s t h (i + 1) else false
  else true
termination_by s.size - i

@[noinline] def equalBytes (s t : @& ByteArray) : Bool := if h : s.size = t.size then equalBytesFrom s t h 0 else false

theorem equalBytesFrom_iff (s t : ByteArray) (h : s.size = t.size) (i : Nat) : equalBytesFrom s t h i = true ↔ ∀ j (_ : i ≤ j) (hj : j < s.size), s[j] = t[j]'(h ▸ hj) := by
  fun_induction equalBytesFrom s t h i with
  | case1 i there same ih =>
    rw [ih]
    refine ⟨fun all j hij hj => ?_, fun all j hij hj => all j (by omega) hj⟩
    rcases Nat.eq_or_lt_of_le hij with rfl | hij
    · exact same
    · exact all j hij hj
  | case2 i there no => exact ⟨(fun h => nomatch h), fun all => absurd (all i (Nat.le_refl i) there) no⟩
  | case3 i no => exact ⟨fun _ j hij hj => absurd (Nat.lt_of_le_of_lt hij hj) no, fun _ => rfl⟩

/-- **Math:** equalBytes(s, t) = true ⟺ s = t -/
theorem equalBytes_iff (s t : ByteArray) : (s = t) = (equalBytes s t = true) := by
  apply propext
  rw [equalBytes]
  constructor
  · rintro rfl
    rw [dite_eq_left rfl, equalBytesFrom_iff]; intros; rfl
  · split
    · rename_i h
      rw [equalBytesFrom_iff]
      exact fun all => ByteArray.ext_getElem h fun j hj _ => all j (Nat.zero_le j) hj
    · exact fun h => nomatch h

theorem equalTextFrom_is (s t : String) (h : s.toByteArray.size = t.toByteArray.size) (i : Nat) : equalTextFrom s t h i = equalBytesFrom s.toByteArray t.toByteArray h i := by
  fun_induction equalTextFrom s t h i with
  | case1 i there same ih => rw [equalBytesFrom, dite_eq_left there, ite_eq_left same, ih]
  | case2 i there no => rw [equalBytesFrom, dite_eq_left there, ite_eq_right no]
  | case3 i no => rw [equalBytesFrom, dite_eq_right no]

/-- **Math:** equalText(s, t) = true ⟺ s = t

**English:** going through the bytes gives the right answer.

**Goal:** Lean compares text to know if two names are the same. If two different ones ever came out equal, it could take one theorem for another.

**Proof:** two strings, `s` and `t`. In memory, a string is a row of bytes.
- `this`: it's enough to look at the two rows of bytes.
  Why: a string is one, and our function reads it byte by byte.
- `equalBytesFrom_iff`: compare them from some place on, up to the end.
  Why: we show this for every place `i`: the answer is yes exactly if all the bytes from there to the end are the same.
  - `case1`: if the two bytes at `i` are the same, the rest decides.
    Why: all the bytes from here on are the same exactly if this one is and all the ones after it are.
  - `case2`: if they aren't, the answer is no.
    Why: and that's right, since one byte that isn't the same is enough.
  - `case3`: at the end, there's nothing left to compare.
    Why: so the answer is yes, and all of the bytes that are left are the same, because there aren't any.
- `equalBytes_iff`: from the start on, that's all the bytes.
  Why: so the answer is yes exactly if the two rows of bytes are the same.
  - `mp`: if they're the same, the answer is yes.
    Why: then they have the same size and the same bytes.
  - `mpr`: if the answer is yes, they're the same.
    Why: two strings that are the same have the same size. So here the sizes are the same, and all of the bytes are.
- `end`: and then the strings are the same.
  Why: Lean's library has a proof that two strings with the same bytes are the same string.

So `s == t` in your function can become this loop. For the machine code of the loop there's a proof from `compile_def`, like for any other function. -/
theorem equalText_iff (s t : String) : (s = t) = (equalText s t = true) := by
  have : equalText s t = equalBytes s.toByteArray t.toByteArray := by
    rw [equalText, equalBytes]
    split
    · exact equalTextFrom_is ..
    · rfl
  rw [this, ← equalBytes_iff]
  exact propext ⟨congrArg _, String.toByteArray_inj.1⟩

end LeanLean
