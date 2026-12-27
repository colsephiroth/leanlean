/-! # Are two strings the same?

Lean compares two strings with a piece of C. This is the same question as a plain function that looks at one byte after the other, with the proof that it answers right. When a function asks `s = t`, the reader calls
this one. `LeanLean/Rows.lean` has the machine code for it. -/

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

**English:** going through the bytes gives the right answer. -/
theorem equalText_iff (s t : String) : (s = t) = (equalText s t = true) := by
  have : equalText s t = equalBytes s.toByteArray t.toByteArray := by
    rw [equalText, equalBytes]
    split
    · exact equalTextFrom_is ..
    · rfl
  rw [this, ← equalBytes_iff]
  exact propext ⟨congrArg _, String.toByteArray_inj.1⟩

end LeanLean
