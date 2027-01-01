/-! # Layer 5: writing out a `Float`, letter by letter

`toString x` is C in Lean, and Lean says nothing about what comes out of it. What it says is that it's a string. So `letterOf` is one letter of that string, whichever it is, and putting all of them together gives the string again.
That's proved here, and the C only has to say what a letter is, which is a number. Our own code makes the string. -/

namespace LeanLean.Point

/-- The letter at `k` in `toString x`, and a number that no letter has if there's none. The C for this is in `LeansPoints.lean`. -/
@[noinline] def letterOf (x : Float) (k : Nat) : UInt32 := match x.toString.toList[k]? with | some c => c.val | none => 0xffffffff

theorem letterOf_is (x : Float) {k : Nat} (h : (letterOf x k).isValidChar) : ∃ now : k < x.toString.toList.length, letterOf x k = x.toString.toList[k].val := by
  by_cases now : k < x.toString.toList.length
  · exact ⟨now, by rw [letterOf, List.getElem?_eq_getElem now]⟩
  · rw [letterOf, List.getElem?_eq_none (Nat.le_of_not_lt now)] at h
    exact absurd h (by decide)

theorem letterOf_end (x : Float) {k : Nat} (h : ¬ (letterOf x k).isValidChar) : x.toString.toList.length ≤ k := by
  refine Nat.le_of_not_lt fun now => h ?_
  rw [letterOf, List.getElem?_eq_getElem now]
  exact x.toString.toList[k].valid

/-- `s`, and then the letters of `toString x` from `k` on. -/
def written (x : Float) (k : Nat) (s : String) : String :=
  if h : (letterOf x k).isValidChar then
    have : k < x.toString.toList.length := (letterOf_is x h).1
    written x (k + 1) (s.push ⟨letterOf x k, h⟩)
  else s
termination_by x.toString.toList.length - k

theorem written_is (x : Float) (k : Nat) (s : String) : written x k s = s ++ String.ofList (x.toString.toList.drop k) := by
  fun_induction written x k s with
  | case1 k s h now ih =>
    have : (⟨letterOf x k, h⟩ : Char) = x.toString.toList[k] := Char.ext (letterOf_is x h).2
    rw [ih, this, List.drop_eq_getElem_cons now]
    apply String.toList_inj.1; simp
  | case2 k s h => rw [List.drop_eq_nil_of_le (letterOf_end x h)]; simp

/-- **Math:** toString(x) is its letters, one after the other -/
theorem toString_way (x : Float) : x.toString = written x 0 "" := by rw [written_is]; simp

end LeanLean.Point
