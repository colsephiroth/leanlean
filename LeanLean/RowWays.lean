/-! # Layer 5: loops over arrays

Lean writes `xs.map f` and `for x in xs do …` with a proof in every step that the place is in range, and with a function that can do anything on the way. That's hard to turn into machine code directly. Here's the same
again in a plain way: go through the array by number, and ask each time whether there's more. Each of them comes with a proof that it's the same function, and the compiler uses that proof, so nobody has to trust it. -/

namespace LeanLean

variable {α β : Type}

/-! ## One after the other -/

/-- **Math:** goOver(f, xs, i, a) = f(… f(f(a, xsᵢ), xsᵢ₊₁) …, xsₖ₋₁)

**English:** start with `a`, and take in everything from place `i` on. -/
def goOver (f : β → α → β) (xs : Array α) (i : Nat) (a : β) : β := if h : i < xs.size then goOver f xs (i + 1) (f a xs[i]) else a
termination_by xs.size - i

/-- **Math:** goBack(f, xs, i, a) = f(xs₀, f(xs₁, … f(xsᵢ₋₁, a) …))

**English:** the same from the end: start with `a`, and take in the first `i` things, the last one of them first. -/
def goBack (f : α → β → β) (xs : Array α) (i : Nat) (a : β) : β := if h : 0 < i ∧ i - 1 < xs.size then goBack f xs (i - 1) (f xs[i - 1] a) else a
termination_by i

/-- `for x in xs do …`, from place `i` on. The step says whether to go on. -/
def loopOver (f : α → β → ForInStep β) (xs : Array α) (i : Nat) (a : β) : β :=
  if h : i < xs.size then match f xs[i] a with | .yield a => loopOver f xs (i + 1) a | .done a => a else a
termination_by xs.size - i

/-- Is there one from place `i` on that `p` says yes to? -/
def anyOver (p : α → Bool) (xs : Array α) (i : Nat) : Bool := if h : i < xs.size then if p xs[i] then true else anyOver p xs (i + 1) else false
termination_by xs.size - i

/-- `f` of everything from place `i` on, behind `ys`. -/
def mapOver (f : α → β) (xs : Array α) (i : Nat) (ys : Array β) : Array β := if h : i < xs.size then mapOver f xs (i + 1) (ys.push (f xs[i])) else ys
termination_by xs.size - i

/-- Everything in a list, behind `ys`. -/
def pushAll (l : List α) (ys : Array α) : Array α := match l with | [] => ys | x :: l => pushAll l (ys.push x)

/-- `n` times `x`, behind `ys`. -/
def pushTimes (x : α) (n : Nat) (ys : Array α) : Array α := if n = 0 then ys else pushTimes x (n - 1) (ys.push x)
termination_by n

/-- The numbers from `i` up to `n`, behind `ys`. -/
def pushRange (n i : Nat) (ys : Array Nat) : Array Nat := if i < n then pushRange n (i + 1) (ys.push i) else ys
termination_by n - i

/-- Everything from place `i` on changes places with what's as far from the end. -/
def turnAround (xs : Array α) (i : Nat) : Array α := if h : i < xs.size - 1 - i then turnAround (xs.swap i (xs.size - 1 - i)) (i + 1) else xs
termination_by xs.size - i

/-- Places `i` up to `j` of `xs`, behind `ys`. -/
def pushPart (xs : Array α) (i j : Nat) (ys : Array α) : Array α := if h : i < j ∧ i < xs.size then pushPart xs (i + 1) j (ys.push xs[i]) else ys
termination_by j - i

/-! ## They're the same -/

theorem drop_at {xs : Array α} {i : Nat} (h : i < xs.size) : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := List.drop_eq_getElem_cons (by simpa using h)

theorem goOver_is (f : β → α → β) (xs : Array α) (i : Nat) (a : β) : goOver f xs i a = (xs.toList.drop i).foldl f a := by
  fun_induction goOver f xs i a with
  | case1 i a h ih => rw [ih, drop_at h]; rfl
  | case2 i a h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem goBack_is (f : α → β → β) (xs : Array α) (i : Nat) (a : β) (h : i ≤ xs.size) : goBack f xs i a = (xs.toList.take i).foldr f a := by
  fun_induction goBack f xs i a with
  | case1 i a k ih =>
    rw [ih (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have : j < xs.toList.length := by simp; omega
    simp only [Nat.add_sub_cancel]
    rw [List.take_succ_eq_append_getElem this, List.foldr_append]; rfl
  | case2 i a k => obtain rfl : i = 0 := by omega
                   simp

theorem loopOver_is (f : α → β → ForInStep β) (xs : Array α) (i : Nat) (a : β) : loopOver f xs i a = Id.run (forIn (m := Id) (xs.toList.drop i) a fun x a => pure (f x a)) := by
  fun_induction loopOver f xs i a with
  | case1 i a h b e ih => rw [ih, drop_at h, List.forIn_cons]; simp [e]
  | case2 i a h b e => rw [drop_at h, List.forIn_cons]; simp [e]
  | case3 i a h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem anyOver_is (p : α → Bool) (xs : Array α) (i : Nat) : anyOver p xs i = (xs.toList.drop i).any p := by
  fun_induction anyOver p xs i with
  | case1 i h e => rw [drop_at h]; simp [e]
  | case2 i h e ih => rw [ih, drop_at h]; simp [e]
  | case3 i h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem mapOver_is (f : α → β) (xs : Array α) (i : Nat) (ys : Array β) : mapOver f xs i ys = ys ++ ((xs.toList.drop i).map f).toArray := by
  fun_induction mapOver f xs i ys with
  | case1 i ys h ih => rw [ih, drop_at h]; apply Array.toList_inj.1; simp
  | case2 i ys h => rw [List.drop_eq_nil_of_le (by simpa using h)]; simp

theorem pushAll_is (l : List α) (ys : Array α) : pushAll l ys = ys ++ l.toArray := by
  induction l generalizing ys with
  | nil => simp [pushAll]
  | cons x l ih => rw [pushAll, ih]; apply Array.toList_inj.1; simp

theorem pushTimes_is (x : α) (n : Nat) (ys : Array α) : pushTimes x n ys = ys ++ Array.replicate n x := by
  fun_induction pushTimes x n ys with
  | case1 ys => simp
  | case2 n ys h ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [ih]; apply Array.toList_inj.1; simp [List.replicate_succ]

theorem pushRange_is (n i : Nat) (ys : Array Nat) : pushRange n i ys = ys ++ (List.range' i (n - i)).toArray := by
  fun_induction pushRange n i ys with
  | case1 i ys h ih => rw [ih, show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]; apply Array.toList_inj.1; simp
  | case2 i ys h => simp [show n - i = 0 by omega]

theorem pushPart_is (xs : Array α) (i j : Nat) (ys : Array α) : pushPart xs i j ys = ys ++ xs.extract i j := by
  fun_induction pushPart xs i j ys with
  | case1 i ys h ih =>
    rw [ih]; apply Array.toList_inj.1
    simp only [Array.toList_append, Array.toList_push, Array.toList_extract, List.extract_eq_take_drop, List.append_assoc]
    rw [show j - i = (j - (i + 1)) + 1 by omega, drop_at h.2, List.take_succ_cons]; rfl
  | case2 i ys h =>
    have : xs.extract i j = #[] := by apply Array.toList_inj.1; simp [List.extract_eq_take_drop]; omega
    simp [this]

theorem turnAround_is (xs : Array α) (i : Nat) (j : Fin xs.size) (e : j.val = xs.size - 1 - i) : Array.reverse.loop xs i j = turnAround xs i := by
  fun_induction Array.reverse.loop xs i j with
  | case1 xs i j h _ ys _ ih =>
    obtain ⟨j, hj⟩ := j
    simp only at e h; subst e
    rw [ih (by simp only [ys, Array.size_swap]; omega)]; conv => rhs; rw [turnAround, dite_eq_left h]
  | case2 xs i j h => rw [turnAround, dite_eq_right (by omega)]

/-! ## The other way to do it, for each of Lean's own -/

theorem foldl_way (f : β → α → β) (a : β) (xs : Array α) : Array.foldl f a xs 0 xs.size = goOver f xs 0 a := by rw [goOver_is, List.drop_zero, Array.foldl_toList]
theorem foldr_way (f : α → β → β) (a : β) (xs : Array α) : Array.foldr f a xs xs.size 0 = goBack f xs xs.size a := by rw [goBack_is _ _ _ _ (Nat.le_refl _), List.take_of_length_le (by simp), Array.foldr_toList]
theorem forIn_way (f : α → β → Id (ForInStep β)) (xs : Array α) (a : β) : Array.forIn' (m := Id) xs a (fun x _ a => f x a) = loopOver (fun x a => Id.run (f x a)) xs 0 a := by
  rw [loopOver_is, List.drop_zero, Array.forIn'_eq_forIn']
  show forIn (m := Id) xs a f = _
  rw [← Array.forIn_toList]; rfl
theorem any_way (p : α → Bool) (xs : Array α) : Array.any xs p 0 xs.size = anyOver p xs 0 := by rw [anyOver_is]; simp
theorem all_way (p : α → Bool) (xs : Array α) : Array.all xs p 0 xs.size = !anyOver (fun x => !p x) xs 0 := by
  rw [anyOver_is, List.drop_zero, Bool.eq_iff_iff]; simp
theorem map_way (f : α → β) (xs : Array α) : Array.map f xs = mapOver f xs 0 #[] := by rw [mapOver_is]; apply Array.toList_inj.1; simp
theorem filter_way (p : α → Bool) (xs : Array α) : Array.filter p xs 0 xs.size = goOver (fun ys x => if p x then ys.push x else ys) xs 0 #[] := by rw [← foldl_way]; rfl
theorem filterMap_way (f : α → Option β) (xs : Array α) : Array.filterMap f xs 0 xs.size = goOver (fun ys x => match f x with | some y => ys.push y | none => ys) xs 0 #[] := by
  rw [goOver_is, List.drop_zero]; apply Array.toList_inj.1
  rw [Array.toList_filterMap]
  suffices ∀ (l : List α) (ys : Array β), (l.foldl (fun ys x => match f x with | some y => ys.push y | none => ys) ys).toList = ys.toList ++ l.filterMap f by rw [this]; rfl
  intro l; induction l with
  | nil => simp
  | cons x l ih => intro ys; rw [List.foldl_cons, ih, List.filterMap_cons]; cases f x <;> simp
theorem toList_way (xs : Array α) : xs.toList = goBack List.cons xs xs.size [] := by rw [goBack_is _ _ _ _ (Nat.le_refl _), List.take_of_length_le (by simp)]; simp
theorem toArray_way (l : List α) : l.toArray = pushAll l #[] := by rw [pushAll_is]; simp
theorem replicate_way (n : Nat) (x : α) : Array.replicate n x = pushTimes x n #[] := by rw [pushTimes_is]; simp
theorem range_way (n : Nat) : Array.range n = pushRange n 0 #[] := by rw [pushRange_is]; apply Array.toList_inj.1; rw [Array.toList_range, List.range_eq_range']; simp
theorem extract_way (xs : Array α) (i j : Nat) : xs.extract i j = pushPart xs i j #[] := by rw [pushPart_is]; simp
theorem reverse_way (xs : Array α) : xs.reverse = turnAround xs 0 := by
  rw [Array.reverse]; split
  · rw [turnAround, dite_eq_right (by omega)]
  · rw [turnAround_is _ _ _ (by simp)]

end LeanLean
