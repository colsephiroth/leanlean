import LeanLean.Runtime.Core.RowWays

/-! # Layer 5: loops that make an array or a list

`RowWays.lean` has the loops that only look at an array. These here make a new array or a new list while they go, or change the one that they have. So they need memory once they're compiled, and that's why they're in `Alloc`.
Each of them comes with a proof that it's the same function as Lean's own, and the compiler uses that proof, so nobody has to trust it. -/

namespace LeanLean

variable {α β : Type}

/-! ## One after the other -/

/-- `f` of everything from place `i` on, behind `ys`. -/
def mapOver (f : α → β) (xs : Array α) (i : Nat) (ys : Array β) : Array β := if h : i < xs.size then have x := xs[i]; mapOver f xs (i + 1) (ys.push (f x)) else ys
termination_by xs.size - i

/-- The same, and `f` also gets the place. -/
def mapIdxOver (f : Nat → α → β) (xs : Array α) (i : Nat) (ys : Array β) : Array β := if h : i < xs.size then have x := xs[i]; mapIdxOver f xs (i + 1) (ys.push (f i x)) else ys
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
def turnAround (xs : Array α) (i : Nat) : Array α := if h : 2 * i + 1 < xs.size then turnAround (xs.swap i (xs.size - 1 - i)) (i + 1) else xs
termination_by xs.size - i

/-- What's at place `j` goes down to place `i`, one place at a time, and each one that it passes goes up by one. -/
def sinkTo (i : Nat) (xs : Array α) (j : Nat) : Array α := if h : i < j ∧ j < xs.size then sinkTo i (xs.swap (j - 1) j) (j - 1) else xs
termination_by j

/-- Places `i` up to `j` of `xs`, behind `ys`. -/
def pushPart (xs : Array α) (i j : Nat) (ys : Array α) : Array α := if h : i < j ∧ i < xs.size then pushPart xs (i + 1) j (ys.push xs[i]) else ys
termination_by j - i

/-! ## They're the same -/

theorem mapOver_is (f : α → β) (xs : Array α) (i : Nat) (ys : Array β) : mapOver f xs i ys = ys ++ ((xs.toList.drop i).map f).toArray := by
  fun_induction mapOver f xs i ys with
  | case1 i ys h x ih => rw [ih, drop_at h]; apply Array.toList_inj.1; simp [x]
  | case2 i ys h => rw [List.drop_eq_nil_of_le (by simpa using h)]; simp

theorem mapIdxOver_is (f : Nat → α → β) (xs : Array α) (i : Nat) (ys : Array β) : mapIdxOver f xs i ys = ys ++ ((xs.toList.drop i).mapIdx fun k x => f (i + k) x).toArray := by
  fun_induction mapIdxOver f xs i ys with
  | case1 i ys h x ih => rw [ih, drop_at h]; apply Array.toList_inj.1; simp [x, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]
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

theorem sinkTo_is (i : Nat) (xs : Array α) (j : Nat) (from_ : i ≤ j) (h : j < xs.size) (k : Nat) :
    (sinkTo i xs j)[k]? = if k < i then xs[k]? else if k = i then xs[j]? else if k ≤ j then xs[k - 1]? else xs[k]? := by
  fun_induction sinkTo i xs j with
  | case1 xs j g ih => rw [ih (by omega) (by simp; omega)]; simp only [Array.getElem?_swap]; grind
  | case2 xs j g => grind

theorem turnAround_is (xs : Array α) (i : Nat) (j : Fin xs.size) (e : j.val = xs.size - 1 - i) : Array.reverse.loop xs i j = turnAround xs i := by
  fun_induction Array.reverse.loop xs i j with
  | case1 xs i j h _ ys _ ih =>
    obtain ⟨j, hj⟩ := j
    simp only at e h; subst e
    rw [ih (by simp only [ys, Array.size_swap]; omega)]; conv => rhs; rw [turnAround, dite_eq_left (by omega)]
  | case2 xs i j h => rw [turnAround, dite_eq_right (by omega)]

/-! ## The other way to do it, for each of Lean's own -/

/-- **Math:** map(f, xs) = the result of pushing f(x₁), …, f(xₙ), one after the other, into an empty array

**English:** Lean's `map` and our loop always give the same.

**Goal:** Lean's source uses `map` all over, and Lean's own way to do it can't be compiled here. This lets the compiler use a loop in its place, and nobody has to believe that it's the same.

**Proof:** the two functions. Lean's own one is written in a way that the compiler can't read.
- `mapOver_is`: say what our loop gives from any place on.
  Why: say that it's at place `i`, and it has made the array `ys` so far. Then in the end it gives `ys`, followed by `f` of everything from place `i` on.
  Math: `mapOver f xs i ys = ys ++ ((xs.toList.drop i).map f).toArray` is mapOver(f, xs, i, ys) = ys · f(xsᵢ) · f(xsᵢ₊₁) · …
  - `i, ys, h`: before the end, one turn keeps it true.
    Why: the turn pushes `f` of thing number `i`, and goes on at the next place. What's left is one thing shorter.
  - `end`: behind the end, that's true.
    Why: nothing is left, so it gives `ys`.
- `end`: from the start on, that's `map`.
  Why: at place 0 with an empty array, it gives `f` of everything. Lean's library says that `map` gives just that.

When your function uses `map`, the compiler puts our loop in its place, and this theorem is why that's allowed. There's one like it for each of Lean's functions that go through an array. -/
theorem map_way (f : α → β) (xs : Array α) : Array.map f xs = mapOver f xs 0 #[] := by rw [mapOver_is]; apply Array.toList_inj.1; simp
/-- `zipIdx` is made of this one. -/
theorem mapIdx_way (f : Nat → α → β) (xs : Array α) : Array.mapIdx f xs = mapIdxOver f xs 0 #[] := by rw [mapIdxOver_is]; apply Array.toList_inj.1; simp
/-- Lean's own loop is private, so this goes by what its library says about each place. `insertIdxIfInBounds` and `insertIdx!` are made of this one. -/
theorem insertIdx_way (xs : Array α) (i : Nat) (x : α) (h : i ≤ xs.size) : Array.insertIdx xs i x h = sinkTo i (xs.push x) xs.size := by
  apply Array.ext_getElem?; intro k
  rw [sinkTo_is i _ _ h (by simp), Array.getElem?_insertIdx]; grind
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
