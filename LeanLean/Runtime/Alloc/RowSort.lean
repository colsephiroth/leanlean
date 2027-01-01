import Lean.Elab.App
import LeanLean.Runtime.Alloc.RowFill

/-! # Layer 5: sorting an array

Lean's `qsort` picks one of the things in the array, puts the smaller ones in front of it and the other ones behind it, and then sorts both parts in the same way. Here's the same again in a plain way, as in `RowFill.lean`, with the proof
that it's the same function. That holds for every `lt`, also for one that makes no sense as an order.

The steps are functions of their own, so the code for each of them is there once. -/

namespace LeanLean

variable {α : Type}

/-! ## One step after the other -/

/-- Everything from place `k` up to `hi` that comes before `pivot` changes places with what's at place `i`, and then `i` goes up by one. In the end what's at place `hi` goes to place `i`. -/
def partOver (lt : α → α → Bool) (pivot : α) (hi : Nat) (xs : Array α) (i k : Nat) : Nat × Array α :=
  if h : k < hi ∧ i ≤ k ∧ hi < xs.size then
    have x := xs[k]
    if lt x pivot then partOver lt pivot hi (xs.swap i k) (i + 1) (k + 1) else partOver lt pivot hi xs i (k + 1)
  else (i, if h : i < xs.size ∧ hi < xs.size then xs.swap i hi else xs)
termination_by hi - k

/-- If what's at place `j` comes before what's at place `i`, they change places. -/
@[noinline] def orderAt (lt : α → α → Bool) (xs : Array α) (i j : Nat) : Array α :=
  if h : i < xs.size ∧ j < xs.size then if lt xs[j] xs[i] then xs.swap i j else xs else xs

/-- What's at place `hi` goes to where it belongs between `lo` and `hi`. The answer says which place that is. -/
@[noinline] def partAll (lt : α → α → Bool) (xs : Array α) (lo hi : Nat) : Nat × Array α :=
  if h : hi < xs.size then partOver lt xs[hi] hi xs lo lo else (lo, xs)

/-- The same with the middle one of three things, so that an array that's in order already doesn't take the longest. -/
@[noinline] def partMid (lt : α → α → Bool) (xs : Array α) (lo mid hi : Nat) : Nat × Array α :=
  partAll lt (orderAt lt (orderAt lt (orderAt lt xs lo mid) lo hi) hi mid) lo hi

/-- Sort from place `lo` up to `hi`. That calls itself twice, and `n` says how deep that can go: each part has one thing less at least.

`next` comes before the first of the two calls. Otherwise the pair has to wait for it until that one is done, and as long as the pair has the array too, every round copies it. -/
def sortOver (lt : α → α → Bool) (n : Nat) (xs : Array α) (lo hi : Nat) : Array α :=
  if 0 < n ∧ lo < hi then match partMid lt xs lo ((lo + hi) / 2) hi with
    | (m, ys) => if m < hi then have next := m + 1; sortOver lt (n - 1) (sortOver lt (n - 1) ys lo m) next hi else ys
  else xs
termination_by n

/-- Sort from place `lo` up to `hi`, or up to the end if `hi` is behind it. -/
@[noinline] def sortPart (lt : α → α → Bool) (xs : Array α) (lo hi : Nat) : Array α :=
  if hi < xs.size then sortOver lt xs.size xs lo hi else if _ : 1 ≤ xs.size then sortOver lt xs.size xs lo (xs.size - 1) else xs

/-! ## They're the same -/

open Lean Elab Term Meta in
/-- Lean's own loops for `qsort` are private, so this says their names in full. -/
local elab "own% " n:ident : term => do
  let c := mkPrivateNameCore `Init.Data.Array.QSort.Basic n.getId
  if !(← getEnv).contains c then executeReservedNameAction c
  mkConstWithFreshMVarLevels c

theorem partOver_is (lt : α → α → Bool) {n lo hi : Nat} (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (a : lo ≤ i) (b : i ≤ k) (c : k ≤ hi) :
    partOver lt pivot hi as.toArray i k = ((own% Array.qpartition.loop) lt lo hi hhi pivot as i k a b c).map (·.1) (·.toArray) := by
  induction h : hi - k generalizing as i k with
  | zero =>
    obtain rfl : k = hi := by omega
    rw [partOver, dite_eq_right (by omega), dite_eq_left (by simp; omega), own% Array.qpartition.loop.eq_def, dite_eq_right (by omega)]
    simp
  | succ d ih =>
    rw [partOver, dite_eq_left (by simp; omega), own% Array.qpartition.loop.eq_def, dite_eq_left (by omega)]
    simp only [Vector.getElem_toArray]
    split
    · rw [← ih (as.swap i k) (i + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)]; simp
    · exact ih as i (k + 1) a (by omega) (by omega) (by omega)

theorem orderAt_is (lt : α → α → Bool) {n : Nat} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) : orderAt lt as.toArray i j = (if lt as[j] as[i] then as.swap i j else as).toArray := by
  rw [orderAt, dite_eq_left (by simp; omega)]
  simp only [Vector.getElem_toArray]
  split <;> simp

theorem partMid_is (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    partMid lt as.toArray lo ((lo + hi) / 2) hi = (Array.qpartition as lt lo hi w hlo hhi).map (·.1) (·.toArray) := by
  have mid : (lo + hi) / 2 < n := by omega
  rw [partMid, orderAt_is lt as _ _ hlo mid, orderAt_is lt _ _ _ hlo hhi, orderAt_is lt _ _ _ hhi mid, partAll, dite_eq_left (by simp; omega)]
  simp only [Vector.getElem_toArray]
  rw [partOver_is lt hhi _ _ lo lo (Nat.le_refl _) (Nat.le_refl _) w]
  simp only [Array.qpartition, Vector.swap_comm _ (i := hi)]

theorem sortOver_is (lt : α → α → Bool) {n : Nat} (d : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (enough : hi - lo ≤ d) :
    sortOver lt d as.toArray lo hi = ((own% Array.qsort.sort) lt as lo hi w hlo hhi).toArray := by
  induction d generalizing as lo hi with
  | zero => rw [sortOver, ite_eq_right (by omega), own% Array.qsort.sort.eq_def, dite_eq_right (by omega)]
  | succ d ih =>
    rw [sortOver, own% Array.qsort.sort.eq_def]
    by_cases h : lo < hi
    · rw [ite_eq_left (by omega), dite_eq_left h, partMid_is lt as lo hi w hlo hhi]
      rcases Array.qpartition as lt lo hi w hlo hhi with ⟨⟨m, hm⟩, ys⟩
      simp only [Prod.map, Nat.add_sub_cancel]
      by_cases g : m < hi
      · rw [ite_eq_left g, dite_eq_right (by omega), ih ys lo m (by omega) (by omega) (by omega) (by omega), ih _ (m + 1) hi (by omega) (by omega) (by omega) (by omega)]
      · rw [ite_eq_right g, dite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), dite_eq_right h]

theorem sortOver_none (lt : α → α → Bool) (n : Nat) (xs : Array α) (lo hi : Nat) (h : hi ≤ lo) : sortOver lt n xs lo hi = xs := by rw [sortOver, ite_eq_right (by omega)]

/-- Lean first makes sure that `lo` and `hi` are places in the array. If `lo` isn't, there's nothing to sort, so only `hi` has to be looked at. -/
theorem qsort_way (xs : Array α) (lt : α → α → Bool) (lo hi : Nat) : xs.qsort lt lo hi = sortPart lt xs lo hi := by
  rw [Array.qsort, sortPart]
  split
  · rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  · rw [← sortOver_is lt xs.size xs.toVector _ _ (by omega) (by omega) (by omega) (by omega)]
    show sortOver lt xs.size xs _ _ = _
    split
    · by_cases h : lo < hi
      · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
      · rw [sortOver_none _ _ _ _ hi (by omega), sortOver_none _ _ _ _ _ (by omega)]
    · rw [dite_eq_left (by omega)]
      by_cases h : lo < xs.size - 1
      · rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega), Nat.max_eq_right (by omega)]
      · rw [sortOver_none _ _ _ _ (xs.size - 1) (by omega), sortOver_none _ _ _ _ _ (by omega)]

end LeanLean
