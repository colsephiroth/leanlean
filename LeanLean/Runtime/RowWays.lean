import LeanLean.Runtime.Loop

/-! # Layer 5: loops over arrays

Lean writes `xs.map f` and `for x in xs do …` with a proof in every step that the place is in range, and with a function that can do anything on the way. That's hard to turn into machine code directly. Here's the same
again in a plain way: go through the array by number, and ask each time whether there's more. Each of them comes with a proof that it's the same function, and the compiler uses that proof, so nobody has to trust it. -/

namespace LeanLean

variable {α β : Type}

/-! ## One after the other

Each step takes the next thing out once and gives it a name, however often `f` looks at it. -/

/-- **Math:** goOver(f, xs, i, a) = f(… f(f(a, xsᵢ), xsᵢ₊₁) …, xsₖ₋₁)

**English:** start with `a`, and take in everything from place `i` on. -/
def goOver (f : β → α → β) (xs : Array α) (i : Nat) (a : β) : β := if h : i < xs.size then have x := xs[i]; goOver f xs (i + 1) (f a x) else a
termination_by xs.size - i

/-- **Math:** goBack(f, xs, i, a) = f(xs₀, f(xs₁, … f(xsᵢ₋₁, a) …))

**English:** the same from the end: start with `a`, and take in the first `i` things, the last one of them first. -/
def goBack (f : α → β → β) (xs : Array α) (i : Nat) (a : β) : β := if h : 0 < i ∧ i - 1 < xs.size then have x := xs[i - 1]; goBack f xs (i - 1) (f x a) else a
termination_by i

/-- `for x in xs do …`, from place `i` on. The step says whether to go on. -/
def loopOver (f : α → β → ForInStep β) (xs : Array α) (i : Nat) (a : β) : β :=
  if h : i < xs.size then have x := xs[i]; match f x a with | .yield a => loopOver f xs (i + 1) a | .done a => a else a
termination_by xs.size - i

/-- Is there one from place `i` on that `p` says yes to? -/
def anyOver (p : α → Bool) (xs : Array α) (i : Nat) : Bool := if h : i < xs.size then have x := xs[i]; if p x then true else anyOver p xs (i + 1) else false
termination_by xs.size - i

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

/-- Places `i` up to `j` of `xs`, behind `ys`. -/
def pushPart (xs : Array α) (i j : Nat) (ys : Array α) : Array α := if h : i < j ∧ i < xs.size then pushPart xs (i + 1) j (ys.push xs[i]) else ys
termination_by j - i

/-! ## They're the same -/

theorem drop_at {xs : Array α} {i : Nat} (h : i < xs.size) : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := List.drop_eq_getElem_cons (by simpa using h)

theorem goOver_is (f : β → α → β) (xs : Array α) (i : Nat) (a : β) : goOver f xs i a = (xs.toList.drop i).foldl f a := by
  fun_induction goOver f xs i a with
  | case1 i a h x ih => rw [ih, drop_at h]; rfl
  | case2 i a h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem goBack_is (f : α → β → β) (xs : Array α) (i : Nat) (a : β) (h : i ≤ xs.size) : goBack f xs i a = (xs.toList.take i).foldr f a := by
  fun_induction goBack f xs i a with
  | case1 i a k x ih =>
    rw [ih (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have : j < xs.toList.length := by simp; omega
    simp only [Nat.add_sub_cancel]
    rw [List.take_succ_eq_append_getElem this, List.foldr_append]; rfl
  | case2 i a k => obtain rfl : i = 0 := by omega
                   simp

theorem loopOver_is (f : α → β → ForInStep β) (xs : Array α) (i : Nat) (a : β) : loopOver f xs i a = Id.run (forIn (m := Id) (xs.toList.drop i) a fun x a => pure (f x a)) := by
  fun_induction loopOver f xs i a with
  | case1 i a h x b e ih => have e : f xs[i] a = .yield b := e
                            rw [ih, drop_at h, List.forIn_cons]; simp [e]
  | case2 i a h x b e => have e : f xs[i] a = .done b := e
                         rw [drop_at h, List.forIn_cons]; simp [e]
  | case3 i a h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

theorem anyOver_is (p : α → Bool) (xs : Array α) (i : Nat) : anyOver p xs i = (xs.toList.drop i).any p := by
  fun_induction anyOver p xs i with
  | case1 i h x e => have e : p xs[i] = true := e
                     rw [drop_at h]; simp [e]
  | case2 i h x e ih => have e : ¬ p xs[i] = true := e
                        rw [ih, drop_at h]; simp [e]
  | case3 i h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl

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

theorem turnAround_is (xs : Array α) (i : Nat) (j : Fin xs.size) (e : j.val = xs.size - 1 - i) : Array.reverse.loop xs i j = turnAround xs i := by
  fun_induction Array.reverse.loop xs i j with
  | case1 xs i j h _ ys _ ih =>
    obtain ⟨j, hj⟩ := j
    simp only at e h; subst e
    rw [ih (by simp only [ys, Array.size_swap]; omega)]; conv => rhs; rw [turnAround, dite_eq_left (by omega)]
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

/-! ## Loops that count

`for i in [a:b] do …` has its plain way in `Loop.lean`, `turns`. If the loop also uses that `i` is in there, it's `turnsIn`, which hands a proof from one turn to the next. Here the question comes again in each turn, and
its answer is the proof. Where it starts and stops are little functions: the proof speaks of those, so they have to stay as they're written, and can't turn into numbers in registers.

`for i in [a:b:s] do …` goes the same way, with `turnsBy` and `turnsInBy`. -/

/-- `for h : i in [start:stop] do …`, from `i` on. -/
def countOver (start stop : Unit → Nat) (f : (i : Nat) → start () ≤ i ∧ i < stop () → β → ForInStep β) (i : Nat) (a : β) : β :=
  if h : start () ≤ i ∧ i < stop () then match f i h a with | .yield a => countOver start stop f (i + 1) a | .done a => a else a
termination_by stop () - i

/-- `for h : i in [start:stop:step] do …`, from `i` on. To ask in each turn if `i` is one of the numbers would take a division. So here the proof goes from one turn to the next, and it's gone when the program runs. -/
def countBy (start stop step : Unit → Nat) (pos : 0 < step ()) (f : (i : Nat) → start () ≤ i ∧ i < stop () ∧ (i - start ()) % step () = 0 → β → ForInStep β) (i : Nat)
    (from_ : start () ≤ i ∧ (i - start ()) % step () = 0) (a : β) : β :=
  if h : i < stop () then match f i ⟨from_.1, h, from_.2⟩ a with
    | .yield a => if step () < stop () - i then countBy start stop step pos f (i + step ()) (Compile.step_from from_) a else a
    | .done a => a
  else a
termination_by stop () - i

open Compile in
theorem countBy_is (start stop step : Nat) (pos : 0 < step) (f : (i : Nat) → start ≤ i ∧ i < stop ∧ (i - start) % step = 0 → β → ForInStep β) (i : Nat)
    (from_ : start ≤ i ∧ (i - start) % step = 0) (a : β) :
    turnsInBy start stop step pos f i from_ a = countBy (fun _ => start) (fun _ => stop) (fun _ => step) pos f i from_ a := by
  fun_induction turnsInBy start stop step pos f i from_ a with
  | case1 i from_ a h b e => rw [countBy, dite_eq_left h, e]
  | case2 i from_ a h b e more ih => rw [ih]; conv => rhs; rw [countBy, dite_eq_left h, e]; simp only [ite_eq_left more]
  | case3 i from_ a h b e more => rw [countBy, dite_eq_left h, e]; simp only [ite_eq_right more]
  | case4 i from_ a h => rw [countBy, dite_eq_right h]

open Compile in
theorem countOver_is (start stop : Nat) (f : (i : Nat) → start ≤ i ∧ i < stop → β → ForInStep β) (i : Nat) (from_ : start ≤ i) (a : β) : turnsIn start stop f i from_ a = countOver (fun _ => start) (fun _ => stop) f i a := by
  fun_induction turnsIn start stop f i from_ a with
  | case1 i from_ a h b e => rw [countOver, dite_eq_left ⟨from_, h⟩, e]
  | case2 i from_ a h b e ih => rw [ih]; conv => rhs; rw [countOver, dite_eq_left ⟨from_, h⟩, e]
  | case3 i from_ a h => rw [countOver, dite_eq_right (by omega)]

section
open Compile Std.Legacy
variable (start stop : Nat) (a : β)
theorem count_way (pos : 0 < 1) (f : Nat → β → Id (ForInStep β)) : Range.forIn' (m := Id) ⟨start, stop, 1, pos⟩ a (fun i _ => f i) = turns stop (fun i a => Id.run (f i a)) start a := for_is_turns start stop a f
theorem count_way_in (pos : 0 < 1) (f : (i : Nat) → i ∈ (⟨start, stop, 1, pos⟩ : Range) → β → Id (ForInStep β)) :
    Range.forIn' (m := Id) ⟨start, stop, 1, pos⟩ a f = countOver (fun _ => start) (fun _ => stop) (fun i h a => Id.run (f i ⟨h.1, h.2, Nat.mod_one _⟩ a)) start a := (for_in_is_turns start stop a f).trans (countOver_is ..)
theorem step_way (step : Nat) (pos : 0 < step) (f : Nat → β → Id (ForInStep β)) :
    Range.forIn' (m := Id) ⟨start, stop, step, pos⟩ a (fun i _ => f i) = turnsBy stop step pos (fun i a => Id.run (f i a)) start a := for_is_turns_by start stop step pos a f
theorem step_way_in (step : Nat) (pos : 0 < step) (f : (i : Nat) → i ∈ (⟨start, stop, step, pos⟩ : Range) → β → Id (ForInStep β)) :
    Range.forIn' (m := Id) ⟨start, stop, step, pos⟩ a f = countBy (fun _ => start) (fun _ => stop) (fun _ => step) pos (fun i h a => Id.run (f i h a)) start (step_start start step) a :=
  (for_in_is_turns_by start stop step pos a f).trans (countBy_is ..)
theorem dots_way (f : Nat → β → Id (ForInStep β)) : forIn' (m := Id) (start...stop) a (fun i _ => f i) = turns stop (fun i a => Id.run (f i a)) start a := for_is_turns' start stop a f
theorem dots_way_in (f : (i : Nat) → i ∈ (start...stop) → β → Id (ForInStep β)) :
    forIn' (m := Id) (start...stop) a f = countOver (fun _ => start) (fun _ => stop) (fun i h a => Id.run (f i ⟨h.1, h.2⟩ a)) start a := (for_in_is_turns' start stop a f).trans (countOver_is ..)
end

/-! ## Loops with something else going on

In `IO` or `Except`, every turn of a loop can also end with an error, and with a `StateT` it hands a state on. These loops go by whatever `m` says about doing one thing after another, so there's one for all of them. -/

section
variable {m : Type → Type} [Monad m]

/-- **Math:** each(f, [], a) = pure(a), and each(f, x :: xs, a) = f(x, a) >>= (yield(b) ↦ each(f, xs, b), done(b) ↦ pure(b))

**English:** `for x in xs do …` over a list. -/
def eachIn (f : α → β → m (ForInStep β)) (xs : List α) (a : β) : m β := match xs with
  | [] => pure a
  | x :: xs => f x a >>= fun | .yield a => eachIn f xs a | .done a => pure a

/-- The same over an array, from place `i` on. -/
def eachItem (f : α → β → m (ForInStep β)) (xs : Array α) (i : Nat) (a : β) : m β :=
  if h : i < xs.size then have x := xs[i]; f x a >>= fun | .yield a => eachItem f xs (i + 1) a | .done a => pure a else pure a
termination_by xs.size - i

/-- `for i in [i:stop] do …`. The question has a name, so that the proof for `f.does` can see that `stop - i` gets smaller. -/
def eachNumber (f : Nat → β → m (ForInStep β)) (stop i : Nat) (a : β) : m β :=
  if _ : i < stop then f i a >>= fun | .yield a => eachNumber f stop (i + 1) a | .done a => pure a else pure a
termination_by stop - i

/-- `for i in [i:stop:step] do …`. It takes a step only if there's room for it, like `turnsBy`. -/
def eachBy (f : Nat → β → m (ForInStep β)) (stop step : Nat) (pos : 0 < step) (i : Nat) (a : β) : m β :=
  if _ : i < stop then f i a >>= fun | .yield a => if step < stop - i then eachBy f stop step pos (i + step) a else pure a | .done a => pure a else pure a
termination_by stop - i

/-- **Math:** for x in xs, starting with a = eachIn(f, xs, a), in every m

**English:** a `for` over a list is the same as `eachIn`, our own function that calls itself. That's true in `IO`, where each turn can end with an error, and in everything else that a loop can run in.

**Goal:** Lean's source is full of loops that also read files, print, or stop with an error. This turns each of them into a function that calls itself, and those we can compile.

**Proof:** how Lean itself goes through a list with `for`. And what a turn gives: it says stop or go on. In `IO`, it can also fail, and then neither of the two happens.
- `this`: show a bit more: it's the same from any place in the list on.
  Why: Lean's own loop also keeps the whole list in mind, so that a turn may know that its thing is in there. So the proof talks about the rest of a list, and about the whole one next to it.
  - `nil`: if nothing's left, both give what they have by now.
    Why: there's no turn, so nothing can go wrong.
  - `cons`: if something's left, both do the same turn first.
    Why: it's the same function with the same thing. So whatever that turn does, it does it in both. If it fails, both end with that error.
- `eachIn`: after the turn, both look at what it said. If it says stop, both stop, and if it says go on, both go on with the rest.
  Why: both give what the turn gave. That's how a `return` in the middle of a loop works too. The rest is one thing shorter, and for that one we know it already.

The proof never asks what a turn can do besides that. So it holds for `IO`, and for functions that take settings along or keep a state. For an array and for a range of numbers there's a loop like this
one, and a proof that goes back to this one. The compiler then only has to know functions that call themselves. -/
theorem each_way (f : α → β → m (ForInStep β)) (xs : List α) (a : β) : List.forIn' xs a (fun x _ a => f x a) = eachIn f xs a := by
  suffices ∀ (all ys : List α) (h : ∃ bs, bs ++ ys = all) (a : β), List.forIn'.loop all (fun x _ a => f x a) ys a h = eachIn f ys a from this ..
  intro all ys h a
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    rw [List.forIn'.loop, eachIn]
    congr 1; funext s
    cases s with
    | done => rfl
    | yield a => exact ih ..

theorem eachItem_is (f : α → β → m (ForInStep β)) (xs : Array α) (i : Nat) (a : β) : eachItem f xs i a = eachIn f (xs.toList.drop i) a := by
  fun_induction eachItem f xs i a with
  | case1 i a h x ih =>
    rw [List.drop_eq_getElem_cons (by simpa using h), eachIn]
    congr 1; funext s
    cases s with
    | done => rfl
    | yield a => exact ih a
  | case2 i a h => rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl
theorem item_way (f : α → β → m (ForInStep β)) (xs : Array α) (a : β) : Array.forIn' xs a (fun x _ a => f x a) = eachItem f xs 0 a := by
  rw [eachItem_is, List.drop_zero, ← each_way]
  exact (Array.forIn'_toList (f := fun x _ a => f x a)).symm

theorem eachNumber_is (f : Nat → β → m (ForInStep β)) (stop i : Nat) (a : β) : eachNumber f stop i a = eachIn f (List.range' i (stop - i) 1) a := by
  fun_induction eachNumber f stop i a with
  | case1 i a h ih =>
    rw [show stop - i = (stop - (i + 1)) + 1 by omega, List.range'_succ, eachIn]
    congr 1; funext s
    cases s with
    | done => rfl
    | yield a => exact ih a
  | case2 i a h => rw [show stop - i = 0 by omega]; rfl
open Std.Legacy in
theorem number_way (pos : 0 < 1) (f : Nat → β → m (ForInStep β)) (start stop : Nat) (a : β) : Range.forIn' (m := m) ⟨start, stop, 1, pos⟩ a (fun i _ => f i) = eachNumber f stop start a := by
  rw [eachNumber_is, ← each_way]
  refine (Range.forIn'_eq_forIn'_range' ⟨start, stop, 1, pos⟩ a (fun i _ => f i)).trans ?_
  simp only [Range.size, Nat.add_sub_cancel, Nat.div_one]; rfl
theorem eachBy_is (f : Nat → β → m (ForInStep β)) (stop step : Nat) (pos : 0 < step) (i : Nat) (a : β) (n : Nat) (enough : stop ≤ i + n * step) (few : 0 < n → i + n * step < stop + step) :
    eachBy f stop step pos i a = eachIn f (List.range' i n step) a := by
  induction n generalizing i a with
  | zero => rw [eachBy, dite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at enough few
    have few := few (Nat.succ_pos n)
    have h : i < stop := by omega
    rw [eachBy, dite_eq_left h, List.range'_succ, eachIn]
    congr 1; funext s
    cases s with
    | done => rfl
    | yield a =>
      show (if step < stop - i then _ else _) = _
      split
      · exact ih (i + step) a (by omega) fun _ => by omega
      · obtain rfl := Compile.none_left few ‹_› h
        rfl
open Std.Legacy in
theorem number_step_way (step : Nat) (pos : 0 < step) (f : Nat → β → m (ForInStep β)) (start stop : Nat) (a : β) :
    Range.forIn' (m := m) ⟨start, stop, step, pos⟩ a (fun i _ => f i) = eachBy f stop step pos start a := by
  have many := Compile.size_enough start stop step pos
  rw [eachBy_is f stop step pos start a _ many.1 many.2, ← each_way]
  exact Range.forIn'_eq_forIn'_range' ⟨start, stop, step, pos⟩ a (fun i _ => f i)
theorem between_way [LawfulMonad m] (f : Nat → β → m (ForInStep β)) (start stop : Nat) (a : β) : forIn' (m := m) (start...stop) a (fun i _ => f i) = eachNumber f stop start a := by
  rw [eachNumber_is, ← each_way, Std.Rco.forIn'_eq_forIn'_toList]
  have : (start...stop).toList = List.range' start (stop - start) 1 := by
    rw [List.range'_eq_toList_rco]
    by_cases h : start ≤ stop
    · rw [Nat.add_sub_cancel' h]
    · rw [Nat.toList_rco_eq_nil (by omega), Nat.toList_rco_eq_nil (by omega)]
  rw [List.forIn'_eq_forIn']
  exact List.forIn'_congr this rfl (fun _ _ _ => rfl)
end

/-! ## Every other range of numbers

`a...=b`, `*...n` and their relatives go through the same numbers as one `a'...b'`, so that's what they turn into first. The body can use that `i` is in the range. -/

section
open Std
variable {m : Type → Type} [Monad m] [LawfulMonad m] (start stop : Nat) (a : β)
theorem closed_dots (f : (i : Nat) → i ∈ (start...=stop) → β → m (ForInStep β)) :
    forIn' (m := m) (start...=stop) a f = forIn' (m := m) (start...(stop + 1)) a fun i (h : i ∈ (start...(stop + 1))) => f i ⟨h.1, Nat.le_of_lt_succ h.2⟩ := by
  rw [Rcc.forIn'_eq_forIn'_toList, Rco.forIn'_eq_forIn'_toList]; exact List.forIn'_congr Nat.toList_rcc_eq_toList_rco rfl fun _ _ _ => rfl
theorem over_dots (f : (i : Nat) → i ∈ (start<...stop) → β → m (ForInStep β)) :
    forIn' (m := m) (start<...stop) a f = forIn' (m := m) ((start + 1)...stop) a fun i (h : i ∈ ((start + 1)...stop)) => f i ⟨Nat.lt_of_succ_le h.1, h.2⟩ := by
  rw [Roo.forIn'_eq_forIn'_toList, Rco.forIn'_eq_forIn'_toList]; exact List.forIn'_congr Nat.toList_roo_eq_toList_rco rfl fun _ _ _ => rfl
theorem over_closed_dots (f : (i : Nat) → i ∈ (start<...=stop) → β → m (ForInStep β)) :
    forIn' (m := m) (start<...=stop) a f = forIn' (m := m) ((start + 1)...(stop + 1)) a fun i (h : i ∈ ((start + 1)...(stop + 1))) => f i ⟨Nat.lt_of_succ_le h.1, Nat.le_of_lt_succ h.2⟩ := by
  rw [Roc.forIn'_eq_forIn'_toList, Rco.forIn'_eq_forIn'_toList]; exact List.forIn'_congr Nat.toList_roc_eq_toList_rco rfl fun _ _ _ => rfl
theorem up_dots (f : (i : Nat) → i ∈ (*...stop) → β → m (ForInStep β)) :
    forIn' (m := m) (*...stop) a f = forIn' (m := m) (0...stop) a fun i (h : i ∈ (0...stop)) => f i h.2 := by
  rw [Rio.forIn'_eq_forIn'_toList, Rco.forIn'_eq_forIn'_toList]; exact List.forIn'_congr Nat.toList_rio_eq_toList_rco rfl fun _ _ _ => rfl
theorem up_closed_dots (f : (i : Nat) → i ∈ (*...=stop) → β → m (ForInStep β)) :
    forIn' (m := m) (*...=stop) a f = forIn' (m := m) (0...(stop + 1)) a fun i (h : i ∈ (0...(stop + 1))) => f i (Nat.le_of_lt_succ h.2) := by
  rw [Ric.forIn'_eq_forIn'_toList, Rco.forIn'_eq_forIn'_toList]; exact List.forIn'_congr Nat.toList_ric_eq_toList_rco rfl fun _ _ _ => rfl
end

/-! In `IO`, doing nothing first or last changes nothing, and it doesn't matter how a row of steps is put together. Lean's library doesn't say so yet. -/

theorem lawful_est {ε σ : Type} : LawfulMonad (EST ε σ) := LawfulMonad.mk' _
  (id_map := fun x => by funext s; show EST.bind x (fun a => EST.pure a) s = x s; unfold EST.bind; cases x s <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by funext s; show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s; unfold EST.bind; cases x s <;> rfl)
theorem lawful_st {σ : Type} : LawfulMonad (ST σ) := LawfulMonad.mk' _ (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

end LeanLean
