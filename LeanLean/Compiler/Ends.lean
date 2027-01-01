import LeanLean.Machine.Layout

/-! # Layer 5: what a function comes to if its calls end

Lean asks for a proof that a function ends, but not always: not for `while`, for `partial_fixpoint` or for `partial`. The claim about such a function is about the calls that do end, and this file says what that means.
`compile_def` writes two functions from the text of `f`, both ordinary Lean:

- `f.once`: what you wrote, with one difference. The inner calls may give nothing, and then this gives nothing either.
- `f.within k`: that, `k` times inside of itself, and nothing at all in the middle. So it's what `f` comes to if there are never more than `k` calls inside of each other, and otherwise nothing.

**Math:** within(k) = once(once(… once(nothing) …)), k times

The theorems here are the steps that the proofs about `f.within` are put together from. Nobody has to read them to know what a claim says. -/

namespace LeanLean

/-- How many calls inside of each other something may take. It's only there for the proofs, and gone when the program runs. -/
structure Limit where
  calls : Nat

instance : MadeOf Limit where made _ := .cell 0 []

namespace Ends
variable {α β : Type}

/-- **Math:** o = some r ⇒ y = r

**English:** if `o` is an answer at all, it's `y`. -/
def Gives (o : Option α) (y : α) : Prop := ∀ r, o = some r → y = r

namespace Gives
theorem plain (y : α) : Gives (some y) y := fun _ h => Option.some.inj h
theorem next {o : Option α} {a : α} {f : α → Option β} {c : α → β} (h : Gives o a) (k : ∀ r, Gives (f r) (c r)) : Gives (o.bind f) (c a) := by
  intro r is
  cases o with
  | none => cases is
  | some b => rw [h b rfl]; exact k b r is
theorem either {p : Prop} [Decidable p] {a b : Option β} {c : α → β} {x y : α} (h : Gives a (c x)) (k : Gives b (c y)) : Gives (if p then a else b) (c (if p then x else y)) := by
  split <;> assumption
theorem either' {p : Prop} [Decidable p] {a : p → Option β} {b : ¬p → Option β} {c : α → β} {x : p → α} {y : ¬p → α} (h : ∀ q, Gives (a q) (c (x q))) (k : ∀ q, Gives (b q) (c (y q))) :
    Gives (dite p a b) (c (dite p x y)) := by
  split
  · exact h _
  · exact k _
theorem of_eq {o : Option α} {x y : α} (h : Gives o y) (is : x = y) : Gives o x := is ▸ h
theorem of_some {o : Option α} {x y : α} (h : o = some x) (is : x = y) : Gives o y := by subst is; subst h; exact plain x
theorem some_of {o : Option α} {y : α} (h : Gives o y) (there : o.isSome) : o = some y := by
  cases o with
  | none => cases there
  | some r => rw [h r rfl]
end Gives

/-! ## The answer itself, once somebody knows that there is one -/

theorem first {o : Option α} {f : α → Option β} (h : (o.bind f).isSome) : o.isSome := by cases o <;> trivial
theorem then_ {o : Option α} {f : α → Option β} {r : α} (is : o = some r) (h : (o.bind f).isSome) : (f r).isSome := by subst is; exact h
theorem bound {o : Option α} {f : α → Option β} {r : α} {y : β} (is : o = some r) (k : f r = some y) : o.bind f = some y := by subst is; exact k

section
variable {p : Prop} [Decidable p]
theorem yes {a b : Option β} (q : p) (h : (if p then a else b).isSome) : a.isSome := by rwa [ite_eq_left q] at h
theorem no {a b : Option β} (q : ¬p) (h : (if p then a else b).isSome) : b.isSome := by rwa [ite_eq_right q] at h
theorem either {a b : Option β} {x : a.isSome → β} {y : b.isSome → β} (hx : ∀ h, a = some (x h)) (hy : ∀ h, b = some (y h)) (h : (if p then a else b).isSome) :
    (if p then a else b) = some (if q : p then x (yes q h) else y (no q h)) := by
  by_cases q : p
  · rw [dite_eq_left q]; exact (ite_eq_left q).trans (hx _)
  · rw [dite_eq_right q]; exact (ite_eq_right q).trans (hy _)
theorem yes' {a : p → Option β} {b : ¬p → Option β} (q : p) (h : (dite p a b).isSome) : (a q).isSome := by rwa [dite_eq_left q] at h
theorem no' {a : p → Option β} {b : ¬p → Option β} (q : ¬p) (h : (dite p a b).isSome) : (b q).isSome := by rwa [dite_eq_right q] at h
theorem either' {a : p → Option β} {b : ¬p → Option β} {x : ∀ q, (a q).isSome → β} {y : ∀ q, (b q).isSome → β} (hx : ∀ q h, a q = some (x q h)) (hy : ∀ q h, b q = some (y q h))
    (h : (dite p a b).isSome) : dite p a b = some (if q : p then x q (yes' q h) else y q (no' q h)) := by
  cases ‹Decidable p› with
  | isTrue q => exact hx q _
  | isFalse q => exact hy q _
end

/-! ## If every inner call gives an answer, so does the one around them -/

theorem some_first {o : Option α} {f : α → Option β} (h : o.isSome) (k : ∀ r, (f r).isSome) : (o.bind f).isSome := by
  cases o with
  | none => cases h
  | some r => exact k r
theorem some_either {p : Prop} [Decidable p] {a b : Option β} (h : a.isSome) (k : b.isSome) : (if p then a else b).isSome := by split <;> assumption
theorem some_either' {p : Prop} [Decidable p] {a : p → Option β} {b : ¬p → Option β} (h : ∀ q, (a q).isSome) (k : ∀ q, (b q).isSome) : (dite p a b).isSome := by
  split
  · exact h _
  · exact k _

theorem got {o : Option β} (h : o.isSome) : o = some (o.get h) := (Option.some_get h).symm
theorem get_is {o o' : Option β} {y : β} (e : o = o') (is : o' = some y) (h : o.isSome) : o.get h = y := by subst e; subst is; rfl
theorem some_of {o : Option β} {y : β} (h : o = some y) : o.isSome := by subst h; rfl
theorem one_answer {o : Option β} {r y : β} (h : o = some r) (is : o = some y) : r = y := Option.some.inj (h.symm.trans is)
theorem get_some {o : Option β} {y : β} (h : o = some y) : o.get (some_of h) = y := by subst h; rfl

/-! ## `f.within k` -/

section
variable {γ : Type} {once : γ → γ} {nothing : γ} {k : Nat}

/-- With no calls at all, there's no answer. -/
theorem some_call (g : γ → Option β) (none_ : g nothing = none) (h : (g (Nat.repeat once k nothing)).isSome) : 0 < k := by
  cases k with
  | zero => rw [show Nat.repeat once 0 nothing = nothing from rfl, none_] at h; cases h
  | succ k => exact Nat.succ_pos k
/-- **Math:** within(k) = once(within(k − 1)) for k > 0

**English:** the compiler needs something that gets smaller with each call. Here that's the number of calls that are left.

**Goal:** Lean's source has functions that nobody proved to end, with `while` for example. With this, the compiler can go through them the same way as through all others.

**If:**
- `h`: `k` isn't 0.

**Proof:** a call with `k` more calls allowed. `once` is what the function does in one call.
- `succ`: however `g` looks at the answer, what it sees is one call of `once`, around the same with `k − 1`.
  Why: that's how it's put together: `once`, `k` times inside of itself. So each inner call has one less.
  Math: `0 < k → g (Nat.repeat once k nothing) = g (once (Nat.repeat once (k - 1) nothing))` is k > 0 ⇒ g(onceᵏ(nothing)) = g(once(onceᵏ⁻¹(nothing)))

The number is only there for the proof. When the program runs, nobody counts. -/
theorem one_call (g : γ → β) (h : 0 < k) : g (Nat.repeat once k nothing) = g (once (Nat.repeat once (k - 1) nothing)) := by
  cases k with
  | zero => cases h
  | succ k => rfl
/-- **Math:** P(nothing), and P(w) ⇒ P(once(w)) for every w, so P(onceᵏ(nothing)) for every k

**English:** Lean writes a second function, `within k`. That's what the first one comes to if there are at most `k` calls inside of each other, and otherwise nothing. This is why an answer from it is
always the one that the first
function gives.

**Goal:** when nobody proved that a function of Lean's ends, its claim is about the calls that do. This connects the answer in that claim with the function in Lean's source.

**If:**
- `start`: `P` is true for nothing.
- `step`: if `P` is true for what the inner calls give, then it's true for the call around them.

**Proof:** what the function does in one call, `once`, where the inner calls may give nothing. If they give nothing, or the right answers, then so does `once`. That's `P`.
- `end`: so it's true for every number of calls.
  Why: with no calls at all there's no answer, so there's nothing that could be wrong. And one more call around it changes nothing about that. So it's true for none, and if it's true for `k`, it's
  true for one more.
  Math: `P nothing → (∀ w, P w → P (once w)) → ∀ k, P (Nat.repeat once k nothing)` is P(nothing), and P(w) ⇒ P(once(w)) for every w, so P(onceᵏ(nothing)) for every k

The promise about the machine code asks for an answer from `within`. With this, that's the answer that the function itself gives. -/
theorem each (P : γ → Prop) (start : P nothing) (step : ∀ w, P w → P (once w)) : ∀ k, P (Nat.repeat once k nothing)
  | 0 => start
  | k + 1 => step _ (each P start step k)
end

/-! The same for a function that calls others that nobody proved to end. Those are inside of its own calls, so what's left of `k` is for them: `once i` is a call with `i` more inside of it. -/

section
variable {γ : Type} {once : Nat → γ → γ} {nothing : γ} {k : Nat}

theorem some_call_left (g : γ → Option β) (none_ : g nothing = none) (h : (g (Nat.fold k (fun i _ w => once i w) nothing)).isSome) : 0 < k := by
  cases k with
  | zero => rw [show Nat.fold 0 (fun i _ w => once i w) nothing = nothing from rfl, none_] at h; cases h
  | succ k => exact Nat.succ_pos k
theorem one_call_left (g : γ → β) (h : 0 < k) : g (Nat.fold k (fun i _ w => once i w) nothing) = g (once (k - 1) (Nat.fold (k - 1) (fun i _ w => once i w) nothing)) := by
  cases k with
  | zero => cases h
  | succ k => rfl
theorem each_left (P : γ → Prop) (start : P nothing) (step : ∀ i w, P w → P (once i w)) : ∀ k, P (Nat.fold k (fun i _ w => once i w) nothing)
  | 0 => start
  | k + 1 => step k _ (each_left P start step k)
end

end Ends
end LeanLean
