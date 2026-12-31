import LeanLean.Machine.Layout

/-! # What a function does with references

`IO.mkRef`, `get` and `set` are opaque in Lean: nobody can look into them, and no theorem says what they do. So nothing that's proved about a function in `IO` can say what it reads or writes.

That's why there's a second way to write such a function, and `compile_def f` writes it for you: `f.does`. It's a list of what `f` does with references, one step after the other: read this one, write that one, make a new one.

- `f.does_is` proves that with Lean's own `mkRef`, `get` and `swap` for these steps, it's `f` itself.
- `Doing.on` says what comes of each step. **These are the four rules.** They're a definition, not an axiom, so nothing can go wrong with the proofs because of them. But whoever reads a claim has to believe that they say what references do. -/

namespace LeanLean

/-- **What a function does with references, and what it answers.**

- `done y`: it's finished, and the answer is `y`.
- `read r k`: it reads `r`, and goes on with what's in there.
- `write r x k`: it puts `x` in `r`, and goes on with what was there before.
- `new x k`: it makes a new reference with `x` in it, and goes on with that. -/
inductive Doing (σ : Type) (α : Type) : Type 1 where
  | done (answer : α)
  | read {β : Type} [MadeOf β] (r : ST.Ref σ β) (then_ : β → Doing σ α)
  | write {β : Type} [MadeOf β] (r : ST.Ref σ β) (x : β) (then_ : β → Doing σ α)
  | new {β : Type} [MadeOf β] (x : β) (then_ : ST.Ref σ β → Doing σ α)

/-! ## Which reference it is -/

/-- **Math:** there's an injective map ℕ → references

**English:** Lean doesn't say how many different references there can be. With fewer than there are numbers, a program could run out of them, and then no rule about new ones can be true.
So whoever wants to say something about a function that makes references assumes this. It's true if a reference is a number, for example, so nobody can prove it wrong. -/
def EnoughRefs : Prop := ∃ ref : Nat → ST.RefPointed.type, ∀ i j, ref i = ref j → i = j

open Classical in
/-- **Math:** a map number : references → ℕ. It takes every value, if there are enough references.

**English:** references have numbers here, in the order in which they're made. -/
noncomputable def refNumber (r : ST.RefPointed.type) : Nat := if h : EnoughRefs then if k : ∃ i, h.choose i = r then k.choose else 0 else 0

open Classical in
/-- Reference number `i`. -/
noncomputable def refOf (i : Nat) : ST.RefPointed.type := if h : EnoughRefs then h.choose i else Classical.choice ST.RefPointed.property

theorem refNumber_refOf (h : EnoughRefs) (i : Nat) : refNumber (refOf i) = i := by
  have k : ∃ j, h.choose j = h.choose i := ⟨i, rfl⟩
  rw [refNumber, dite_eq_left h, refOf, dite_eq_left h, dite_eq_left k]
  exact h.choose_spec _ _ k.choose_spec

/-- **Math:** made(r) = ref(number(r)) -/
noncomputable instance {σ α : Type} : MadeOf (ST.Ref σ α) where made r := .ref (refNumber r.ref)

/-! ## What's in them -/

/-- One thing, of any type that we can describe. -/
structure Kept where
  {type : Type}
  [is : MadeOf type]
  it : type

/-- **What's in the references**, by their numbers. Only the ones are in here that no other thread can get to: they're in memory that this thread alone may touch. -/
abbrev Store := List Kept

namespace Store
open Classical

/-- What a store is made of. -/
def made (S : Store) : List Made := S.map fun k => k.is.made k.it

/-- **Math:** S(r) = x if thing number(r) of S is x, and there's nothing if S has no such thing, or something of another type -/
noncomputable def get? {σ β : Type} [MadeOf β] (S : Store) (r : ST.Ref σ β) : Option β := if h : ∃ x : β, S[refNumber r.ref]? = some ⟨x⟩ then some h.choose else none

-- The rule for writing only asks for this if `r` is in the store.
set_option linter.panic false in
/-- **Math:** S[r ↦ x] -/
noncomputable def put {σ β : Type} [MadeOf β] (S : Store) (r : ST.Ref σ β) (x : β) : Store := S.set (refNumber r.ref) ⟨x⟩

theorem get?_iff {σ β : Type} [MadeOf β] {S : Store} {r : ST.Ref σ β} {x : β} : S.get? r = some x ↔ S[refNumber r.ref]? = some ⟨x⟩ := by
  constructor
  · intro h
    rw [get?] at h
    split at h
    · rename_i k; cases h; exact k.choose_spec
    · cases h
  · intro h
    have k : ∃ x : β, S[refNumber r.ref]? = some ⟨x⟩ := ⟨x, h⟩
    rw [get?, dite_eq_left k]
    have := k.choose_spec.symm.trans h
    injection this with this; injection this with _ _ e
    rw [e]

end Store

namespace Doing
variable {σ ε α β γ : Type}

/-! ## The four rules -/

/-- **The four rules.** This is what references do.

**Math:** for a store S and a reference r that's in it,
1. on(done(y), S) = (y, S)
2. on(read(r, k), S) = on(k(S(r)), S)
3. on(write(r, x, k), S) = on(k(S(r)), S[r ↦ x])
4. on(new(x, k), S) = on(k(r'), S[r' ↦ x]), where r' is the next reference that isn't in S

**English:** reading gives what was written last, writing changes that one reference and no other, and a new reference is none of the ones that there are.

If `r` isn't in the store, there's no rule, and that's what `none` means: nothing is said about it. That's how it is for a reference that another thread can get to too, because then somebody else can write in between. -/
noncomputable def on : Doing σ α → Store → Option (α × Store)
  | done y, S => some (y, S)
  | read r k, S => (S.get? r).bind fun x => (k x).on S
  | write r x k, S => (S.get? r).bind fun old => (k old).on (S.put r x)
  | new x k, S => if refNumber (refOf S.length) = S.length then (k ⟨refOf S.length, ⟨x⟩⟩).on (S ++ [⟨x⟩]) else none

/-- **With Lean's own functions**: each step is `ST.Prim.Ref.get`, `ST.Prim.Ref.swap` or `ST.Prim.mkRef`. -/
def real : Doing σ α → ST σ α
  | done y => pure y
  | read r k => do (k (← ST.Prim.Ref.get r)).real
  | write r x k => do (k (← ST.Prim.Ref.swap r x)).real
  | new x k => do (k (← ST.Prim.mkRef x)).real

/-! ## Putting them together -/

/-- Do one thing, and then another one with what came of it. -/
protected def bind : Doing σ α → (α → Doing σ β) → Doing σ β
  | done y, f => f y
  | read r k, f => read r fun x => (k x).bind f
  | write r x k, f => write r x fun old => (k old).bind f
  | new x k, f => new x fun r => (k r).bind f

instance : Monad (Doing σ) where
  pure := done
  bind := Doing.bind

theorem on_bind (t : Doing σ α) (f : α → Doing σ β) : ∀ S : Store, (t.bind f).on S = (t.on S).bind fun p => (f p.1).on p.2 := by
  induction t with
  | done y => exact fun S => rfl
  | read r k ih => intro S; simp only [Doing.bind, on]; cases S.get? r with | none => rfl | some x => exact ih x S
  | write r x k ih => intro S; simp only [Doing.bind, on]; cases S.get? r with | none => rfl | some old => exact ih old _
  | new x k ih => intro S; simp only [Doing.bind, on]; split
                  · exact ih _ _
                  · rfl

theorem real_bind (t : Doing σ α) (f : α → Doing σ β) : (t.bind f).real = ST.bind t.real fun x => (f x).real := by
  induction t with
  | done y => rfl
  | read r k ih => funext w; simp only [Doing.bind, real, bind, ST.bind, ih]
  | write r x k ih => funext w; simp only [Doing.bind, real, bind, ST.bind, ih]
  | new x k ih => funext w; simp only [Doing.bind, real, bind, ST.bind, ih]

/-! ## With errors

A function in `IO` answers with a value or with an error. An error skips the rest, and what was written before stays written. -/

/-- That's what a function in `EST` or `IO` does, if its answer can be an error. -/
def realE (t : Doing σ (Except ε α)) : EST ε σ α := fun w => match t.real w with
  | .mk (.ok a) w => .ok a w
  | .mk (.error e) w => .error e w

/-- Something that can't go wrong. -/
def lift (t : Doing σ α) : Doing σ (Except ε α) := t.bind fun a => done (.ok a)
/-- Do one thing, and then another one, unless there was an error. -/
def andThen (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε β)) : Doing σ (Except ε β) := t.bind fun
  | .ok a => f a
  | .error e => done (.error e)
/-- If there was an error, go on with `h`. -/
def orElse (t : Doing σ (Except ε α)) (h : ε → Doing σ (Except ε α)) : Doing σ (Except ε α) := t.bind fun
  | .ok a => done (.ok a)
  | .error e => h e
/-- Go on with `f` after an answer, and with `h` after an error. What comes then can have another kind of error, or none at all. That's how a step of `IO` runs inside of `CoreM`, whose errors are something else. -/
def either (t : Doing σ (Except ε α)) (f : α → Doing σ β) (h : ε → Doing σ β) : Doing σ β := t.bind fun
  | .ok a => f a
  | .error e => h e

theorem realE_ok (a : α) : (done (.ok a) : Doing σ (Except ε α)).realE = EST.pure a := rfl
theorem realE_error (e : ε) : (done (.error e) : Doing σ (Except ε α)).realE = EST.throw e := rfl
theorem realE_lift (t : Doing σ α) : (t.lift : Doing σ (Except ε α)).realE = fun w => match t.real w with | .mk a w => .ok a w := by
  funext w; simp only [realE, lift, real_bind, ST.bind]; rfl
theorem realE_andThen (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε β)) : (t.andThen f).realE = EST.bind t.realE fun a => (f a).realE := by
  funext w; simp only [realE, andThen, real_bind, ST.bind, EST.bind]
  rcases t.real w with ⟨a | a, w⟩ <;> rfl
theorem realE_orElse (t : Doing σ (Except ε α)) (h : ε → Doing σ (Except ε α)) : (t.orElse h).realE = EST.tryCatch t.realE fun e => (h e).realE := by
  funext w; simp only [realE, orElse, real_bind, ST.bind, EST.tryCatch]
  rcases t.real w with ⟨a | a, w⟩ <;> rfl
theorem realE_bind (t : Doing σ α) (f : α → Doing σ (Except ε β)) : (t.bind f).realE = fun w => match t.real w with | .mk a w => (f a).realE w := by
  funext w; simp only [realE, real_bind, ST.bind]
theorem real_either (t : Doing σ (Except ε α)) (f : α → Doing σ β) (h : ε → Doing σ β) :
    (t.either f h).real = fun w => match t.realE w with | .ok a w => (f a).real w | .error e w => (h e).real w := by
  funext w; simp only [realE, either, real_bind, ST.bind]
  rcases t.real w with ⟨a | a, w⟩ <;> rfl
theorem realE_either {ε' : Type} (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε' β)) (h : ε → Doing σ (Except ε' β)) :
    (t.either f h).realE = fun w => match t.realE w with | .ok a w => (f a).realE w | .error e w => (h e).realE w := by
  funext w; simp only [realE, either, real_bind, ST.bind]
  rcases t.real w with ⟨a | a, w⟩ <;> rfl

end Doing
end LeanLean
