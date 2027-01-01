import LeanLean.Machine.Doing
import LeanLean.Runtime.Alloc.Refs
import LeanLean.Runtime.Alloc.Steps

/-! # From one step with references to the next

The compiler goes through what a function does one step at a time. `Leads y cur` is what it knows on the way: `cur` is what's still to do, and `y` is what has to come of the whole function. Here's what each step says about that,
and what a function that works with references promises in the end. -/

namespace LeanLean
open ST.Internal (Void)
variable {L : Layout} {C : Counts L} {desk w : Word} {R : List Holder} {σ ε α β γ : Type}

attribute [local instance] lowestFirst

namespace Doing

/-! ## How far it got -/

/-- **The first `n` steps**, and then it stops. There's no answer, so it's `()`.

**Math:** first(0, t) = done(()), first(n + 1, read(r, k)) = read(r, x ↦ first(n, k(x))), and the same for write and new -/
def first : Nat → Doing σ α → Doing σ Unit
  | 0, _ | _ + 1, done _ => done ()
  | n + 1, read r k => read r fun x => (k x).first n
  | n + 1, write r x k => write r x fun old => (k old).first n
  | n + 1, new x k => new x fun r => (k r).first n

/-- After some of its steps, `T` is what's in the references. That can be none of them, or all.

**Math:** ∃ n. on(first(n, t), S) = ((), T) -/
def Stops (t : Doing σ α) (S T : Store) : Prop := ∃ n, (t.first n).on S = some ((), T)

theorem Stops.here (t : Doing σ α) (S : Store) : t.Stops S S := ⟨0, by cases t <;> rfl⟩

/-- **Whoever has a reference can still read it** when the function has stopped somewhere on the way: there's something in it, and that has the type that it should.

**Math:** if T is what's in the references after some of the steps, and S(r) = x, then T(r) = x′ for some x′ -/
theorem Stops.get? {t : Doing σ α} {S T : Store} (h : t.Stops S T) {τ : Type} [MadeOf β] {r : ST.Ref τ β} {x : β} (is : S.get? r = some x) : ∃ x', T.get? r = some x' := by
  obtain ⟨n, h⟩ := h
  induction n generalizing t S x with
  | zero => cases t <;> (simp only [first, on] at h; cases h; exact ⟨x, is⟩)
  | succ n ih =>
    cases t with
    | done y => simp only [first, on] at h; cases h; exact ⟨x, is⟩
    | read r' k =>
      simp only [first, on, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h; exact ih is h
    | write r' x' k =>
      simp only [first, on, Option.bind_eq_some_iff] at h
      obtain ⟨old, there, h⟩ := h
      by_cases e : refNumber r'.ref = refNumber r.ref
      · have a := Store.get?_iff.1 is; have b := Store.get?_iff.1 there
        rw [e] at b
        have same := Option.some.inj (a.symm.trans b)
        injection same with t i v
        subst t; cases i
        refine ih (x := x') (Store.get?_iff.2 ?_) h
        rw [Store.put, e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1]
      · refine ih (x := x) (Store.get?_iff.2 ?_) h
        rw [Store.put, List.getElem?_set_ne e]; exact Store.get?_iff.1 is
    | new x' k =>
      simp only [first, on] at h
      split at h
      · have a := Store.get?_iff.1 is
        refine ih (x := x) (Store.get?_iff.2 ?_) h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
      · cases h

end Doing

/-! ## What comes of something

The same rules once more, the way the compiler goes through them. The answer is what the machine has, `ST.Out` or `EST.Out`, and those have the world in them. Nobody cares which one that is, because it isn't there when the
program runs. -/

/-- **What comes of something that works with references.** It's there as what one can say about it: `run ok Q` says that something comes of it, that `ok` is true for what's in the references after each change on the way, and `Q` for the
answer and what's in them at the end. Written like this, two things after each other are the same as one thing by definition, however they're put together.

**Math:** either nothing comes of it, or there are T₁, …, Tₙ, x and S with: run(ok, Q) ⇔ ok(T₁) ∧ … ∧ ok(Tₙ) ∧ Q(x, S) -/
structure Course (α : Type) : Type 1 where
  run : (Store → Prop) → (α → Store → Prop) → Prop
  law : ∃ d : Option (List Store × α × Store), ∀ ok Q, run ok Q ↔ ∃ l x S, d = some (l, x, S) ∧ (∀ T ∈ l, ok T) ∧ Q x S

namespace Course

/-- One answer, and what's in the references then. -/
def Is (x : α) (S : Store) : α → Store → Prop := fun x' S' => x' = x ∧ S' = S

theorem split {e : Course α} {ok : Store → Prop} {Q : α → Store → Prop} (h : e.run ok Q) : ∃ x S, e.run ok (Is x S) ∧ Q x S := by
  obtain ⟨d, law⟩ := e.law
  obtain ⟨l, x, S, a, b, c⟩ := (law ..).1 h
  exact ⟨x, S, (law ..).2 ⟨l, x, S, a, b, rfl, rfl⟩, c⟩

theorem mono {e : Course α} {ok : Store → Prop} {Q Q' : α → Store → Prop} (h : e.run ok Q) (k : ∀ x S, Q x S → Q' x S) : e.run ok Q' := by
  obtain ⟨d, law⟩ := e.law
  obtain ⟨l, x, S, a, b, c⟩ := (law ..).1 h
  exact (law ..).2 ⟨l, x, S, a, b, k _ _ c⟩

theorem once {e : Course α} {ok ok' : Store → Prop} {x x' : α} {S S' : Store} (h : e.run ok (Is x S)) (k : e.run ok' (Is x' S')) : x = x' ∧ S = S' := by
  obtain ⟨d, law⟩ := e.law
  obtain ⟨l, _, _, a, -, rfl, rfl⟩ := (law ..).1 h
  obtain ⟨l', _, _, a', -, rfl, rfl⟩ := (law ..).1 k
  cases a.symm.trans a'; exact ⟨rfl, rfl⟩

open Classical in
/-- **How much room the rest needs**, if `f` says that for each answer and for what's in the references then. If nothing comes of `e`, there's no rest.

**Math:** f(x, S) if x and S come of e, and 0 if nothing does -/
noncomputable def room (e : Course α) (f : α → Store → Nat) : Nat := if h : ∃ p : α × Store, e.run (fun _ => True) (Is p.1 p.2) then f h.choose.1 h.choose.2 else 0

theorem room_is {e : Course α} {ok : Store → Prop} {x : α} {S : Store} (h : e.run ok (Is x S)) (f : α → Store → Nat) : e.room f = f x S := by
  have k : ∃ p : α × Store, e.run (fun _ => True) (Is p.1 p.2) := by
    obtain ⟨d, law⟩ := e.law
    obtain ⟨l, _, _, a, -, c⟩ := (law ..).1 h
    exact ⟨(x, S), (law ..).2 ⟨l, _, _, a, fun _ _ => trivial, c⟩⟩
  rw [room, dite_eq_left k]
  obtain ⟨a, b⟩ := once k.choose_spec h
  rw [a, b]

end Course

namespace Doing

/-- It's finished: `x` is the answer, and `S` is what's in the references now. -/
def now (x : α) (S : Store) : Course α := ⟨fun _ Q => Q x S, some ([], x, S), fun ok Q => ⟨fun h => ⟨_, _, _, rfl, nofun, h⟩, fun ⟨_, _, _, a, _, h⟩ => by cases a; exact h⟩⟩

/-- One thing, and then another one with what came of it. -/
def next (e : Course α) (F : α → Store → Course β) : Course β := ⟨fun ok Q => e.run ok fun x S => (F x S).run ok Q, by
  obtain ⟨d, law⟩ := e.law
  match d with
  | none => exact ⟨none, fun ok Q => ⟨fun h => (by obtain ⟨_, _, _, a, _⟩ := (law ..).1 h; cases a), fun ⟨_, _, _, a, _⟩ => by cases a⟩⟩
  | some (l, x, S) =>
    obtain ⟨d', law'⟩ := (F x S).law
    refine ⟨d'.map fun p => (l ++ p.1, p.2), fun ok Q => ⟨fun h => ?_, fun ⟨m, y, T, a, b, c⟩ => ?_⟩⟩
    · obtain ⟨_, _, _, a, b, c⟩ := (law ..).1 h; cases a
      obtain ⟨m, y, T, a', b', c'⟩ := (law' ..).1 c
      exact ⟨l ++ m, y, T, by rw [a']; rfl, fun T h => (List.mem_append.1 h).elim (b T) (b' T), c'⟩
    · obtain ⟨⟨m', y', T'⟩, rfl, e⟩ := Option.map_eq_some_iff.1 a
      cases e
      exact (law ..).2 ⟨l, x, S, rfl, fun T h => b T (List.mem_append_left _ h), (law' ..).2 ⟨m', y, T, rfl, fun T h => b T (List.mem_append_right _ h), c⟩⟩⟩

theorem next_now (x : α) (S : Store) (F : α → Store → Course β) : next (now x S) F = F x S := rfl

/-- Something that may not be there, and then nothing comes of it. `T` is what's in the references afterwards. -/
theorem law_one {o : Option α} {l : List Store} {T : Store} : ∃ d : Option (List Store × α × Store), ∀ (ok : Store → Prop) (Q : α → Store → Prop),
    (∃ x, o = some x ∧ (∀ T ∈ l, ok T) ∧ Q x T) ↔ ∃ l x S, d = some (l, x, S) ∧ (∀ T ∈ l, ok T) ∧ Q x S :=
  ⟨o.map fun x => (l, x, T), fun ok Q => ⟨fun ⟨x, a, b, c⟩ => ⟨l, x, T, by rw [a]; rfl, b, c⟩, fun ⟨_, _, _, a, b, c⟩ => by
    obtain ⟨_, e, k⟩ := Option.map_eq_some_iff.1 a; cases k; exact ⟨_, e, b, c⟩⟩⟩

/-- What `get` gives. Nothing changes. -/
def _root_.LeanLean.Store.read? [MadeOf β] (S : Store) (r : ST.Ref σ β) : Course β := ⟨fun ok Q => ∃ x, S.get? r = some x ∧ (∀ T ∈ [], ok T) ∧ Q x S, law_one⟩
/-- What `swap` gives. -/
def _root_.LeanLean.Store.swap? [MadeOf β] (S : Store) (r : ST.Ref σ β) (x : β) : Course β := ⟨fun ok Q => ∃ old, S.get? r = some old ∧ (∀ T ∈ [S.put r x], ok T) ∧ Q old (S.put r x), law_one⟩
open Classical in
/-- What `mkRef` gives. -/
def _root_.LeanLean.Store.new? [MadeOf β] (S : Store) (x : β) : Course (ST.Ref σ β) :=
  ⟨fun ok Q => ∃ r, (if refNumber (refOf S.length) = S.length then some ⟨refOf S.length, ⟨x⟩⟩ else none) = some r ∧ (∀ T ∈ [S ++ [⟨x⟩]], ok T) ∧ Q r (S ++ [⟨x⟩]), law_one⟩

/-- What comes of all the steps. -/
def course : Doing σ α → Store → Course α
  | done y, S => now y S
  | read r k, S => next (S.read? r) fun x S => (k x).course S
  | write r x k, S => next (S.swap? r x) fun old S => (k old).course S
  | new x k, S => next (S.new? x) fun r S => (k r).course S

/-- An answer or an error, like `IO` has it. -/
def outE (w : Void σ) : Except ε α → EST.Out ε σ α
  | .ok a => .ok a w
  | .error e => .error e w

/-- What comes of it, with the answer as `ST` gives it back. -/
def ran (t : Doing σ α) (S : Store) (w : Void σ) : Course (ST.Out σ α) := next (t.course S) fun y S => now (.mk y w) S
/-- What comes of it, with the answer as `IO` gives it back. -/
def ranE (t : Doing σ (Except ε α)) (S : Store) (w : Void σ) : Course (EST.Out ε σ α) := next (t.course S) fun y S => now (outE w y) S

section
variable {S : Store} {w : Void σ} [MadeOf β]
theorem ran_done' (y : α) : (done y : Doing σ α).ran S w = now (.mk y w) S := rfl
theorem ran_read' (r : ST.Ref σ β) (k : β → Doing σ α) : (read r k).ran S w = next (S.read? r) fun x S => (k x).ran S w := rfl
theorem ran_write' (r : ST.Ref σ β) (x : β) (k : β → Doing σ α) : (write r x k).ran S w = next (S.swap? r x) fun x S => (k x).ran S w := rfl
theorem ran_new' (x : β) (k : ST.Ref σ β → Doing σ α) : (new x k).ran S w = next (S.new? x) fun r S => (k r).ran S w := rfl
theorem ranE_done' (y : Except ε α) : (done y : Doing σ (Except ε α)).ranE S w = now (outE w y) S := rfl
theorem ranE_read' (r : ST.Ref σ β) (k : β → Doing σ (Except ε α)) : (read r k).ranE S w = next (S.read? r) fun x S => (k x).ranE S w := rfl
theorem ranE_write' (r : ST.Ref σ β) (x : β) (k : β → Doing σ (Except ε α)) : (write r x k).ranE S w = next (S.swap? r x) fun x S => (k x).ranE S w := rfl
theorem ranE_new' (x : β) (k : ST.Ref σ β → Doing σ (Except ε α)) : (new x k).ranE S w = next (S.new? x) fun r S => (k r).ranE S w := rfl
end

theorem course_bind (t : Doing σ α) (f : α → Doing σ β) : ∀ S, (t.bind f).course S = next (t.course S) fun a S => (f a).course S := by
  induction t with
  | done y => exact fun S => rfl
  | read r k ih | write r x k ih | new x k ih =>
    intro S
    simp only [Doing.bind, course, ih]
    rfl

/-- For something that goes one way or the other, it doesn't matter who asks first. -/
theorem next_same {e : Course α} {F G : α → Store → Course β} (h : ∀ x S, F x S = G x S) : next e F = next e G := by rw [show F = G from funext fun x => funext (h x)]

section
variable {S : Store} {w : Void σ}
theorem ran_bind' (t : Doing σ α) (f : α → Doing σ β) : (t.bind f).ran S w = next (t.ran S w) fun o S => match o with | .mk a w => (f a).ran S w := by
  rw [ran, course_bind]; rfl
theorem ranE_bind' (t : Doing σ α) (f : α → Doing σ (Except ε β)) : (t.bind f).ranE S w = next (t.ran S w) fun o S => match o with | .mk a w => (f a).ranE S w := by
  rw [ranE, course_bind]; rfl
theorem ranE_lift' (t : Doing σ α) : (t.lift : Doing σ (Except ε α)).ranE S w = next (t.ran S w) fun o S => match o with | .mk a w => now (.ok a w) S := by
  rw [lift, ranE_bind']; rfl
theorem ranE_andThen' (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε β)) :
    (t.andThen f).ranE S w = next (t.ranE S w) fun o S => match o with | .ok a w => (f a).ranE S w | .error e w => now (.error e w) S := by
  rw [andThen, ranE, course_bind]
  show _ = next (t.course S) fun y S => match outE w y with | .ok a w => (f a).ranE S w | .error e w => now (.error e w) S
  exact next_same (e := t.course S) (F := fun y S => next (course _ S) fun y S => now (outE w y) S) fun y S => by cases y <;> rfl
theorem ranE_orElse' (t : Doing σ (Except ε α)) (h : ε → Doing σ (Except ε α)) :
    (t.orElse h).ranE S w = next (t.ranE S w) fun o S => match o with | .ok a w => now (.ok a w) S | .error e w => (h e).ranE S w := by
  rw [orElse, ranE, course_bind]
  show _ = next (t.course S) fun y S => match outE w y with | .ok a w => now (.ok a w) S | .error e w => (h e).ranE S w
  exact next_same (e := t.course S) (F := fun y S => next (course _ S) fun y S => now (outE w y) S) fun y S => by cases y <;> rfl
theorem ran_either' (t : Doing σ (Except ε α)) (f : α → Doing σ β) (h : ε → Doing σ β) :
    (t.either f h).ran S w = next (t.ranE S w) fun o S => match o with | .ok a w => (f a).ran S w | .error e w => (h e).ran S w := by
  rw [either, ran, course_bind]
  show _ = next (t.course S) fun y S => match outE w y with | .ok a w => (f a).ran S w | .error e w => (h e).ran S w
  exact next_same (e := t.course S) (F := fun y S => next (course _ S) fun y S => now (ST.Out.mk y w) S) fun y S => by cases y <;> rfl
theorem ranE_either' {ε' : Type} (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε' β)) (h : ε → Doing σ (Except ε' β)) :
    (t.either f h).ranE S w = next (t.ranE S w) fun o S => match o with | .ok a w => (f a).ranE S w | .error e w => (h e).ranE S w := by
  rw [either, ranE, course_bind]
  show _ = next (t.course S) fun y S => match outE w y with | .ok a w => (f a).ranE S w | .error e w => (h e).ranE S w
  exact next_same (e := t.course S) (F := fun y S => next (course _ S) fun y S => now (outE w y) S) fun y S => by cases y <;> rfl
end

/-- The four rules say what comes of it, and `Stops` what's in the references on the way. -/
theorem course_on {t : Doing σ α} {S S' : Store} {y : α} (h : t.on S = some (y, S')) {ok : Store → Prop} (all : ∀ T, t.Stops S T → ok T) : (t.course S).run ok (Course.Is y S') := by
  induction t generalizing S with
  | done y => cases h; exact ⟨rfl, rfl⟩
  | read r k ih =>
    simp only [on, Option.bind_eq_some_iff] at h
    obtain ⟨x, there, h⟩ := h
    exact ⟨x, there, nofun, ih x h fun T ⟨n, k⟩ => all T ⟨n + 1, by simp only [first, on, there]; exact k⟩⟩
  | write r x k ih =>
    simp only [on, Option.bind_eq_some_iff] at h
    obtain ⟨old, there, h⟩ := h
    have more (T) : (k old).Stops (S.put r x) T → ok T := fun ⟨n, k⟩ => all T ⟨n + 1, by simp only [first, on, there]; exact k⟩
    exact ⟨old, there, fun T m => List.mem_singleton.1 m ▸ more _ (.here ..), ih old h more⟩
  | new x k ih =>
    simp only [on] at h
    split at h
    · rename_i n
      have more (T) : (k ⟨refOf S.length, ⟨x⟩⟩).Stops (S ++ [⟨x⟩]) T → ok T := fun ⟨m, k⟩ => all T ⟨m + 1, by simp only [first, on, ite_eq_left n]; exact k⟩
      exact ⟨_, ite_eq_left n, fun T m => List.mem_singleton.1 m ▸ more _ (.here ..), ih _ h more⟩
    · cases h

/-- What's in the references at the end is what's in them after the last change, or nothing has changed. -/
theorem course_last {t : Doing σ α} {S S' : Store} {y : α} {ok : Store → Prop} (h : (t.course S).run ok (Course.Is y S')) (here : ok S) : ok S' := by
  induction t generalizing S with
  | done => obtain ⟨-, rfl⟩ := h; exact here
  | read r k ih => obtain ⟨x, _, _, h⟩ := h; exact ih x h here
  | write r x k ih => obtain ⟨old, _, all, h⟩ := h; exact ih old h (all _ (.head _))
  | new x k ih => obtain ⟨r, _, all, h⟩ := h; exact ih r h (all _ (.head _))

/-! ## What comes of the whole -/

/-- What has to come of a function: its answer, what's in the references then, and what may be in them if it stops on the way. -/
structure Aim (α : Type) : Type 1 where
  answer : α
  store  : Store
  may    : Store → Prop

/-- `cur` is what's left to do, and `y` comes of it. -/
def Leads (y : Aim α) (cur : Course α) : Prop := cur.run y.may (Course.Is y.answer y.store)

theorem Leads.same {y : Aim α} {a b : Course α} (h : Leads y a) (e : a = b) : Leads y b := e ▸ h

theorem Leads.last {t : Doing σ α} {S : Store} {w : Void σ} {y : Aim (ST.Out σ α)} (h : Leads y (t.ran S w)) (here : y.may S) : y.may y.store := by
  obtain ⟨x, T, a, -, e⟩ := Course.split (e := t.course S) h
  rw [show y.store = T from e.symm]; exact course_last a here
theorem Leads.lastE {t : Doing σ (Except ε α)} {S : Store} {w : Void σ} {y : Aim (EST.Out ε σ α)} (h : Leads y (t.ranE S w)) (here : y.may S) : y.may y.store := by
  obtain ⟨x, T, a, -, e⟩ := Course.split (e := t.course S) h
  rw [show y.store = T from e.symm]; exact course_last a here

variable {F : Course β → Course α} {y : Aim α} {S : Store}

/-- Another function comes next, and something comes of it. -/
theorem Leads.call {e : Course β} (h : Leads y (F e)) (first : F e = next e fun x S => F (now x S)) :
    ∃ p : β × Store, Leads ⟨p.1, p.2, y.may⟩ e ∧ (∀ f, e.room f = f p.1 p.2) ∧ Leads y (F (now p.1 p.2)) := by
  rw [first] at h
  obtain ⟨x, S, a, b⟩ := Course.split (show e.run y.may _ from h)
  exact ⟨(x, S), a, Course.room_is a, b⟩

/-- Reading comes next. So the reference is there, and there's an `x` in it. -/
theorem Leads.read [MadeOf β] {r : ST.Ref σ β} (h : Leads y (F (S.read? r))) (first : F (S.read? r) = next (S.read? r) fun x S => F (now x S)) :
    ∃ x, S[refNumber r.ref]? = some ⟨x⟩ ∧ (∀ f, (S.read? r).room f = f x S) ∧ Leads y (F (now x S)) := by
  rw [first] at h
  obtain ⟨x, there, _, k⟩ := h
  exact ⟨x, Store.get?_iff.1 there, Course.room_is (ok := fun _ => True) ⟨x, there, nofun, rfl, rfl⟩, k⟩

/-- Writing comes next. So the reference is there, and there's an `x` in it. -/
theorem Leads.swap [MadeOf β] {r : ST.Ref σ β} {x : β} (h : Leads y (F (S.swap? r x))) (first : F (S.swap? r x) = next (S.swap? r x) fun x S => F (now x S)) :
    ∃ old S', S' = S.put r x ∧ S[refNumber r.ref]? = some ⟨old⟩ ∧ y.may S' ∧ (∀ f, (S.swap? r x).room f = f old S') ∧ Leads y (F (now old S')) := by
  rw [first] at h
  obtain ⟨old, there, may, k⟩ := h
  exact ⟨old, _, rfl, Store.get?_iff.1 there, may _ (.head _), Course.room_is (ok := fun _ => True) ⟨old, there, fun _ _ => trivial, rfl, rfl⟩, k⟩

/-- A new reference comes next. Its number is the next one. -/
theorem Leads.new {F : Course (ST.Ref σ β) → Course α} [MadeOf β] {x : β} (h : Leads y (F (S.new? x))) (first : F (S.new? x) = next (S.new? x) fun x S => F (now x S)) :
    ∃ (r : ST.Ref σ β) (S' : Store), S' = S ++ [⟨x⟩] ∧ refNumber r.ref = S.length ∧ y.may S' ∧ (∀ f, (S.new? (σ := σ) x).room f = f r S') ∧ Leads y (F (now r S')) := by
  rw [first] at h
  obtain ⟨r, there, may, k⟩ := h
  refine ⟨r, _, rfl, ?_, may _ (.head _), Course.room_is (ok := fun _ => True) ⟨r, there, fun _ _ => trivial, rfl, rfl⟩, k⟩
  split at there
  · rename_i n; cases there; exact n
  · cases there

end Doing

/-! ## What the memory says -/

theorem Store.made_at [MadeOf β] {S : Store} {i : Nat} {x : β} (h : S[i]? = some ⟨x⟩) : S.made[i]? = some (MadeOf.made x) := by
  rw [Store.made, List.getElem?_map, h]; rfl
theorem Store.made_length (S : Store) : S.made.length = S.length := List.length_map _
theorem Store.made_put [MadeOf β] (S : Store) (r : ST.Ref σ β) (x : β) : S.made.set (refNumber r.ref) (MadeOf.made x) = (S.put r x).made := by
  simp only [Store.made, Store.put, List.map_set]
theorem Store.made_new [MadeOf β] (S : Store) (x : β) : S.made ++ [MadeOf.made x] = (S ++ [⟨x⟩] : Store).made := by
  simp only [Store.made, List.map_append]; rfl

/-- After `getRef`: one more holder, for `x`. -/
theorem Got.on [MadeOf β] {S : Store} {r : ST.Ref σ β} {x : β} {P : Pool} {o : Word × Pool} (h : Got C desk P (MadeOf.made x) (.value w (.ref (refNumber r.ref)) :: .store S.made :: R) o) :
    Fine C desk o.2.bytes.out (.value o.1 (MadeOf.made x) :: .value w (MadeOf.made r) :: .store S.made :: R) := h.fine
/-- After `swapRef`: `x` is in the reference, and you have what was there. -/
theorem Swapped.on [MadeOf β] {S S' : Store} {r : ST.Ref σ β} {x old : β} {P : Pool} {o : Word × Pool} (e : S' = S.put r x)
    (h : Swapped C desk P (MadeOf.made old) (.value w (.ref (refNumber r.ref)) :: .store (S.made.set (refNumber r.ref) (MadeOf.made x)) :: R) o) :
    Fine C desk o.2.bytes.out (.value o.1 (MadeOf.made old) :: .value w (MadeOf.made r) :: .store S'.made :: R) := by
  subst e; have := h.fine; rwa [Store.made_put] at this
/-- After `newRef`: there's one more reference, with `x` in it. -/
theorem Began.on [MadeOf β] {S S' : Store} {r : ST.Ref σ β} {x : β} {b n : Nat} {o : Word × Pool} (e : S' = S ++ [⟨x⟩]) (h : Began C desk S.made (MadeOf.made x) R b n o) (is : refNumber r.ref = S.length) (ne : o.1 ≠ 0) :
    Fine C desk o.2.bytes.out (.value o.1 (MadeOf.made r) :: .store S'.made :: R) := by
  subst e; have := (h.found ne).1
  rw [Store.made_length, ← is, Store.made_new] at this; exact this

/-! ## The promise -/

/-- What a function that works with references promises. `r` is a word and the pool.

**Math:** if r₁ ≠ 0, then Fine(r₂, (r₁, y) :: store(S) :: R) and b ≤ left(r₂) + n. If r₁ = 0, then Fine(r₂, store(T) :: R) for some T with may(T), and b < n.

**English:** the word stands for the right answer, and whoever called has it now. The references have in them what the four rules say. 0 means that there wasn't enough room. Then the function stopped somewhere on the way, and `may`
says what can be in the references there. The rest is for the claim about how much room is enough: if there were `b` boxes at the start that nobody had ever used, then at most `n` of them are used now, and it fails only if
there were fewer than `n`. -/
structure GivesOn (C : Counts L) (desk : Word) (y : Made) (S : List Made) (may : Store → Prop) (R : List Holder) (b n : Nat) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 y :: .store S :: R) ∧ b ≤ r.2.bytes.out.left desk + n
  none  : r.1 = 0 → (∃ T : Store, may T ∧ Fine C desk r.2.bytes.out (.store T.made :: R)) ∧ b < n

open Doing (Leads Aim)

theorem GivesOn.done [MadeOf α] {y : Aim α} {v : α} {S : Store} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out (.value w (MadeOf.made v) :: .store S.made :: R)) (e : Leads y (Doing.now v S))
    (left : b ≤ P.bytes.out.left desk + n) : GivesOn C desk (MadeOf.made y.answer) y.store.made y.may R b n (w, P) := by
  obtain ⟨rfl, rfl⟩ := e; exact ⟨fun _ => ⟨h, left⟩, fun z => absurd z h.not_zero⟩
theorem GivesOn.fail {y : Made} {S : List Made} {may : Store → Prop} {T : Store} {b n : Nat} {P : Pool} (h : Fine C desk P.bytes.out (.store T.made :: R)) (ok : may T) (few : b < n) :
    GivesOn C desk y S may R b n (0, P) := ⟨fun z => absurd rfl z, fun _ => ⟨⟨T, ok, h⟩, few⟩⟩

/-- What `f.compiled` says about a function that works with references. `t` is `f.does x`, what the function does with them.

**Math:** ∃ r. Returns(code, x, r) ∧ GivesOn(desk, y, S', {T | T is what's in the references after some of the steps of t, from S}, still(others, stack), left(P), room, r) ∧ dom(P) ⊆ dom(r₂)

**English:** call this code with `x`, which has the desk, the words of the arguments and the pool in it. It always comes back, it's safe, and it changes nothing outside the pool. What it answers is a word and the pool:

- If the word isn't 0, it stands for `y`, and `S'` is what's in the references now.
- If it's 0, there wasn't enough room. That happens only if there were fewer than `room` boxes that nobody had ever used, the same as in `Makes`. The function stopped after some of its steps, and what's in the references is what those
  steps wrote, by the same four rules. So there's still something in each one, and it has the right type.

`room` can depend on what's in the references, so it comes from `S` too. Everybody else in `others` still has exactly what they had, and the pool still has all the boxes that it had.
Whoever knows which cells stay for good still knows it, as `Makes` says. -/
def MakesOn (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (y : β) (S' : Store) {σ γ : Type} (t : Doing σ γ) (S : Store) (others : List Holder) (P : Pool)
    (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool, Returns T code x r stack ∧ GivesOn C desk (MadeOf.made y) S'.made (t.Stops S) (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

theorem MakesOn.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {y : β} {S' : Store} {σ γ : Type} {t : Doing σ γ} {S : Store} {others : List Holder} {P : Pool} {room stack : Nat}
    (r : {r : Word × Pool // GivesOn C desk (MadeOf.made (Erased.mk (⟨y, S', t.Stops S⟩ : Aim β)).out.answer) (Erased.mk (⟨y, S', t.Stops S⟩ : Aim β)).out.store.made (Erased.mk (⟨y, S', t.Stops S⟩ : Aim β)).out.may (Erased.mk (still C others stack)).out
      (Erased.mk (P.bytes.out.left desk)).out (Erased.mk room).out r})
    (h : Returns T code x r stack) (keeps : Compile.Keeps 64 x r) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : MakesOn T code C desk x y S' t S others P room stack := by
  refine ⟨r.1, h.without, ?_, fun a ha => ?_⟩
  case refine_2 => have k : (Piece.empty.join r.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k
  have := r.2
  simp only [Erased.out_mk] at this
  exact this

/-- What a caller knows at the start: something comes of it, and it may stop right here. -/
theorem Doing.leads_ran {t : Doing σ α} {S S' : Store} {y : α} (h : t.on S = some (y, S')) (w : Void σ) : Leads ⟨.mk y w, S', t.Stops S⟩ (t.ran S w) ∧ t.Stops S S :=
  ⟨Course.mono (e := t.course S) (Q' := fun x T => Course.Is (ST.Out.mk y w) S' (.mk x w) T) (course_on h fun _ h => h) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩), .here ..⟩
theorem Doing.leads_ranE {t : Doing σ (Except ε α)} {S S' : Store} {y : Except ε α} (h : t.on S = some (y, S')) (w : Void σ) : Leads ⟨outE w y, S', t.Stops S⟩ (t.ranE S w) ∧ t.Stops S S :=
  ⟨Course.mono (e := t.course S) (Q' := fun x T => Course.Is (outE w y) S' (outE w x) T) (course_on h fun _ h => h) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩), .here ..⟩

/-- What a function needs that comes after a call, if we know what the four rules say about the call. -/
theorem Doing.room_ran {t : Doing σ α} {S S' : Store} {y : α} (h : t.on S = some (y, S')) (w : Void σ) (f : ST.Out σ α → Store → Nat) : (t.ran S w).room f = f (.mk y w) S' := Course.room_is (Doing.leads_ran h w).1 f
theorem Doing.room_ranE {t : Doing σ (Except ε α)} {S S' : Store} {y : Except ε α} (h : t.on S = some (y, S')) (w : Void σ) (f : EST.Out ε σ α → Store → Nat) : (t.ranE S w).room f = f (outE w y) S' :=
  Course.room_is (Doing.leads_ranE h w).1 f
theorem Store.room_read [MadeOf β] {S : Store} {r : ST.Ref σ β} {x : β} (h : S.get? r = some x) (f : β → Store → Nat) : (S.read? r).room f = f x S := Course.room_is (e := S.read? r) (ok := fun _ => True) ⟨x, h, nofun, rfl, rfl⟩ f
theorem Store.room_swap [MadeOf β] {S : Store} {r : ST.Ref σ β} {x old : β} (h : S.get? r = some old) (f : β → Store → Nat) : (S.swap? r x).room f = f old (S.put r x) :=
  Course.room_is (e := S.swap? r x) (ok := fun _ => True) ⟨old, h, fun _ _ => trivial, rfl, rfl⟩ f

end LeanLean
