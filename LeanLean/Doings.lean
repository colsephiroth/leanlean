import LeanLean.Doing
import LeanLean.Steps

/-! # From one step with references to the next

The compiler goes through what a function does one step at a time. `Leads y cur` is what it knows on the way: `cur` is what's still to do, and `y` is what comes of the whole function. Here's what each step says about that,
and what a function that works with references promises in the end. -/

namespace LeanLean
open ST.Internal (Void)
variable {L : Layout} {C : Counts L} {desk w : Word} {R : List Holder} {σ ε α β γ : Type}

attribute [local instance] lowestFirst

namespace Doing

/-- It's finished: `x` is the answer, and `S` is what's in the references now. -/
def now (x : α) (S : Store) : Option (α × Store) := some (x, S)
/-- One thing, and then another one with what came of it. -/
def next (e : Option (α × Store)) (F : α → Store → Option (β × Store)) : Option (β × Store) := e.bind fun p => F p.1 p.2

theorem next_now (x : α) (S : Store) (F : α → Store → Option (β × Store)) : next (now x S) F = F x S := rfl

section
variable {S : Store} {w : Void σ} [MadeOf β]
theorem ran_done' (y : α) : (done y : Doing σ α).ran S w = now (.mk y w) S := rfl
theorem ran_read' (r : ST.Ref σ β) (k : β → Doing σ α) : (read r k).ran S w = next (S.read? r) fun x S => (k x).ran S w := ran_read r k
theorem ran_write' (r : ST.Ref σ β) (x : β) (k : β → Doing σ α) : (write r x k).ran S w = next (S.swap? r x) fun x S => (k x).ran S w := ran_write r x k
theorem ran_new' (x : β) (k : ST.Ref σ β → Doing σ α) : (new x k).ran S w = next (S.new? x) fun r S => (k r).ran S w := ran_new x k
theorem ranE_done' (y : Except ε α) : (done y : Doing σ (Except ε α)).ranE S w = now (outE w y) S := rfl
theorem ranE_read' (r : ST.Ref σ β) (k : β → Doing σ (Except ε α)) : (read r k).ranE S w = next (S.read? r) fun x S => (k x).ranE S w := ranE_read r k
theorem ranE_write' (r : ST.Ref σ β) (x : β) (k : β → Doing σ (Except ε α)) : (write r x k).ranE S w = next (S.swap? r x) fun x S => (k x).ranE S w := ranE_write r x k
theorem ranE_new' (x : β) (k : ST.Ref σ β → Doing σ (Except ε α)) : (new x k).ranE S w = next (S.new? x) fun r S => (k r).ranE S w := ranE_new x k
end

section
variable {S : Store} {w : Void σ}
theorem ran_bind' (t : Doing σ α) (f : α → Doing σ β) : (t.bind f).ran S w = next (t.ran S w) fun o S => match o with | .mk a w => (f a).ran S w := ran_bind t f
theorem ranE_bind' (t : Doing σ α) (f : α → Doing σ (Except ε β)) : (t.bind f).ranE S w = next (t.ran S w) fun o S => match o with | .mk a w => (f a).ranE S w := ranE_bind t f
theorem ranE_lift' (t : Doing σ α) : (t.lift : Doing σ (Except ε α)).ranE S w = next (t.ran S w) fun o S => match o with | .mk a w => now (.ok a w) S := ranE_lift t
theorem ranE_andThen' (t : Doing σ (Except ε α)) (f : α → Doing σ (Except ε β)) :
    (t.andThen f).ranE S w = next (t.ranE S w) fun o S => match o with | .ok a w => (f a).ranE S w | .error e w => now (.error e w) S := by
  rw [ranE_andThen]; unfold next now; congr 1
theorem ranE_orElse' (t : Doing σ (Except ε α)) (h : ε → Doing σ (Except ε α)) :
    (t.orElse h).ranE S w = next (t.ranE S w) fun o S => match o with | .ok a w => now (.ok a w) S | .error e w => (h e).ranE S w := by
  rw [ranE_orElse]; unfold next now; congr 1
end

/-! ## What comes of the whole -/

/-- `cur` is what's left to do, and `y` comes of it: an answer, and what's in the references then. -/
def Leads (y : α × Store) (cur : Option (α × Store)) : Prop := cur = some y

theorem Leads.same {y : α × Store} {a b : Option (α × Store)} (h : Leads y a) (e : a = b) : Leads y b := e ▸ h

variable {F : Option (β × Store) → Option (α × Store)} {y : α × Store} {S : Store}

/-- Another function comes next, and something comes of it. -/
theorem Leads.call {e : Option (β × Store)} (h : Leads y (F e)) (strict : F none = none) : ∃ p, e = some p ∧ Leads y (F (now p.1 p.2)) := step_there strict h

/-- Reading comes next. So the reference is there, and there's an `x` in it. -/
theorem Leads.read [MadeOf β] {r : ST.Ref σ β} (h : Leads y (F (S.read? r))) (strict : F none = none) : ∃ x, S[refNumber r.ref]? = some ⟨x⟩ ∧ Leads y (F (now x S)) := by
  obtain ⟨p, e, k⟩ := h.call strict
  simp only [Store.read?, Option.bind_eq_some_iff] at e
  obtain ⟨x, there, e⟩ := e
  cases e
  exact ⟨x, Store.get?_iff.1 there, k⟩

/-- Writing comes next. So the reference is there, and there's an `x` in it. -/
theorem Leads.swap [MadeOf β] {r : ST.Ref σ β} {x : β} (h : Leads y (F (S.swap? r x))) (strict : F none = none) :
    ∃ old S', S' = S.put r x ∧ S[refNumber r.ref]? = some ⟨old⟩ ∧ Leads y (F (now old S')) := by
  obtain ⟨p, e, k⟩ := h.call strict
  simp only [Store.swap?, Option.bind_eq_some_iff] at e
  obtain ⟨old, there, e⟩ := e
  cases e
  exact ⟨old, _, rfl, Store.get?_iff.1 there, k⟩

/-- A new reference comes next. Its number is the next one. -/
theorem Leads.new {F : Option (ST.Ref σ β × Store) → Option (α × Store)} [MadeOf β] {x : β} (h : Leads y (F (S.new? x))) (strict : F none = none) :
    ∃ (r : ST.Ref σ β) (S' : Store), S' = S ++ [⟨x⟩] ∧ refNumber r.ref = S.length ∧ Leads y (F (now r S')) := by
  obtain ⟨p, e, k⟩ := h.call strict
  simp only [Store.new?] at e
  split at e
  · rename_i n; cases e; exact ⟨_, _, rfl, n, k⟩
  · cases e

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

**Math:** if r₁ ≠ 0, then Fine(r₂, (r₁, y) :: store(S) :: R). If r₁ = 0, then Fine(r₂, store(S') :: R) for some S'.

**English:** the word stands for the right answer, and whoever called has it now. The references have in them what the four rules say. 0 means that there wasn't enough room. Then the function stopped somewhere on the way, so nothing
is said about what it wrote until then, but every reference still has something in it that's fine. -/
structure GivesOn (C : Counts L) (desk : Word) (y : Made) (S : List Made) (R : List Holder) (r : Word × Pool) : Prop where
  found : r.1 ≠ 0 → Fine C desk r.2.bytes.out (.value r.1 y :: .store S :: R)
  none  : r.1 = 0 → ∃ S' : Store, Fine C desk r.2.bytes.out (.store S'.made :: R)

open Doing (Leads)

theorem GivesOn.done [MadeOf α] {y : α × Store} {v : α} {S : Store} {P : Pool} (h : Fine C desk P.bytes.out (.value w (MadeOf.made v) :: .store S.made :: R)) (e : Leads y (Doing.now v S)) :
    GivesOn C desk (MadeOf.made y.1) y.2.made R (w, P) := by
  cases e; exact ⟨fun _ => h, fun z => absurd z h.not_zero⟩
theorem GivesOn.fail {y : Made} {S : List Made} {S' : Store} {P : Pool} (h : Fine C desk P.bytes.out (.store S'.made :: R)) : GivesOn C desk y S R (0, P) := ⟨fun z => absurd rfl z, fun _ => ⟨S', h⟩⟩

/-- What `f.compiled` says about a function that works with references.

**Math:** ∃ r. Returns(code, x, r) ∧ GivesOn(desk, y, S', still(others, stack), r) ∧ dom(P) ⊆ dom(r₂)

**English:** call this code with `x`, which has the desk, the words of the arguments and the pool in it. It always comes back, it's safe, and it changes nothing outside the pool. What it answers is a word and the pool. If the word
isn't 0, it stands for `y`, and `S'` is what's in the references now. If it's 0, there wasn't enough room. Everybody else in `others` still has exactly what they had, and the pool still has all the boxes that it had.
Whoever knows which cells stay for good still knows it, as `Makes` says. -/
def MakesOn (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (y : β) (S' : Store) (others : List Holder) (P : Pool) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool, Returns T code x r stack ∧ GivesOn C desk (MadeOf.made y) S'.made (still C others stack) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

theorem MakesOn.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {y : β} {S' : Store} {others : List Holder} {P : Pool} {stack : Nat}
    (r : {r : Word × Pool // GivesOn C desk (MadeOf.made (Erased.mk (y, S')).out.1) (Erased.mk (y, S')).out.2.made (Erased.mk (still C others stack)).out r})
    (h : Returns T code x r stack) (keeps : Compile.Keeps 64 x r) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : MakesOn T code C desk x y S' others P stack := by
  refine ⟨r.1, h.without, ?_, fun a ha => ?_⟩
  case refine_2 => have k : (Piece.empty.join r.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k
  have := r.2
  simp only [Erased.out_mk] at this
  exact this

theorem Doing.leads_ran {t : Doing σ α} {S S' : Store} {y : α} (h : t.on S = some (y, S')) (w : Void σ) : Leads (.mk y w, S') (t.ran S w) := by rw [Leads, ran, h]; rfl
theorem Doing.leads_ranE {t : Doing σ (Except ε α)} {S S' : Store} {y : Except ε α} (h : t.on S = some (y, S')) (w : Void σ) : Leads (outE w y, S') (t.ranE S w) := by rw [Leads, ranE, h]; rfl

end LeanLean
