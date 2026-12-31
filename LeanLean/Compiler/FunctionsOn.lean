import LeanLean.Compiler.Functions

/-! # Layer 5: functions as values that work with references

`Functions.lean` says what a word promises that stands for such a function, `Lib.StandsOn`. Here is what it takes to call one, and to make one. It goes the same way as for the other functions, and only what's in the references comes on top. -/

namespace LeanLean
open ST.Internal (Void)
open Doing (Leads Aim)

universe u v
variable {L : Layout} {T : Target 64} {C : Counts L} {σ β : Type}

/-! ## What comes of it, and what the four rules say -/

namespace Doing

/-- Something comes of it, so the four rules say what. -/
theorem on_course {t : Doing σ β} {S : Store} {ok : Store → Prop} {y : β} {S' : Store} (h : (t.course S).run ok (Course.Is y S')) : t.on S = some (y, S') := by
  induction t generalizing S with
  | done => obtain ⟨rfl, rfl⟩ := h; rfl
  | read r k ih => obtain ⟨x, there, _, h⟩ := h; simp only [on, there]; exact ih x h
  | write r x k ih => obtain ⟨old, there, _, h⟩ := h; simp only [on, there]; exact ih old h
  | new x k ih =>
    obtain ⟨r, there, _, h⟩ := h
    split at there
    · rename_i n; cases there; simp only [on, ite_eq_left n]; exact ih _ h
    · cases there

/-- Whatever is in the references when it stops on the way was fine for whoever asked. -/
theorem course_stops {t : Doing σ β} {S T : Store} {ok : Store → Prop} {Q : β → Store → Prop} (h : (t.course S).run ok Q) (here : ok S) (stops : t.Stops S T) : ok T := by
  obtain ⟨n, stops⟩ := stops
  induction n generalizing t S with
  | zero => cases t <;> (simp only [first, on] at stops; cases stops; exact here)
  | succ n ih =>
    cases t with
    | done => simp only [first, on] at stops; cases stops; exact here
    | read r k => obtain ⟨x, there, _, h⟩ := h; simp only [first, on, there] at stops; exact ih h here stops
    | write r x k => obtain ⟨old, there, all, h⟩ := h; simp only [first, on, there] at stops; exact ih h (all _ (.head _)) stops
    | new x k =>
      obtain ⟨r, there, all, h⟩ := h
      split at there
      · rename_i n; cases there; simp only [first, on, ite_eq_left n] at stops; exact ih h (all _ (.head _)) stops
      · cases there

theorem on_leads {t : Doing σ β} {S : Store} {w : Void σ} {y : Aim (ST.Out σ β)} (h : Leads y (t.ran S w)) : t.on S = some (y.answer.val, y.store) := by
  obtain ⟨x, S', a, b, c⟩ := Course.split (e := t.course S) h
  rw [show y.answer = .mk x w from b.symm, show y.store = S' from c.symm]; exact on_course a

theorem stops_leads {t : Doing σ β} {S T : Store} {w : Void σ} {y : Aim (ST.Out σ β)} (h : Leads y (t.ran S w)) (here : y.may S) (stops : t.Stops S T) : y.may T := course_stops (t := t) h here stops

end Doing

/-! ## Calling one -/

variable {α : Type u} [MadeOf α] [MadeOf β] {F : α → Doing σ β}

theorem Lib.stays_on (lib : Lib T C) (F : α → Doing σ β) : Stays L (lib.StandsOn F) where
  grow h := fun ⟨i, a, ps, code, is, r⟩ => ⟨i, a, ps, code, is.grow h, r⟩
  keep once h c real := fun ⟨i, a, ps, code, is, r⟩ l => ⟨i, a, ps, code, is.keep once h c real l, r⟩

variable [lib : Lib T C] {desk w v spare : Word} {R others : List Holder} {P : Pool 64} {x : α} {S S' : LeanLean.Store} {y : β}

/-- What a word for such a function comes with. -/
structure Lib.HasOn (lib : Lib T C) (F : α → Doing σ β) (w : Word) (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte) : Prop where
  small : L.nat.of a.toNat < 2 ^ 64
  there : lib.on.Has code a
  keeps : ∀ (desk : Word) (x : α) (y : β) (S S' : Store) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → (F x).on S = some (y, S') →
      Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .store S.made :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧
        GivesOn C desk (made y) S'.made ((F x).Stops S) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.roomOn (made x) (F x) S spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- **Whoever has a function has a cell.** -/
theorem Fine.opened_on {c : Piece 64} (h : Fine C desk c (.value w (made F) :: R)) : ∃ i a ps code, lib.HasOn F w i a ps code ∧ Fine C desk c (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have is := v w _ (.head _)
  cases is with
  | fn _ _ is =>
    obtain ⟨i, a, ps, code, is, small, there, keeps⟩ := is
    refine ⟨i, a, ps, code, ⟨small, there, keeps⟩, M, free, lo, hi, g, r, fun x n k => ?_⟩
    rcases List.mem_cons.1 k with e | k
    · cases e; exact is
    · exact v x n (.tail _ k)

/-- **Making a function** is making that cell. -/
theorem Fine.closed_on {c : Piece 64} {i : Nat} {a : Word} {ps : List (Part Made)} {code : List Byte} (h : Fine C desk c (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: R)) (has : lib.HasOn F w i a ps code) :
    Fine C desk c (.value w (made F) :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, g, r, fun x n k => ?_⟩
  rcases List.mem_cons.1 k with e | k
  · cases e; exact .fn (v w _ (.head _)) (lib.stays_on F) ⟨i, a, ps, code, v w _ (.head _), has.small, has.there, has.keeps⟩
  · exact v x n (.tail _ k)

/-- What a call of such a function comes to. -/
structure Lib.ReplyOn (lib : Lib T C) (F : α → Doing σ β) (desk w v spare : Word) (P : Pool 64) (x : α) (y : β) (S S' : Store) (others : List Holder) (r : Word × Pool 64) : Prop where
  code  : ∃ i a ps code, L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .store S.made :: .note spare :: others) ∧ Comes lib.on code (desk, w, v, P) r spare.toNat
  gives : GivesOn C desk (made y) S'.made ((F x).Stops S) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.roomOn (made x) (F x) S spare) r
  keeps : ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

theorem Lib.reply_on (enough : Enough spare) (does : (F x).on S = some (y, S')) (h : Fine C desk P.bytes.out (.value w (made F) :: .value v (made x) :: .store S.made :: .note spare :: others)) :
    ∃ r, lib.ReplyOn F desk w v spare P x y S S' others r := by
  obtain ⟨i, a, ps, code, has, fine⟩ := h.opened_on
  obtain ⟨r, comes, gives, keeps⟩ := has.keeps desk x y S S' v spare others P enough does fine
  exact ⟨r, ⟨i, a, ps, code, has.small, has.there, fine, comes⟩, gives, keeps⟩

/-- **Math:** acted(F, x, S) is what comes of F(x), from S

**English:** a call of a function that somebody handed over, and that works with references. It's a step like any other. -/
@[noinline] def acted (F : α → Doing σ β) (x : Held α) (S : Store) (world : Void σ) : Course (ST.Out σ β) := (F x.get).ran S world

/-- What it takes to call one, the way the compiler has it. -/
abbrev Lib.Acts (lib : Lib T C) (desk : Word) (F : α → Doing σ β) (w : Word) (x : Held α) (v : Word) (S : Store) (world : Void σ) (spare : Word) (y : Aim (ST.Out σ β)) (R : List Holder) (b n : Nat) (P : Pool 64) : Prop :=
  (Fine C desk P.bytes.out (.value w (made F) :: .value v (made x) :: .store S.made :: .note spare :: R) ∧ (Leads y (acted F x S world) ∧ y.may S) ∧
    b + lib.roomOn (made x) (F x.get) S spare ≤ P.bytes.out.left desk + n ∧ Enough spare) ∧ Few C R (spare.toNat + 1024)

theorem GivesOn.more {y : Made} {S : List Made} {may may' : Store → Prop} {R : List Holder} {l b m n : Nat} {r : Word × Pool 64} (h : GivesOn C desk y S may R l m r) (all : ∀ T, may T → may' T) (le : b + m ≤ l + n) :
    GivesOn C desk y S may' R b n r where
  found z := ⟨(h.found z).1, by have := (h.found z).2; omega⟩
  none z := let ⟨⟨T, a, b⟩, c⟩ := h.none z; ⟨⟨T, all T a, b⟩, by omega⟩

theorem Lib.Acts.reply {x : Held α} {world : Void σ} {y : Aim (ST.Out σ β)} {b n : Nat} (h : lib.Acts desk F w x v S world spare y R b n P) : ∃ r, lib.ReplyOn F desk w v spare P x.get y.answer.val S y.store R r :=
  lib.reply_on h.1.2.2.2 (Doing.on_leads h.1.2.1.1) h.1.1

/-- **Call one.** The code is the same as for any other function: `X86.handed` or `Arm.handed`. -/
noncomputable def Lib.acting (lib : Lib T C) (desk : Word) (F : Erased (α → Doing σ β)) (w : Word) (x : Erased (Held α)) (v : Word) (S : Erased Store) (world : Erased (Void σ)) (spare : Erased Word) (y : Erased (Aim (ST.Out σ β)))
    (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64) (h : lib.Acts desk F.out w x.out v S.out world.out spare.out y.out R.out b.out n.out P) :
    {r : Word × Pool 64 // GivesOn C desk (made y.out.answer) y.out.store.made y.out.may (.note spare.out :: R.out) b.out n.out r} :=
  ⟨h.reply.choose, by
    have g := h.reply.choose_spec.gives
    rw [h.2.still_all (Nat.le_refl _)] at g
    exact g.more (fun T => Doing.stops_leads h.1.2.1.1 h.1.2.1.2) h.1.2.2.1⟩

theorem Compile.Jumps.acting {H : Compile.Chip} {A : Compile.Calls H} (K : Compile.Speaks H A lib.on) {is : List H.Instr} {jump : H.Instr} (J : Compile.Jumps H A L.nat C.linkAt is jump) (few : 4 ≤ lib.on.argument.length)
    (desk : Word) (F : Erased (α → Doing σ β)) (w : Word) (x : Erased (Held α)) (v : Word) (S : Erased LeanLean.Store) (world : Erased (Void σ)) (spare : Erased Word) (y : Erased (Aim (ST.Out σ β)))
    (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64) (h : lib.Acts desk F.out w x.out v S.out world.out spare.out y.out R.out b.out n.out P) :
    Comes lib.on (H.assemble (is ++ [jump])) (desk, w, v, P) (lib.acting desk F w x v S world spare y R b n P h) spare.out.toNat := by
  obtain ⟨⟨i, a, ps, code, small, has, fine, comes⟩, -, -⟩ := h.reply.choose_spec
  have w := J.there_too K small has fine (r := lib.acting desk F w x v S world spare y R b n P h)
    ⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := comes.works.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, comes.works.yours, comes.works.over⟩
  exact ⟨⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := w.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, w.yours, w.over⟩, .inl (Nat.le_trans (show 3 ≤ 4 by decide) few), comes.small, comes.whole⟩

theorem Lib.acting_keeps (desk : Word) (F : Erased (α → Doing σ β)) (w : Word) (x : Erased (Held α)) (v : Word) (S : Erased Store) (world : Erased (Void σ)) (spare : Erased Word) (y : Erased (Aim (ST.Out σ β)))
    (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64) (h : lib.Acts desk F.out w x.out v S.out world.out spare.out y.out R.out b.out n.out P) :
    Compile.Keeps 64 (desk, w, v, P) (lib.acting desk F w x v S world spare y R b n P h) := by
  intro a ha
  have ha : P.bytes.out.Has a := none_first.1 (none_first.1 (none_first.1 ha))
  exact none_first.2 (h.reply.choose_spec.keeps a ha)

/-! ## Making one -/

/-- **Math:** closureOn(f, c) = (x ↦ f(c, x))

**English:** what `closure` is, for a function that works with references. -/
def closureOn {E : Type u} {α : Type v} (f : Nat × E → Held α → Doing σ β) (c : Nat × E) : α → Doing σ β := fun x => f c ⟨x⟩

/-- **The code for a new function that works with references is there, and it's right, whatever it remembers.** That's `Lib.Kept`, for the other kind of promise.

**Math:** there's `code` at a in the text, a as a number fits in a word, and for all e, x, w, v, every s with 1024 ≤ s < 2³¹, all stores S and S' and every y with on(f((a, e), x), S) = (y, S'), and every pool P where w stands for (a, e), v for x,
S is in the references and the note says s, there's an r with Comes(code, (desk, w, v, P), r, s) and
GivesOn(desk, y, S', {T | T is what's in the references after some of the steps of f((a, e), x), from S}, note(s) :: still(others, s), left(P), roomOn(x, f((a, e), x), S, s), r) -/
structure Lib.KeptOn {T : Target 64} {C : Counts L} (lib : Lib T C) {E : Type u} {α : Type v} {σ β : Type} [MadeOf E] [MadeOf α] [MadeOf β] (code : List Byte) (f : Nat × E → Held α → Doing σ β) (a : Word) : Prop where
  there : lib.on.Has code a
  small : L.nat.of a.toNat < 2 ^ 64
  keeps : ∀ (e : E) (desk : Word) (x : α) (y : β) (S S' : Store) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → (f (a.toNat, e) ⟨x⟩).on S = some (y, S') →
    Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .store S.made :: .note spare :: others) →
    ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧
      GivesOn C desk (made y) S'.made ((f (a.toNat, e) ⟨x⟩).Stops S) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.roomOn (made x) (f (a.toNat, e) ⟨x⟩) S spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- **Math:** if the code at a does f(e, x) for every e and x, then a cell with a and e stands for the function that takes x to f(e, x)

**English:** the same as `Fine.closing`: making a function is making a cell with the address of its code and everything that it remembers. A reference is one of the things that it can remember. -/
theorem Fine.closing_on {E : Type u} {α : Type v} [MadeOf E] [MadeOf α] {code : List Byte} {f : Nat × E → Held α → Doing σ β} {a : Word} (k : lib.KeptOn code f a) {c : Piece 64} {e : E} (h : Fine C desk c (.value w (made (a.toNat, e)) :: R)) :
    Fine C desk c (.value w (made (closureOn f (a.toNat, e))) :: R) :=
  h.closed_on (F := closureOn f (a.toNat, e)) (i := 0) (a := a) (ps := [.linked (made e)]) (code := code)
    ⟨k.small, k.there, fun desk x y S S' v spare others P enough does h => k.keeps e desk x y S S' w v spare others P enough does h⟩

theorem GivesOn.deeper {y : Made} {S : List Made} {may : Store → Prop} {b n less more : Nat} {r : Word × Pool 64} (h : GivesOn C desk y S may (still C R less) b n r) (le : less ≤ more) : GivesOn C desk y S may (still C R more) b n r := by
  rw [← still_still C R le]
  exact ⟨fun z => ⟨Fine.still (A := [_, _]) (h.found z).1, (h.found z).2⟩, fun z => let ⟨⟨T, ok, fine⟩, few⟩ := h.none z; ⟨⟨T, ok, Fine.still (A := [_]) fine⟩, few⟩⟩

theorem GivesOn.anyway {y : Made} {S : List Made} {may : Store → Prop} {m n : Nat} {r : Word × Pool 64} (h : GivesOn C desk y S may R (P.bytes.out.left desk) m r) (le : min m (2 ^ 64) ≤ n) : GivesOn C desk y S may R (P.bytes.out.left desk) n r := by
  have lt : P.bytes.out.left desk < 2 ^ 64 := Piece.left_lt _ _
  exact ⟨fun z => ⟨(h.found z).1, by have := (h.found z).2; omega⟩, fun z => ⟨(h.none z).1, by have := (h.none z).2; omega⟩⟩

omit lib in
open Compile in
/-- If the claim for its code holds and the code is in the text, then it's kept. -/
theorem Lib.KeptOn.of {H : Chip} {A : Calls H} {lib : Lib T C} (K : Speaks H A T) (none_ : T.text = [] ∧ T.base = 0) {E : Type u} {α : Type v} [MadeOf E] [MadeOf α] {code : List Byte} {f : Nat × E → Held α → Doing σ β} {a : Word}
    (there : lib.on.Has code a) (small : L.nat.of a.toNat < 2 ^ 64)
    (h : ∀ (e : E) (desk : Word) (x : α) (y : β) (S S' : LeanLean.Store) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → (f (a.toNat, e) ⟨x⟩).on S = some (y, S') →
      LeanLean.Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .store S.made :: .note spare :: others) →
      ∃ stack room, stack ≤ spare.toNat ∧ min room (2 ^ 64) ≤ lib.roomOn (made x) (f (a.toNat, e) ⟨x⟩) S spare ∧
        MakesOnAnywhere lib.on code C desk (desk, w, v, P) y S' (f (a.toNat, e) ⟨x⟩) S (.note spare :: others) P room stack) : lib.KeptOn code f a where
  there := there
  small := small
  keeps e desk x y S S' w v spare others P enough does fine :=
    let ⟨_, _, deep, room, r, comes, gives, keeps⟩ := h e desk x y S S' w v spare others P enough does fine
    ⟨r, comes.more (K.with none_ lib.base lib.text) deep enough.small, (GivesOn.deeper (R := .note spare :: others) (gives.anyway room) deep), keeps⟩

/-! ## The note about the stack -/

/-- What came back, once the note is as it was. -/
theorem GivesOn.restored {y : Made} {S : List Made} {may : Store → Prop} {k : 1280 ≤ spare.toNat} {n : Nat} {P P₁ P₂ P₃ : Pool 64} {w : Word} (B R : List Holder)
    (h : GivesOn C desk y S may (.note (spend spare k) :: (B ++ R)) (P₁.bytes.out.left desk) n (w, P₂)) (h₁ : Renoted C desk (· - 256) P P₁) (h₃ : Renoted C desk (· + 256) P₂ P₃) :
    GivesOn C desk y S may (B ++ .note spare :: R) (P.bytes.out.left desk) n (w, P₃) := by
  have same : spend spare k + 256 = spare := BitVec.sub_add_cancel ..
  rw [← h₁.left]
  constructor <;> intro z
  · obtain ⟨a, b⟩ := h.found z
    have a := h₃.fine (A := [.value w y, .store S]) a
    rw [same] at a
    exact ⟨a.perm (.cons _ (.cons _ List.perm_middle.symm)), by rw [h₃.left]; exact b⟩
  · obtain ⟨⟨T, ok, a⟩, b⟩ := h.none z
    have a := h₃.fine (A := [.store T.made]) a
    rw [same] at a
    exact ⟨⟨T, ok, a.perm (.cons _ List.perm_middle.symm)⟩, b⟩

/-- The note is still there afterwards. -/
theorem GivesOn.note_there {y : Made} {S : List Made} {may : Store → Prop} {s : Word} {l n : Nat} {r : Word × Pool 64} (h : GivesOn C desk y S may (.note s :: R) l n r) : ∃ A s B, Fine C desk r.2.bytes.out (A ++ .note s :: B) :=
  if z : r.1 = 0 then let ⟨⟨T, _, a⟩, _⟩ := h.none z; ⟨[.store T.made], s, R, a⟩ else ⟨[.value r.1 y, .store S], s, R, (h.found z).1⟩

end LeanLean
