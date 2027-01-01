import LeanLean.Compiler.Chip
import LeanLean.Compiler.Glue
import LeanLean.Compiler.Doings

/-! # Layer 5: functions as values

In Lean, a function can get another function handed to it, keep one in a list, or give one back. This file says what that means for machine code. There are two parts to it:

1. **Where the code is.** A function that gets another one doesn't know which one that will be. So the code of all functions that can get handed around lies in one row somewhere in memory, the text. A claim about a function
   like that holds for every text.
2. **What a word promises that stands for a function.** It leads to an ordinary cell. The first link in it says where the function's code is, and the other ones lead to what the function remembers. That code keeps the
   same promise as all other compiled code: call it with a value, and it comes back with the right answer.

For something to do in `IO` there are two kinds of promise. `Lib.Stands` is only about the answer, and says nothing about how often it gets done. `Lib.StandsOn` is for functions that work with references, and it also says what's in those
afterwards.

What it takes to call such a function isn't something that its caller can know. So there's a note at the end of the pool's desk that says how much of the stack is left for such functions, `spare`. Before a call, the caller looks if
that's enough, and takes what it needs for itself off the note. If it isn't enough, that's the same error as for no memory. How much new memory a call can take has a name in the claim, `Lib.room f x spare`.

To know what a claim about a function like that promises, read this file down to the line that says so. -/

namespace LeanLean

universe u
variable {bits : Nat}

/-! ## The text -/

/-- The same computer, with some code already in memory.

**Math:** T with text = t and base = b. slip(c) is slip(c) ∪ Takes(b, |t|), and called also says that for every i < |t|, code(s, b + i) = tᵢ, and that this is code that can be called.

**English:** nobody has written to that code since it was put there, and whoever calls a function only lends it. -/
abbrev Target.with (T : Target bits) (base : Address bits) (text : List Byte) : Target bits :=
  { T with
    text, base
    slip   := fun c a => T.slip c a ∨ T.Takes base text.length a
    called := fun code place back s => T.called code place back s ∧ T.called text base back s ∧ ∀ i (h : i < text.length), T.code s (base + BitVec.ofNat bits i) = text[i] }

theorem Target.with_code {T : Target bits} {base : Address bits} {text : List Byte} : (T.with base text).code = T.code := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e, _⟩ := T; cases e <;> rfl
theorem Target.with_takes {T : Target bits} {base : Address bits} {text : List Byte} : (T.with base text).Takes = T.Takes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e, _⟩ := T; cases e <;> rfl

theorem Target.with_number {T : Target bits} {base : Address bits} {text : List Byte} (s : T.chip.S) (i : Nat) : (T.with base text).number s i = T.number s i := by
  obtain ⟨_, _, args, _, _, more, _, _, _, _, _, _, _⟩ := T
  unfold Target.number; dsimp only [Target.with]
  cases args[i]? <;> rfl
theorem Target.with_free {T : Target bits} {base : Address bits} {text : List Byte} {α : Type} [Passed α bits] {x : α} {c : T.chip.Core} {n : Nat} {a : Address bits} :
    (T.with base text).Free x c n a ↔ T.Free x c n a := by
  obtain ⟨_, _, args, _, _, more, _, _, _, _, _, _, _⟩ := T
  cases more <;> exact Iff.rfl

/-- This code is a part of the text.

**Math:** text = u ++ code ++ v and a = base + |u| for some rows of bytes u and v, and whoever can call the text can call the code at a.

**English:** the second part is about chips where code can't start everywhere, like Arm. -/
structure Target.Has (T : Target bits) (code : List Byte) (a : Address bits) : Prop where
  there : ∃ before after, T.text = before ++ (code ++ after) ∧ a = T.base + BitVec.ofNat bits before.length
  can   : ∀ back s, T.called [] T.base back s → T.called code a back s

/-- The claim about code that others may call from anywhere, also from inside the text.

**Math:** the same as Returns(code, x, y, stack), said about the way from the call to the end and not about the first time that pc = back

**English:** `Returns` watches the chip until it's back at the caller. With functions that get handed around, that's not enough to know: `f` can call `g`, and `g` can call `f` again, and then the core comes by at the same place
in the middle of it. So this says that there is a way from the call to the end where every step is fine, however often it comes by. -/
structure Comes (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  works : Compile.Works T code x y stack False
  fits  : T.Fits (Passed.words bits x).length
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y

theorem Comes.of_from {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat} (h : Compile.ComesFrom T code x y stack) : Comes T code x y stack :=
  ⟨h.works, h.fits, h.small, h.whole⟩

/-- If there's no text, that's more than `Returns` says. -/
theorem Comes.returns {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat} (h : Comes T code x y stack) (none_ : T.text = [])
    (accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length := by exact trivial) : Returns T code x y stack := h.works.returns none_ h.fits h.small h.whole accepted

/-! ## What a function costs -/

variable {L : Layout}

/-- Everything that's known about the functions that a program hands around.

**Math:** a text and where it is, for all sets α and β a map room : (α → β) × α × ℕ → ℕ, for every set α a map other : α → Made, and a map roomOn that gives a number for every m ∈ Made, everything t that something can do with references,
every store S and every number

**English:** `room f x s` is how much new memory `f` can need for `x`, if it may use `s` boxes of the stack. That number is only there for the claims, and no program ever looks at it. A number that's more than there is, like 2⁶⁴,
says that a call may give the error whenever it wants. So there's always one that fits.

`other x` is what a value is made of that nobody here can describe, like a number with a decimal point in a list, or a file that's open. A claim holds for every `other`, so whoever has such values can say what they are.
A function can keep one, hand it on, or let go of it, and never look inside.

`roomOn m t S s` is what `room` is, for a function that works with references: how much new memory it can need to do `t`, if what it gets is made of `m`, and `S` is what's in the references. -/
class Lib (T : outParam (Target 64)) {L : outParam Layout} (C : outParam (Counts L)) where
  text : List Byte
  base : Word
  room : ∀ {α β : Type}, (α → β) → α → Word → Nat
  other : ∀ {α : Type}, α → Made
  roomOn : ∀ {σ β : Type}, Made → Doing σ β → Store → Word → Nat := fun _ _ _ _ => 2 ^ 64

/-- **Math:** 1024 ≤ s < 2³¹

**English:** this much of the stack is enough for the start of any function that gets handed around. The rest of it goes to the ones that it calls. -/
structure Enough (spare : Word) : Prop where
  least : 1024 ≤ spare.toNat
  small : spare.toNat < 2 ^ 31

/-- **Math:** s − 256, for s ≥ 1280

**English:** what's left for a function that somebody handed over, after what the caller needs for itself. -/
def spend (spare : Word) (_ : 1280 ≤ spare.toNat) : Word := spare - 256

/-- The computer, with the text in memory. -/
abbrev Lib.on {T : Target 64} {L : Layout} {C : Counts L} (lib : Lib T C) : Target 64 := T.with lib.base lib.text

/-- **What it means that a word stands for a function.** `M` are the cells that there are.

**Math:** there are a value m = cell(i, linked(nat(a)), …) that w stands for, where a is small enough for a link, and a code at a in the text, such that for every x and v where v stands for x, every s with 1024 ≤ s < 2³¹ and every pool P where the note says s, there's an r
with Comes(code, (desk, w, v, P), r, s), Gives(desk, f x, note(s) :: still(others, s), left(P), room(f, x, s), r) and dom(P) ⊆ dom(r₂)

**English:** the word leads to a cell, and the first link in that is the address of some code. Whoever has the cell and an argument can call that code with both, and the note on the desk says how much of the stack
it may use. Then they get the word for `f x`. That's the same promise as `Makes`. What else is in the cell is only between the code and whoever made the cell.

If `f` is something to do in `IO`, then `x` is the world. The promise is still only about the answer. It holds for all `others`, and one of those can know what's in the references. So a word like that is for something that leaves
everything as it was. `Tests/X86/HowOften.lean` shows what that means: the code of `a` also passes for `do let _ ← a; a`. One that writes to a reference has no such word, and it has the next kind. -/
def Lib.Stands {T : Target 64} {C : Counts L} (lib : Lib T C) {α β : Type} [MadeOf α] [MadeOf β] (f : α → β) (M : List Obj) (w : Word) : Prop :=
  ∃ (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte), Is L M w (.cell i (.linked (.nat a.toNat) :: ps)) ∧ L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    ∀ (desk : Word) (x : α) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f x)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room f x spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- **What it means that a word stands for a function that works with references.** `F x` is the list of what it does with them for `x`, as in `f.does`. `M` are the cells that there are.

**Math:** there are a value m = cell(i, linked(nat(a)), …) that w stands for, where a is small enough for a link, and a code at a in the text, such that for every x and v where v stands for x, every s with 1024 ≤ s < 2³¹, all stores S and S' and every y
with on(F(x), S) = (y, S'), and every pool P where S is in the references and the note says s, there's an r with Comes(code, (desk, w, v, P), r, s),
GivesOn(desk, y, S', {T | T is what's in the references after some of the steps of F(x), from S}, note(s) :: still(others, s), left(P), roomOn(x, F(x), S, s), r) and dom(P) ⊆ dom(r₂)

**English:** it's the same cell as for any other function, and the same promise as `MakesOn`. Whoever has the cell and an argument can call that code with both. Then they get the word for the answer, and what's in the references is what the four
rules of `Doing.on` say. If there wasn't enough room, they get 0, and the references have in them what the function had written until then, by the same rules. If the rules say nothing, because `F x` wants a reference that isn't in `S`, then
nobody promises anything.

A function with several arguments gets them as one: `F (x, y)`. And something to do that wants nothing gets `()`. -/
def Lib.StandsOn {T : Target 64} {C : Counts L} (lib : Lib T C) {α : Type u} {σ β : Type} [MadeOf α] [MadeOf β] (F : α → Doing σ β) (M : List Obj) (w : Word) : Prop :=
  ∃ (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte), Is L M w (.cell i (.linked (.nat a.toNat) :: ps)) ∧ L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧
    ∀ (desk : Word) (x : α) (y : β) (S S' : Store) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → (F x).on S = some (y, S') →
      Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .store S.made :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧
        GivesOn C desk (made y) S'.made ((F x).Stops S) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.roomOn (made x) (F x) S spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- With a text, a function is a value like any other.

**Math:** made(f) = fn(Stands(f)) -/
instance {T : Target 64} {C : Counts L} [lib : Lib T C] {α β : Type} [MadeOf α] [MadeOf β] : MadeOf (α → β) where made f := .fn (lib.Stands f)

/-- And so is one that works with references.

**Math:** made(F) = fn(StandsOn(F)) -/
instance {T : Target 64} {C : Counts L} [lib : Lib T C] {α : Type u} {σ β : Type} [MadeOf α] [MadeOf β] : MadeOf (α → Doing σ β) where made F := .fn (lib.StandsOn F)

/-- A function in `IO` gets the world when somebody calls it. There's nothing in it, and a call hands over one word for each thing, so it gets the word for a constructor without parts. Lean's own runtime does it this way too.
It's the same word for every world, and what comes back doesn't say which world is next. So nobody can tell from it what got done.

**Math:** made(world) = cell(0) -/
instance {σ : Type} : MadeOf (ST.Internal.Void σ) where made _ := .cell 0 []

/-- What `f.compiled` says about a function that gets another function, or makes one. It's `Makes`, for code that can also be called from inside the text.

**Math:** ∃ r. Comes(code, x, r) ∧ Gives(desk, v, still(others, stack), left(P), room, r) ∧ dom(P) ⊆ dom(r₂) -/
def MakesAnywhere (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (v : β) (others : List Holder) (P : Pool 64) (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool 64, Comes T code x r stack ∧ Gives C desk (made v) (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- That's more than `Makes`, if there's no text. -/
theorem MakesAnywhere.makes {T : Target 64} {code : List Byte} {C : Counts L} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {v : β} {others : List Holder} {P : Pool 64} {room stack : Nat}
    (h : MakesAnywhere T code C desk x v others P room stack) (none_ : T.text = []) (accepts : ∀ gets gives, T.accepts code gets gives := by exact fun _ _ => trivial) :
    Makes T code C desk x v others P room stack :=
  let ⟨r, a, b⟩ := h; ⟨r, a.returns none_ (accepts ..), b⟩

/-- What `f.compiled` says about a function that works with references and also has to do with something that `Lib` knows more about, like a value that nobody here can describe. Every function in `CoreM` is one of those, because of its settings.
It's `MakesOn`, for code that can also be called from inside the text.

**Math:** ∃ r. Comes(code, x, r) ∧ GivesOn(desk, y, S', {T | T is what's in the references after some of the steps of t, from S}, still(others, stack), left(P), room, r) ∧ dom(P) ⊆ dom(r₂) -/
def MakesOnAnywhere (T : Target 64) (code : List Byte) (C : Counts L) {α β : Type} [Passed α 64] [MadeOf β] (desk : Word) (x : α) (y : β) (S' : Store) {σ γ : Type} (t : Doing σ γ) (S : Store) (others : List Holder) (P : Pool)
    (room : Nat) (stack : Nat := 0) : Prop :=
  ∃ r : Word × Pool, Comes T code x r stack ∧ GivesOn C desk (made y) S'.made (t.Stops S) (still C others stack) (P.bytes.out.left desk) room r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- That's more than `MakesOn`, if there's no text. -/
theorem MakesOnAnywhere.makes {T : Target 64} {code : List Byte} {C : Counts L} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {y : β} {S' : Store} {σ γ : Type} {t : Doing σ γ} {S : Store} {others : List Holder} {P : Pool}
    {room stack : Nat} (h : MakesOnAnywhere T code C desk x y S' t S others P room stack) (none_ : T.text = []) (accepts : ∀ gets gives, T.accepts code gets gives := by exact fun _ _ => trivial) :
    MakesOn T code C desk x y S' t S others P room stack :=
  let ⟨r, a, b⟩ := h; ⟨r, a.returns none_ (accepts ..), b⟩

/-! That's all that a claim says. From here on it's proofs, and nobody has to read them. -/

namespace Compile

/-! ## What's true without the text is true with it -/

theorem Path.with {T : Target bits} {base : Address bits} {text : List Byte} {code mine lent : Address bits → Prop} {s t : T.chip.S} (p : Path T code mine lent s t) :
    Path (T.with base text) code mine lent s t := by
  induction p with
  | here => exact .here
  | step f st _ ih => exact .step ⟨f.here, f.goes, f.alone, f.blind⟩ st ih

theorem Works.with {T : Target bits} {base : Address bits} {text : List Byte} {α β : Type} [Passed α bits] [Passed β bits] {code : Entry} {x : α} {y : β} {n : Nat} {far : Prop}
    (none_ : T.text = []) (w : Works T code x y n far) : Works (T.with base text) code x y n far where
  runs place back s e out := by
    have e : Enters (T.with base text) code place back x s n := e
    have loaded := e.loaded; have apart := e.apart; have room := e.room
    have there := e.there
    simp only [Target.with_code, Target.with_takes, Target.with_free] at loaded apart room there ⊢
    exact let ⟨t, p, h⟩ := w.runs place back s ⟨loaded, e.begins, ⟨fun i h => (Target.with_number (T := T) (base := base) (text := text) s i).symm.trans (e.argument.1 i h), e.argument.2, e.argument.3⟩, e.called.1, fun a ha => let ⟨x, y, z⟩ := apart a ha; ⟨x, y, fun h => z (.inl h)⟩,
      fun a ha => let ⟨x, y, z, u⟩ := room a ha; ⟨x, y, fun h => z (.inl h), u⟩, fun a ha => there a (ha.imp id (.imp id (.imp id .inl))), e.enough⟩ out
    ⟨t, (p.mono (fun a h => .inl (h.resolve_right (by rw [Target.Runs, none_]; exact Nat.not_lt_zero _))) (fun _ => id) fun a h => .inr (h.imp id (.imp id .inl))).with,
      h.1, ⟨h.2.1.1, h.2.1.2, h.2.1.3⟩, h.2.2⟩
  yours := w.yours
  over := w.over

/-- The compiler is right there too. -/
def Speaks.with {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) (none_ : T.text = [] ∧ T.base = 0) (base : Word) (text : List Byte) : Speaks C R (T.with base text) :=
  { K with
    slip := fun c a => by
      show T.slip c a ∨ T.Takes base text.length a ↔ _
      rw [K.takes, K.slip, Target.Runs, none_.1, or_iff_left none_runs]; rfl
    called := fun {code place back s} => by
      show T.called code place back s ∧ T.called text base back s ∧ _ ↔ _
      rw [K.called, K.called, none_.1, none_.2]
      exact ⟨fun ⟨a, b, l⟩ => ⟨a.1, fun i h => (K.code ..).symm.trans (l i h), b.1.1.1, b.1.1.2.1⟩, fun ⟨a, l⟩ => ⟨⟨a, .none⟩, ⟨⟨⟨l.fresh, l.even, a.1.2.2⟩, a.2⟩, .none⟩, fun i h => (K.code ..).trans (l.bytes i h)⟩⟩ }

/-- Code that starts at a place in the text where code can start. -/
theorem _root_.LeanLean.Target.Has.of {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {code : List Byte} {k : Nat} (sits : Sits T.text code k) (even : C.even ∣ k) :
    T.Has code (T.base + BitVec.ofNat 64 k) where
  there := let ⟨u, v, e, l⟩ := sits; ⟨u, v, e, by rw [l]⟩
  can back s h := by
    obtain ⟨⟨⟨-, -, b⟩, e⟩, l⟩ := K.called.1 h
    exact K.called.2 ⟨⟨⟨fun a ha => l.fresh a (sits.row ha), Chip.even_add l.even even, b⟩, e⟩, l⟩

theorem _root_.LeanLean.Target.Has.sits {T : Target 64} {code : List Byte} {a : Word} (h : T.Has code a) : ∃ k, a = T.base + BitVec.ofNat 64 k ∧ Sits T.text code k :=
  let ⟨u, v, e, l⟩ := h.there; ⟨_, l, u, v, e, rfl⟩

/-- With more stack than it needs, it works too. -/
theorem _root_.LeanLean.Comes.more {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {n m : Nat} (h : Comes T code x y n)
    (le : n ≤ m) (small : m < 2 ^ 31) : Comes T code x y m where
  works := by
    refine ⟨fun place back s e o => ?_, h.works.yours, h.works.over⟩
    have wide (a : Word) (h : T.Free x s.1 n a) : T.Free x s.1 m a := by
      refine h.imp_left fun h => ?_
      rw [K.stack, row_depth (Nat.le_refl _) (by omega)] at h ⊢; omega
    obtain ⟨t, p, home, holds, rest, kept⟩ := h.works.runs place back s ⟨e.loaded, e.begins, e.argument, e.called, e.apart, fun a h => e.room a (wide a h), fun _ _ => K.there .., K.enough ..⟩ o
    exact ⟨t, p.mono (fun _ => id) (fun a h => h.imp id (wide a)) fun _ => .inr, home, holds, fun a h h' => rest a h fun k => h' (wide a k), kept⟩
  fits := h.fits
  small := small
  whole := h.whole

/-! For a function that calls another one, and knows which. -/

theorem Answers.of_plain {T : Target bits} {base : Address bits} {text : List Byte} (none_ : T.text = []) {code : Entry} {far : Prop} {args : List Word} {got second info : Got bits} {kept : Nat}
    {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) (r : ComesFrom T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers (T.with base text) code far args got second info kept :=
  .of_works x y (far := far) ⟨fun place back s e _ => (r.works.with none_).runs place back s e nofun, r.works.yours, r.works.over⟩ words answer more gave lent back

/-- The same for one that somebody proved by itself. All of it comes after the caller. -/
theorem Answers.of_alone {T : Target bits} {base : Address bits} {text : List Byte} (none_ : T.text = []) {code : List Byte} {args : List Word} {got second info : Got bits} {kept : Nat}
    {α β : Type} [Passed α bits] [Passed β bits] (x : α) (y : β) (r : Returns T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers (T.with base text) code (true = true) args got second info kept :=
  .of_works x y (far := true = true) ⟨fun place back s e out => ((Works.of_returns r).with none_).runs place back s e fun _ => out rfl, r.yours, r.over⟩ words answer more gave lent back

/-- For code with a claim that says that others may call it from anywhere. -/
theorem Answers.of_comes {T : Target bits} {code : List Byte} {args : List Word} {got second info : Got bits} {kept : Nat} {α β : Type} [Passed α bits] [Passed β bits]
    (x : α) (y : β) (r : Comes T code x y info.stack) (words : args = Passed.words bits x) (answer : 1 ≤ kept → (Passed.words bits y)[0]? = some got.value.full)
    (more : 2 ≤ kept → (Passed.words bits y)[1]? = some second.value.full) (gave : Passed.memory x = info.gave) (lent : Passed.lent x = info.lent)
    (back : Passed.memory y = info.back) : Answers T code (true = true) args got second info kept :=
  .of_works x y (far := true = true) ⟨fun place back s e _ => r.works.runs place back s e nofun, r.works.yours, r.works.over⟩ words answer more gave lent back

/-! ## From one function to another

A function that calls another one through its address doesn't go there with a call. It puts everything where it has to be and jumps, and the other function goes back to the first one's caller. -/

/-- **English:** if some code gets from its start to the start of `code`, and nothing that a function counts on is different there, then it does what `code` does. -/
theorem Works.jump {C : Chip} {R : Calls C} {T : Target 64} (K : Speaks C R T) {α β : Type} [Passed α] [Passed β] {way code : List Byte} {a : Word} {x : α} {y : β} {n : Nat} (has : T.Has code a)
    (w : Works T code x y n False)
    (go : ∀ place back s, Enters T way place back x s n → ∃ c : C.Core, Path T (Zone T place way.length) (fun a => (Passed.memory x).Has a ∨ T.Free x s.1 n a)
        (fun a => row place way.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) s (K.set s.1 c, s.2) ∧ C.pc c = a ∧ C.sp c = C.sp (K.get s.1) ∧ (∀ i < R.args, C.r c (R.argument i) = C.r (K.get s.1) (R.argument i)) ∧
        (∀ q ∈ C.theirs, C.r c q = C.r (K.get s.1) q)) : Works T way x y n False where
  runs place back s e _ := by
    obtain ⟨c, p, pc, sp, args, theirs⟩ := go place back s e
    obtain ⟨k, at_, sits⟩ := has.sits
    have called := K.called.1 e.called
    obtain ⟨⟨⟨-, -, b⟩, es, rd⟩, l⟩ := called
    have slip (a) : T.slip (K.set s.1 c) a ↔ T.slip s.1 a := by rw [K.slip, K.slip, K.get_set, sp]
    have stack (a) : T.Free x (K.set s.1 c) n a ↔ T.Free x s.1 n a := K.free_same (by rw [K.get_set, sp])
    have own (b) (h : row a code.length b) : T.Runs b := sits.row (at_ ▸ h)
    have lent (b) (h : T.Runs b) : T.slip s.1 b := (K.slip ..).2 (.inr h)
    have b' : R.Back (K.get (K.set s.1 c)) s.2 back := R.back_same (fun q hq => by rw [K.get_set]; exact theirs q (R.link_theirs q hq)) (by rw [K.get_set, sp]) (fun _ _ => rfl) b
    have l' : Loaded C T.text T.base (K.get (K.set s.1 c)) s.2 := by
      refine l.along K (lent := T.slip s.1) ⟨lent, fun b h h' => ?_⟩ p fun _ _ => rfl
      exact h.elim (fun h => (e.apart b h).2.2 (lent b h')) fun h => (e.room b h).2.2.1 (lent b h')
    have can : T.called code a back (K.set s.1 c, s.2) := has.can back _ <| K.called.2 ⟨⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), l'.even, b'⟩, by rw [K.get_set, sp]; exact es, K.ready_set _ rd⟩, l'⟩
    have enters : Enters T code a back x (K.set s.1 c, s.2) n := by
      refine ⟨fun i (h : i < code.length) => ?_, by rw [K.pc, K.get_set]; exact pc.trans (BitVec.add_zero _).symm, ⟨fun i h => ?_, e.argument.2, e.argument.3⟩, can, fun b h => ?_, fun b h => ?_, fun _ _ => K.there .., K.enough ..⟩
      · rw [K.code, ← sits.get i h, ← l.bytes _ (by have := sits.long; omega), at_, BitVec.add_assoc, ← BitVec.ofNat_add]
      · have := e.argument.1 i h
        by_cases few : i < R.args
        · rw [K.number_reg few] at this ⊢
          rw [K.get_set, args i few]; exact this
        · rw [K.number_mem (by omega)] at this ⊢
          rw [K.get_set, sp]; exact this
      · have := e.apart b h
        exact ⟨fun h => this.2.2 (lent b (own b (K.row.1 h))), this.2.1, fun h => this.2.2 ((slip b).1 h)⟩
      · have := e.room b ((stack b).1 h)
        exact ⟨fun h => this.2.2.1 (lent b (own b (K.row.1 h))), this.2.1, fun h => this.2.2.1 ((slip b).1 h), this.2.2.2⟩
    obtain ⟨t, q, home, holds, rest, kept⟩ := w.runs a back _ enters nofun
    rw [K.takes] at q ⊢
    refine ⟨t, p.trans (q.mono (fun b h => .inr (h.elim (own b) id)) (fun b h => h.imp id (stack b).1) fun b h => .inr ?_), home, holds, fun b h h' => rest b h fun h => h' ((stack b).1 h), ?_⟩
    · exact h.elim (fun h => .inr (.inr (lent b (own b h)))) fun h => .inr (h.imp id (slip b).1)
    · have := K.kept.1 kept
      rw [K.get_set, sp] at this
      exact K.kept.2 ⟨⟨this.1.1, fun q hq => (this.1.2 q hq).trans (theirs q (K.keeps_theirs q hq))⟩, this.2⟩
  yours := w.yours
  over := w.over

end Compile

/-! ## Making a function, and calling one -/

variable {T : Target 64} {C : Counts L} {α β : Type} [MadeOf α] [MadeOf β] {f : α → β}

theorem Lib.stays (lib : Lib T C) (f : α → β) : Stays L (lib.Stands f) where
  grow h := fun ⟨i, a, ps, code, is, r⟩ => ⟨i, a, ps, code, is.grow h, r⟩
  keep once h c real := fun ⟨i, a, ps, code, is, r⟩ l => ⟨i, a, ps, code, is.keep once h c real l, r⟩

variable [lib : Lib T C] {desk w v spare : Word} {R others : List Holder} {P : Pool 64} {x : α}

/-- What a word for a function comes with. -/
structure Lib.Has (lib : Lib T C) (f : α → β) (w : Word) (i : Nat) (a : Word) (ps : List (Part Made)) (code : List Byte) : Prop where
  small : L.nat.of a.toNat < 2 ^ 64
  there : lib.on.Has code a
  keeps : ∀ (desk : Word) (x : α) (v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .note spare :: others) →
      ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f x)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room f x spare) r ∧ ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- **Whoever has a function has a cell.** -/
theorem Fine.opened {c : Piece 64} (h : Fine C desk c (.value w (made f) :: R)) : ∃ i a ps code, lib.Has f w i a ps code ∧ Fine C desk c (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: R) := by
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
theorem Fine.closed {c : Piece 64} {i : Nat} {a : Word} {ps : List (Part Made)} {code : List Byte} (h : Fine C desk c (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: R)) (has : lib.Has f w i a ps code) :
    Fine C desk c (.value w (made f) :: R) := by
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  refine ⟨M, free, lo, hi, g, r, fun x n k => ?_⟩
  rcases List.mem_cons.1 k with e | k
  · cases e; exact .fn (v w _ (.head _)) (lib.stays f) ⟨i, a, ps, code, v w _ (.head _), has.small, has.there, has.keeps⟩
  · exact v x n (.tail _ k)

/-- What a call of a function that's only known as a word comes to. -/
structure Lib.Reply (lib : Lib T C) (f : α → β) (desk w v spare : Word) (P : Pool 64) (x : α) (others : List Holder) (r : Word × Pool 64) : Prop where
  code  : ∃ i a ps code, L.nat.of a.toNat < 2 ^ 64 ∧ lib.on.Has code a ∧ Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: .value v (made x) :: .note spare :: others) ∧ Comes lib.on code (desk, w, v, P) r spare.toNat
  gives : Gives C desk (made (f x)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room f x spare) r
  keeps : ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

theorem Lib.reply (enough : Enough spare) (h : Fine C desk P.bytes.out (.value w (made f) :: .value v (made x) :: .note spare :: others)) : ∃ r, lib.Reply f desk w v spare P x others r := by
  obtain ⟨i, a, ps, code, has, fine⟩ := h.opened
  obtain ⟨r, comes, gives, keeps⟩ := has.keeps desk x v spare others P enough fine
  exact ⟨r, ⟨i, a, ps, code, has.small, has.there, fine, comes⟩, gives, keeps⟩

/-- **Call a function that somebody handed over.** For x86-64 the code is `X86.handed`, and for Arm it's `Arm.handed`. -/
noncomputable def Lib.call (lib : Lib T C) (desk w v spare : Word) (f : Erased (α → β)) (x : Erased α) (others : Erased (List Holder)) (P : Pool 64) (enough : Enough spare)
    (h : Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare :: others.out)) :
    {r : Word × Pool 64 // Gives C desk (made (f.out x.out)) (.note spare :: still C others.out spare.toNat) (P.bytes.out.left desk) (lib.room f.out x.out spare) r} :=
  ⟨(Lib.reply enough h).choose, (Lib.reply enough h).choose_spec.gives⟩

/-! ## The code for that -/

/-- The first link of a cell, if that's a number that fits in it. -/
theorem Fine.first {c : Piece 64} {i n : Nat} {ps : List (Part Made)} (h : Fine C desk c (.value w (.cell i (.linked (.nat n) :: ps)) :: R)) (small : L.nat.of n < 2 ^ 64) :
    Can c w C.linkAt ∧ c.num (w.toNat + C.linkAt) = BitVec.ofNat 64 (L.nat.of n) := by
  have mem : (L.partAt ((Part.linked (Made.nat n) :: ps).map Part.kind) 0, Made.nat n) ∈ (Made.cell i (.linked (.nat n) :: ps)).slots L := .head _
  have at_ := h.can_slot (.head _) _ mem
  obtain ⟨M, free, lo, hi, g, r, v⟩ := h
  have is := v w _ (.head _)
  have : ∃ o ∈ M, o.at_ = w := by cases is with | cell o m _ e => exact ⟨o, m, e⟩
  obtain ⟨o, hm, rfl⟩ := this
  have k := g.slots r hm is rfl
  have e := k.2.2.2.1 0 (Nat.zero_lt_succ _)
  have e : L.partAt ((Part.linked (Made.nat n) :: ps).map Part.kind) 0 = C.linkAt := e
  have is := (k.2.2.2.2 _ mem).2.2
  simp only [e] at at_ is
  cases is with
  | nat _ word => exact ⟨at_, word⟩
  | big _ _ _ _ _ _ _ none_ => omega

namespace Compile

/-- What a chip has to know to call a function that's only known as a word: some instructions that get the address, and one that jumps there.

**English:** whatever is in the core, if the eight boxes at `linkAt` after its second argument say 2ˢ · a + p, then it ends up at a. It looks only at those boxes, writes nothing, and changes no register that counts. -/
structure Jumps (C : Chip) (R : Calls C) (N : InWord) (linkAt : Nat) (is : List C.Instr) (jump : C.Instr) : Prop where
  goes  : ∀ s, C.Goes s is
  looks : ∀ (c : C.Core) m b, C.Looks (c, m) is b → row (C.r c (R.argument 1) + BitVec.ofNat 64 linkAt) 8 b
  stores : ∀ s b, ¬ C.Stores s is b
  able  : ∀ s, C.able (C.run s is).1 jump
  still : ∀ c b, ¬ C.loads c jump b ∧ ¬ C.stores c jump b
  there : ∀ (c : C.Core) m a, N.of a.toNat < 2 ^ 64 → wordAt m (C.r c (R.argument 1) + BitVec.ofNat 64 linkAt) = BitVec.ofNat 64 (N.of a.toNat) →
    C.pc (C.exec (C.run (c, m) is).1 m jump).1 = a
  same  : ∀ c m, C.sp (C.exec (C.run (c, m) is).1 m jump).1 = C.sp c ∧ (∀ i < R.args, C.r (C.exec (C.run (c, m) is).1 m jump).1 (R.argument i) = C.r c (R.argument i)) ∧
    ∀ q ∈ C.theirs, C.r (C.exec (C.run (c, m) is).1 m jump).1 q = C.r c q
  room  : 4 ≤ R.args

variable {H : Chip} {A : Calls H}

/-- **These instructions do what the code does whose address is in the cell.** It's the same for every kind of promise that comes with a word. -/
theorem Jumps.there_too (K : Speaks H A lib.on) {is : List H.Instr} {jump : H.Instr} (J : Jumps H A L.nat C.linkAt is jump) {i n : Nat} {a : Word} {ps : List (Part Made)} {code : List Byte} {γ : Type} [Passed γ 64] {r : γ}
    (small : L.nat.of a.toNat < 2 ^ 64) (has : lib.on.Has code a) (fine : LeanLean.Fine C desk P.bytes.out (.value w (.cell i (.linked (.nat a.toNat) :: ps)) :: R)) (w' : Works lib.on code (desk, w, v, P) r n False) :
    Works lib.on (H.assemble (is ++ [jump])) (desk, w, v, P) r n False := by
  obtain ⟨can, num⟩ := fine.first small
  refine w'.jump K has fun place back s e => ?_
  obtain ⟨⟨⟨fresh, even, -⟩, -⟩, -⟩ := K.called.1 e.called
  have loaded : Loaded H _ place (K.get s.1) s.2 := ⟨fun k hk => (K.code ..).symm.trans (e.loaded k hk), fresh, even⟩
  have apart : ∀ b, ((Passed.memory (desk, w, v, P) : Piece 64).Has b ∨ lib.on.Free (desk, w, v, P) s.1 n b) → ¬ row place (H.assemble (is ++ [jump])).length b :=
    fun b h => h.elim (fun h => mt K.row.2 (e.apart b h).1) fun h => mt K.row.2 (e.room b h).1
  have room : Room (H.assemble (is ++ [jump])) place (fun b => (Passed.memory (desk, w, v, P) : Piece 64).Has b ∨ lib.on.Free (desk, w, v, P) s.1 n b)
      (fun b => row place (H.assemble (is ++ [jump])).length b ∨ Passed.Lends (desk, w, v, P) b ∨ lib.on.slip s.1 b) := ⟨fun _ => .inl, apart⟩
  have w1 : H.r (K.get s.1) (A.argument 1) = w := by
    have := e.argument.1 1 (by show 1 < 3; decide)
    rw [K.number_reg (Nat.lt_of_lt_of_le (by decide) J.room)] at this
    exact Option.some.inj this
  have at_ : w + BitVec.ofNat 64 C.linkAt = BitVec.ofNat 64 (w.toNat + C.linkAt) := by have := can.at_; rwa [BitVec.setWidth_eq] at this
  have mine (b : Word) (h : row (w + BitVec.ofNat 64 C.linkAt) 8 b) : (Passed.memory (desk, w, v, P) : Piece 64).Has b := by
    have := can.row b (by rw [BitVec.setWidth_eq]; exact h)
    exact none_first.2 (none_first.2 (none_first.2 this))
  have says : wordAt s.2 (H.r (K.get s.1) (A.argument 1) + BitVec.ofNat 64 C.linkAt) = BitVec.ofNat 64 (L.nat.of a.toNat) := by
    rw [w1, ← num, at_]
    refine wordAt_is fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := of_row hb
    rw [← BitVec.ofNat_add, show (BitVec.ofNat 64 (w.toNat + C.linkAt + k) - BitVec.ofNat 64 (w.toNat + C.linkAt)).toNat = k by
      rw [BitVec.ofNat_add]; exact Address.from_start _ (by omega)]
    refine e.argument.2 _ _ ?_
    have byte := Piece.num_byte can.room can.has hk
    show (Piece.empty.join (Piece.empty.join (Piece.empty.join (Piece.empty.join P.bytes.out)))) _ = _
    simpa [Piece.join, Piece.empty] using byte
  obtain ⟨sits, sits'⟩ := Sits.split (a := H.assemble is) (b := H.bytes jump) (off := 0) (whole := H.assemble (is ++ [jump])) ⟨[], [], by simp [Chip.assemble], rfl⟩
  have pc : H.pc (K.get s.1) = place := by rw [← K.pc]; exact e.begins.trans (BitVec.add_zero _)
  obtain ⟨p₁, l₁⟩ := go_on K room (c := s.1) (m := s.2) (J.goes _) sits (Nat.dvd_zero _) loaded (by rw [pc]; exact (BitVec.add_zero _).symm)
    (fun b hb => .inl (.inl (mine b (w1 ▸ J.looks _ _ b hb)))) fun b hb => (J.stores _ b hb).elim
  have mem : (H.run (K.get s.1, s.2) is).2 = s.2 := funext fun b => Chip.run_other (J.stores _ b)
  have pc₁ : H.pc (H.run (K.get s.1, s.2) is).1 = place + BitVec.ofNat 64 (0 + (H.assemble is).length) := by rw [Chip.run_pc (J.goes _), pc, Nat.zero_add]
  obtain ⟨p₂, -⟩ := one_of K room (c := K.set s.1 (H.run (K.get s.1, s.2) is).1) (m := (H.run (K.get s.1, s.2) is).2) (i := jump) sits' (Nat.dvd_add (Nat.dvd_zero _) (Chip.assemble_even _))
    (by rw [K.get_set]; exact l₁) (by rw [K.get_set]; exact pc₁) (by rw [K.get_set]; exact J.able _) (fun b hb => ((J.still _ b).1 hb).elim) fun b hb => ((J.still _ b).2 hb).elim
  rw [K.get_set, K.set_set, mem] at p₂
  rw [mem] at p₁
  have mem₂ : (H.exec (H.run (K.get s.1, s.2) is).1 s.2 jump).2 = s.2 := funext fun b => H.exec_other (J.still _ b).2
  rw [mem₂] at p₂
  exact ⟨_, p₁.trans p₂, J.there _ _ _ small says, J.same _ _⟩

/-- **A call of a function that somebody handed over is right.** -/
theorem Jumps.right (K : Speaks H A lib.on) {is : List H.Instr} {jump : H.Instr} (J : Jumps H A L.nat C.linkAt is jump) {f : Erased (α → β)} {x : Erased α} {others : Erased (List Holder)} (enough : Enough spare)
    (h : LeanLean.Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare :: others.out)) :
    Works lib.on (H.assemble (is ++ [jump])) (desk, w, v, P) (lib.call desk w v spare f x others P enough h) spare.toNat False := by
  obtain ⟨⟨i, a, ps, code, small, has, fine, comes⟩, gives, keeps⟩ := (Lib.reply enough h).choose_spec
  exact J.there_too K small has fine ⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := comes.works.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, comes.works.yours, comes.works.over⟩

end Compile

/-! ## The same for the compiler

`f x` for a function `f` that isn't known until the program runs is `applied f ⟨x⟩` to the compiler. That's a function like any other, and here is the second one for it, with the pool in its hands. -/

/-- A value that's in a word, or that has a word leading to it. For a number in a register, that's something else. -/
structure Held (α : Type u) where
  get : α

instance {α : Type u} [MadeOf α] : MadeOf (Held α) where made x := made x.get

/-- **Math:** applied(f, x) = f(x) -/
@[noinline] def applied {α β : Type} (f : α → β) (x : Held α) : β := f x.get

theorem spare_small {m s : Nat} (own : m < 2 ^ 31) (small : s < 2 ^ 31) : max m s < 2 ^ 31 := Nat.max_lt.2 ⟨own, small⟩

theorem spend_toNat {h : 1280 ≤ spare.toNat} : (spend spare h).toNat = spare.toNat - 256 := by
  rw [spend, BitVec.toNat_sub_of_le (BitVec.le_def.2 (Nat.le_trans (by decide) h))]; rfl

/-- The function's own part of the stack is also enough for what it holds. -/
theorem spend_few {h : 1280 ≤ spare.toNat} {c : Nat} (mine : c ≤ 256) : (spend spare h).toNat + 1024 + c ≤ spare.toNat + 1024 := by rw [spend_toNat]; omega

theorem spend_enough (h : 1280 ≤ spare.toNat) (small : spare.toNat < 2 ^ 31) : Enough (spend spare h) := by
  constructor <;> rw [spend_toNat] <;> omega

/-- Less to spare is less in all. -/
theorem spend_less {h : 1280 ≤ spare.toNat} {m : Nat} : max m (spend spare h).toNat ≤ max m spare.toNat := by rw [spend_toNat]; omega

/-- What the caller needs and what the other one gets go into what there was. -/
theorem spend_le {h : 1280 ≤ spare.toNat} {c m : Nat} (mine : c ≤ 256) (least : c + m ≤ 1280) : c + max m (spend spare h).toNat ≤ spare.toNat := by rw [spend_toNat]; omega
theorem spend_le' {h : 1280 ≤ spare.toNat} {c : Nat} (mine : c ≤ 256) : c + (spend spare h).toNat ≤ spare.toNat := by rw [spend_toNat]; omega

/-! ### Making a new one

`fun x => x + k` is an ordinary cell too: the address of its code, and what it remembers, here `k`. The code gets that cell and the argument. -/

/-- **Math:** closure(f, c) = (x ↦ f(c, x))

**English:** `f` is the function with everything that it remembers as an argument, and `c` is that together with the address of the code. -/
def closure {E α β : Type} (f : Nat × E → Held α → β) (c : Nat × E) : α → β := fun x => f c ⟨x⟩

/-- **The code for a new function is there, and it's right, whatever it remembers.**

**Math:** there's `code` at a in the text, a as a number fits in a word, and for all e, x, w, v, every s with 1024 ≤ s < 2³¹ and every pool P where w stands for (a, e), v for x, and the note says s, there's an r with
Comes(code, (desk, w, v, P), r, s) and Gives(desk, f((a, e), x), note(s) :: still(others, s), left(P), room(closure(f, (a, e)), x, s), r) -/
structure Lib.Kept {T : Target 64} {C : Counts L} (lib : Lib T C) {E α β : Type} [MadeOf E] [MadeOf α] [MadeOf β] (code : List Byte) (f : Nat × E → Held α → β) (a : Word) : Prop where
  there : lib.on.Has code a
  small : L.nat.of a.toNat < 2 ^ 64
  keeps : ∀ (e : E) (desk : Word) (x : α) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .note spare :: others) →
    ∃ r : Word × Pool 64, Comes lib.on code (desk, w, v, P) r spare.toNat ∧ Gives C desk (made (f (a.toNat, e) ⟨x⟩)) (.note spare :: still C others spare.toNat) (P.bytes.out.left desk) (lib.room (closure f (a.toNat, e)) x spare) r ∧
      ∀ a, P.bytes.out.Has a → r.2.bytes.out.Has a

/-- **Math:** if the code at a gives f(e, x) for every e and x, then a cell with a and e stands for the function that takes x to f(e, x)

**English:** to make a new function like `fun x => x + k` while the program runs, the code makes an ordinary cell: the address of some code, and what the function remembers. That cell stands for the
new function.

**Goal:** Lean's source makes functions while it runs, nearly everywhere: each `fun x => …` that uses something from outside is one. This says that a small cell is all it takes.

**If:**
- `k`: the code at the address `a` is right, whatever the cell remembers.
- `h`: the pool is in order, and `w` is a cell with that address and with `e`.

**Proof:** a pool that's in order, with that cell in it. And a proof about the code at that address: called with any cell like this one and any `x`, it gives the right answer. `compile_def` makes that
proof for each new function in your code.
- `Lib.Stands`: say what it takes to stand for a function.
  Why: the word has to lead to a cell that starts with an address, there has to be code at that address, and that code has to give `f x` for every `x` when it gets the cell too.
- `Lib.Kept`: the address is there, the code is too, and it gives the right answer for this cell.
  Why: the first part of the cell is the address. That the code really is there is a condition in the claim, and whoever puts the program together shows it. The proof about the code is for all cells
  of this kind, whatever they remember. This cell remembers some `k`, so with that one, the code gives what the new function gives.
- `end`, `Fine.closed`: so the word stands for the new function.
  Why: not one byte changed. We only know more about this cell now, and everybody else still has what they had.

From here on it's a value like any other. You can put it in a list, share it, let go of it, and call it like any function that somebody hands you. -/
theorem Fine.closing {E : Type} [MadeOf E] {code : List Byte} {f : Nat × E → Held α → β} {a : Word} (k : lib.Kept code f a) {c : Piece 64} {e : E} (h : Fine C desk c (.value w (made (a.toNat, e)) :: R)) :
    Fine C desk c (.value w (made (closure f (a.toNat, e))) :: R) :=
  h.closed (f := closure f (a.toNat, e)) (i := 0) (a := a) (ps := [.linked (made e)]) (code := code) ⟨k.small, k.there, fun desk x v spare others P enough h => k.keeps e desk x w v spare others P enough h⟩

theorem at_most {a b : Nat} (h : a ≤ b) : max a b ≤ b := by omega
theorem its_own (a : Word) : (BitVec.ofNat 64 a.toNat) = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The address, as a word that isn't one of a cell. -/
theorem address_word (i : InWord) (a : Word) : (a <<< i.shift) + BitVec.ofNat 64 i.plus = BitVec.ofNat 64 (i.of a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, InWord.of, Nat.shiftLeft_eq]
  rw [Nat.mul_comm a.toNat, ← Nat.add_mod]

/-- A function finds its own address in its cell. -/
theorem Fine.home {E : Type} [MadeOf E] {c : Nat × E} {p : Piece 64} (h : Fine C desk p (.value w (made c) :: R)) (small : L.nat.of c.1 < 2 ^ 64) : Can p w C.linkAt ∧ p.num (w.toNat + C.linkAt) >>> L.nat.shift = BitVec.ofNat 64 c.1 := by
  obtain ⟨n, e⟩ := c
  obtain ⟨can, num⟩ := Fine.first (i := 0) (n := n) (ps := [.linked (made e)]) h small
  exact ⟨can, by rw [num]; exact L.nat.back small⟩

theorem Gives.more {y : Made} {R : List Holder} {l b m n : Nat} {r : Word × Pool 64} (h : Gives C desk y R l m r) (le : b + m ≤ l + n) : Gives C desk y R b n r where
  found z := ⟨(h.found z).1, by have := (h.found z).2; omega⟩
  none z := ⟨(h.none z).1, by have := (h.none z).2; omega⟩

/-! Before such a call, the caller takes what it needs for itself off the note, and afterwards it puts that back. -/

/-- What to call it with. -/
theorem Renoted.takes {P P' : Pool 64} (h : Renoted C desk (· - 256) P P') (k : 1280 ≤ spare.toNat) (A B R : List Holder) (fine : Fine C desk P.bytes.out (A ++ (B ++ .note spare :: R))) :
    Fine C desk P'.bytes.out (A ++ .note (spend spare k) :: (B ++ R)) := by
  rw [← List.append_assoc] at fine
  refine (h.fine fine).perm ?_
  rw [List.append_assoc]
  exact .append_left _ List.perm_middle

/-- The note is still there afterwards. -/
theorem Gives.note_there {y : Made} {s : Word} {l n : Nat} {r : Word × Pool 64} (h : Gives C desk y (.note s :: R) l n r) : ∃ A s B, Fine C desk r.2.bytes.out (A ++ .note s :: B) :=
  if z : r.1 = 0 then ⟨[], s, R, (h.none z).1⟩ else ⟨[.value r.1 y], s, R, (h.found z).1⟩

/-- What came back, once the note is as it was. -/
theorem Gives.restored {y : Made} {k : 1280 ≤ spare.toNat} {n : Nat} {P P₁ P₂ P₃ : Pool 64} {w : Word} (B R : List Holder) (h : Gives C desk y (.note (spend spare k) :: (B ++ R)) (P₁.bytes.out.left desk) n (w, P₂))
    (h₁ : Renoted C desk (· - 256) P P₁) (h₃ : Renoted C desk (· + 256) P₂ P₃) : Gives C desk y (B ++ .note spare :: R) (P.bytes.out.left desk) n (w, P₃) := by
  have same : spend spare k + 256 = spare := BitVec.sub_add_cancel ..
  rw [← h₁.left]
  constructor <;> intro z
  · obtain ⟨a, b⟩ := h.found z
    have a := h₃.fine (A := [.value w y]) a
    rw [same] at a
    exact ⟨a.perm (.cons _ List.perm_middle.symm), by rw [h₃.left]; exact b⟩
  · obtain ⟨a, b⟩ := h.none z
    have a := h₃.fine (A := []) a
    rw [same] at a
    exact ⟨a.perm List.perm_middle.symm, b⟩

/-- `applied`, the way the compiler wants it. -/
noncomputable def Lib.calling (lib : Lib T C) (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64)
    (h : (Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧
      b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few C R.out (spare.out.toNat + 1024)) :
    {r : Word × Pool 64 // Gives C desk y.out (.note spare.out :: R.out) b.out n.out r} :=
  let r := lib.call desk w v spare.out f (.mk x.out.get) R P h.1.2.2.2 (by rw [Erased.out_mk]; exact h.1.1)
  ⟨r.1, by
    have same : ∀ z R', z = x.out.get → R' = R.out → Gives C desk (made (f.out z)) (.note spare.out :: R') (P.bytes.out.left desk) (lib.room f.out z spare.out) r.1 → Gives C desk y.out (.note spare.out :: R.out) b.out n.out r.1 := by
      rintro _ _ rfl rfl k; rw [h.1.2.1]; exact k.more h.1.2.2.1
    exact same _ _ (Erased.out_mk _) (h.2.still_all (Nat.le_refl _)) r.2⟩

theorem Compile.Jumps.calling {H : Compile.Chip} {A : Compile.Calls H} (K : Compile.Speaks H A lib.on) {is : List H.Instr} {jump : H.Instr} (J : Compile.Jumps H A L.nat C.linkAt is jump)
    (few : 4 ≤ lib.on.argument.length) (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64)
    (h : (LeanLean.Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧
      b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few C R.out (spare.out.toNat + 1024)) :
    Comes lib.on (H.assemble (is ++ [jump])) (desk, w, v, P) (lib.calling desk f w x v spare y R b n P h) spare.out.toNat := by
  have fine : LeanLean.Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made (Erased.mk x.out.get).out) :: .note spare.out :: R.out) := by rw [Erased.out_mk]; exact h.1.1
  obtain ⟨⟨i, a, ps, code, -, has, -, comes⟩, -, -⟩ := (Lib.reply h.1.2.2.2 fine).choose_spec
  have w := J.right K h.1.2.2.2 fine
  exact ⟨⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := w.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, w.yours, w.over⟩, .inl (Nat.le_trans (show 3 ≤ 4 by decide) few), comes.small, comes.whole⟩

theorem Lib.calling_keeps (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64)
    (h : (Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧
      b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few C R.out (spare.out.toNat + 1024)) :
    Compile.Keeps 64 (desk, w, v, P) (lib.calling desk f w x v spare y R b n P h) := by
  have fine : Fine C desk P.bytes.out (.value w (made f.out) :: .value v (made (Erased.mk x.out.get).out) :: .note spare.out :: R.out) := by rw [Erased.out_mk]; exact h.1.1
  have k := (Lib.reply h.1.2.2.2 fine).choose_spec.keeps
  intro a ha
  have ha : P.bytes.out.Has a := none_first.1 (none_first.1 (none_first.1 ha))
  exact none_first.2 (k a ha)

theorem note_out (s : Word) (R : List Holder) : Holder.note (Erased.mk s).out :: (Erased.mk R).out = .note s :: R := by rw [Erased.out_mk, Erased.out_mk]

theorem MakesAnywhere.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {v : β} {others : List Holder} {P : Pool 64} {room : Nat} {stack : Nat} {R : List Holder} (is : R = still C others stack)
    (y : {r : Word × Pool 64 // Gives C desk (Erased.mk (made v)).out R (Erased.mk (P.bytes.out.left desk)).out (Erased.mk room).out r})
    (h : Comes T code x y stack) (keeps : Compile.Keeps 64 x y) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : MakesAnywhere T code C desk x v others P room stack := by
  refine ⟨y.1, ⟨⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := h.works.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, h.works.yours, h.works.over⟩, h.fits, h.small, h.whole⟩, ?_, fun a ha => ?_⟩
  · have := y.2; simp only [Erased.out_mk] at this; exact is ▸ this
  · have k : (Piece.empty.join y.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k

theorem MakesOnAnywhere.of {T : Target 64} {code : List Byte} {α β : Type} [Passed α 64] [MadeOf β] {desk : Word} {x : α} {y : β} {S' : Store} {σ γ : Type} {t : Doing σ γ} {S : Store} {others : List Holder} {P : Pool} {room stack : Nat} {R : List Holder} (is : R = still C others stack)
    (r : {r : Word × Pool // GivesOn C desk (made (Erased.mk (⟨y, S', t.Stops S⟩ : Doing.Aim β)).out.answer) (Erased.mk (⟨y, S', t.Stops S⟩ : Doing.Aim β)).out.store.made (Erased.mk (⟨y, S', t.Stops S⟩ : Doing.Aim β)).out.may
      R (Erased.mk (P.bytes.out.left desk)).out (Erased.mk room).out r})
    (h : Comes T code x r stack) (keeps : Compile.Keeps 64 x r) (all : ∀ a, P.bytes.out.Has a → (Passed.memory x : Piece 64).Has a) : MakesOnAnywhere T code C desk x y S' t S others P room stack := by
  refine ⟨r.1, ⟨⟨fun p b s e o => let ⟨t, q, y, z, u⟩ := h.works.runs p b s e o; ⟨t, q, y, ⟨z.1, z.2, z.3⟩, u⟩, h.works.yours, h.works.over⟩, h.fits, h.small, h.whole⟩, ?_, fun a ha => ?_⟩
  · have := r.2; simp only [Erased.out_mk] at this; exact is ▸ this
  · have k : (Piece.empty.join r.1.2.bytes.out).Has a := keeps a (all a ha); exact none_first.1 k

/-- With more room than there is, any answer will do that's right. -/
theorem Gives.anyway {y : Made} {R : List Holder} {m n : Nat} {P : Pool 64} {r : Word × Pool 64} (h : Gives C desk y R (P.bytes.out.left desk) m r) (le : min m (2 ^ 64) ≤ n) :
    Gives C desk y R (P.bytes.out.left desk) n r := by
  have lt : P.bytes.out.left desk < 2 ^ 64 := Piece.left_lt _ _
  exact ⟨fun z => ⟨(h.found z).1, by have := (h.found z).2; omega⟩, fun z => ⟨(h.none z).1, by have := (h.none z).2; omega⟩⟩

omit lib in
open Compile in
/-- If the claim for its code holds and the code is in the text, then it's kept. -/
theorem Lib.Kept.of {H : Chip} {R : Calls H} {lib : Lib T C} (K : Speaks H R T) (none_ : T.text = [] ∧ T.base = 0) {E : Type} [MadeOf E] {code : List Byte} {f : Nat × E → Held α → β} {a : Word} (there : lib.on.Has code a)
    (small : L.nat.of a.toNat < 2 ^ 64)
    (h : ∀ (e : E) (desk : Word) (x : α) (w v spare : Word) (others : List Holder) (P : Pool 64), Enough spare → Fine C desk P.bytes.out (.value w (made (a.toNat, e)) :: .value v (made x) :: .note spare :: others) →
      ∃ stack room, stack ≤ spare.toNat ∧ min room (2 ^ 64) ≤ lib.room (closure f (a.toNat, e)) x spare ∧
        MakesAnywhere lib.on code C desk (desk, w, v, P) (f (a.toNat, e) ⟨x⟩) (.note spare :: others) P room stack) : lib.Kept code f a where
  there := there
  small := small
  keeps e desk x w v spare others P enough fine :=
    let ⟨_, _, deep, room, r, comes, gives, keeps⟩ := h e desk x w v spare others P enough fine
    ⟨r, comes.more (K.with none_ lib.base lib.text) deep enough.small, (Gives.deeper (R := .note spare :: others) (gives.anyway room) deep), keeps⟩

end LeanLean
