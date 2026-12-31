import Tests.X86.Compiled
import Tests.Arm.Compiled

/-! ## The promise as it was when all the numbers of an argument had to be in registers, word for word

Now there can be more of them, and then the others are on the stack. For any argument that fits in registers, today's claim says the same as the one before, with nothing left out and nothing added. That goes for every kind of computer,
WebAssembly included. -/

namespace Tests.InRegisters
open LeanLean

variable {bits : Nat}

structure Call (T : Target bits) {α : Type} [Passed α bits] (code : List Byte) (place back : Address bits) (x : α) (s : T.chip.S) (stack : Nat := 0) : Prop where
  loaded   : ∀ i (h : i < code.length), T.code s (place + BitVec.ofNat bits i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ T.Takes place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back
  room     : ∀ a, T.stack s.1 stack a → ¬ T.Takes place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a ∧ ¬ (Passed.memory x).Has a
  there    : ∀ a, (Passed.memory x).Has a ∨ T.stack s.1 stack a ∨ Passed.Lends x a ∨ T.slip s.1 a → T.there s.1 a
  enough   : T.enough s.1 stack

structure Returns (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
      (fun a => T.Takes place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a : Address bits, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List (Piece bits)) = []
  fits : (Passed.words bits x).length ≤ T.argument.length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole bits x ∧ Passed.whole bits y
  accepted : T.accepts code (Passed.words bits x).length (Passed.words bits y).length

variable {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] {code : List Byte} {x : α} {y : β} {stack : Nat}

/-- They're where they were. -/
theorem handed (few : (Passed.words bits x).length ≤ T.argument.length) {s : T.chip.S} : Holds T.argument x s ↔ Handed x s := by
  have same (i : Nat) (h : i < (Passed.words bits x).length) : T.number s i = T.argument[i]?.map (· s.1) := by
    unfold Target.number
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h few)]; rfl
  exact ⟨fun ⟨a, b, c⟩ => ⟨fun i h => (same i h).trans (a i h), b, c⟩, fun ⟨a, b, c⟩ => ⟨fun i h => (same i h).symm.trans (a i h), b, c⟩⟩

/-- And a function may use the same boxes of the stack, and no others. -/
theorem free (few : (Passed.words bits x).length ≤ T.argument.length) {c : T.chip.Core} : T.Free x c stack = T.stack c stack := funext fun a => propext <| or_iff_left fun h => by
  unfold Target.Over at h
  cases e : T.more with
  | none => rw [e] at h; exact h
  | some start => rw [e, Nat.sub_eq_zero_of_le few] at h; exact Nat.not_lt_zero _ h

theorem call (few : (Passed.words bits x).length ≤ T.argument.length) {place back : Address bits} {s : T.chip.S} : Call T code place back x s stack ↔ LeanLean.Call T code place back x s stack :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, (handed few).1 c, d, e, f, by rw [free few]; exact g, by rw [free few]; exact h, i⟩,
    fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, (handed few).2 c, d, e, f, by rw [free few] at g; exact g, by rw [free few] at h; exact h, i⟩⟩

/-- **Math:** the last Returns(code, x, y, n) ⇔ Returns(code, x, y, n) and |words(x)| ≤ |argument|

**English:** nothing got weaker, and nothing got stronger. -/
theorem same : Returns T code x y stack ↔ LeanLean.Returns T code x y stack ∧ (Passed.words bits x).length ≤ T.argument.length := by
  constructor
  · rintro ⟨a, b, c, d, few, f, g, h, i⟩
    refine ⟨⟨fun p k s j => ?_, fun p k s j => ?_, c, d, .inl few, fun p k s j => f p k s ((call few).2 j), g, h, i⟩, few⟩
    · rw [free few]; exact a p k s ((call few).2 j)
    · rw [free few]; exact b p k s ((call few).2 j)
  · rintro ⟨⟨a, b, c, d, -, f, g, h, i⟩, few⟩
    refine ⟨fun p k s j => ?_, fun p k s j => ?_, c, d, few, fun p k s j => f p k s ((call few).1 j), g, h, i⟩
    · have := a p k s ((call few).1 j); rwa [free few] at this
    · have := b p k s ((call few).1 j); rwa [free few] at this

end Tests.InRegisters

/-! ## The promise as it was when functions had one argument, couldn't choose and couldn't call each other, word for word, only with other names.

- It said nothing about the stack, because no function got any.
- On x86-64 there were two registers for an argument, and not six. Here that's `few`.
- There was one piece of memory on loan at most, and not a list of them. Here that's `onLoan`.

Every claim of today about such a function still says all of that. It says one thing more: the core runs only the function's own bytes. -/

namespace Tests.Before
open LeanLean

/-- The one piece that's lent, or nothing. -/
def onLoan {α : Type} [Passed α] (x : α) : Piece := (Passed.lent x : List Piece).headD .empty

structure Holds {α : Type} [Passed α] {T : Target 64} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words 64 v).length), registers[i]?.map (· s.1) = some (Passed.words 64 v)[i]
  memory : (Passed.memory v).In s.2
  lent   : (onLoan v).In s.2

structure Call (T : Target 64) (few : Nat) {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : T.chip.S) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds (T.argument.take few) x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ (onLoan x).Has a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back

structure Returns (T : Target 64) (few : Nat) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) : Prop where
  answers : ∀ place back s, Call T few code place back x s →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧ (∀ a, ¬ (Passed.memory x).Has a → t.2 a = s.2 a) ∧
      T.kept s.1 t.1
  safe : ∀ place back s, Call T few code place back x s →
    ∃ own, Safe (T.until back) (Passed.memory x).Has (fun a => row place code.length a ∨ (onLoan x).Has a ∨ T.slip s.1 a) nothing
      (T.BackAt back) s own
  yours : ∀ a : Word, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : onLoan y = .empty
  fits : (Passed.words 64 x).length ≤ (T.argument.take few).length

/-- What's new: until it's back, the core is in the function's own bytes. -/
def Stays (T : Target 64) (few : Nat) {α : Type} [Passed α] (code : List Byte) (x : α) : Prop :=
  ∀ place back s, Call T few code place back x s → ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)

/-- A value from before: at most one thing in it is on loan, and nothing in it gets lost in a register. -/
structure Old {α : Type} [Passed α] (x : α) : Prop where
  one   : (Passed.lent x : List Piece).length ≤ 1
  whole : Passed.whole 64 x

theorem lends {α : Type} [Passed α] {x : α} (one : (Passed.lent x : List Piece).length ≤ 1) (a : Word) : (onLoan x).Has a ↔ Passed.Lends x a := by
  unfold onLoan Passed.Lends
  match (Passed.lent x : List Piece), one with
  | [], _ => exact ⟨fun h => (h rfl).elim, fun ⟨_, h, _⟩ => nomatch h⟩
  | [c], _ => exact ⟨fun h => ⟨c, .head _, h⟩, fun ⟨_, h, h'⟩ => by cases h with | head => exact h' | tail _ h => cases h⟩

theorem holds {α : Type} [Passed α] {T : Target 64} {registers more : List (T.chip.Core → Word)} {v : α} {s : T.chip.S} (one : (Passed.lent v : List Piece).length ≤ 1)
    (same : ∀ i < (Passed.words 64 v).length, registers[i]? = more[i]?) : Holds registers v s ↔ LeanLean.Holds more v s := by
  have loan : (onLoan v).In s.2 ↔ ∀ c ∈ (Passed.lent v : List Piece), c.In s.2 := by
    unfold onLoan
    match (Passed.lent v : List Piece), one with
    | [], _ => exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩
    | [c], _ =>
      refine ⟨fun h _ h' => ?_, fun h => h c (.head _)⟩
      cases h' with
      | head => exact h
      | tail _ h => cases h
  exact ⟨fun ⟨w, m, l⟩ => ⟨fun i h => same i h ▸ w i h, m, loan.1 l⟩, fun ⟨w, m, l⟩ => ⟨fun i h => same i h ▸ w i h, m, loan.2 l⟩⟩

/-- **English:** a computer like x86-64 and Arm: its code is in memory, every address has a box, nothing about calls is kept outside of memory, and it runs any code that it's given. -/
structure Plain (T : Target 64) : Prop where
  inMemory : T.elsewhere = none
  there    : ∀ c a, T.there c a
  enough   : ∀ c n, T.enough c n
  accepts  : ∀ code gets gives, T.accepts code gets gives

theorem linux : Plain X86.linux := ⟨rfl, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
theorem arm : Plain Arm.bare := ⟨rfl, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- **Math:** Returns(code, x, y, 0) ⇔ the old Returns(code, x, y), and pc stays in the code

**English:** nothing got weaker. -/
theorem same_as_before {T : Target 64} (plain : Plain T) (none_ : ∀ c a, ¬ T.stack c 0 a) (few : Nat) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β)
    (hx : Old x) (hy : (Passed.lent y : List Piece) = [] ∧ Passed.whole 64 y) (short : (Passed.words 64 x).length ≤ few) :
    InRegisters.Returns T code x y ↔ Returns T few code x y ∧ Stays T few code x := by
  have inMemory := plain.inMemory
  have takes := Compile.takes_in inMemory
  have call {place back s} : InRegisters.Call T code place back x s ↔ Call T few code place back x s := by
    have arg := holds (s := s) hx.one (registers := T.argument.take few) (more := T.argument) fun i h => List.getElem?_take_of_lt (by omega)
    have loaded : (∀ i (h : i < code.length), T.code s (place + BitVec.ofNat 64 i) = code[i]) ↔ ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i] := by simp only [Compile.code_in inMemory]
    exact ⟨fun ⟨a, b, c, d, e, f, _, _, _⟩ => ⟨loaded.1 a, b, arg.2 c, d, fun a h => ⟨takes ▸ (e a h).1, fun h' => (e a h).2.1 ((lends hx.one a).1 h'), (e a h).2.2⟩, f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨loaded.2 a, b, arg.1 c, d, fun a h => ⟨takes ▸ (e a h).1, fun h' => (e a h).2.1 ((lends hx.one a).2 h'), (e a h).2.2⟩, f,
        fun a h => (none_ _ _ h).elim, fun _ _ => plain.there .., plain.enough ..⟩⟩
  have mine (s : T.chip.S) : (fun a => (Passed.memory x).Has a ∨ T.stack s.1 0 a) = (Passed.memory x).Has :=
    funext fun a => propext ⟨(·.elim id fun h => (none_ _ _ h).elim), .inl⟩
  have theirs (place : Word) (s : T.chip.S) : (fun a => row place code.length a ∨ (onLoan x).Has a ∨ T.slip s.1 a) =
      fun a => row place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a := funext fun a => by rw [propext (lends hx.one a)]
  have answer {t} : Holds T.answer y t ↔ LeanLean.Holds T.answer y t := holds (by rw [hy.1]; decide) fun _ _ => rfl
  have fits : (Passed.words 64 x).length ≤ (T.argument.take few).length ↔ (Passed.words 64 x).length ≤ T.argument.length := by rw [List.length_take]; omega
  constructor
  · rintro ⟨answers, safe, yours, -, fits', stays, -, -, -⟩
    refine ⟨⟨fun p b s h => ?_, fun p b s h => ?_, yours, by rw [onLoan, hy.1]; rfl, fits.2 fits'⟩, fun p b s h => stays p b s (call.2 h)⟩
    · obtain ⟨t, r, h1, h2, h3, h4⟩ := answers p b s (call.2 h)
      exact ⟨t, r, h1, answer.2 h2, fun a ha => h3 a ha (none_ _ _), h4⟩
    · have := safe p b s (call.2 h); rwa [mine, takes, ← theirs] at this
  · rintro ⟨⟨answers, safe, yours, -, fits'⟩, stays⟩
    refine ⟨fun p b s h => ?_, fun p b s h => ?_, yours, hy.1, fits.1 fits', fun p b s h => stays p b s (call.1 h), by decide, ⟨hx.whole, hy.2⟩, plain.accepts ..⟩
    · obtain ⟨t, r, h1, h2, h3, h4⟩ := answers p b s (call.1 h)
      exact ⟨t, r, h1, answer.1 h2, fun a ha _ => h3 a ha, h4⟩
    · rw [mine, takes, ← theirs]; exact safe p b s (call.1 h)

theorem on_linux {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (short : (Passed.words 64 x).length ≤ 2) (one : (Passed.lent x : List Piece).length ≤ 1)
    (r : LeanLean.Returns X86.linux code x y) : Returns X86.linux 2 code x y :=
  ((same_as_before linux (fun _ _ => Nat.not_lt_zero _) 2 _ _ _ ⟨one, r.whole.1⟩ ⟨r.over, r.whole.2⟩ short).1 (InRegisters.same.2 ⟨r, Nat.le_trans short (by decide)⟩)).1
theorem on_arm {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (short : (Passed.words 64 x).length ≤ 8) (one : (Passed.lent x : List Piece).length ≤ 1)
    (r : LeanLean.Returns Arm.bare code x y) : Returns Arm.bare 8 code x y :=
  ((same_as_before arm (fun _ _ => Nat.not_lt_zero _) 8 _ _ _ ⟨one, r.whole.1⟩ ⟨r.over, r.whole.2⟩ short).1 (InRegisters.same.2 ⟨r, short⟩)).1

/-! So the old claims are still there, as they were. -/

example (x : UInt64) : Returns X86.linux 2 double.code x (double x) := on_linux (Nat.le_succ 1) (Nat.zero_le _) (X86.double_compiled x)
example (b : Buf) (h : 0 < b.size) : Returns X86.linux 2 good.code b (good b h) := on_linux (Nat.le_refl 2) (Nat.zero_le _) (X86.good_compiled b h)
example (x : UInt64) : Returns Arm.bare 8 double.arm.code x (double x) := on_arm (by decide : 1 ≤ 8) (Nat.zero_le _) (Arm.double_compiled x)
example (b : Buf) (h : 0 < b.size) : Returns Arm.bare 8 good.arm.code b (good b h) := on_arm (by decide : 2 ≤ 8) (Nat.zero_le _) (Arm.good_compiled b h)

end Tests.Before

/-! ## The promise as it was when every address had 64 bits and all code was in memory, word for word

The hardware says now how big an address is, and where the code is, and it can say that some boxes aren't there, that calls take up room outside of memory, or that it refuses some code. A chip that says 64, has its code in memory and says none of the rest is `Plain`,
and for that it's the same promise, with nothing left out and nothing added. x86-64 and Arm are like that. -/

namespace Tests.AllOf64
open LeanLean
open Before (Plain)

structure Holds {α : Type} [Passed α] {T : Target 64} (registers : List (T.chip.Core → Word)) (v : α) (s : T.chip.S) : Prop where
  words  : ∀ i (h : i < (Passed.words 64 v).length), registers[i]?.map (· s.1) = some (Passed.words 64 v)[i]
  memory : (Passed.memory v).In s.2
  lent   : ∀ c ∈ Passed.lent v, c.In s.2

structure Call (T : Target 64) {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : T.chip.S) (stack : Nat := 0) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back
  room     : ∀ a, T.stack s.1 stack a → ¬ row place code.length a ∧ ¬ Passed.Lends x a ∧ ¬ T.slip s.1 a ∧ ¬ (Passed.memory x).Has a

structure Returns (T : Target 64) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) (stack : Nat := 0) : Prop where
  answers : ∀ place back s, Call T code place back x s stack →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧
      (∀ a, ¬ (Passed.memory x).Has a → ¬ T.stack s.1 stack a → t.2 a = s.2 a) ∧ T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s stack →
    ∃ own, Safe (T.until back) (fun a => (Passed.memory x).Has a ∨ T.stack s.1 stack a)
      (fun a => row place code.length a ∨ Passed.Lends x a ∨ T.slip s.1 a) nothing (T.BackAt back) s own
  yours : ∀ a : Word, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : (Passed.lent y : List Piece) = []
  fits : (Passed.words 64 x).length ≤ T.argument.length
  stays : ∀ place back s, Call T code place back x s stack →
    ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)
  small : stack < 2 ^ 31
  whole : Passed.whole 64 x ∧ Passed.whole 64 y

variable {T : Target 64} {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {stack : Nat}

theorem holds {registers : List (T.chip.Core → Word)} {v : α} {s : T.chip.S} : Holds registers v s ↔ LeanLean.Holds registers v s :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem call (plain : Plain T) {place back : Word} {s : T.chip.S} : Call T code place back x s stack ↔ InRegisters.Call T code place back x s stack := by
  have takes := Compile.takes_in plain.inMemory
  have byte := Compile.code_in plain.inMemory s
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨by simpa only [byte] using a, b, holds.1 c, d, by simpa only [takes] using e, f, by simpa only [takes] using g, fun _ _ => plain.there .., plain.enough ..⟩,
    fun ⟨a, b, c, d, e, f, g, _, _⟩ => ⟨by simpa only [byte] using a, b, holds.2 c, d, by simpa only [takes] using e, f, by simpa only [takes] using g⟩⟩

/-- **Math:** Returns(code, x, y, n) and |words(x)| ≤ |argument| ⇔ the Returns(code, x, y, n) from then -/
theorem same (plain : Plain T) : LeanLean.Returns T code x y stack ∧ (Passed.words 64 x).length ≤ T.argument.length ↔ Returns T code x y stack := by
  rw [← InRegisters.same]
  have takes := Compile.takes_in plain.inMemory
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, -⟩
    refine ⟨fun p k s i => ?_, fun p k s i => by have := b p k s ((call plain).1 i); rwa [takes] at this, c, d, e, fun p k s i => f p k s ((call plain).1 i), g, h⟩
    obtain ⟨t, r, j, l, m⟩ := a p k s ((call plain).1 i); exact ⟨t, r, j, holds.2 l, m⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨fun p k s i => ?_, fun p k s i => by rw [takes]; exact b p k s ((call plain).2 i), c, d, e, fun p k s i => f p k s ((call plain).2 i), g, h, plain.accepts ..⟩
    obtain ⟨t, r, j, l, m⟩ := a p k s ((call plain).2 i); exact ⟨t, r, j, holds.1 l, m⟩

end Tests.AllOf64
