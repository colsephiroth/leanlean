import Tests.X86.Compiled
import Tests.Arm.Compiled

/-! The promise as it was before functions could call each other, word for word, only with other names. It said nothing about the stack, because no
function got any.

Every claim of today that doesn't mention the stack still says all of that. It says one thing more: the core runs only the function's own bytes. -/

namespace Tests.Before
open Leanlean

structure Call (T : Target) {α : Type} [Passed α] (code : List Byte) (place back : Word) (x : α) (s : T.chip.S) : Prop where
  loaded   : ∀ i (h : i < code.length), s.2 (place + BitVec.ofNat 64 i) = code[i]
  begins   : T.pc s.1 = place
  argument : Holds T.argument x s
  called   : T.called code place back s
  apart    : ∀ a, (Passed.memory x).Has a → ¬ row place code.length a ∧ ¬ (Passed.lent x).Has a ∧ ¬ T.slip s.1 a
  outside  : ¬ row place code.length back

structure Returns (T : Target) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) : Prop where
  answers : ∀ place back s, Call T code place back x s →
    ∃ t, (T.until back).Reaches s t ∧ T.BackAt back t ∧ Holds T.answer y t ∧ (∀ a, ¬ (Passed.memory x).Has a → t.2 a = s.2 a) ∧
      T.kept s.1 t.1
  safe : ∀ place back s, Call T code place back x s →
    ∃ own, Safe (T.until back) (Passed.memory x).Has (fun a => row place code.length a ∨ (Passed.lent x).Has a ∨ T.slip s.1 a) nothing
      (T.BackAt back) s own
  yours : ∀ a, (Passed.memory y).Has a → (Passed.memory x).Has a
  over : Passed.lent y = .empty
  fits : (Passed.words x).length ≤ T.argument.length

/-- What's new: until it's back, the core is in the function's own bytes. -/
def Stays (T : Target) {α : Type} [Passed α] (code : List Byte) (x : α) : Prop :=
  ∀ place back s, Call T code place back x s → ∀ u, (T.until back).Reaches s u → T.BackAt back u ∨ row place code.length (T.pc u.1)

/-- **Math:** Returns(code, x, y, 0) ⇔ the old Returns(code, x, y), and pc stays in the code

**English:** nothing got weaker. -/
theorem same_as_before {T : Target} (none_ : ∀ c a, ¬ T.stack c 0 a) {α β : Type} [Passed α] [Passed β] (code : List Byte) (x : α) (y : β) :
    Leanlean.Returns T code x y ↔ Returns T code x y ∧ Stays T code x := by
  have call {place back s} : Leanlean.Call T code place back x s ↔ Call T code place back x s :=
    ⟨fun ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f, fun a h => (none_ _ _ h).elim⟩⟩
  have mine (s : T.chip.S) : (fun a => (Passed.memory x).Has a ∨ T.stack s.1 0 a) = (Passed.memory x).Has :=
    funext fun a => propext ⟨(·.elim id fun h => (none_ _ _ h).elim), .inl⟩
  constructor
  · rintro ⟨answers, safe, yours, over, fits, stays, -⟩
    refine ⟨⟨fun p b s h => ?_, fun p b s h => ?_, yours, over, fits⟩, fun p b s h => stays p b s (call.2 h)⟩
    · obtain ⟨t, r, h1, h2, h3, h4⟩ := answers p b s (call.2 h)
      exact ⟨t, r, h1, h2, fun a ha => h3 a ha (none_ _ _), h4⟩
    · have := safe p b s (call.2 h); rwa [mine] at this
  · rintro ⟨⟨answers, safe, yours, over, fits⟩, stays⟩
    refine ⟨fun p b s h => ?_, fun p b s h => ?_, yours, over, fits, fun p b s h => stays p b s (call.1 h), by decide⟩
    · obtain ⟨t, r, h1, h2, h3, h4⟩ := answers p b s (call.1 h)
      exact ⟨t, r, h1, h2, fun a ha _ => h3 a ha, h4⟩
    · rw [mine]; exact safe p b s (call.1 h)

theorem on_linux {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (r : Leanlean.Returns X86.linux code x y) :
    Returns X86.linux code x y := ((same_as_before (fun _ _ => X86.no_stack) ..).1 r).1
theorem on_arm {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} (r : Leanlean.Returns Arm.bare code x y) :
    Returns Arm.bare code x y := ((same_as_before (fun _ _ => Arm.no_stack) ..).1 r).1

/-! So the old claims are still there, as they were. -/

example (x : UInt64) : Returns X86.linux double.code x (double x) := on_linux (X86.double_compiled x)
example (b : Buf) (h : 0 < b.size) : Returns X86.linux good.code b (good b h) := on_linux (X86.good_compiled b h)
example (x : UInt64) : Returns Arm.bare double.arm.code x (double x) := on_arm (Arm.double_compiled x)
example (b : Buf) (h : 0 < b.size) : Returns Arm.bare good.arm.code b (good b h) := on_arm (Arm.good_compiled b h)

end Tests.Before
