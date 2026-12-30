import LeanLean.Machine.Memory

/-! # Layer 3: hardware -/

namespace LeanLean

/-- **Math:** a set S and a partial function step : S ⇀ S × Event*

**English:** a machine is always in some state. Each step takes it to the next one and may do something that can be seen from
outside, or it stops. -/
structure Steps (Event : Type) where
  S    : Type
  step : S → Option (S × List Event)

/-- **Math:** Reaches(start, s) means start →* s

**English:** the machine can get from `start` to `s` in some number of steps, zero included. -/
inductive Steps.Reaches {Event : Type} (m : Steps Event) (start : m.S) : m.S → Prop where
  | here : m.Reaches start start
  | next {s t : m.S} {es : List Event} : m.Reaches start s → m.step s = some (t, es) → m.Reaches start t

/-- What a kind of hardware says about itself.

**Math:** S = Core × Mem bits, with a step function on it, two relations between states and addresses, and two between events and
addresses.

**English:** the state has two parts: the memory, and everything else, like registers. For each state, the hardware also says
which boxes the next step reads and which it writes to. For each event, it says which boxes were handed over, in either direction.

Writing isn't the same as changing. Storing a 5 where there's a 5 already changes nothing, and turning on a light by writing to its
address changes no byte of memory. Both write. A device that does something when it's read counts as written to. -/
structure Hardware (bits : Nat) (Event : Type) where
  Core    : Type
  step    : Core × Mem bits → Option ((Core × Mem bits) × List Event)
  reads   : Core × Mem bits → Address bits → Prop
  writes  : Core × Mem bits → Address bits → Prop
  gives   : Event → Address bits → Prop
  gets    : Event → Address bits → Prop

namespace Hardware
variable {bits : Nat} {Event : Type} (h : Hardware bits Event)

abbrev S : Type := h.Core × Mem bits

abbrev steps : Steps Event := { S := h.S, step := h.step }

abbrev Reaches (start s : h.S) : Prop := h.steps.Reaches start s

/-- What holds at the start, and survives every step, holds wherever the machine can get. -/
theorem Reaches.induct {h : Hardware bits Event} {start : h.S} {motive : h.S → Prop} (here : motive start)
    (next : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → motive s → motive t) {s : h.S}
    (hs : h.Reaches start s) : motive s :=
  Steps.Reaches.rec (motive := fun s _ => motive s) here (fun hs step ih => next _ _ _ hs step ih) hs

/-- **English:** in these events, the program gave this box to somebody else. -/
def gaveAway (es : List Event) (a : Address bits) : Prop := ∃ e ∈ es, h.gives e a

/-- **English:** in these events, somebody else gave this box to the program. -/
def given (es : List Event) (a : Address bits) : Prop := ∃ e ∈ es, h.gets e a

/-- **Math:** if s steps to t, then for every address a outside own: a ∉ writes(s) and mem(t)(a) = mem(s)(a)

**English:** a step writes only to memory that it may write to. The second half follows from the first if the hardware tells the truth
about what it writes to. It's here so that nothing below has to believe that. -/
def LeavesAlone (own : Address bits → Prop) (s : h.S) : Prop :=
  ∀ t es, h.step s = some (t, es) → ∀ a, ¬ own a → ¬ h.writes s a ∧ t.2 a = s.2 a

/-- **Math:** core(s) = core(s'), and mem(s)(a) = mem(s')(a) for every a in may

**English:** a program that may look only at these boxes can't tell the two states apart. -/
def LooksSame (may : Address bits → Prop) (s s' : h.S) : Prop := s.1 = s'.1 ∧ ∀ a, may a → s.2 a = s'.2 a

/-- The partner of `LeavesAlone`, for reading.

**Math:** if s steps, then reads(s) ⊆ may. And if s and s' look the same, then either both stop, or they step to t and t' with the
same events, and t and t' look the same

**English:** a step reads only what it may look at, and what it does can't depend on anything else. Change the rest of memory, and the
step still does the same. -/
def LooksOnlyAt (may : Address bits → Prop) (s : h.S) : Prop :=
  (∀ a, (h.step s).isSome → h.reads s a → may a) ∧
  ∀ s', h.LooksSame may s s' →
    (h.step s = none ∧ h.step s' = none) ∨
    ∃ t t' es, h.step s = some (t, es) ∧ h.step s' = some (t', es) ∧ h.LooksSame may t t'

/-- **Math:** the same machine, with step(s) undefined when stop(s) holds

**English:** watch the machine only until `stop`. A function is done when it's back at whoever called it. What happens after that
is the caller's business. -/
def stopAt (stop : h.S → Prop) [DecidablePred stop] : Hardware bits Event :=
  { h with step := fun s => if stop s then none else h.step s }

end Hardware
end LeanLean
