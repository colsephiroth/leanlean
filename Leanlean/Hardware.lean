import Leanlean.Memory

/-! # Layer 3: hardware -/

namespace Leanlean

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

**Math:** S = Core × Mem, with a step function on it, and three relations between events and addresses.

**English:** the state has two parts: the memory, and everything else, like registers. For each event, the hardware also says
which boxes it hands over in either direction, and which boxes it used. The last one is for devices: turning on a light by
writing to its address changes no byte of memory, but it does use that address. -/
structure Hardware (Event : Type) where
  Core    : Type
  step    : Core × Mem → Option ((Core × Mem) × List Event)
  gives   : Event → Word → Prop
  gets    : Event → Word → Prop
  touches : Event → Word → Prop

namespace Hardware
variable {Event : Type} (h : Hardware Event)

abbrev S : Type := h.Core × Mem

abbrev steps : Steps Event := { S := h.S, step := h.step }

abbrev Reaches (start s : h.S) : Prop := h.steps.Reaches start s

/-- What holds at the start, and survives every step, holds wherever the machine can get. -/
theorem Reaches.induct {h : Hardware Event} {start : h.S} {motive : h.S → Prop} (here : motive start)
    (next : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → motive s → motive t) {s : h.S}
    (hs : h.Reaches start s) : motive s :=
  Steps.Reaches.rec (motive := fun s _ => motive s) here (fun hs step ih => next _ _ _ hs step ih) hs

/-- **English:** in these events, the program gave this box to somebody else. -/
def gaveAway (es : List Event) (a : Word) : Prop := ∃ e ∈ es, h.gives e a

/-- **English:** in these events, somebody else gave this box to the program. -/
def given (es : List Event) (a : Word) : Prop := ∃ e ∈ es, h.gets e a

/-- **English:** in these events, the program used this box, whether or not a byte changed. -/
def touched (es : List Event) (a : Word) : Prop := ∃ e ∈ es, h.touches e a

/-- **Math:** if s steps to t, then mem(t)(a) = mem(s)(a) for every address a that isn't owned

**English:** a step changes only memory that it was handed. -/
def LeavesAlone (own : Word → Prop) (s : h.S) : Prop :=
  ∀ t es, h.step s = some (t, es) → ∀ a, ¬ own a → t.2 a = s.2 a

/-- **Math:** core(s) = core(s'), and mem(s)(a) = mem(s')(a) for every owned a

**English:** the program can't tell these two states apart. They differ only in memory it doesn't own. -/
def LooksSame (own : Word → Prop) (s s' : h.S) : Prop := s.1 = s'.1 ∧ ∀ a, own a → s.2 a = s'.2 a

/-- The partner of `LeavesAlone`, for reading.

**Math:** if s and s' look the same, then either both stop, or they step to t and t' with the same events, and t and t' look
the same

**English:** what a step does can't depend on memory it wasn't handed. Change that memory, and the step still does the same. -/
def LooksOnlyAt (own : Word → Prop) (s : h.S) : Prop :=
  ∀ s', h.LooksSame own s s' →
    (h.step s = none ∧ h.step s' = none) ∨
    ∃ t t' es, h.step s = some (t, es) ∧ h.step s' = some (t', es) ∧ h.LooksSame own t t'

/-- **Math:** the same machine, with step(s) undefined when stop(s) holds

**English:** watch the machine only until `stop`. A function is done when it's back at whoever called it. What happens after that
is the caller's business. -/
def stopAt (stop : h.S → Prop) [DecidablePred stop] : Hardware Event :=
  { h with step := fun s => if stop s then none else h.step s }

end Hardware
end Leanlean
