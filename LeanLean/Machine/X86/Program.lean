import LeanLean.Machine.Safe
import LeanLean.Machine.Decimal
import LeanLean.Machine.X86.File

/-! # Layer 6: what a whole program promises

`Returns` is about a function: somebody calls it, and it comes back. A program has nobody to come back to. Linux puts its file in memory and jumps to the first instruction, and it's over when it
quits. What counts is what somebody outside gets to see on the way.

`Prints` is the claim for the first kind of program that we can make: it prints a text, and quits. `Plays` is the one for a program that prints one thing after the other and waits in between. This is what a person should read, together with `Machine/X86.lean`, `Linux.lean`,
`loads` in `File.lean`, and `Machine/Safe.lean`. How a program does it is in `Programs/X86/Start.lean`, and nobody has to look at that. -/

namespace LeanLean.X86
open Linux

/-- Linux has just started a program, and it's about to run its first instruction.

**English:** what's in the file is in memory where the file wants it, and the core goes to the first instruction. The program hasn't written anything yet and hasn't quit. Everything else can
be anything: what's in the registers and the flags, what's in the rest of memory, and what Linux is going to say. Linux does tell a program more than that. It makes a stack and puts the words of
the command on it, for example. Our programs don't look at that yet, so nothing here says so. -/
structure Starts (i : Image) (s : process.S) : Prop where
  begins : s.1.core.pc = i.entry
  there  : ∀ p ∈ i.parts, ∀ k (h : k < p.bytes.length), s.2 (p.place + BitVec.ofNat 64 k) = p.bytes[k]
  fresh  : ∀ a, s.1.core.wrote a = false
  runs   : s.1.over = false

/-- The boxes that a program gets to keep: the parts that it may write to. -/
def Image.owns (i : Image) (a : Word) : Prop := ∃ p ∈ i.parts, p.mayWrite = true ∧ row p.place p.bytes.length a

/-- The boxes that it may only look at. Its instructions are in there. -/
def Image.lent (i : Image) (a : Word) : Prop := ∃ p ∈ i.parts, p.mayWrite = false ∧ row p.place p.bytes.length a

/-- **Math:** the bytes of all the `wrote` in es, one after the other

**English:** everything that came out. -/
def output (es : List Event) : List Byte := es.flatMap fun | .wrote bytes => bytes | _ => []

/-- **Math:** let i = loads(file). For every start s of i, whatever Linux is going to say, there are events es, a number e and a state t with s →* t, where es and then quit(e) can be seen on
the way, and t has quit. Either e = 0, output(es) = text, and refused ∉ es, or e = 1, output(es) is the beginning of text, and refused ∈ es. The run is Safe, with owns(i) handed over and
lent(i) lent, and t counts as a proper end only if it has quit. For every state u on the way that hasn't quit, pc(u) ∈ lent(i).

**English:** start this file, and it prints the text, leaves 0 behind and is done. If Linux says no on the way, it gives up right there and leaves 1. Then what came out is the beginning of the
text. It never leaves 0 if something is missing, and never 1 if Linux took everything without a word. It always comes to an end, as long as Linux lets it go on. From the first instruction to
the last, it writes only to its own memory and looks only at that and at its own file, and it never runs anything but what's in the file. -/
structure Prints (file : List Byte) (text : String) : Prop where
  starts : ∃ i, loads file = some i
  ends : ∀ i s, loads file = some i → Starts i s → ∃ es code t, process.Shows s (es ++ [.quit code]) t ∧ t.1.over = true ∧
    (code = 0 ∧ output es = asBytes text ∧ .refused ∉ es ∨ code = 1 ∧ output es <+: asBytes text ∧ .refused ∈ es)
  safe : ∀ i s, loads file = some i → Starts i s → ∃ own, Safe process i.owns i.lent nothing (fun t => t.1.over = true) s own
  stays : ∀ i s, loads file = some i → Starts i s → ∀ u, process.Reaches s u → u.1.over = true ∨ i.lent u.1.core.pc

/-! ## One thing after the other -/

/-- One thing that a program does for whoever is looking.

**English:** print a text, or wait for so many nanoseconds. -/
inductive Act where
  | print (text : String)
  | wait (nanos : Nat)

/-- What somebody sees, one thing at a time: a byte that comes out, or a wait. -/
inductive Mark where
  | byte (b : Byte)
  | waited (nanos : Nat)

/-- **Math:** a text of n bytes is n marks, and a wait is one -/
def Act.marks : Act → List Mark
  | print text => (asBytes text).map .byte
  | wait nanos => [.waited nanos]

/-- What somebody saw.

**English:** it doesn't matter how many bytes Linux took at once. But it does matter which ones came before a wait, and which ones after it. -/
def seen (es : List Event) : List Mark := es.flatMap fun | .wrote bytes => bytes.map .byte | .waited nanos => [.waited nanos] | _ => []

/-- **Math:** let i = loads(file), and w = marks(a₁) ++ … ++ marks(aₙ) for acts = (a₁, …, aₙ). For every start s of i, whatever Linux is going to say, there are events es, a number e and a state t with s →* t, where es
and then quit(e) can be seen on the way, and t has quit. Either e = 0, seen(es) = w, and refused ∉ es, or e = 1, seen(es) is the beginning of w, and refused ∈ es. The rest is the same as for `Prints`.

**English:** start this file, and it does all of that in this order, leaves 0 behind and is done. Everything else is as for `Prints`: if Linux says no on the way, it gives up right there and leaves 1, it's Safe from the first
instruction to the last, and it never runs anything but what's in the file. -/
structure Plays (file : List Byte) (acts : List Act) : Prop where
  starts : ∃ i, loads file = some i
  ends : ∀ i s, loads file = some i → Starts i s → ∃ es code t, process.Shows s (es ++ [.quit code]) t ∧ t.1.over = true ∧
    (code = 0 ∧ seen es = acts.flatMap Act.marks ∧ .refused ∉ es ∨ code = 1 ∧ seen es <+: acts.flatMap Act.marks ∧ .refused ∈ es)
  safe : ∀ i s, loads file = some i → Starts i s → ∃ own, Safe process i.owns i.lent nothing (fun t => t.1.over = true) s own
  stays : ∀ i s, loads file = some i → Starts i s → ∀ u, process.Reaches s u → u.1.over = true ∨ i.lent u.1.core.pc

/-! ## What that's worth -/

theorem Shows.reaches {s t : process.S} {es : List Event} (h : process.Shows s es t) : process.Reaches s t := by
  induction h with
  | here => exact .here
  | next _ st ih => exact .next ih st

/-- There's always one next step at most, so what a program shows until some moment is the beginning of what it shows in the end. -/
theorem Shows.before {s t u : process.S} {es es' : List Event} (h : process.Shows s es t) (h' : process.Shows s es' u) (done : process.step t = none) : es' <+: es := by
  -- Go from `u` as far as `t`.
  have on : ∃ more, process.Shows u more t ∧ es = es' ++ more := by
    induction h' with
    | here => exact ⟨es, h, rfl⟩
    | @next v w es₁ es₂ _ st ih =>
      obtain ⟨more, rest, e⟩ := ih
      have first : ∀ {a b : process.S} {fs : List Event}, process.Shows a fs b → a = b ∧ fs = [] ∨
          ∃ c es₁ es₂, process.step a = some (c, es₁) ∧ process.Shows c es₂ b ∧ fs = es₁ ++ es₂ := by
        intro a b fs h
        induction h with
        | here => exact .inl ⟨rfl, rfl⟩
        | @next x y fs gs _ st ih =>
          rcases ih with ⟨rfl, rfl⟩ | ⟨c, e₁, e₂, st', rest, rfl⟩
          · exact .inr ⟨y, gs, [], st, .here, by simp⟩
          · exact .inr ⟨c, e₁, e₂ ++ gs, st', .next rest st, by simp⟩
      rcases first rest with ⟨rfl, -⟩ | ⟨c, e₁, e₂, st', rest', rfl⟩
      · rw [done] at st; cases st
      · cases st.symm.trans st'
        exact ⟨e₂, rest', by rw [e, List.append_assoc]⟩
  obtain ⟨more, -, rfl⟩ := on
  exact ⟨more, rfl⟩

theorem step_over {s : process.S} (h : s.1.over = true) : process.step s = none := ite_eq_left h

theorem output_append (es es' : List Event) : output (es ++ es') = output es ++ output es' := List.flatMap_append

/-- **Math:** if start →* u shows es, then output(es) is the beginning of the text.

**English:** look at any moment, and what came out so far is right. So if somebody stops the program in the middle, there's something missing at the end, and nothing else is wrong.

**Extra:** it's about `Prints`, so it goes with that one. `Plays` has one of its own.

**If:**
- `p`: the file has the promise that it prints this text.
- `is`: this is what Linux makes of the file.
- `start`: that's how the program starts.
- `run`: some time later, somebody looks. `es` is what happened up to then.

**Proof:** the promise for the whole program: when it runs to the end, the right text came out, or the beginning of it if Linux said no. And the moment when somebody stops it.
- `all, code, t, shows_, over, how`: think of the run that nobody stops.
  Why: the promise says that it ends, and what came out then.
- `more, e`: the moment is somewhere on that run.
  Why: from each state there's only one next step. So the run that got stopped is the first part of the whole one.
- `this`: so what came out by then is the beginning of what comes out in the end.
  Why: the rest of the run only adds something behind it.
- `code = 0 ∧ output all = asBytes text ∧ ¬Event.refused ∈ all`: if the program got through, that's the beginning of the right text.
  Why: then all of the text comes out in the end.
- `code = 1 ∧ output all <+: asBytes text ∧ Event.refused ∈ all`: and if Linux refused something, it is too.
  Why: then a beginning of the text comes out in the end. The beginning of a beginning is a beginning too.

So if somebody stops the program, something may be missing at the end, and nothing else is wrong. -/
theorem Prints.so_far {file : List Byte} {text : String} (p : Prints file text) {i : Image} {s u : process.S} (is : loads file = some i) (start : Starts i s) {es : List Event}
    (run : process.Shows s es u) : output es <+: asBytes text := by
  obtain ⟨all, code, t, shows_, over, how⟩ := p.ends i s is start
  obtain ⟨more, e⟩ := Shows.before shows_ run (step_over over)
  have : output es <+: output all := ⟨output more, by
    rw [← output_append, e, output_append]; exact List.append_nil _⟩
  rcases how with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h ▸ this
  · exact this.trans h

theorem seen_append (es es' : List Event) : seen (es ++ es') = seen es ++ seen es' := List.flatMap_append

/-- **Math:** if start →* u shows es, then seen(es) is the beginning of what acts say.

**English:** the same for a program that does one thing after the other. If somebody stops it in the middle, everything until then was right, and at the right moment. -/
theorem Plays.so_far {file : List Byte} {acts : List Act} (p : Plays file acts) {i : Image} {s u : process.S} (is : loads file = some i) (start : Starts i s) {es : List Event}
    (run : process.Shows s es u) : seen es <+: acts.flatMap Act.marks := by
  obtain ⟨all, code, t, shows_, over, how⟩ := p.ends i s is start
  obtain ⟨more, e⟩ := Shows.before shows_ run (step_over over)
  have : seen es <+: seen all := ⟨seen more, by
    rw [← seen_append, e, seen_append]; exact List.append_nil _⟩
  rcases how with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact h ▸ this
  · exact this.trans h

/-- **Math:** if all acts are print(t₁), …, print(tₙ), then this is the claim that the file prints t₁ ++ … ++ tₙ.

**English:** without a wait, it's the same promise as `Prints`. -/
theorem Plays.prints {file : List Byte} {text : String} (p : Plays file [.print text]) : Prints file text := by
  have back (es : List Event) : output es = (seen es).filterMap fun | .byte b => some b | _ => none := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have : seen (e :: es) = seen [e] ++ seen es := seen_append [e] es
      rw [this, List.filterMap_append, ← ih]
      cases e <;> simp [seen, output, Function.comp_def]
  have wanted : ([Act.print text].flatMap Act.marks).filterMap (fun | .byte b => some b | _ => none) = asBytes text := by simp [Act.marks, Function.comp_def]
  refine ⟨p.starts, fun i s is start => ?_, p.safe, p.stays⟩
  obtain ⟨es, code, t, shows_, over, how⟩ := p.ends i s is start
  refine ⟨es, code, t, shows_, over, how.imp (fun ⟨a, b, c⟩ => ⟨a, by rw [back, b, wanted], c⟩) fun ⟨a, b, c⟩ => ⟨a, ?_, c⟩⟩
  have := b.filterMap (fun | Mark.byte b => some b | _ => none)
  rwa [← back, wanted] at this

/-- Linux takes at least something each time, and nothing goes wrong. -/
def Willing (replies : Nat → Reply) : Prop := ∀ k, (replies k).error = none ∧ 0 < (replies k).took

/-- **Math:** if every reply r has no error and took(r) > 0, then the output is the text, and the program leaves 0.

**English:** if Linux does its part, the whole text comes out, also if Linux takes it in small bites. -/
theorem Prints.all {file : List Byte} {text : String} (p : Prints file text) {i : Image} {s : process.S} (is : loads file = some i) (start : Starts i s) (willing : Willing s.1.replies) :
    ∃ es t, process.Shows s (es ++ [.quit 0]) t ∧ t.1.over = true ∧ output es = asBytes text := by
  obtain ⟨es, code, t, shows_, over, how⟩ := p.ends i s is start
  have calm : ∀ {es t}, process.Shows s es t → Willing t.1.replies ∧ .refused ∉ es := by
    intro es t h
    induction h with
    | here => exact ⟨willing, nofun⟩
    | @next v w es₁ es₂ _ st ih =>
      obtain ⟨will, no⟩ := ih
      obtain ⟨⟨c, r, o⟩, m⟩ := v
      simp only [process] at st
      split at st
      · cases st
      · split at st
        · cases st; exact ⟨will, by simpa using no⟩
        · split at st
          · obtain ⟨wish, -, e⟩ := Option.bind_eq_some_iff.1 st
            split at e
            case isFalse => cases e
            cases e
            cases wish with
            | wait a =>
              have e : (r 0).error = none := (will 0).1
              exact ⟨fun k => will (k + 1), by simpa [Process.ask, e] using no⟩
            | quit => exact ⟨will, by simpa [Process.ask] using no⟩
            | write a n =>
              have fine : (r 0).no n = false := by
                obtain ⟨e, t⟩ := will 0
                have e : (r 0).error = none := e
                have t : 0 < (r 0).took := t
                simp only [Reply.no, Reply.much, e]; simp; omega
              exact ⟨fun k => will (k + 1), by simpa [Process.ask, fine] using no⟩
          · cases st
  rcases how with ⟨rfl, out, -⟩ | ⟨-, -, no⟩
  · exact ⟨es, t, shows_, over, out⟩
  · exact absurd (List.mem_append_left _ no) (calm shows_).2

/-- What a file wants in memory can be there: the parts don't get in each other's way. So there is a way to start it, and the promise isn't empty.

**Math:** if loads(f) = i, then for all registers, flags and replies there's a state s with Starts(i, s) -/
theorem can_start {f : List Byte} {i : Image} (is : loads f = some i) (r x upper : Reg → Word) (flags : Flags) (replies : Nat → Reply) :
    ∃ m, Starts i (⟨⟨r, i.entry, flags, fun _ => false, x, upper⟩, replies, false⟩, m) := by
  have clear : Clear (2 ^ 16) i.parts := by
    unfold loads at is
    dsimp only at is
    split at is
    · obtain ⟨parts, -, is⟩ := Option.bind_eq_some_iff.1 is
      split at is
      · rename_i ok; cases is; exact ok.2
      · cases is
    · cases is
  suffices ∀ ps n, Clear n ps → n ≤ 2 ^ 32 ∧ (∀ p ∈ ps, n ≤ p.place.toNat ∧ p.place.toNat + p.bytes.length ≤ 2 ^ 32) ∧
      ∃ m : Mem 64, ∀ p ∈ ps, ∀ k (h : k < p.bytes.length), m (p.place + BitVec.ofNat 64 k) = p.bytes[k] by
    obtain ⟨-, -, m, h⟩ := this _ _ clear
    exact ⟨m, rfl, h, fun _ => rfl, rfl⟩
  intro ps
  induction ps with
  | nil => exact fun n h => ⟨h, nofun, fun _ => 0, nofun⟩
  | cons p ps ih =>
    intro n h
    obtain ⟨from_, -, rest⟩ := h
    obtain ⟨le, where_, m, there⟩ := ih _ rest
    have down : p.place.toNat / page * page ≤ p.place.toNat := Nat.div_mul_le_self ..
    refine ⟨by omega, ?_, fun a => if h : (a - p.place).toNat < p.bytes.length then p.bytes[(a - p.place).toNat] else m a, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨by omega, le⟩
      · have := where_ q hq; exact ⟨by omega, this.2⟩
    · intro q hq k hk
      rcases List.mem_cons.1 hq with rfl | hq
      · have e : (q.place + BitVec.ofNat 64 k - q.place).toNat = k := Address.from_start _ (by omega)
        simp only [e]; exact dite_eq_left hk
      · have := where_ q hq
        have e : (q.place + BitVec.ofNat 64 k).toNat = q.place.toNat + k := Address.add_ofNat (by omega)
        refine (dite_eq_right fun h => ?_).trans (there q hq k hk)
        rw [BitVec.toNat_sub, e] at h
        have := p.place.isLt
        omega

end LeanLean.X86
