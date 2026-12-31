import LeanLean.Machine.Wasm.Target
import LeanLean.Machine.Run
import LeanLean.Machine.Buf
import Tests.Tools

/-! # WebAssembly: a few modules by hand

The compiler doesn't make WebAssembly yet. So here are some small modules that somebody wrote, with the same claim that compiled code comes with: twice a number, a function that calls another one, a loop with up to 2⁶⁴ − 1
rounds, and a byte in memory. `scripts/chips/compare_wasm.py` runs these very files in real engines. Then come claims that nobody can prove. -/

namespace Tests.Wasm
open LeanLean LeanLean.Wasm
open Compile hiding Frame

/-- An instruction that leaves memory alone. -/
def Calm : Instr → Prop
  | .load _ | .loadWord _ | .store _ | .storeWord _ => False
  | _ => True

theorem Calm.not_loads {c : Core} {i : Instr} (h : Calm i) (a : Word) : ¬ c.loads i a := by cases i <;> first | exact id | exact h.elim
theorem Calm.not_stores {c : Core} {i : Instr} (h : Calm i) (a : Word) : ¬ c.stores i a := by cases i <;> first | exact id | exact h.elim

variable {n : Nat} {mine lent : Word → Prop} {file : Module} {number : Nat} {place : Word} {locals pile gave : List Word} {open_ left size : Nat} {waiting : List Frame} {c' : Core} {m : Mem 64} {i : Instr}

/-- A step that leaves memory alone. -/
theorem quiet (here : file.at_ place = some i) (away : place ≠ 0) (inside : place.toNat < n) (calm : Calm i)
    (does : ∀ m, Core.exec ⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩ m i = some (c', m)) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩, m) (c', m) := by
  have go (m : Mem 64) : machine.step (⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩, m) = some ((c', m), []) := by
    show (if place = 0 then _ else (file.at_ place).bind fun i => (Core.exec _ m i).map (·, [])) = _
    rw [ite_eq_right away, here]
    show (Core.exec _ m i).map (·, []) = _
    rw [does]; rfl
  refine .step ⟨by show (place - 0).toNat < n; rw [show place - 0 = place from BitVec.sub_zero place]; exact inside, by rw [show fromJS.chip.step _ = _ from go m]; rfl, ?_, ?_, ?_⟩ (go m) .here
  · rintro ⟨_, m'⟩ ⟨rfl, -⟩ t es st a -
    cases (go m').symm.trans st
    exact ⟨fun ⟨_, i', is, w⟩ => by cases here.symm.trans is; exact calm.not_stores a w, rfl⟩
  · rintro a - ⟨_, i', is, w⟩
    cases here.symm.trans is; exact (calm.not_loads a w).elim
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    exact .inr ⟨_, _, _, go m, go m', rfl, same⟩

/-- The first step, from the front of the file to function 0. -/
theorem begins (inside : 0 < n) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, 0, locals, pile, open_⟩, waiting, gave, left, size⟩, m) (⟨file, file.enter 0 locals, waiting, gave, left, size⟩, m) := by
  have go (m : Mem 64) : machine.step (⟨file, ⟨number, 0, locals, pile, open_⟩, waiting, gave, left, size⟩, m) = some ((⟨file, file.enter 0 locals, waiting, gave, left, size⟩, m), []) := by
    show (if (0 : Word) = 0 then some (((⟨file, file.enter 0 locals, waiting, gave, left, size⟩ : Core), m), []) else (none : Option Unit).bind fun _ => none) = _
    exact ite_eq_left rfl
  refine .step ⟨by simpa [row] using inside, by rw [show fromJS.chip.step _ = _ from go m]; rfl, ?_, ?_, ?_⟩ (go m) .here
  · rintro ⟨_, m'⟩ ⟨rfl, -⟩ t es st a -
    cases (go m').symm.trans st
    exact ⟨fun ⟨no, _⟩ => no rfl, rfl⟩
  · rintro a - ⟨no, _⟩; exact (no rfl).elim
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    exact .inr ⟨_, _, _, go m, go m', rfl, same⟩

/-- The start of a function: it gets its other locals, and there has to be enough room for the call. -/
theorem starts {k : BitVec 32} {f : Function} {cost : Nat} (here : file.at_ place = some (.locals k)) (away : place ≠ 0) (inside : place.toNat < n) (me : file[number]? = some f) (costs : f.cost file = cost)
    (enough : cost ≤ left) : Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩, m)
      (⟨file, ⟨number, place + 7, locals ++ List.replicate k.toNat 0, pile, open_⟩, waiting, gave, left - cost, size⟩, m) :=
  quiet here away inside trivial fun m => by
    subst costs
    show (file[number]?.bind fun me => if me.cost file ≤ left then _ else none) = _
    rw [me]; exact ite_eq_left enough

/-- The end of a function. Its answers go to whoever called, and so does the room that it had. -/
theorem goes_back {caller : Frame} {rest : List Frame} {f : Function} {cost all : Nat} (here : file.at_ place = some .done) (away : place ≠ 0) (inside : place.toNat < n) (me : file[number]? = some f)
    (costs : f.cost file = cost) (gives : f.gives = pile.length) (room : left + cost = all) : Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, pile, 0⟩, caller :: rest, gave, left, size⟩, m)
      (⟨file, { caller with pile := pile ++ caller.pile }, rest, pile.reverse, all, size⟩, m) :=
  quiet here away inside trivial fun m => by
    subst costs room
    show (Core.back ⟨file, ⟨number, place, locals, pile, 0⟩, caller :: rest, gave, left, size⟩).map (·, m) = _
    simp only [Core.back, me, gives, Nat.le_refl, ite_eq_left, List.take_length, Option.map_some]

/-- A call of another function, or of the same one. -/
theorem calls {k : BitVec 32} {g : Function} {to : Word} (here : file.at_ place = some (.call k)) (away : place ≠ 0) (inside : place.toNat < n) (is : file[k.toNat]? = some g) (start : BitVec.ofNat 64 (file.place k.toNat) = to)
    (args : g.gets ≤ pile.length) : Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩, m)
      (⟨file, ⟨k.toNat, to, (pile.take g.gets).reverse, [], 0⟩, ⟨number, place + 6, locals, pile.drop g.gets, open_⟩ :: waiting, gave, left, size⟩, m) :=
  quiet here away inside trivial fun m => by
    subst start
    show (file[k.toNat]?.bind fun g => if g.gets ≤ pile.length then _ else none) = _
    rw [is]; exact ite_eq_left args

/-- Putting a byte in memory. The box has to be the function's own, and it has to be there. -/
theorem puts {k : BitVec 32} {v y : Word} (here : file.at_ place = some (.store k)) (away : place ≠ 0) (inside : place.toNat < n) (there : y.toNat + k.toNat + 1 ≤ size) (own : mine (BitVec.ofNat 64 (y.toNat + k.toNat))) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, v :: y :: pile, open_⟩, waiting, gave, left, size⟩, m)
      (⟨file, ⟨number, place + BitVec.ofNat 64 (Instr.store k).bytes.length, locals, pile, open_⟩, waiting, gave, left, size⟩,
        fun a => if a = BitVec.ofNat 64 (y.toNat + k.toNat) then v.setWidth 8 else m a) := by
  have go (m : Mem 64) : machine.step (⟨file, ⟨number, place, locals, v :: y :: pile, open_⟩, waiting, gave, left, size⟩, m) =
      some ((⟨file, ⟨number, place + BitVec.ofNat 64 (Instr.store k).bytes.length, locals, pile, open_⟩, waiting, gave, left, size⟩, fun a => if a = BitVec.ofNat 64 (y.toNat + k.toNat) then v.setWidth 8 else m a), []) := by
    show (if place = 0 then _ else (file.at_ place).bind fun i => (Core.exec _ m i).map (·, [])) = _
    rw [ite_eq_right away, here]
    show ((if y.toNat + k.toNat + 1 ≤ size then _ else none : Option (Core × Mem 64)).map (·, [])) = _
    rw [ite_eq_left there]; rfl
  refine .step ⟨by show (place - 0).toNat < n; rw [show place - 0 = place from BitVec.sub_zero place]; exact inside, by rw [show fromJS.chip.step _ = _ from go m]; rfl, ?_, ?_, ?_⟩ (go m) .here
  · rintro ⟨_, m'⟩ ⟨rfl, -⟩ t es st a no
    cases (go m').symm.trans st
    have other : a ≠ BitVec.ofNat 64 (y.toNat + k.toNat) := fun h => no (h ▸ own)
    exact ⟨fun ⟨_, i', is, w⟩ => by cases here.symm.trans is; exact other w, ite_eq_right other⟩
  · rintro a - ⟨_, i', is, w⟩
    cases here.symm.trans is; exact w.elim
  · rintro ⟨_, m'⟩ ⟨rfl, same⟩
    exact .inr ⟨_, _, _, go m, go m', rfl, fun a h => by show (if _ then _ else _) = (if _ then _ else _); rw [show m a = m' a from same a h]⟩

/-- `return_call`: it gives its own room back, and the other function takes its place. -/
theorem jumps {k : BitVec 32} {f g : Function} {to : Word} {cost all : Nat} (here : file.at_ place = some (.jump k)) (away : place ≠ 0) (inside : place.toNat < n) (is : file[k.toNat]? = some g) (me : file[number]? = some f)
    (costs : f.cost file = cost) (start : BitVec.ofNat 64 (file.place k.toNat) = to) (args : g.gets ≤ pile.length) (room : left + cost = all) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, pile, open_⟩, waiting, gave, left, size⟩, m) (⟨file, ⟨k.toNat, to, (pile.take g.gets).reverse, [], 0⟩, waiting, gave, all, size⟩, m) :=
  quiet here away inside trivial fun m => by
    subst start costs room
    show (match file[k.toNat]?, file[number]? with | some g, some me => if g.gets ≤ pile.length then _ else none | _, _ => none) = _
    rw [is, me]; exact ite_eq_left args

/-- An `if` with a number that isn't 0. -/
theorem goes_in {x : Word} (here : file.at_ place = some .when) (away : place ≠ 0) (inside : place.toNat < n) (is : x ≠ 0) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, x :: pile, open_⟩, waiting, gave, left, size⟩, m) (⟨file, ⟨number, place + BitVec.ofNat 64 Instr.when.bytes.length, locals, pile, open_ + 1⟩, waiting, gave, left, size⟩, m) :=
  quiet here away inside trivial fun _ => ite_eq_right is

/-- An `if` with 0. It goes on after the `end` that belongs to it. -/
theorem goes_past {to : Word} (here : file.at_ place = some .when) (away : place ≠ 0) (inside : place.toNat < n) (next : file.afterEnd file.bytes.length 0 (place + BitVec.ofNat 64 Instr.when.bytes.length) = some to) :
    Path fromJS (row 0 n) mine lent (⟨file, ⟨number, place, locals, 0 :: pile, open_⟩, waiting, gave, left, size⟩, m) (⟨file, ⟨number, to, locals, pile, open_⟩, waiting, gave, left, size⟩, m) :=
  quiet here away inside trivial fun m => by
    show (if (0 : Word) = 0 then (file.afterEnd file.bytes.length 0 (place + _)).map _ else _) = _
    rw [ite_eq_left rfl, next]; rfl

/-- What a caller hands over, if the file is `m` and its function 0 is `f`. -/
theorem called_is {m : Module} (fine : m.Fine) {f : Function} (first : m.head? = some f) {α : Type} [Passed α] {place back : Word} {x : α} {s : fromJS.chip.S} {n : Nat}
    (e : Enters fromJS m.bytes place back x s n) (words : (Passed.words 64 x).length = f.gets) (few : f.gets ≤ 1000) :
    ∃ caller rest gave left size, place = 0 ∧ caller.place = back ∧ n ≤ left ∧ size < 2 ^ 32 ∧ s.1 = ⟨m, ⟨0, 0, Passed.words 64 x, [], 0⟩, caller :: rest, gave, left, size⟩ := by
  obtain ⟨⟨file, ⟨number, at_, locals, pile, open_⟩, waiting, gave, left, size⟩, mem⟩ := s
  obtain ⟨-, begins, ⟨args, -, -⟩, ⟨rfl, bytes, fine', small, ⟨g, first', count⟩, rfl, rfl, rfl, caller, has, home⟩, -, -, -, enough⟩ := e
  cases Module.bytes_once fine'.short fine.short bytes
  cases first.symm.trans first'
  cases show at_ = 0 from begins
  have count : locals.length = f.gets := count
  have same : locals = Passed.words 64 x := by
    refine List.ext_getElem (count.trans words.symm) fun i hi hi' => ?_
    have := args i hi'
    unfold Target.number at this
    rw [show fromJS.argument[i]? = _ from argument_at (by omega)] at this
    have : locals[i]?.getD 0 = _ := Option.some.inj this
    rwa [List.getElem?_eq_getElem hi] at this
  cases same
  cases waiting with
  | nil => cases has
  | cons c rest => cases has; exact ⟨caller, rest, gave, left, size, rfl, home, enough, small, rfl⟩

/-- **English:** to show such a claim, take any caller, and walk from the front of the file to where that caller goes on. The caller gets everything back as it was, with the answers on top. -/
theorem claim {m : Module} (fine : m.Fine) {f : Function} (first : m.head? = some f) {α β : Type} [Passed α] [Passed β] {x : α} {y : β} {n : Nat}
    (gets : f.gets = (Passed.words 64 x).length) (gives : f.gives = (Passed.words 64 y).length) (small : n < 2 ^ 31) (whole : Passed.whole 64 x ∧ Passed.whole 64 y)
    (yours : ∀ a : Word, (Passed.memory y).Has a → (Passed.memory x).Has a) (over : (Passed.lent y : List (Piece 64)) = [])
    (walk : ∀ (caller : Frame) (rest : List Frame) (gave : List Word) (left size : Nat) (mem : Mem 64), n ≤ left → size < 2 ^ 32 → (Passed.memory x).In mem → (∀ c ∈ Passed.lent x, c.In mem) →
      (∀ a : Word, (Passed.memory x).Has a ∨ Passed.Lends x a → a.toNat < size) →
      ∃ mem', Path fromJS (row 0 m.bytes.length) (Passed.memory x).Has (Passed.Lends x) (⟨m, ⟨0, 0, Passed.words 64 x, [], 0⟩, caller :: rest, gave, left, size⟩, mem)
          (⟨m, { caller with pile := (Passed.words 64 y).reverse ++ caller.pile }, rest, Passed.words 64 y, left, size⟩, mem') ∧
        (Passed.memory y).In mem' ∧ ∀ a, ¬ (Passed.memory x).Has a → mem' a = mem a) : Returns fromJS m.bytes x y n := by
  have in_f := fine.2.2.2 f (List.mem_of_mem_head? first)
  refine Works.returns (far := False) ⟨?_, yours, over⟩ rfl (.regs (by rw [many_arguments, ← gets]; exact in_f.1)) small whole ⟨m, rfl, fine, f, first, gets, gives⟩
  rintro place back ⟨c, mem⟩ e -
  obtain ⟨caller, rest, gave, left, size, rfl, rfl, enough, small, is⟩ := called_is fine first e gets.symm in_f.1
  cases is
  obtain ⟨mem', path, holds, same⟩ := walk caller rest gave left size mem enough small e.argument.memory (fun c h => e.argument.lent c h) fun a h => e.there a (h.elim .inl fun h => .inr (.inr (.inl h)))
  refine ⟨_, path.mono (fun _ => .inl) (fun _ => .inl) fun _ h => .inr (.inr (.inl h)), rfl, ⟨fun i hi => ?_, holds, by rw [over]; exact fun _ h => nomatch h⟩, fun a h _ => same a h, caller, rest, rfl, rfl⟩
  show answers[i]?.map _ = _
  rw [answer_at (by have := in_f.2.1; omega)]
  show some ((Passed.words 64 y)[i]?.getD 0) = _
  rw [List.getElem?_eq_getElem hi]; rfl

/-- One instruction that leaves memory alone, and the core after it. -/
local macro "does " i:term:max ppSpace "then " c:term : tactic =>
  `(tactic| refine .trans (quiet (i := $i) (c' := $c) (by decide +kernel) (by decide) (by decide) trivial fun _ => rfl) ?_)

/-! ## Twice a number -/

def double : Module := [⟨1, 0, 1, [.get 0, .get 0, .work .add]⟩]

/-- **Math:** Returns(fromJS, bytes(double), x, 2x mod 2⁶⁴, 352), for every x

**English:** whoever calls `run` in this file with a number gets twice that number. It takes no memory, and no more room for calls than one call has. -/
theorem double_returns (x : UInt64) : Returns fromJS double.bytes x (x + x) 352 := by
  refine claim (by decide +kernel) rfl rfl rfl (by decide) ⟨trivial, trivial⟩ (fun _ h => h) rfl fun caller rest gave left size mem enough _ _ _ _ => ⟨mem, ?_, (fun _ _ h => nomatch h), fun _ _ => rfl⟩
  rw [show double.bytes.length = 118 by decide +kernel]
  refine .trans (begins (by decide)) ?_
  rw [Module.enter, show BitVec.ofNat 64 (double.place 0) = 105 by decide +kernel]
  refine .trans (starts (k := 0) (cost := 352) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) enough) ?_
  let x := x.toBitVec
  let s (place : Word) (pile : List Word) : Core := ⟨double, ⟨0, place, [x], pile, 0⟩, caller :: rest, gave, left - 352, size⟩
  does (.get 0) then s 114 [x]
  does (.get 0) then s 116 [x, x]
  does (.work .add) then s 117 [x + x]
  exact goes_back (cost := 352) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) rfl (Nat.sub_add_cancel enough)

/-! ## Twice a number, with a function that calls another one twice -/

/-- It gives four times the number. -/
def twice : Module := [⟨1, 0, 1, [.get 0, .call 1, .call 1]⟩, ⟨1, 0, 1, [.get 0, .get 0, .work .add]⟩]

/-- One call of the inner function, from anywhere in the module. -/
theorem twice_inner {mine lent : Word → Prop} {caller : Frame} {rest : List Frame} {gave : List Word} {left size : Nat} {m : Mem 64} (x : Word) (enough : 352 ≤ left) :
    Path fromJS (row 0 163) mine lent (⟨twice, ⟨1, 150, [x], [], 0⟩, caller :: rest, gave, left, size⟩, m) (⟨twice, { caller with pile := (x + x) :: caller.pile }, rest, [x + x], left, size⟩, m) := by
  refine .trans (starts (k := 0) (cost := 352) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) enough) ?_
  let s (place : Word) (pile : List Word) : Core := ⟨twice, ⟨1, place, [x], pile, 0⟩, caller :: rest, gave, left - 352, size⟩
  does (.get 0) then s 159 [x]
  does (.get 0) then s 161 [x, x]
  does (.work .add) then s 162 [x + x]
  exact goes_back (cost := 352) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) rfl (Nat.sub_add_cancel enough)

/-- **English:** the outer call still has its room while the inner one runs, so the claim has both of them in it, 320 + 352. The two inner calls come one after the other, so they count once. -/
theorem twice_returns (x : UInt64) : Returns fromJS twice.bytes x (x + x + (x + x)) 672 := by
  refine claim (by decide +kernel) rfl rfl rfl (by decide) ⟨trivial, trivial⟩ (fun _ h => h) rfl fun caller rest gave left size mem enough _ _ _ _ => ⟨mem, ?_, (fun _ _ h => nomatch h), fun _ _ => rfl⟩
  rw [show twice.bytes.length = 163 by decide +kernel]
  refine .trans (begins (by decide)) ?_
  rw [Module.enter, show BitVec.ofNat 64 (twice.place 0) = 123 by decide +kernel]
  refine .trans (starts (k := 0) (cost := 320) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by omega)) ?_
  let x := x.toBitVec
  let s (place : Word) (pile gave : List Word) : Core := ⟨twice, ⟨0, place, [x], pile, 0⟩, caller :: rest, gave, left - 320, size⟩
  does (.get 0) then s 132 [x] gave
  refine .trans (calls (place := 132) (k := 1) (to := 150) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (Nat.le_refl 1)) ?_
  refine .trans (twice_inner x (by omega)) ?_
  refine .trans (calls (place := 138) (k := 1) (to := 150) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (Nat.le_refl 1)) ?_
  refine .trans (twice_inner (x + x) (by omega)) ?_
  exact goes_back (place := 144) (cost := 320) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) rfl (by omega)

/-! ## Twice a number, in as many rounds as the number says -/

/-- The second function takes its own place again and again, with one less to go and two more counted. -/
def rounds : Module :=
  [⟨1, 0, 1, [.get 0, .const 0, .jump 1]⟩, ⟨2, 0, 1, [.const 0, .get 0, .work .lt, .when, .get 0, .const 1, .work .sub, .get 1, .const 2, .work .add, .jump 1, .done, .get 1]⟩]

theorem rounds_inner {mine lent : Word → Prop} {caller : Frame} {rest : List Frame} {gave : List Word} {left size : Nat} {m : Mem 64} (enough : 416 ≤ left) (n : Nat) (x sum : Word) (is : x.toNat = n) :
    Path fromJS (row 0 181) mine lent (⟨rounds, ⟨1, 147, [x, sum], [], 0⟩, caller :: rest, gave, left, size⟩, m)
      (⟨rounds, { caller with pile := (x + x + sum) :: caller.pile }, rest, [x + x + sum], left, size⟩, m) := by
  refine .trans (starts (k := 0) (cost := 416) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) enough) ?_
  let s (place : Word) (pile : List Word) (open_ : Nat := 0) : Core := ⟨rounds, ⟨1, place, [x, sum], pile, open_⟩, caller :: rest, gave, left - 416, size⟩
  does (.const 0) then s 156 [0]
  does (.get 0) then s 158 [x, 0]
  does (.work .lt) then s 159 [if 0 < x then 1 else 0]
  cases n with
  | zero =>
    obtain rfl : x = 0 := BitVec.eq_of_toNat_eq is
    refine .trans (goes_past (to := 178) (by decide +kernel) (by decide) (by decide) (by decide +kernel)) ?_
    does (.get 1) then s 180 [sum]
    rw [show (0 : Word) + 0 + sum = sum by simp]
    exact goes_back (cost := 416) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) rfl (Nat.sub_add_cancel enough)
  | succ n =>
    rw [show (if 0 < x then 1 else 0 : Word) = 1 from ite_eq_left (by show (0 : Word).toNat < x.toNat; rw [is]; exact Nat.succ_pos n)]
    refine .trans (goes_in (by decide +kernel) (by decide) (by decide) (by decide)) ?_
    does (.get 0) then s 163 [x] 1
    does (.const 1) then s 165 [1, x] 1
    does (.work .sub) then s 166 [x - 1] 1
    does (.get 1) then s 168 [sum, x - 1] 1
    does (.const 2) then s 170 [2, sum, x - 1] 1
    does (.work .add) then s 171 [sum + 2, x - 1] 1
    refine .trans (jumps (k := 1) (cost := 416) (to := 147) (by decide +kernel) (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel) (Nat.le_refl 2) (Nat.sub_add_cancel enough)) ?_
    have next := rounds_inner (mine := mine) (lent := lent) (caller := caller) (rest := rest) (gave := gave) (size := size) (m := m) enough n (x - 1) (sum + 2) (by rw [BitVec.toNat_sub, is]; simp; omega)
    rwa [show x - 1 + (x - 1) + (sum + 2) = x + x + sum by
      rw [show (2 : Word) = 1 + 1 by decide]; simp only [BitVec.sub_eq_add_neg]
      rw [show x + -1 + (x + -1) + (sum + (1 + 1)) = x + x + sum + ((1 + -1) + (1 + -1)) by ac_rfl]; simp] at next

/-- **English:** up to 2⁶⁴ − 1 rounds, and it takes no more room for calls than one round has. `return_call` gives its own room back before the next round starts. -/
theorem rounds_returns (x : UInt64) : Returns fromJS rounds.bytes x (x + x) 416 := by
  refine claim (by decide +kernel) rfl rfl rfl (by decide) ⟨trivial, trivial⟩ (fun _ h => h) rfl fun caller rest gave left size mem enough _ _ _ _ => ⟨mem, ?_, (fun _ _ h => nomatch h), fun _ _ => rfl⟩
  rw [show rounds.bytes.length = 181 by decide +kernel]
  refine .trans (begins (by decide)) ?_
  rw [Module.enter, show BitVec.ofNat 64 (rounds.place 0) = 124 by decide +kernel]
  refine .trans (starts (k := 0) (cost := 352) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by omega)) ?_
  let y := x.toBitVec
  let s (place : Word) (pile : List Word) : Core := ⟨rounds, ⟨0, place, [y], pile, 0⟩, caller :: rest, gave, left - 352, size⟩
  does (.get 0) then s 133 [y]
  does (.const 0) then s 135 [0, y]
  refine .trans (jumps (k := 1) (cost := 352) (to := 147) (by decide +kernel) (by decide) (by decide) rfl rfl (by decide +kernel) (by decide +kernel) (Nat.le_refl 2) (Nat.sub_add_cancel (by omega))) ?_
  have := rounds_inner (mine := (Passed.memory x).Has) (lent := Passed.Lends x) (caller := caller) (rest := rest) (gave := gave) (size := size) (m := mem) enough y.toNat y 0 rfl
  rwa [show y + y + 0 = y + y by simp] at this

/-! ## A byte in memory -/

/-- It gets a block, as its length and its address, and gives the same two numbers back. -/
def clear : Module := [⟨2, 0, 2, [.get 1, .wrap, .const 0, .store 0, .get 0, .get 1]⟩]

/-- **Math:** Returns(fromJS, bytes(clear), b, b[0 ↦ 0], 384), for every b with |b| > 0

**English:** it puts a 0 in the first box of a block, and leaves everything else alone. The address has 64 bits in the claim and only 32 in the instruction. The caller hands over only boxes that are there, so nothing gets lost. -/
theorem clear_returns (b : Buf) (some_ : 0 < b.size) : Returns fromJS clear.bytes b (b.set 0 0 some_) 384 := by
  have first : (Passed.memory b).Has b.address := by
    intro none_
    exact nomatch none_.symm.trans ((Buf.memory_at b b.address).trans (dite_eq_left (by simpa using some_)))
  refine claim (by decide +kernel) rfl rfl rfl (by decide) ⟨trivial, trivial⟩ ?_ rfl fun caller rest gave left size mem enough small has _ near => ⟨fun a => if a = b.address then 0 else mem a, ?_, ?_, ?_⟩
  · intro a h none_
    refine h ((Buf.memory_at (b.set 0 0 some_) a).trans (dite_eq_right fun i => ?_))
    exact nomatch none_.symm.trans ((Buf.memory_at b a).trans (dite_eq_left i))
  · have low := near _ (.inl first)
    rw [show clear.bytes.length = 127 by decide +kernel]
    refine .trans (begins (by decide)) ?_
    rw [Module.enter, show BitVec.ofNat 64 (clear.place 0) = 107 by decide +kernel]
    refine .trans (starts (k := 0) (cost := 384) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) enough) ?_
    let n : Word := BitVec.ofNat 64 b.size
    let p : Word := b.address
    have same : b.address.setWidth 64 = p := BitVec.setWidth_eq _
    have words : Passed.words 64 b = [n, p] := by show [n, b.address.setWidth 64] = _; rw [same]
    have words' : Passed.words 64 (b.set 0 0 some_) = [n, p] := words
    rw [words, words']
    let s (place : Word) (pile : List Word) : Core := ⟨clear, ⟨0, place, [n, p], pile, 0⟩, caller :: rest, gave, left - 384, size⟩
    have fits : (p.setWidth 32).setWidth 64 = p := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; have : p.toNat < size := low; omega)
    have there : BitVec.ofNat 64 (p.toNat + (0 : BitVec 32).toNat) = b.address := by simp [p]
    does (.get 1) then s 116 [p]
    does .wrap then s 117 [(p.setWidth 32).setWidth 64]
    rw [fits]
    does (.const 0) then s 119 [0, p]
    refine .trans (puts (k := 0) (by decide +kernel) (by decide) (by decide) (Nat.succ_le_of_lt low) (by rw [there]; exact first)) ?_
    rw [there]
    does (.get 0) then s 124 [n]
    does (.get 1) then s 126 [p, n]
    exact goes_back (cost := 384) (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) rfl (Nat.sub_add_cancel enough)
  · intro a v h
    have h := (Buf.memory_at (b.set 0 0 some_) a).symm.trans h
    by_cases i : (a - b.address).toNat < b.size
    · have h := Option.some.inj ((dite_eq_left i).symm.trans h)
      have h := (congrArg UInt8.toBitVec (Buf.getElem_items_set b 0 _ 0 some_ i)).symm.trans h
      show (if a = b.address then 0 else mem a) = v
      by_cases e : a = b.address
      · rw [ite_eq_left e, ← h, ite_eq_left (by rw [e]; simp)]; rfl
      · rw [ite_eq_right e, ← h, ite_eq_right fun z => e (by have := BitVec.eq_of_toNat_eq (x := a - b.address) (y := 0) z.symm; rw [← BitVec.sub_add_cancel a b.address, this]; simp)]
        exact has a _ ((Buf.memory_at b a).trans (dite_eq_left i))
    · exact nomatch (dite_eq_right i).symm.trans h
  · intro a h
    exact ite_eq_right fun (e : a = b.address) => h (e ▸ first)

/-! ## What nobody can claim

"Not `Returns`" means that nobody can prove such a claim, whatever they try. -/

/-- A module that an engine refuses, because the answer has 32 bits, and the function says 64. -/
def refused : Module := [⟨1, 0, 1, [.get 0, .wrap]⟩]

/-- **English:** no claim about a file that engines refuse, whatever the claim says. Nobody could ever call that code. Without `accepted` in `Returns`, every claim about it would be true. -/
theorem refused_never {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (n : Nat) : ¬ Returns fromJS refused.bytes x y n := by
  intro r
  obtain ⟨m, bytes, fine, -⟩ := r.accepted
  cases Module.bytes_once fine.short (by decide +kernel) bytes
  exact absurd fine (by decide +kernel)

/-- And none about a file without anything in it. -/
theorem empty_never {α β : Type} [Passed α] [Passed β] (x : α) (y : β) (n : Nat) : ¬ Returns fromJS [] x y n := by
  intro r
  obtain ⟨m, bytes, -⟩ := r.accepted
  have := congrArg List.length bytes
  simp [Module.bytes, Module.front] at this

/-- **English:** the claim has to be about as many numbers as the function gets. JavaScript fills in what's missing with an error, and leaves out what's too much. -/
theorem two_never (x x' y : UInt64) (n : Nat) : ¬ Returns fromJS double.bytes (x, x') y n := by
  intro r
  obtain ⟨m, bytes, fine, f, first, gets, -⟩ := r.accepted
  cases Module.bytes_once fine.short (by decide +kernel) bytes
  cases first; exact absurd (show 1 = 2 from gets) (by decide)

/-- Somebody calls it with 5, from place 2⁴⁰, with so much room for calls. Every box of the memory has the same byte in it. The run stops when it's back, when it can't go on, or after 30 steps. -/
def tryOut (m : Module) (room : Nat) (byte : Byte := 7) : fromJS.chip.S :=
  runFor (fromJS.until (BitVec.ofNat 64 (2 ^ 40))) 30 (justCalled m [5] (BitVec.ofNat 64 (2 ^ 40)) room fun _ => byte)

/-- If the code stops somewhere else than at the caller, or with another answer, then the claim is wrong. -/
theorem caught {m : Module} (fine : m.Fine) {f : Function} (first : m.head? = some f) (gets : f.gets = 1) {y : UInt64} {room : Nat} (byte : Byte)
    (stop : ((fromJS.until (BitVec.ofNat 64 (2 ^ 40))).step (tryOut m room byte)).isNone)
    (wrong : ¬ ((tryOut m room byte).1.now.place = BitVec.ofNat 64 (2 ^ 40) ∧ (tryOut m room byte).1.gave[0]?.getD 0 = y.toBitVec)) : ¬ Returns fromJS m.bytes (5 : UInt64) y room := by
  intro r
  have call := is_a_call (x := (5 : UInt64)) (mem := fun _ => byte) fine first gets (fun _ _ h => nomatch h) nofun (fun _ h => (h rfl).elim) (fun a h => h.elim (fun h => (h rfl).elim) fun ⟨_, h, _⟩ => nomatch h)
    (back := BitVec.ofNat 64 (2 ^ 40)) (Nat.le_trans fine.2.2.1 (by decide)) room
  obtain ⟨t, run, back, has, -⟩ := r.answers _ _ _ call
  have stop' : (fromJS.until (BitVec.ofNat 64 (2 ^ 40))).step t = none := ite_eq_left (c := fromJS.BackAt (BitVec.ofNat 64 (2 ^ 40)) t) back
  have same : t = tryOut m room byte := by
    have r := one_end (runFor_reaches 30 _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  refine wrong (same ▸ ⟨back, ?_⟩)
  have := has.words 0 Nat.one_pos
  rw [show fromJS.answer[0]? = _ from answer_at (by decide)] at this
  exact Option.some.inj this

/-- **English:** one less than it needs, and the claim is false. -/
theorem too_little_room : ¬ Returns fromJS double.bytes (5 : UInt64) (10 : UInt64) 351 := caught (by decide +kernel) rfl rfl 7 (by decide +kernel) (by decide +kernel)

/-- With inner calls, too: 320 for the outer call and 352 for each inner one. -/
theorem too_little_for_two : ¬ Returns fromJS twice.bytes (5 : UInt64) (20 : UInt64) 671 := caught (by decide +kernel) rfl rfl 7 (by decide +kernel) (by decide +kernel)

/-- Another answer than the right one. -/
theorem wrong_answer : ¬ Returns fromJS double.bytes (5 : UInt64) (11 : UInt64) 352 := caught (by decide +kernel) rfl rfl 7 (by decide +kernel) (by decide +kernel)

/-- It takes its argument for an address, and gives the byte that's there. An engine takes this file, because only the claim says which boxes are the function's. -/
def peek : Module := [⟨1, 0, 1, [.get 0, .wrap, .load 0]⟩]

/-- **English:** nobody lent it that box. So there's something else in it for every caller, and no answer is right for all of them. -/
theorem peek_never (y : UInt64) : ¬ Returns fromJS peek.bytes (5 : UInt64) y 352 := by
  by_cases h : y = 7
  · exact caught (by decide +kernel) rfl rfl 8 (by decide +kernel) (by rw [h]; decide +kernel)
  · exact caught (by decide +kernel) rfl rfl 7 (by decide +kernel) fun r => h (UInt64.toBitVec_inj.1 (r.2.symm.trans (by decide +kernel)))

end Tests.Wasm
