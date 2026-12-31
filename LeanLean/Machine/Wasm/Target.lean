import LeanLean.Machine.Wasm
import LeanLean.Machine.Call

/-! # Layer 5: calling a function in a WebAssembly module from JavaScript -/

namespace LeanLean.Wasm

/-- Argument number `i` is in local `i`. -/
@[irreducible] def arguments : List (Core → Word) := (List.range 1000).map fun i c => c.now.locals[i]?.getD 0

/-- Answer number `i` is the one that the last function gave as number `i`. -/
@[irreducible] def answers : List (Core → Word) := (List.range 1000).map fun i c => c.gave[i]?.getD 0

/-- `code` is the whole file, and somebody calls function 0 in it, the one that JavaScript knows as `run`. In JavaScript, that's

```
const { instance } = await WebAssembly.instantiate(code, { js: { memory } })
instance.exports.run(…)
```

**English:**
- The places are the numbers of the bytes in the file, so `place` is always 0. `back` stands for wherever JavaScript goes on. That's outside of the file.
- The arguments are the first locals, and the answers are what the function gives back, in the same order. Both are numbers of 64 bits. JavaScript has those as `BigInt`. There can be a thousand of each.
- An engine has taken the file, and the function has as many locals as it has arguments. Nothing is on its pile yet.
- There's no slip and no stack in memory. The engine keeps all of that to itself. When the function comes back, whoever called has everything as it was, with the answers on top, and there's as much room for calls as before.
- A box is there if its number is below the size of the memory. So the caller has to hand over only memory that's really there. An address in WebAssembly has 32 bits, so there's never more than 4 GB. And if there's that
  much, the very last box doesn't count. The specification has nothing against that one, but one of the compilers in Safari's engine stops a program that goes there.
- `stack` in a claim is how much room for calls it needs, with 256 and more for each call. It's no memory here, but the engine has to have that much left.
- An engine refuses some files. So a claim says that this one gets taken, and that the function gets and gives as many numbers as the claim is about. -/
abbrev fromJS : Target 64 where
  chip := machine
  pc c := c.now.place
  argument := arguments
  answer := answers
  called code place back s := place = 0 ∧ s.1.file.bytes = code ∧ s.1.file.Fine ∧ s.1.size < 2 ^ 32 ∧
    (∃ f ∈ s.1.file.head?, s.1.now.locals.length = f.gets) ∧ s.1.now.number = 0 ∧ s.1.now.pile = [] ∧ s.1.now.open_ = 0 ∧ ∃ caller ∈ s.1.waiting.head?, caller.place = back
  slip _ _ := False
  stack _ _ _ := False
  kept c c' := ∃ caller rest, c.waiting = caller :: rest ∧
    c' = { c with now := { caller with pile := c'.gave.reverse ++ caller.pile }, waiting := rest, gave := c'.gave }
  elsewhere := some fun c => c.file.code
  stays := by
    rintro _ ⟨⟩ s t es st
    exact congrArg Module.code (machine_file st)
  there c a := a.toNat < c.size
  enough c n := n ≤ c.left
  accepts code gets gives := ∃ m : Module, m.bytes = code ∧ m.Fine ∧ ∃ f ∈ m.head?, f.gets = gets ∧ f.gives = gives

/-- A state in which somebody has just called function 0 of a module with these numbers. Everything that a claim doesn't mention is as empty as it can be. -/
def justCalled (m : Module) (args : List Word) (back : Word) (stack : Nat) (mem : Mem 64) : fromJS.chip.S :=
  (⟨m, ⟨0, 0, args, [], 0⟩, [⟨0, back, [], [], 0⟩], [], stack, 2 ^ 32 - 1⟩, mem)

private theorem range_at {β : Type} (f : Nat → β) {n i : Nat} (h : i < n) : ((List.range n).map f)[i]? = some (f i) := by rw [List.getElem?_map, List.getElem?_range h]; rfl

theorem argument_at {i : Nat} (h : i < 1000) : arguments[i]? = some fun c => c.now.locals[i]?.getD 0 := by unfold arguments; exact range_at (fun i (c : Core) => c.now.locals[i]?.getD 0) h
theorem answer_at {i : Nat} (h : i < 1000) : answers[i]? = some fun c => c.gave[i]?.getD 0 := by unfold answers; exact range_at (fun i (c : Core) => c.gave[i]?.getD 0) h
theorem many_arguments : fromJS.argument.length = 1000 := by show arguments.length = _; unfold arguments; exact (List.length_map _).trans List.length_range

/-- **English:** that's a proper call, if an engine takes the file, the function gets as many numbers as there are in the argument, and the argument's memory is there. -/
theorem is_a_call {α : Type} [Passed α] {m : Module} (fine : m.Fine) {f : Function} (first : m.head? = some f) {x : α} (gets : f.gets = (Passed.words 64 x).length) {mem : Mem 64}
    (has : (Passed.memory x).In mem) (lent : ∀ c ∈ Passed.lent x, c.In mem) (apart : ∀ a : Word, (Passed.memory x).Has a → ¬ Passed.Lends x a)
    (near : ∀ a : Word, (Passed.memory x).Has a ∨ Passed.Lends x a → a.toNat < 2 ^ 32 - 1) {back : Word} (outside : m.bytes.length ≤ back.toNat) (stack : Nat) :
    Call fromJS m.bytes 0 back x (justCalled m (Passed.words 64 x) back stack mem) stack := by
  have few : f.gets ≤ 1000 := (fine.2.2.2 f (List.mem_of_mem_head? first)).1
  have short := fine.2.2.1
  refine ⟨fun i hi => ?_, rfl, ⟨fun i hi => ?_, has, lent⟩, ⟨rfl, rfl, fine, (by show 2 ^ 32 - 1 < 2 ^ 32; decide), ⟨f, first, gets.symm⟩, rfl, rfl, rfl, _, rfl, rfl⟩, fun a h => ⟨id, apart a h, id⟩, ?_,
    fun _ h => h.elim (·.elim) (·.elim), fun a h => ?_, Nat.le_refl _⟩
  · show m.bytes[(0 + BitVec.ofNat 64 i).toNat]?.getD 0 = _
    rw [show (0 + BitVec.ofNat 64 i).toNat = i by simp; omega, List.getElem?_eq_getElem hi]; rfl
  · have : fromJS.argument[i]? = _ := argument_at (by omega)
    unfold Target.number
    rw [this]
    show some ((Passed.words 64 x)[i]?.getD 0) = _
    rw [List.getElem?_eq_getElem hi]; rfl
  · unfold row; simpa using outside
  · rcases h with h | h | h | h
    · exact near a (.inl h)
    · exact h.elim (·.elim) (·.elim)
    · exact near a (.inr h)
    · exact h.elim

/-- **Math:** let Returns(code, x, y, n). If m has memory(x) and lent(x) in it, those two share no box, and all their boxes are below 2³² − 1, then there's a call of the code with x and n

**English:** no claim about WebAssembly is empty. Whenever the argument's memory fits into the memory that WebAssembly can have, somebody can call the code. The engine takes the file, there are as many locals as numbers in the
argument, and there can be as much room for calls as the claim asks for. What's left is up to a real engine: whether it really has that much room. -/
theorem can_be_called {α β : Type} [Passed α] [Passed β] {code : List Byte} {x : α} {y : β} {stack : Nat} (claim : Returns fromJS code x y stack) {mem : Mem 64}
    (has : (Passed.memory x).In mem) (lent : ∀ c ∈ Passed.lent x, c.In mem) (apart : ∀ a : Word, (Passed.memory x).Has a → ¬ Passed.Lends x a)
    (near : ∀ a : Word, (Passed.memory x).Has a ∨ Passed.Lends x a → a.toNat < 2 ^ 32 - 1) : ∃ s, Call fromJS code 0 (BitVec.ofNat 64 (2 ^ 40)) x s stack := by
  obtain ⟨m, rfl, fine, f, first, gets, -⟩ := claim.accepted
  exact ⟨_, is_a_call fine first gets has lent apart near (Nat.le_trans fine.2.2.1 (by decide)) stack⟩

end LeanLean.Wasm
