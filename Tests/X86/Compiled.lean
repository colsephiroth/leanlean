import Tests.Tools
import Tests.Functions

/-! `double`, `good` and the others, all the way from Lean to the bytes that a normal PC or server runs. `Cheats.lean` tries to get wrong code
past the same promise, and `Native.lean` calls the bytes from a normal Lean program. -/

namespace Tests.X86
open LeanLean Compile LeanLean.X86

/-- No boxes of the stack are no boxes at all. So a claim that doesn't mention the stack is about a function that gets none, as long as all of its numbers are in registers. -/
theorem no_stack {c : Core} {a more : Word} : ¬ (linux.stack c 0 a ∨ row more 0 a) := fun h => h.elim (Nat.not_lt_zero _) (Nat.not_lt_zero _)

/-! ## `double`: only arithmetic -/

compile_def double

/-- Seven bytes: `mov rax, rdi`, `add rax, rdi` and `ret`. -/
example : double.code = [0x48, 0x89, 0xf8,  0x48, 0x01, 0xf8,  0xc3] := rfl

/-- **Math:** for every x, calling the code with x always comes back, with double(x)

**English:** the machine code of `double` does what `double` does, and it's Safe. -/
theorem double_compiled (x : UInt64) : Returns linux double.code x (double x) := double.compiled x

/-- What's proved about the Lean function holds for the machine code too. -/
theorem double_code_doubles (x : UInt64) : Returns linux double.code x (2 * x) := double_eq x ▸ double_compiled x

/-- One way to call some code: it's at address 0, the caller at 100, and the slip with the 100 on it at 300. `first` and `second` are in the
registers for the argument, and everything else holds 0. -/
def callWith (code : List Byte) (first second : Word) : chip.S :=
  (⟨fun q => if q = rsp then 300 else if q = rdi then first else if q = rsi then second else 0, 0, .ofAdd 0 0, fun _ => false, fun _ => 0, fun _ => 0⟩,
    testMem code)

/-- The promise isn't empty: there is a way to call it. -/
theorem double_can_be_called (x : UInt64) : Call linux double.code 0 100 x (callWith double.code x.toBitVec 0) := by
  refine ⟨testMem_loaded (by decide), rfl, ⟨?_, nofun, nofun⟩,
    ⟨fun _ _ => rfl, (by decide +kernel : wordAt (testMem double.code) 300 = 100)⟩, fun _ h => absurd rfl h, outside_code (by decide),
    fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  intro i hi
  match i, hi with | 0, _ => rfl

/-! ## `good`: it changes memory that it owns -/

compile_def good

/-- Twenty bytes: `mov eax, 7`, `mov [rsi], al`, `mov rax, rdi`, `mov rdx, rsi` and `ret`. A block comes in as its length in `rdi` and its
address in `rsi`, and goes back in `rax` and `rdx`. -/
example : good.code = [0x40, 0xb8, 0x07, 0x00, 0x00, 0x00,  0x40, 0x88, 0x86, 0x00, 0x00, 0x00, 0x00,  0x48, 0x89, 0xf8,  0x48, 0x89, 0xf2,
  0xc3] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b always comes back, with good(b) = b[0 ↦ 7]. For every a outside
b's memory, mem(a) stays as it was.

**English:** the machine code of `good` does what `good` does, changes no memory apart from the block, and it's Safe. -/
theorem good_compiled (b : Buf) (h : 0 < b.size) : Returns linux good.code b (good b h) := good.compiled b h

/-- The same, without any of our own words for memory.

**Math:** let s be any state that calls the code with b. The run ends in a state t with mem(t) = mem(s)[rsi(s) ↦ 7], rax(t) = rdi(s),
rdx(t) = rsi(s) and rsp(t) = rsp(s) + 8.

**English:** when it comes back, the byte at the block's address is 7, and every other byte in the whole memory is what it was. The answer is
the block's length and address, and the return address is off the stack. -/
theorem good_changes_one_byte (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S)
    (call : Call linux good.code place back b s) :
    ∃ t, (linux.until back).Reaches s t ∧ t.1.pc = back ∧ t.2 (s.1.r rsi) = 7 ∧ (∀ a, a ≠ s.1.r rsi → t.2 a = s.2 a) ∧
      t.1.r rax = s.1.r rdi ∧ t.1.r rdx = s.1.r rsi ∧ t.1.r rsp = s.1.r rsp + 8 := by
  obtain ⟨t, run, back, has, rest, kept⟩ := (good_compiled b h).answers place back s call
  have len := Option.some.inj (call.argument.words 0 (by decide : 0 < 2))
  have at_ : s.1.r rsi = b.address := Option.some.inj (call.argument.words 1 (by decide : 1 < 2))
  refine ⟨t, run, back, ?_, fun a ne => ?_, (Option.some.inj (has.words 0 (by decide : 0 < 2))).trans len.symm,
    (Option.some.inj (has.words 1 (by decide : 1 < 2))).trans at_.symm, kept.1⟩
  · refine has.memory _ 7 ?_
    have : (b.address - (good b h).address).toNat = 0 := by show (b.address - b.address).toNat = 0; simp
    simp only [Buf.memory_at, at_, this]
    exact (dite_eq_left (show 0 < (good b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) (good_first b h))
  · by_cases ha : (a - b.address).toNat < b.size
    · have old := Buf.memory_at b a
      have new := Buf.memory_at (good b h) a
      rw [dite_eq_left ha] at old
      rw [dite_eq_left (show (a - (good b h).address).toNat < (good b h).size from ha)] at new
      have ne0 : (a - b.address).toNat ≠ 0 := by
        intro e; apply ne; rw [at_]
        have := b.address.isLt; have := a.isLt
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub] at e; omega
      rw [has.memory a _ new, call.argument.memory a _ old]
      exact congrArg UInt8.toBitVec (good_others b h _ ha ne0)
    · exact rest a (fun has => has (by rw [Buf.memory_at, dite_eq_right ha])) no_stack

/-- Not only when it comes back: at every moment of the run, memory outside the block is as it was. That goes for its own code and the slip with
the return address too. -/
theorem good_never_damages (b : Buf) (h : 0 < b.size) (place back : Word) (s t : chip.S) (call : Call linux good.code place back b s)
    (run : (linux.until back).Reaches s t) (a : Word) (block : ¬ (Passed.memory b).Has a) :
    t.2 a = s.2 a := by
  obtain ⟨own, safe⟩ := (good_compiled b h).safe place back s call
  exact safe.never_damages run a (·.elim block no_stack) id

/-! ## The others -/

compile_def quadruple
compile_def plusTen
compile_def four
compile_def same
compile_def Flag.raise
example (x : UInt64) : Returns linux quadruple.code x (quadruple x) := quadruple.compiled x
example (x : UInt64) : Returns linux plusTen.code x (plusTen x) := plusTen.compiled x
example (b : Buf) (h : 5000 < b.size) : Returns linux four.code b (four b h) := four.compiled b h
example (f : Flag) : Returns linux Flag.raise.code f f.raise := Flag.raise.compiled f

/-- Doing nothing isn't free here, because the answer goes in other registers than the argument: `mov rax, rdi`, `mov rdx, rsi`, `ret`. -/
example : same.code = [0x48, 0x89, 0xf8,  0x48, 0x89, 0xf2,  0xc3] := rfl

/-- This is the biggest number that there's room for. -/
def plusMany (x : UInt64) : UInt64 := x.wrappingAdd 4294967295
compile_def plusMany
example (x : UInt64) : Returns linux plusMany.code x (plusMany x) := plusMany.compiled x

end Tests.X86
