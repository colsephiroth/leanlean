import Tests.Tools
import Tests.Functions

/-! `double` and `good`, all the way from Lean to the bytes that an Arm core runs. `Cheats.lean` tries to get wrong code past
the same promise. -/

namespace Tests.Arm
open LeanLean Compile LeanLean.Arm

/-- No boxes of the stack are no boxes at all. So a claim that doesn't mention the stack is about a function that gets none, as long as all of its numbers are in registers. -/
theorem no_stack {c : Core} {a more : Word} : ¬ (bare.stack c 0 a ∨ row more 0 a) := fun h => h.elim (Nat.not_lt_zero _) (Nat.not_lt_zero _)

/-- What the last `cmp` wrote down, if there was none. Nothing here depends on it. -/
def noFlags : Flags := ⟨false, false, false, false⟩

/-! ## `double`: only arithmetic -/

compile_def double for arm

/-- Eight bytes: `add x0, x0, x0` and `ret`. -/
example : double.arm.code = [0x00, 0x00, 0x00, 0x8b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every x, calling the code with x always comes back, with double(x)

**English:** the machine code of `double` does what `double` does, and it's Safe. -/
theorem double_compiled (x : UInt64) : Returns bare double.arm.code x (double x) := double.arm.compiled x

/-- What's proved about the Lean function holds for the machine code too. -/
theorem double_code_doubles (x : UInt64) : Returns bare double.arm.code x (2 * x) := double_eq x ▸ double_compiled x

/-- The promise isn't empty: there is a way to call it. Here the code is at address 0, and the caller at 100. -/
theorem double_can_be_called (x : UInt64) : ∃ s, Call bare double.arm.code 0 100 x s := by
  refine ⟨(⟨fun r => if r = 0 then x.toBitVec else 100, 2048, noFlags, 0, fun _ => false⟩, testMem double.arm.code),
    testMem_loaded (by decide), rfl, ⟨?_, nofun, nofun⟩, ⟨fun _ _ => rfl, rfl, rfl, (by decide : (2048 : Word).toNat % 16 = 0)⟩, fun _ h => absurd rfl h, outside_code (by decide),
    fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
  intro i hi
  match i, hi with | 0, _ => rfl

/-! ## `good`: it changes memory that it owns -/

compile_def good for arm

/-- Twelve bytes: `mov x9, #7`, `strb w9, [x1]` and `ret`. A block comes in as its length in `x0` and its address in `x1`. -/
example : good.arm.code = [0xe9, 0x00, 0x80, 0xd2,  0x29, 0x00, 0x00, 0x39,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b always comes back, with good(b) = b[0 ↦ 7]. For every a outside
b's memory, mem(a) stays as it was.

**English:** the machine code of `good` does what `good` does, changes no memory apart from the block, and it's Safe. -/
theorem good_compiled (b : Buf) (h : 0 < b.size) : Returns bare good.arm.code b (good b h) := good.arm.compiled b h

/-- The same, without any of our own words for memory.

**Math:** let s be any state that calls the code with b. The run ends in a state t with mem(t) = mem(s)[x1(s) ↦ 7], x0(t) =
x0(s) and x1(t) = x1(s).

**English:** when it comes back, the byte at the block's address is 7, and every other byte in the whole memory is what it was. -/
theorem good_changes_one_byte (b : Buf) (h : 0 < b.size) (place back : Word) (s : chip.S)
    (call : Call bare good.arm.code place back b s) :
    ∃ t, (bare.until back).Reaches s t ∧ t.1.pc = back ∧ t.2 (s.1.x 1) = 7 ∧ (∀ a, a ≠ s.1.x 1 → t.2 a = s.2 a) ∧
      t.1.x 0 = s.1.x 0 ∧ t.1.x 1 = s.1.x 1 := by
  obtain ⟨t, run, back, has, rest, -⟩ := (good_compiled b h).answers place back s call
  have x0 := Option.some.inj (call.argument.words 0 (by decide : 0 < 2))
  have x1 : s.1.x 1 = b.address := Option.some.inj (call.argument.words 1 (by decide : 1 < 2))
  refine ⟨t, run, back, ?_, fun a ne => ?_, (Option.some.inj (has.words 0 (by decide : 0 < 2))).trans x0.symm,
    (Option.some.inj (has.words 1 (by decide : 1 < 2))).trans x1.symm⟩
  · refine has.memory _ 7 ?_
    have : (b.address - (good b h).address).toNat = 0 := by show (b.address - b.address).toNat = 0; simp
    simp only [Buf.memory_at, x1, this]
    exact (dite_eq_left (show 0 < (good b h).size from h)).trans (congrArg (some ∘ UInt8.toBitVec) (good_first b h))
  · by_cases ha : (a - b.address).toNat < b.size
    · have old := Buf.memory_at b a
      have new := Buf.memory_at (good b h) a
      rw [dite_eq_left ha] at old
      rw [dite_eq_left (show (a - (good b h).address).toNat < (good b h).size from ha)] at new
      have ne0 : (a - b.address).toNat ≠ 0 := by
        intro e; apply ne; rw [x1]
        have := b.address.isLt; have := a.isLt
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub] at e; omega
      rw [has.memory a _ new, call.argument.memory a _ old]
      exact congrArg UInt8.toBitVec (good_others b h _ ha ne0)
    · exact rest a (fun has => has (by rw [Buf.memory_at, dite_eq_right ha])) no_stack

/-- Not only when it comes back: at every moment of the run, memory outside the block is as it was. That goes for its own code too. -/
theorem good_never_damages (b : Buf) (h : 0 < b.size) (place back : Word) (s t : chip.S) (call : Call bare good.arm.code place back b s)
    (run : (bare.until back).Reaches s t) (a : Word) (block : ¬ (Passed.memory b).Has a) :
    t.2 a = s.2 a := by
  obtain ⟨own, safe⟩ := (good_compiled b h).safe place back s call
  exact safe.never_damages run a (·.elim block no_stack) id

/-! ## The others -/

compile_def quadruple for arm
compile_def plusTen for arm
compile_def four for arm
compile_def same for arm
compile_def Flag.raise for arm
example (x : UInt64) : Returns bare quadruple.arm.code x (quadruple x) := quadruple.arm.compiled x
example (b : Buf) (h : 5000 < b.size) : Returns bare four.arm.code b (four b h) := four.arm.compiled b h
example (f : Flag) : Returns bare Flag.raise.arm.code f f.raise := Flag.raise.arm.compiled f
example : same.arm.code = [0xc0, 0x03, 0x5f, 0xd6] := rfl

/-! Several arguments work here too. -/

compile_def addEight for arm
compile_def byteAt for arm
example (a b c d e f g h : UInt64) : Returns bare addEight.arm.code (a, b, c, d, e, f, g, h) (addEight a b c d e f g h) := addEight.arm.compiled a b c d e f g h
example (b : Buf) (i : Nat) (h : i < b.size) (i_fits : i < 2 ^ 64) : Returns bare byteAt.arm.code (Lent.mk b, i) (byteAt b i h) := byteAt.arm.compiled b i h i_fits

end Tests.Arm
