import Tests.Functions

/-! `double` and `good`, all the way from Lean to the bytes that an Arm core runs. `Cheats.lean` tries to get wrong code past
the same promise. -/

namespace Tests
open Leanlean Compile

/-! ## `double`: only arithmetic -/

compile_def double

/-- Eight bytes: `add x0, x0, x0` and `ret`. -/
example : double.code = [0x00, 0x00, 0x00, 0x8b,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every x, calling the code with x always comes back, with double(x)

**English:** the machine code of `double` does what `double` does, and it's Safe. -/
theorem double_compiled (x : UInt64) : Returns double.code x (double x) := double.compiled x

/-- What's proved about the Lean function holds for the machine code too. -/
theorem double_code_doubles (x : UInt64) : Returns double.code x (2 * x) := double_eq x ▸ double_compiled x

/-- The promise isn't empty: there is a way to call it. Here the code is at address 0, and the caller at 100. -/
theorem double_can_be_called (x : UInt64) : ∃ s, Call double.code 0 100 x s := by
  refine ⟨(⟨fun r => if r = 0 then x.toBitVec else 100, 0, fun _ => false⟩, fun a => double.code[a.toNat]?.getD 0),
    ?_, fun _ _ => rfl, rfl, rfl, ⟨?_, nofun, nofun⟩, fun _ h => absurd rfl h, rfl, by unfold row; decide⟩
  · intro i h
    have : i < 8 := h
    have e : (0 + BitVec.ofNat 64 i).toNat = i := by simp; omega
    show double.code[_]?.getD 0 = _
    rw [e, List.getElem?_eq_getElem h]; rfl
  · intro i hi
    match i, hi with | 0, _ => rfl

/-! ## `good`: it changes memory that it owns -/

compile_def good

/-- Twelve bytes: `mov x9, #7`, `strb w9, [x1]` and `ret`. A block comes in as its length in `x0` and its address in `x1`. -/
example : good.code = [0xe9, 0x00, 0x80, 0xd2,  0x29, 0x00, 0x00, 0x39,  0xc0, 0x03, 0x5f, 0xd6] := rfl

/-- **Math:** for every b with |b| > 0, calling the code with b always comes back, with good(b) = b[0 ↦ 7]. For every a outside
b's memory, mem(a) stays as it was.

**English:** the machine code of `good` does what `good` does, changes no memory apart from the block, and it's Safe. -/
theorem good_compiled (b : Buf) (h : 0 < b.size) : Returns good.code b (good b h) := good.compiled b h

/-- The same, without any of our own words for memory.

**Math:** let s be any state that calls the code with b. The run ends in a state t with mem(t) = mem(s)[x1(s) ↦ 7], x0(t) =
x0(s) and x1(t) = x1(s).

**English:** when it comes back, the byte at the block's address is 7, and every other byte in the whole memory is what it was. -/
theorem good_changes_one_byte (b : Buf) (h : 0 < b.size) (place back : Word) (s : arm.S)
    (call : Call good.code place back b s) :
    ∃ t, (armUntil back).Reaches s t ∧ t.1.pc = back ∧ t.2 (s.1.x 1) = 7 ∧ (∀ a, a ≠ s.1.x 1 → t.2 a = s.2 a) ∧
      t.1.x 0 = s.1.x 0 ∧ t.1.x 1 = s.1.x 1 := by
  obtain ⟨t, run, back, has, rest, -⟩ := (good_compiled b h).answers place back s call
  have x0 := call.argument.words 0 (by decide : 0 < 2)
  have x1 : s.1.x 1 = b.address := call.argument.words 1 (by decide : 1 < 2)
  refine ⟨t, run, back, ?_, fun a ne => ?_, (has.words 0 (by decide : 0 < 2)).trans x0.symm,
    (has.words 1 (by decide : 1 < 2)).trans x1.symm⟩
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
    · exact rest a fun has => has (by rw [Buf.memory_at, dite_eq_right ha])

/-- Not only when it comes back: at every moment of the run, memory outside the block is as it was. That goes for its own code too. -/
theorem good_never_damages (b : Buf) (h : 0 < b.size) (place back : Word) (s t : arm.S) (call : Call good.code place back b s)
    (run : (armUntil back).Reaches s t) (a : Word) (block : ¬ (Passed.memory b).Has a) :
    t.2 a = s.2 a := by
  obtain ⟨own, safe⟩ := (good_compiled b h).safe place back s call
  exact safe.never_damages run a block id

/-! ## Other functions -/

/-- It uses `double`, and a name for something on the way. -/
def quadruple (x : UInt64) : UInt64 :=
  let y := double x
  y + y
compile_def quadruple
example (x : UInt64) : Returns quadruple.code x (quadruple x) := quadruple.compiled x

def plusTen (x : UInt64) : UInt64 := x + 10
compile_def plusTen
example (x : UInt64) : Returns plusTen.code x (plusTen x) := plusTen.compiled x

/-- It uses `good`, and then changes three more bytes. The last one is too far for a single instruction. -/
def four (b : Buf) (h : 5000 < b.size) : Buf :=
  let c := good b (by omega)
  have hc : c.size = b.size := rfl
  ((c.set 1 8 (by omega)).set 4095 9 (by simp; omega)).set 5000 10 (by simp; omega)
compile_def four
example (b : Buf) (h : 5000 < b.size) : Returns four.code b (four b h) := four.compiled b h

/-- Doing nothing needs no code apart from `ret`. -/
def same (b : Buf) : Buf := b
compile_def same
example : same.code = [0xc0, 0x03, 0x5f, 0xd6] := rfl

/-! ### A piece of your own

The compiler never heard of this one. It's a byte with a permission, and that's enough. -/

structure Flag where
  place : Ptr UInt8
  value : Erased UInt8
  own   : Owns place value

noncomputable instance : Passed Flag where
  words f := [f.place.addr]
  memory f := f.place.holds f.value.out

def Flag.raise (f : Flag) : Flag := { f with value := .mk 1, own := f.place.write f.own 1 }
compile_def Flag.raise
example (f : Flag) : Returns Flag.raise.code f f.raise := Flag.raise.compiled f

/-! ## What it says no to

These are limits of today's compiler. None of these functions is wrong. -/

def triple (x : UInt64) : UInt64 := 3 * x
/--
error: I can't turn this into Arm code yet:
  3 * x
So far I only know the function's own argument, numbers, bytes that it loads, and +.
-/
#guard_msgs in
compile_def triple

def length (b : Buf) : UInt64 := .ofNat b.size
/--
error: 'Tests.length' forgets memory that it owns, and so far I can't give memory back.
If it only looks at that, mark the argument with @&. Then it's only lent.
-/
#guard_msgs in
compile_def length

def maybe (b : Buf) (h : 0 < b.size) : Buf := if b.size = 3 then b else b.set 0 7
/--
error: I can't turn this into Arm code yet:
  if b.size = 3 then b else b.set 0 7 h
So far I can't choose between two ways to go on.
-/
#guard_msgs in
compile_def maybe

end Tests
