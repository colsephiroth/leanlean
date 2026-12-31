import LeanLean.Machine.Hardware

/-! # Layer 3: WebAssembly

WebAssembly isn't a chip. It's a made-up machine that every browser has inside, and the browser's engine turns its code into code for the real chip. For a program, that makes no difference: there are
instructions, and each of them does something. So it's described here like the chips, after the WebAssembly specification (version 3.0). There are only the twenty-eight instructions that a compiler of ours needs. Anything else
counts as an instruction without a meaning.

Four things are different from a chip:

- **The code isn't in memory.** It's in a file of its own, called a module, and no instruction can read or change that. A place in the code is the number of a byte in this file.
- **There are no registers.** Each call of a function has its own numbered locals, and a pile of numbers that instructions take from and put on.
- **The engine keeps track of calls,** where no program can get at it. There's only so much room for that.
- **The engine looks at the whole file before it runs any of it,** and refuses it if something in there doesn't fit. `Module.Fine` says when it takes one.

This description is trusted. `scripts/chips/compare_wasm.py` compares it with real engines, and with an assembler that other people wrote.
-/

namespace LeanLean.Wasm

/-- What works out one number from two. All numbers here have 64 bits, and none of them has a sign. -/
inductive Op where
  /-- `i64.add` -/
  | add
  /-- `i64.sub` -/
  | sub
  /-- `i64.mul` -/
  | mul
  /-- `i64.div_u` -/
  | div
  /-- `i64.rem_u`: what's left over after dividing. -/
  | rem
  /-- `i64.and` -/
  | and
  /-- `i64.or` -/
  | or
  /-- `i64.xor` -/
  | xor
  /-- `i64.shl`: move the bits of the first number to the left. How far is in the lowest six bits of the second one. -/
  | shl
  /-- `i64.shr_u`: the same to the right, with zeros in front. -/
  | shr
  /-- `i64.eq`: 1 if both are the same, and 0 if not. -/
  | eq
  /-- `i64.lt_u`: 1 if the first one is below the second one, and 0 if not. -/
  | lt
  deriving DecidableEq, Repr

inductive Instr where
  /-- `local.get i`: put local `i` on the pile. -/
  | get (i : BitVec 32)
  /-- `local.set i`: take a number off the pile, and put it in local `i`. -/
  | set (i : BitVec 32)
  /-- `local.tee i`: the same, but leave it on the pile too. -/
  | tee (i : BitVec 32)
  /-- `i64.const v`: put a number on the pile. -/
  | const (v : Word)
  /-- Take two numbers, and put back what comes out. The first number is the one below. -/
  | work (o : Op)
  /-- `select`: take a yes or no and two numbers. Put the lower one of the two back if it's a yes, and the upper one if it's a no. -/
  | select
  /-- `i32.wrap_i64`: keep only the lowest 32 bits. -/
  | wrap
  /-- `i64.extend_i32_u`: the same number with 32 more zeros in front. -/
  | extend
  /-- `i64.load8_u i`: take an address, and load the byte that's `i` boxes after it. -/
  | load (i : BitVec 32)
  /-- `i64.load i`: the same for eight bytes, as one number. -/
  | loadWord (i : BitVec 32)
  /-- `i64.store8 i`: take a number and an address below it, and store the lowest byte of the number `i` boxes after the address. -/
  | store (i : BitVec 32)
  /-- `i64.store i`: the same for all eight bytes, lowest first. -/
  | storeWord (i : BitVec 32)
  /-- `if`: take a yes or no. After a no, go on after the `end` that belongs to it. -/
  | when
  /-- `end`: the end of an `if`, or of the whole function. At the end of a function, go back to whoever called. -/
  | done
  /-- `call f`: call function number `f`. Its arguments come off the pile, and its answers go on it. -/
  | call (f : BitVec 32)
  /-- `return`: go back to whoever called. -/
  | ret
  /-- `return_call f`: call function number `f`, and have it go back to whoever called this one. -/
  | jump (f : BitVec 32)
  /-- The front of a function's code: how many locals it has on top of its arguments. In the specification that's not an instruction, but the first thing in a function. Here it's a step like the others. -/
  | locals (n : BitVec 32)
  deriving DecidableEq, Repr

/-! ## Which bytes stand for which instruction -/

/-- **Math:** the digits of n in base 128, lowest first, with 128 added to each but the last. At most k + 1 digits.

**English:** WebAssembly writes a number in as few bytes as it needs. Each byte has seven bits of it, and the eighth bit says if there's more to come. -/
def short : Nat → Nat → List Byte
  | 0, n => [BitVec.ofNat 8 n]
  | k + 1, n => if n < 128 then [BitVec.ofNat 8 n] else BitVec.ofNat 8 (128 + n % 128) :: short k (n / 128)

/-- **English:** the same number, but always in five bytes. The specification allows that. So the bytes in front of something don't get longer if the number in there grows. -/
def five (n : BitVec 32) : List Byte :=
  [1#1 ++ n.extractLsb' 0 7, 1#1 ++ n.extractLsb' 7 7, 1#1 ++ n.extractLsb' 14 7, 1#1 ++ n.extractLsb' 21 7, 0#4 ++ n.extractLsb' 28 4]

/-- **English:** the number in an `i64.const`. That one has a sign, so the highest one of the last seven bits counts for all bits in front of it. -/
def signed : Nat → Word → List Byte
  | 0, v => [0#1 ++ v.extractLsb' 0 7]
  | k + 1, v => if v = (v.extractLsb' 0 7).signExtend 64 then [0#1 ++ v.extractLsb' 0 7] else (1#1 ++ v.extractLsb' 0 7) :: signed k (v.sshiftRight 7)

def Op.byte : Op → Byte
  | add => 0x7c | sub => 0x7d | mul => 0x7e | div => 0x80 | rem => 0x82
  | and => 0x83 | or => 0x84 | xor => 0x85 | shl => 0x86 | shr => 0x88
  | eq => 0x51 | lt => 0x54

namespace Instr

/-- The bytes of an instruction, from 1 to 11 of them. The second byte of a load or a store says that the address is most likely a multiple of 8, or that it can be any address. Engines may go by that to be faster, and what
happens is always the same.

Many instructions can be written in more than one way. This is the only way that has a meaning here. -/
def bytes : Instr → List Byte
  | get i => 0x20 :: short 4 i.toNat
  | set i => 0x21 :: short 4 i.toNat
  | tee i => 0x22 :: short 4 i.toNat
  | const v => 0x42 :: signed 9 v
  | work o => [o.byte]
  | select => [0x1b]
  | wrap => [0xa7]
  | extend => [0xad]
  | load i => 0x31 :: 0 :: short 4 i.toNat
  | loadWord i => 0x29 :: 3 :: short 4 i.toNat
  | store i => 0x3c :: 0 :: short 4 i.toNat
  | storeWord i => 0x37 :: 3 :: short 4 i.toNat
  | when => [0x04, 0x40]
  | done => [0x0b]
  | call f => 0x10 :: five f
  | ret => [0x0f]
  | jump f => 0x12 :: five f
  | locals n => 0x01 :: (five n ++ [0x7e])

/-- **Math:** f(k) = bytes(i)ₖ for every k < |bytes(i)|

**English:** the bytes of `i` are here. It doesn't matter what comes after them. -/
def Fits (f : Nat → Byte) (i : Instr) : Prop := ∀ k (h : k < i.bytes.length), f k = i.bytes[k]

instance (f : Nat → Byte) (i : Instr) : Decidable (Fits f i) := by unfold Fits; infer_instance

/-- Read a number from byte `j` on. It ends at the first byte below 128, or after `k + 1` bytes. -/
def readShort : Nat → (Nat → Byte) → Nat → Nat
  | 0, f, j => (f j).toNat % 128
  | k + 1, f, j => if (f j).toNat < 128 then (f j).toNat else (f j).toNat % 128 + 128 * readShort k f (j + 1)

def readSigned : Nat → (Nat → Byte) → Nat → Word
  | 0, f, j => ((f j).extractLsb' 0 7).signExtend 64
  | k + 1, f, j => if (f j).extractLsb' 7 1 = 0#1 then ((f j).extractLsb' 0 7).signExtend 64 else readSigned k f (j + 1) <<< 7 ||| ((f j).extractLsb' 0 7).setWidth 64

def readFive (f : Nat → Byte) (j : Nat) : BitVec 32 :=
  (f (j + 4)).extractLsb' 0 4 ++ (f (j + 3)).extractLsb' 0 7 ++ (f (j + 2)).extractLsb' 0 7 ++ (f (j + 1)).extractLsb' 0 7 ++ (f j).extractLsb' 0 7

/-- The only instruction that these bytes could stand for. -/
def guess (f : Nat → Byte) : Instr :=
  let near := BitVec.ofNat 32 (readShort 4 f 1)
  let far := BitVec.ofNat 32 (readShort 4 f 2)
  if f 0 = 0x20#8 then get near
  else if f 0 = 0x21#8 then set near
  else if f 0 = 0x22#8 then tee near
  else if f 0 = 0x42#8 then const (readSigned 9 f 1)
  else if f 0 = 0x1b#8 then select
  else if f 0 = 0xa7#8 then wrap
  else if f 0 = 0xad#8 then extend
  else if f 0 = 0x31#8 then load far
  else if f 0 = 0x29#8 then loadWord far
  else if f 0 = 0x3c#8 then store far
  else if f 0 = 0x37#8 then storeWord far
  else if f 0 = 0x04#8 then when
  else if f 0 = 0x0b#8 then done
  else if f 0 = 0x10#8 then call (readFive f 1)
  else if f 0 = 0x0f#8 then ret
  else if f 0 = 0x12#8 then jump (readFive f 1)
  else if f 0 = 0x01#8 then locals (readFive f 1)
  else if f 0 = 0x7c#8 then work .add
  else if f 0 = 0x7d#8 then work .sub
  else if f 0 = 0x7e#8 then work .mul
  else if f 0 = 0x80#8 then work .div
  else if f 0 = 0x82#8 then work .rem
  else if f 0 = 0x83#8 then work .and
  else if f 0 = 0x84#8 then work .or
  else if f 0 = 0x85#8 then work .xor
  else if f 0 = 0x86#8 then work .shl
  else if f 0 = 0x88#8 then work .shr
  else if f 0 = 0x51#8 then work .eq
  else work .lt

/-- **English:** the instruction whose bytes these are, if there is one. -/
def decode (f : Nat → Byte) : Option Instr := if Fits f (guess f) then some (guess f) else none

private theorem read_short : ∀ (k n : Nat) (f : Nat → Byte) (j : Nat), n < 128 ^ (k + 1) → (∀ i (h : i < (short k n).length), f (j + i) = (short k n)[i]) → readShort k f j = n
  | 0, n, f, j, small, h => by
    have h0 : f j = BitVec.ofNat 8 n := h 0 (by simp [short])
    rw [readShort, h0, BitVec.toNat_ofNat]; omega
  | k + 1, n, f, j, small, h => by
    rw [readShort]
    unfold short at h
    split at h
    · have h0 : f j = BitVec.ofNat 8 n := h 0 (by simp)
      rw [h0, BitVec.toNat_ofNat, ite_eq_left (show n % 2 ^ 8 < 128 by omega)]; omega
    · have h0 : f j = BitVec.ofNat 8 (128 + n % 128) := h 0 (by simp)
      have rest := read_short k (n / 128) f (j + 1) (by rw [Nat.pow_succ] at small; omega) fun i hi => by
        have := h (i + 1) (by simpa using hi)
        rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this
      rw [rest, h0, BitVec.toNat_ofNat, ite_eq_right (show ¬ (128 + n % 128) % 2 ^ 8 < 128 by omega)]; omega

private theorem read_index {f : Nat → Byte} {j : Nat} {v : BitVec 32} (h : ∀ i (h : i < (short 4 v.toNat).length), f (j + i) = (short 4 v.toNat)[i]) :
    BitVec.ofNat 32 (readShort 4 f j) = v := by
  rw [read_short 4 v.toNat f j (Nat.lt_trans v.isLt (by decide)) h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem read_five {f : Nat → Byte} {j : Nat} {v : BitVec 32} (h : ∀ i (h : i < (five v).length), f (j + i) = (five v)[i]) : readFive f j = v := by
  have h0 := h 0 (by simp [five]); have h1 := h 1 (by simp [five]); have h2 := h 2 (by simp [five]); have h3 := h 3 (by simp [five]); have h4 := h 4 (by simp [five])
  simp only [five, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1 h2 h3 h4
  simp only [readFive, h0, h1, h2, h3, h4]
  bv_decide

private theorem put_back (v : Word) : v.sshiftRight 7 <<< 7 ||| ((1#1 ++ v.extractLsb' 0 7 : BitVec 8).extractLsb' 0 7).setWidth 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : (1#1 ++ v.extractLsb' 0 7 : BitVec 8).extractLsb' 0 7 = v.extractLsb' 0 7 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
  rw [e, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_extractLsb']
  by_cases h : i < 7
  · simp [h, hi]
  · simp [h, hi, show 7 + (i - 7) = i by omega, show ¬ 64 ≤ i - 7 by omega]

private theorem one_sign (v : Word) : v.sshiftRight 63 = ((v.sshiftRight 63).extractLsb' 0 7).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases h7 : i < 7 <;> simp [hi, h7, show ¬ 63 + i < 64 by omega, show ¬ 64 ≤ i by omega]

private theorem more : ∀ x : BitVec 7, ¬ (1#1 ++ x : Byte).extractLsb' 7 1 = 0#1 := by decide

private theorem read_signed : ∀ (k : Nat) (v : Word) (f : Nat → Byte) (j : Nat), v.sshiftRight (7 * k) = ((v.sshiftRight (7 * k)).extractLsb' 0 7).signExtend 64 →
    (∀ i (h : i < (signed k v).length), f (j + i) = (signed k v)[i]) → readSigned k f j = v
  | 0, v, f, j, small, h => by
    have h0 : f j = 0#1 ++ v.extractLsb' 0 7 := h 0 (by simp [signed])
    simp only [Nat.mul_zero, BitVec.sshiftRight_zero] at small
    rw [readSigned, h0]
    refine Eq.trans ?_ small.symm
    bv_decide
  | k + 1, v, f, j, small, h => by
    rw [readSigned]
    unfold signed at h
    split at h <;> rename_i e
    · have h0 : f j = 0#1 ++ v.extractLsb' 0 7 := h 0 (by simp)
      rw [h0]; refine Eq.trans ?_ e.symm
      bv_decide
    · have h0 : f j = 1#1 ++ v.extractLsb' 0 7 := h 0 (by simp)
      have rest := read_signed k (v.sshiftRight 7) f (j + 1) (by rwa [← BitVec.sshiftRight_add, show 7 + 7 * k = 7 * (k + 1) by omega]) fun i hi => by
        have := h (i + 1) (by simpa using hi)
        rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this
      rw [rest, h0, ite_eq_right (more _)]; exact put_back v

private theorem after_first {f : Nat → Byte} {b : Byte} {xs : List Byte} (h : ∀ k (h : k < (b :: xs).length), f k = (b :: xs)[k]) :
    f 0 = b ∧ ∀ i (h : i < xs.length), f (1 + i) = xs[i] :=
  ⟨h 0 (by simp), fun i hi => (congrArg f (Nat.add_comm 1 i)).trans (h (i + 1) (by simpa using hi))⟩

private theorem after_second {f : Nat → Byte} {b c : Byte} {xs : List Byte} (h : ∀ k (h : k < (b :: c :: xs).length), f k = (b :: c :: xs)[k]) :
    f 0 = b ∧ ∀ i (h : i < xs.length), f (2 + i) = xs[i] :=
  ⟨h 0 (by simp), fun i hi => (congrArg f (Nat.add_comm 2 i)).trans (h (i + 2) (by simpa using hi))⟩

private theorem guess_eq {f : Nat → Byte} {i : Instr} (h : Fits f i) : guess f = i := by
  cases i with
  | get i | set i | tee i =>
    obtain ⟨h0, h⟩ := after_first h
    simp [guess, h0, read_index h]
  | load i | loadWord i | store i | storeWord i =>
    obtain ⟨h0, h⟩ := after_second h
    simp [guess, h0, read_index h]
  | const v =>
    obtain ⟨h0, h⟩ := after_first h
    simp [guess, h0, read_signed 9 v f 1 (one_sign v) h]
  | call v | jump v =>
    obtain ⟨h0, h⟩ := after_first h
    simp [guess, h0, read_five h]
  | locals v =>
    obtain ⟨h0, h⟩ := after_first (b := 0x01) (xs := five v ++ [0x7e]) h
    have h := read_five (f := f) (j := 1) (v := v) fun i hi => (h i (by simp; omega)).trans (List.getElem_append_left hi)
    simp [guess, h0, h]
  | work o => have h0 := h 0 (by simp [bytes]); cases o <;> simp [bytes, Op.byte] at h0 <;> simp [guess, h0]
  | _ => have h0 := h 0 (by simp [bytes]); simp [bytes] at h0; simp [guess, h0]

/-- **Math:** decode(f) = i if and only if f(k) = bytes(i)ₖ for every k < |bytes(i)|

**English:** `decode` finds an instruction exactly when its bytes are there. So nobody has to read `decode`, and no bytes stand
for two instructions, not even if one goes on where the other ends. -/
theorem decode_iff (f : Nat → Byte) (i : Instr) : decode f = some i ↔ Fits f i := by
  constructor
  · intro h; unfold decode at h; split at h
    · cases h; assumption
    · cases h
  · intro h; have e := guess_eq h
    exact (ite_eq_left (e.symm ▸ h)).trans (congrArg some e)

end Instr

/-! ## The file -/

/-- One function in a module. It gets and gives back only numbers of 64 bits.

**English:**
- `gets`: how many numbers it gets. Those are its first locals.
- `more`: how many other locals it has. They're 0 at the start.
- `gives`: how many numbers it gives back.
- `code`: its instructions, without the last `end`. -/
@[ext] structure Function where
  gets  : Nat
  more  : Nat
  gives : Nat
  code  : List Instr
  deriving DecidableEq, Repr

/-- A whole file. Its functions have numbers, from 0 on. JavaScript can call number 0, and the others are only for the functions in here. -/
abbrev Module := List Function

/-- How long something is, and then the thing itself. -/
def sized (xs : List Byte) : List Byte := five (BitVec.ofNat 32 xs.length) ++ xs

/-- How many things there are, and then one after the other. -/
def counted (xs : List (List Byte)) : List Byte := five (BitVec.ofNat 32 xs.length) ++ xs.flatten

/-- The bytes of a function's code: how many more locals it has, its instructions and the last `end`. -/
def Function.body (f : Function) : List Byte := (Instr.locals (BitVec.ofNat 32 f.more)).bytes ++ (f.code.flatMap Instr.bytes ++ Instr.done.bytes)

/-- What a function gets and gives back. `0x7e` stands for a number of 64 bits. -/
def Function.type (f : Function) : List Byte := 0x60 :: counted (List.replicate f.gets [0x7e]) ++ counted (List.replicate f.gives [0x7e])

/-- Everything in front of the first function. A file has parts, each with a number, and these are the ones that it needs:

- `00 61 73 6d` and `01 00 00 00`: this is WebAssembly, version 1. All of today's files say 1.
- Part 1: the type of each function.
- Part 2: it wants a memory from outside, under the name `js.memory`. Any size will do, also 0.
- Part 3: function i has type i.
- Part 7: function 0 is there for others, under the name `run`.
- Part 10: the code. How long that is and how many functions there are stands here, and the functions come after it. -/
def Module.front (m : Module) : List Byte :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ++
  0x01 :: sized (counted (m.map Function.type)) ++
  0x02 :: sized (counted [[0x02, 0x6a, 0x73, 0x06, 0x6d, 0x65, 0x6d, 0x6f, 0x72, 0x79, 0x02, 0x00, 0x00]]) ++
  0x03 :: sized (counted ((List.range m.length).map fun i => five (BitVec.ofNat 32 i))) ++
  0x07 :: sized (counted [[0x03, 0x72, 0x75, 0x6e, 0x00, 0x00]]) ++
  0x0a :: five (BitVec.ofNat 32 (counted (m.map fun f => sized f.body)).length) ++ five (BitVec.ofNat 32 m.length)

/-- The bytes of the file. -/
def Module.bytes (m : Module) : List Byte := m.front ++ m.flatMap fun f => sized f.body

/-- **Math:** |front| + (5 + |body₀|) + … + (5 + |bodyᵢ₋₁|) + 5

**English:** the place of function number `i`: its first byte, after the five bytes that say how long it is. -/
def Module.place (m : Module) (i : Nat) : Nat := m.front.length + ((m.takeAtMost i).flatMap fun f => sized f.body).length + 5

/-! ## Which files an engine takes

An engine looks at the whole file first. It keeps track of what kind of number is where on the pile, without running anything, and refuses the file if an instruction gets the wrong kind or finds nothing there. -/

/-- The two kinds of numbers on the pile. Locals, arguments and answers are all of the first kind. An address for a load or a store is of the second kind, and so is a yes or no. -/
inductive Kind where
  /-- 64 bits, `i64`. -/
  | long
  /-- 32 bits, `i32`. -/
  | short
  deriving DecidableEq, Repr

/-- What's known at a place in a function, before anything runs.

- `pile`: what's on the pile, the top one first. Inside an `if`, only what was put there since.
- `never`: nothing ever gets here, because there was a `return` or a `return_call` before. Then an instruction finds whatever it wants.
- `outer`: the same two things for what's around each `if` that's still open. -/
structure Known where
  pile  : List Kind := []
  never : Bool := false
  outer : List (List Kind × Bool) := []

/-- Take numbers off the pile, the top one first. -/
def Known.take (k : Known) : List Kind → Option Known
  | [] => some k
  | want :: wants => match k.pile with
    | has :: rest => if has = want then { k with pile := rest }.take wants else none
    | [] => if k.never then k.take wants else none

def Known.put (k : Known) (new : List Kind) : Known := { k with pile := new ++ k.pile }

/-- Nothing gets past a `return`. -/
def Known.leave (k : Known) : Known := { k with pile := [], never := true }

/-- How many numbers are on the pile, the ones around each open `if` included. -/
def Known.height (k : Known) : Nat := k.pile.length + (k.outer.map (·.1.length)).sum

/-- What's known after an instruction, or nothing if the engine refuses it. -/
def Known.after (m : Module) (f : Function) (k : Known) : Instr → Option Known
  | .get i => if i.toNat < f.gets + f.more then k.put [.long] else none
  | .set i => if i.toNat < f.gets + f.more then k.take [.long] else none
  | .tee i => if i.toNat < f.gets + f.more then (k.take [.long]).map (·.put [.long]) else none
  | .const _ => k.put [.long]
  | .work .eq | .work .lt => (k.take [.long, .long]).map (·.put [.short])
  | .work _ => (k.take [.long, .long]).map (·.put [.long])
  | .select => (k.take [.short, .long, .long]).map (·.put [.long])
  | .wrap => (k.take [.long]).map (·.put [.short])
  | .extend | .load _ | .loadWord _ => (k.take [.short]).map (·.put [.long])
  | .store _ | .storeWord _ => k.take [.long, .short]
  | .when => (k.take [.short]).map fun k => ⟨[], false, (k.pile, k.never) :: k.outer⟩
  | .done => match k.pile, k.outer with
    | [], (pile, never) :: outer => some ⟨pile, never, outer⟩
    | _, _ => none
  | .call g => m[g.toNat]?.bind fun g => (k.take (List.replicate g.gets .long)).map (·.put (List.replicate g.gives .long))
  | .ret => (k.take (List.replicate f.gives .long)).map (·.leave)
  | .jump g => m[g.toNat]?.bind fun g => if g.gives = f.gives then (k.take (List.replicate g.gets .long)).map (·.leave) else none
  | .locals _ => none

/-- **Math:** the largest height on the way through the code, if the engine takes all of it

**English:** at the end, the answers are on the pile and nothing else, and every `if` has its `end`. -/
def Function.look (m : Module) (f : Function) (k : Known) : List Instr → Option Nat
  | [] => match k.take (List.replicate f.gives .long) with
    | some ⟨[], _, []⟩ => some k.height
    | _ => none
  | i :: is => (k.after m f i).bind fun k' => (f.look m k' is).map (max k.height)

/-- The most numbers that are ever on the pile in this function, if an engine takes it. -/
def Function.tall (m : Module) (f : Function) : Option Nat := f.look m {} f.code

/-- How many bytes of code one function can have. -/
def longest : Nat := 7654321

/-- How many functions there can be. -/
def most : Nat := 1000000

/-- **English:** an engine takes this function, if it's not too big. The four numbers aren't in WebAssembly itself, but in the rules for using it from JavaScript, and all browsers have the same ones. -/
def Function.Fine (m : Module) (f : Function) : Prop :=
  f.gets ≤ 1000 ∧ f.gives ≤ 1000 ∧ f.gets + f.more ≤ 50000 ∧ f.body.length ≤ longest ∧ (f.tall m).isSome

/-- **English:** an engine takes the file. There's a function 0 in it, each function is fine, and it's not too big. -/
def Module.Fine (m : Module) : Prop := 0 < m.length ∧ m.length ≤ most ∧ m.bytes.length ≤ 2 ^ 30 ∧ ∀ f ∈ m, f.Fine m

instance (m : Module) (f : Function) : Decidable (f.Fine m) := by unfold Function.Fine; infer_instance
instance (m : Module) : Decidable m.Fine := by unfold Module.Fine; infer_instance

/-! ## A file can only be read in one way -/

private theorem five_once : ∀ {a b : BitVec 32}, five a = five b → a = b := by
  intro a b h
  simp only [five, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have cut {n k : Nat} {c : BitVec n} {x y : BitVec k} (h : c ++ x = c ++ y) : x = y := by
    have := congrArg (BitVec.extractLsb' 0 k) h
    simpa [BitVec.extractLsb'_append_eq_right] using this
  have h0 := cut h0; have h1 := cut h1; have h2 := cut h2; have h3 := cut h3; have h4 := cut h4
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have get {s n : Nat} (h : a.extractLsb' s n = b.extractLsb' s n) (l : s ≤ i) (r : i < s + n) : a.getLsbD i = b.getLsbD i := by
    have := congrArg (·.getLsbD (i - s)) h
    simpa [BitVec.getLsbD_extractLsb', show i - s < n by omega, show s + (i - s) = i by omega] using this
  by_cases l0 : i < 7
  · exact get h0 (by omega) (by omega)
  by_cases l1 : i < 14
  · exact get h1 (by omega) (by omega)
  by_cases l2 : i < 21
  · exact get h2 (by omega) (by omega)
  by_cases l3 : i < 28
  · exact get h3 (by omega) (by omega)
  · exact get h4 (by omega) (by omega)

private theorem five_long (a : BitVec 32) : (five a).length = 5 := rfl

/-- Two numbers below 2³² with the same five bytes, and what comes after them. -/
private theorem five_more {a b : Nat} {r s : List Byte} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : five (BitVec.ofNat 32 a) ++ r = five (BitVec.ofNat 32 b) ++ s) : a = b ∧ r = s := by
  obtain ⟨h, h'⟩ := List.append_inj h rfl
  have := congrArg BitVec.toNat (five_once h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact ⟨this, h'⟩

private theorem sized_more {a b r s : List Byte} (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32) (h : sized a ++ r = sized b ++ s) : a = b ∧ r = s := by
  simp only [sized, List.append_assoc] at h
  obtain ⟨l, h⟩ := five_more ha hb h
  exact List.append_inj h l

/-- Rows of things of a kind that can only be read in one way: if there are equally many, they're the same ones. -/
private theorem row_more {α : Type} {f : α → List Byte} {P : α → Prop} (once : ∀ a b r s, P a → P b → f a ++ r = f b ++ s → a = b ∧ r = s) :
    ∀ {as bs : List α} {r s : List Byte}, as.length = bs.length → (∀ a ∈ as, P a) → (∀ b ∈ bs, P b) → as.flatMap f ++ r = bs.flatMap f ++ s → as = bs ∧ r = s
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | a :: as, b :: bs, r, s, l, ha, hb, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e, more⟩ := once _ _ _ _ (ha a (.head _)) (hb b (.head _)) h
    obtain ⟨es, more⟩ := row_more once (Nat.succ.inj l) (fun a h => ha a (.tail _ h)) (fun b h => hb b (.tail _ h)) more
    exact ⟨by rw [e, es], more⟩

private theorem instr_more {i j : Instr} {r s : List Byte} (h : i.bytes ++ r = j.bytes ++ s) : i = j ∧ r = s := by
  have fits {i : Instr} {r : List Byte} : Instr.Fits (fun k => (i.bytes ++ r)[k]?.getD 0) i := fun k hk => by
    show ((i.bytes ++ r)[k]?).getD 0 = _
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]; rfl
  have e := (Instr.decode_iff _ i).2 (fits (r := r))
  rw [h, (Instr.decode_iff _ j).2 fits] at e
  cases e
  exact ⟨rfl, List.append_cancel_left h⟩

private theorem instr_some (i : Instr) : i.bytes ≠ [] := by cases i <;> simp [Instr.bytes]

private theorem code_once : ∀ {as bs : List Instr}, as.flatMap Instr.bytes = bs.flatMap Instr.bytes → as = bs
  | [], [], _ => rfl
  | [], b :: bs, h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; exact absurd (List.append_eq_nil_iff.1 h.symm).1 (instr_some b)
  | a :: as, [], h => by simp only [List.flatMap_nil, List.flatMap_cons] at h; exact absurd (List.append_eq_nil_iff.1 h).1 (instr_some a)
  | a :: as, b :: bs, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, more⟩ := instr_more h
    rw [e, code_once more]

private theorem body_once {f g : Function} (hf : f.more < 2 ^ 32) (hg : g.more < 2 ^ 32) (h : f.body = g.body) : f.more = g.more ∧ f.code = g.code := by
  unfold Function.body at h
  obtain ⟨m, h⟩ := instr_more h
  have m := congrArg BitVec.toNat (Instr.locals.inj m)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg] at m
  exact ⟨m, code_once (List.append_cancel_right h)⟩

private theorem numbers_more {a b : Nat} {r s : List Byte} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : counted (List.replicate a [0x7e]) ++ r = counted (List.replicate b [0x7e]) ++ s) : a = b ∧ r = s := by
  simp only [counted, List.length_replicate, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := five_more ha hb h
  exact ⟨rfl, List.append_cancel_left h⟩

private theorem type_more (a b : Nat × Nat) (r s : List Byte) (ha : a.1 < 2 ^ 32 ∧ a.2 < 2 ^ 32) (hb : b.1 < 2 ^ 32 ∧ b.2 < 2 ^ 32)
    (h : (⟨a.1, 0, a.2, []⟩ : Function).type ++ r = (⟨b.1, 0, b.2, []⟩ : Function).type ++ s) : a = b ∧ r = s := by
  simp only [Function.type, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
  obtain ⟨x, h⟩ := numbers_more ha.1 hb.1 h
  obtain ⟨y, h⟩ := numbers_more ha.2 hb.2 h
  exact ⟨Prod.ext x y, h⟩

private theorem counted_more {α : Type} {f : α → List Byte} {P : α → Prop} (once : ∀ a b r s, P a → P b → f a ++ r = f b ++ s → a = b ∧ r = s) {as bs : List α}
    (la : as.length < 2 ^ 32) (lb : bs.length < 2 ^ 32) (ha : ∀ a ∈ as, P a) (hb : ∀ b ∈ bs, P b) (h : counted (as.map f) = counted (bs.map f)) : as = bs := by
  simp only [counted, List.length_map, ← List.flatMap_def] at h
  obtain ⟨l, h⟩ := five_more la lb h
  exact (row_more (r := []) (s := []) once l ha hb (by simpa using h)).1

/-- **English:** every number in the file fits in its five bytes. That's always so in a file that an engine takes, and in many others too. -/
def Module.Short (m : Module) : Prop := m.length < 2 ^ 32 ∧ m.bytes.length < 2 ^ 32 ∧ ∀ f ∈ m, f.gets < 2 ^ 32 ∧ f.gives < 2 ^ 32 ∧ f.more < 2 ^ 32 ∧ f.body.length < 2 ^ 32

instance (m : Module) : Decidable m.Short := by unfold Module.Short; infer_instance

theorem Module.Fine.short {m : Module} (h : m.Fine) : m.Short := by
  have few : most < 2 ^ 32 := by decide
  have : longest < 2 ^ 32 := by decide
  refine ⟨Nat.lt_of_le_of_lt h.2.1 few, Nat.lt_of_le_of_lt h.2.2.1 (by decide), fun f hf => ?_⟩
  obtain ⟨a, b, c, d, -⟩ := h.2.2.2 f hf
  omega

private theorem types_eq (m : Module) : m.map Function.type = (m.map fun f => (f.gets, f.gives)).map fun a => (⟨a.1, 0, a.2, []⟩ : Function).type := by
  rw [List.map_map]; rfl

/-- **Math:** if m and m' are short and bytes(m) = bytes(m'), then m = m'

**English:** no file stands for two modules. So whoever has the bytes of a file knows everything about it, and a claim about those bytes can't mean another module. -/
theorem Module.bytes_once {m m' : Module} (fine : m.Short) (fine' : m'.Short) (h : m.bytes = m'.bytes) : m = m' := by
  have short {m : Module} (fine : m.Short) : m.length < 2 ^ 32 ∧ (counted (m.map Function.type)).length < 2 ^ 32 ∧
      (counted ((List.range m.length).map fun i => five (BitVec.ofNat 32 i))).length < 2 ^ 32 := by
    obtain ⟨l, b, -⟩ := fine
    simp only [Module.bytes, Module.front, sized, List.length_append, List.length_cons] at b
    omega
  obtain ⟨l, t, i⟩ := short fine
  obtain ⟨l', t', i'⟩ := short fine'
  simp only [Module.bytes, Module.front, List.cons_append, List.append_assoc, List.cons.injEq, true_and, List.nil_append] at h
  obtain ⟨types, h⟩ := sized_more t t' h
  rw [types_eq, types_eq] at types
  have small {m : Module} (fine : m.Short) : ∀ a ∈ m.map (fun f => (f.gets, f.gives)), a.1 < 2 ^ 32 ∧ a.2 < 2 ^ 32 := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    have := fine.2.2 f hf
    exact ⟨this.1, this.2.1⟩
  have types := counted_more (P := fun a : Nat × Nat => a.1 < 2 ^ 32 ∧ a.2 < 2 ^ 32) type_more (by simpa using l) (by simpa using l') (small fine) (small fine') types
  have same : m.length = m'.length := by simpa using congrArg List.length types
  rw [same] at h
  simp only [List.cons.injEq, true_and, List.append_cancel_left_eq] at h
  have h := List.append_inj_right h rfl
  have bodies : m.map Function.body = m'.map Function.body := by
    have small {m : Module} (fine : m.Short) : ∀ a ∈ m.map Function.body, a.length < 2 ^ 32 := by
      intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
      exact (fine.2.2 f hf).2.2.2
    refine (row_more (f := sized) (r := []) (s := []) (P := fun a => a.length < 2 ^ 32) (fun _ _ _ _ => sized_more) (by simpa using same) (small fine) (small fine') ?_).1
    simpa [List.flatMap_map] using h
  refine List.ext_getElem same fun i hi hi' => ?_
  have a := List.getElem_of_eq types (by simpa using hi)
  have b := List.getElem_of_eq bodies (by simpa using hi)
  simp only [List.getElem_map, Prod.mk.injEq] at a b
  obtain ⟨more, code⟩ := body_once (fine.2.2 _ (List.getElem_mem hi)).2.2.1 (fine'.2.2 _ (List.getElem_mem hi')).2.2.1 b
  exact Function.ext a.1 more a.2 code

/-! ## What the machine does -/

/-- One call of a function.

- `number`: which function it is.
- `place`: where the next instruction is, as the number of a byte in the file.
- `locals`: its arguments and its other locals.
- `pile`: the numbers that its instructions take from and put on, the top one first. One of 32 bits is a number below 2³². The engine has seen to it that no instruction gets the wrong kind.
- `open_`: how many `if`s the core is in. That's how an `end` knows if it ends the function. -/
structure Frame where
  number : Nat
  place  : Word
  locals : List Word
  pile   : List Word
  open_  : Nat

/-- The part of the state that isn't memory.

- `file`: the module. No instruction changes it.
- `now`: the call that runs right now.
- `waiting`: the calls that wait for that one to come back, the last one first. The very last of them is whoever called from outside.
- `gave`: what the last call that came back gave, in order. It's on the pile of whoever called it as well. This is here so that a claim can say what that was.
- `left`: how much room for calls is left. An engine keeps track of calls on a stack of its own. Nobody can see how much it uses, so we count it here, with a generous number for each call. `Function.cost` says which.
- `size`: how many boxes of memory the program can use. They have the numbers 0 to `size` - 1. -/
structure Core where
  file    : Module
  now     : Frame
  waiting : List Frame
  gave    : List Word
  left    : Nat
  size    : Nat

/-- **Math:** 256 + 32 · (gets + more + tall)

**English:** how much room for one call of this function we count. No specification says what an engine needs, and none of them promises anything. So this is a number that's larger than what we've seen in any engine:
at most 21 bytes for each local and for each place on the pile, and 164 more for the call. -/
def Function.cost (m : Module) (f : Function) : Nat := 256 + 32 * (f.gets + f.more + (f.tall m).getD 0)

/-- The byte at a place in the file. After its end, there's nothing, and that counts as 0 here. No instruction begins with that. -/
def Module.code (m : Module) (a : Word) : Byte := m.bytes[a.toNat]?.getD 0

/-- The instruction at a place, if there is one. -/
def Module.at_ (m : Module) (a : Word) : Option Instr := Instr.decode fun k => m.code (a + BitVec.ofNat 64 k)

/-- **Math:** ⌊a / b⌋ and a mod b need b ≠ 0. shl and shr move by b mod 64.

**English:** what comes out. If somebody divides by 0, the engine stops the program, so that has no meaning. -/
def Op.on (a b : Word) : Op → Option Word
  | add => some (a + b)
  | sub => some (a - b)
  | mul => some (a * b)
  | div => if b = 0 then none else some (BitVec.ofNat 64 (a.toNat / b.toNat))
  | rem => if b = 0 then none else some (BitVec.ofNat 64 (a.toNat % b.toNat))
  | and => some (a &&& b)
  | or => some (a ||| b)
  | xor => some (a ^^^ b)
  | shl => some (a <<< (b.toNat % 64))
  | shr => some (a >>> (b.toNat % 64))
  | eq => some (if a = b then 1 else 0)
  | lt => some (if a.toNat < b.toNat then 1 else 0)

/-- **English:** the place right after the `end` that belongs to an `if`. This reads one instruction after the other, and `inner` is how many `if`s have begun on the way. -/
def Module.afterEnd (m : Module) : (fuel : Nat) → (inner : Nat) → Word → Option Word
  | 0, _, _ => none
  | fuel + 1, inner, a => (m.at_ a).bind fun i =>
    let next := a + BitVec.ofNat 64 i.bytes.length
    match i, inner with
    | .done, 0 => some next
    | .done, inner + 1 => m.afterEnd fuel inner next
    | .when, inner => m.afterEnd fuel (inner + 1) next
    | _, inner => m.afterEnd fuel inner next

/-- The core with another call that runs right now. -/
def Core.run (c : Core) (now : Frame) : Core := { c with now }

/-- **Math:** for a pile gₙ₋₁, …, g₀, …, where n is what the function gives: the pile of whoever called gets the same n numbers on top, gave = (g₀, …, gₙ₋₁), and left goes up by the cost

**English:** go back to whoever called. The answers go from this pile to that one, and everything else about this call is gone. -/
def Core.back (c : Core) : Option Core :=
  match c.waiting, c.file[c.now.number]? with
  | caller :: rest, some f =>
    if f.gives ≤ c.now.pile.length then
      let gave := c.now.pile.take f.gives
      some { c with now := { caller with pile := gave ++ caller.pile }, waiting := rest, gave := gave.reverse, left := c.left + f.cost c.file }
    else none
  | _, _ => none

/-- **English:** a new call of function `f`, with `args` in order. The core stands at the function's first byte, and the first step there makes the other locals. -/
def Module.enter (m : Module) (f : Nat) (args : List Word) : Frame := ⟨f, BitVec.ofNat 64 (m.place f), args, [], 0⟩

/-- **Math:** each of these also does place := place + the length of the instruction, except done, call, ret and jump, and `when` with a 0. Let x be the top of the pile, y the number below and z the one below that.
- get i: put locals(i) on the pile
- set i, tee i: locals(i) := x, and only set takes x off
- const v: put v on the pile
- work o: put o(y, x) in the place of both
- select: put z in the place of the three if x ≠ 0, and y if x = 0
- wrap: x := x mod 2³²
- extend: nothing, because the same number is on the pile before and after
- load i, loadWord i: put m(x + i), or the word at x + i, in the place of x. Only if these boxes are below size
- store i, storeWord i: m(y + i) := x mod 2⁸, or the word at y + i := x, and take off both. Only if these boxes are below size
- when: take off x, and go on in there if x ≠ 0. Otherwise go on after its end
- done: go on if the core is in an `if`, and go back if not
- call f, jump f: take gets(f) numbers off the pile. The one that was put there first is the first argument
- ret: go back
- locals n: n more locals that are 0, and left goes down by cost. Only if there's so much left

**English:** what each instruction does, or nothing if it has no meaning in this state. An address here never starts again at 0: a load that's too far out stops the program. -/
def Core.exec (c : Core) (m : Mem 64) (i : Instr) : Option (Core × Mem 64) :=
  let now := { c.now with place := c.now.place + BitVec.ofNat 64 i.bytes.length }
  match i, now.pile with
  | .get i, pile => now.locals[i.toNat]?.map fun v => (c.run { now with pile := v :: pile }, m)
  | .set i, x :: pile => if i.toNat < now.locals.length then some (c.run { now with locals := now.locals.set i.toNat x, pile }, m) else none
  | .tee i, x :: pile => if i.toNat < now.locals.length then some (c.run { now with locals := now.locals.set i.toNat x, pile := x :: pile }, m) else none
  | .const v, pile => some (c.run { now with pile := v :: pile }, m)
  | .work o, x :: y :: pile => (o.on y x).map fun v => (c.run { now with pile := v :: pile }, m)
  | .select, x :: y :: z :: pile => some (c.run { now with pile := (if x = 0 then y else z) :: pile }, m)
  | .wrap, x :: pile => some (c.run { now with pile := (x.setWidth 32).setWidth 64 :: pile }, m)
  | .extend, x :: pile => some (c.run { now with pile := x :: pile }, m)
  | .load i, x :: pile => if x.toNat + i.toNat + 1 ≤ c.size then some (c.run { now with pile := (m (BitVec.ofNat 64 (x.toNat + i.toNat))).setWidth 64 :: pile }, m) else none
  | .loadWord i, x :: pile => if x.toNat + i.toNat + 8 ≤ c.size then some (c.run { now with pile := wordAt m (BitVec.ofNat 64 (x.toNat + i.toNat)) :: pile }, m) else none
  | .store i, x :: y :: pile => if y.toNat + i.toNat + 1 ≤ c.size then some (c.run { now with pile }, fun a => if a = BitVec.ofNat 64 (y.toNat + i.toNat) then x.setWidth 8 else m a) else none
  | .storeWord i, x :: y :: pile => if y.toNat + i.toNat + 8 ≤ c.size then some (c.run { now with pile }, putWord m (BitVec.ofNat 64 (y.toNat + i.toNat)) x) else none
  | .when, x :: pile =>
    if x = 0 then (c.file.afterEnd c.file.bytes.length 0 now.place).map fun place => (c.run { now with place, pile }, m)
    else some (c.run { now with pile, open_ := now.open_ + 1 }, m)
  | .done, _ => if now.open_ = 0 then c.back.map (·, m) else some (c.run { now with open_ := now.open_ - 1 }, m)
  | .call f, pile => c.file[f.toNat]?.bind fun g =>
    if g.gets ≤ pile.length then some ({ c with now := c.file.enter f.toNat (pile.take g.gets).reverse, waiting := { now with pile := pile.drop g.gets } :: c.waiting }, m) else none
  | .ret, _ => c.back.map (·, m)
  | .jump f, pile => match c.file[f.toNat]?, c.file[c.now.number]? with
    | some g, some me => if g.gets ≤ pile.length then some ({ c with now := c.file.enter f.toNat (pile.take g.gets).reverse, left := c.left + me.cost c.file }, m) else none
    | _, _ => none
  | .locals n, _ => c.file[c.now.number]?.bind fun me =>
    if me.cost c.file ≤ c.left then some ({ c with now := { now with locals := now.locals ++ List.replicate n.toNat 0 }, left := c.left - me.cost c.file }, m) else none
  | _, _ => none

/-- **Math:** loads(load i) = {x + i}, loads(loadWord i) = {x + i, …, x + i + 7}, and ∅ for the others

**English:** the boxes that an instruction takes something from. -/
def Core.loads (c : Core) (i : Instr) (a : Word) : Prop :=
  match i, c.now.pile with
  | .load i, x :: _ => a = BitVec.ofNat 64 (x.toNat + i.toNat)
  | .loadWord i, x :: _ => row (BitVec.ofNat 64 (x.toNat + i.toNat)) 8 a
  | _, _ => False

/-- **Math:** stores(store i) = {y + i}, stores(storeWord i) = {y + i, …, y + i + 7}, and ∅ for the others

**English:** the boxes that an instruction puts something in, also when the same byte was there before. -/
def Core.stores (c : Core) (i : Instr) (a : Word) : Prop :=
  match i, c.now.pile with
  | .store i, _ :: y :: _ => a = BitVec.ofNat 64 (y.toNat + i.toNat)
  | .storeWord i, _ :: y :: _ => row (BitVec.ofNat 64 (y.toNat + i.toNat)) 8 a
  | _, _ => False

/-- **Math:** step(c, m) = (c with now = enter(0, locals), m) if place(c) = 0. Otherwise exec(c, m, i) if the bytes of i are at place(c), and undefined if there's no such i. It reads whatever the instruction loads, and
writes to whatever it stores to.

**English:** whoever calls from outside stands at the first byte of the file, and the first step goes from there to function 0. After that, each step reads the instruction where the core is, and does it. The code isn't in
memory, so reading it reads no boxes. None of these instructions shows anything to the outside, so there are no events. -/
def machine : Hardware 64 Empty where
  Core := Core
  step := fun (c, m) =>
    if c.now.place = 0 then some ((c.run (c.file.enter 0 c.now.locals), m), [])
    else (c.file.at_ c.now.place).bind fun i => (c.exec m i).map (·, [])
  reads := fun (c, _) a => c.now.place ≠ 0 ∧ ∃ i, c.file.at_ c.now.place = some i ∧ c.loads i a
  writes := fun (c, _) a => c.now.place ≠ 0 ∧ ∃ i, c.file.at_ c.now.place = some i ∧ c.stores i a
  gives := nofun
  gets := nofun

/-! ## What a step leaves alone -/

theorem Core.back_file {c c' : Core} (h : c.back = some c') : c'.file = c.file := by
  unfold Core.back at h
  split at h
  · split at h <;> cases h; rfl
  · cases h

/-- **English:** no instruction changes the file. -/
theorem Core.exec_file {c c' : Core} {m m' : Mem 64} {i : Instr} (h : c.exec m i = some (c', m')) : c'.file = c.file := by
  unfold Core.exec at h
  dsimp only at h
  split at h
  all_goals first
    | (cases h <;> rfl)
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; first | rfl | exact back_file ‹_›)
    | (split at h <;> first | (cases h; rfl) | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; first | rfl | exact back_file ‹_›))
    | (obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 h; split at e <;> cases e; rfl)
    | (split at h <;> try split at h) <;> cases h <;> rfl

/-- An instruction changes nothing in memory but what's on the list. -/
theorem Core.exec_other {c c' : Core} {m m' : Mem 64} {i : Instr} (h : c.exec m i = some (c', m')) {a : Word} (other : ¬ c.stores i a) : m' a = m a := by
  unfold Core.exec at h
  dsimp only at h
  split at h
  all_goals first
    | (cases h <;> rfl)
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl)
    | (rename_i e; split at h <;> cases h; exact ite_eq_right (by simpa only [Core.stores, e, row] using other))
    | (split at h <;> first | (cases h; rfl) | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; cases e; rfl))
    | (obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 h; split at e <;> cases e; rfl)
    | (split at h <;> try split at h) <;> cases h <;> rfl

/-- What a step is: the first one, or an instruction. -/
theorem machine_step {c c' : Core} {m m' : Mem 64} {es : List Empty} (h : machine.step (c, m) = some ((c', m'), es)) :
    (c.now.place = 0 ∧ c' = c.run (c.file.enter 0 c.now.locals) ∧ m' = m) ∨ (c.now.place ≠ 0 ∧ ∃ i, c.file.at_ c.now.place = some i ∧ c.exec m i = some (c', m')) := by
  unfold machine at h
  dsimp only at h
  split at h <;> rename_i z
  · cases h; exact .inl ⟨z, rfl, rfl⟩
  · obtain ⟨i, is, e⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, e, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'; exact .inr ⟨z, i, is, by assumption⟩

/-- **English:** no step changes the code. -/
theorem machine_file {s t : machine.S} {es : List Empty} (h : machine.step s = some (t, es)) : t.1.file = s.1.file := by
  rcases machine_step h with ⟨-, e, -⟩ | ⟨-, _, -, e⟩
  · rw [e]; rfl
  · exact Core.exec_file e

/-- `writes` leaves nothing out: whatever a step changes is on that list. -/
theorem machine_writes_all {s t : machine.S} {es : List Empty} (h : machine.step s = some (t, es)) {a : Word} (changed : t.2 a ≠ s.2 a) : machine.writes s a := by
  rcases machine_step h with ⟨-, -, e⟩ | ⟨z, i, is, e⟩
  · exact absurd (congrFun e a) changed
  · exact ⟨z, i, is, Classical.byContradiction fun h => changed (Core.exec_other e h)⟩

end LeanLean.Wasm
