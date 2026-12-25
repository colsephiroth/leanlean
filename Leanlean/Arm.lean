import Leanlean.Hardware

/-! # Layer 3: a 64-bit Arm core

Only the five instructions that a program has needed so far, written after the Arm Architecture Reference Manual (DDI 0487).
Anything else counts as an instruction without a meaning. The flags and the stack pointer aren't here yet, because none of the
five reads or changes them.

It takes every address for plain memory. Real memory can also have pages that nobody may write to, and devices that do something when
they're written to.

This description is trusted. `scripts/compare.py` compares it with an emulator and an assembler that other people wrote.
-/

namespace Leanlean

/-- The number of a register, 0 to 31. Number 31 isn't a real one: most instructions read it as zero. -/
abbrev Reg := BitVec 5

inductive Instr where
  /-- `add xd, xn, xm` -/
  | add (d n m : Reg)
  /-- `ret xn`: go on at the address in `xn`. -/
  | ret (n : Reg)
  /-- `mov xd, #v`: put a number below 65536 in `xd`. -/
  | mov (d : Reg) (v : BitVec 16)
  /-- `strb wt, [xn, #i]`: store the lowest byte of `xt` at the address `xn + i`. -/
  | strb (t n : Reg) (i : BitVec 12)
  /-- `ldrb wt, [xn, #i]`: load the byte at the address `xn + i` into `xt`. The rest of `xt` becomes 0. -/
  | ldrb (t n : Reg) (i : BitVec 12)
  deriving DecidableEq, Repr

namespace Instr

/-- The 32 bits of an instruction. -/
def encode : Instr → BitVec 32
  | .add d n m => 0b10001011000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .ret n => 0b1101011001011111000000#22 ++ n ++ 0b00000#5
  | .mov d v => 0b11010010100#11 ++ v ++ d
  | .strb t n i => 0b0011100100#10 ++ i ++ n ++ t
  | .ldrb t n i => 0b0011100101#10 ++ i ++ n ++ t

/-- **English:** the instruction that has these 32 bits, if there is one. -/
def decode (w : BitVec 32) : Option Instr :=
  let d := w.extractLsb' 0 5
  let n := w.extractLsb' 5 5
  [.add d n (w.extractLsb' 16 5), .ret n, .mov d (w.extractLsb' 5 16), .strb d n (w.extractLsb' 10 12),
    .ldrb d n (w.extractLsb' 10 12)].find? (encode · = w)

private theorem cat {a b : Nat} (x : BitVec a) (y : BitVec b) : (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt]
/-- The 32 bits as a sum, which is what the arithmetic below needs. -/
private def number : Instr → Nat
  | .add d n m => 0b10001011000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .ret n => 0b1101011001011111000000 * 2^10 + n.toNat * 2^5
  | .mov d v => 0b11010010100 * 2^21 + v.toNat * 2^5 + d.toNat
  | .strb t n i => 0b0011100100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
  | .ldrb t n i => 0b0011100101 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
private theorem encode_number (i : Instr) : (encode i).toNat = number i := by
  cases i <;> simp only [encode, number, cat, BitVec.toNat_ofNat] <;> omega

/-- No two instructions have the same bits. -/
theorem encode_inj {i j : Instr} (h : encode i = encode j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [encode_number, encode_number] at this
  cases i <;> cases j <;> simp only [number] at this <;>
    simp only [reduceCtorEq, add.injEq, ret.injEq, mov.injEq, strb.injEq, ldrb.injEq, ← BitVec.toNat_inj] <;> omega

/-- Every instruction survives being turned into bits and back. -/
theorem decode_encode (i : Instr) : decode (encode i) = some i := by
  have here : ∃ j ∈ ([.add ((encode i).extractLsb' 0 5) ((encode i).extractLsb' 5 5) ((encode i).extractLsb' 16 5),
      .ret ((encode i).extractLsb' 5 5), .mov ((encode i).extractLsb' 0 5) ((encode i).extractLsb' 5 16),
      .strb ((encode i).extractLsb' 0 5) ((encode i).extractLsb' 5 5) ((encode i).extractLsb' 10 12),
      .ldrb ((encode i).extractLsb' 0 5) ((encode i).extractLsb' 5 5) ((encode i).extractLsb' 10 12)] : List Instr), j = i := by
    have e := encode_number i
    cases i <;> simp only [List.mem_cons, exists_eq_right, reduceCtorEq, add.injEq, ret.injEq, mov.injEq, strb.injEq, ldrb.injEq, List.not_mem_nil,
      false_or, or_false, ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, e, number, Nat.shiftRight_eq_div_pow] <;> omega
  obtain ⟨j, hj, rfl⟩ := here
  cases h : decode (encode j) with
  | none => exact absurd (by simp) (List.find?_eq_none.1 h j hj)
  | some k => exact congrArg some (encode_inj (by simpa using List.find?_some h))

/-- The four bytes of an instruction, lowest first. -/
def bytes (i : Instr) : List Byte :=
  [i.encode.extractLsb' 0 8, i.encode.extractLsb' 8 8, i.encode.extractLsb' 16 8, i.encode.extractLsb' 24 8]

end Instr

/-- The part of the state that isn't memory: the registers `x0` to `x30`, the address of the next instruction, and which boxes
this core has written to.

No real core has a list like the last one. It's here because of something that real cores do: they read instructions ahead of
time and keep copies. So after a store, nobody knows whether the old or the new bytes run. There are instructions that settle it,
but they aren't described yet. Until then, running bytes that this core has written has no meaning. -/
structure ArmCore where
  x     : Reg → Word
  pc    : Word
  wrote : Word → Bool

namespace ArmCore

/-- Register 31 reads as zero. -/
def get (c : ArmCore) (r : Reg) : Word := if r = 31 then 0 else c.x r

/-- Writing to register 31 does nothing. -/
def set (c : ArmCore) (r : Reg) (v : Word) : ArmCore :=
  if r = 31 then c else { c with x := fun q => if q = r then v else c.x q }

/-- **Math:** each of these also does pc := pc + 4, except ret.
- add: x_d := x_n + x_m mod 2⁶⁴
- ret: pc := x_n
- mov: x_d := v
- strb: m := m[x_n + i ↦ x_t mod 2⁸]
- ldrb: x_t := m(x_n + i)

**English:** what each instruction does. In `strb` and `ldrb`, number 31 for the address means the stack pointer. That isn't described
yet, so it has no meaning here. -/
def exec (c : ArmCore) (m : Mem) : Instr → Option (ArmCore × Mem)
  | .add d n k => some ({ c.set d (c.get n + c.get k) with pc := c.pc + 4 }, m)
  | .ret n => some ({ c with pc := c.get n }, m)
  | .mov d v => some ({ c.set d (v.setWidth 64) with pc := c.pc + 4 }, m)
  | .strb t n i =>
    let here := c.x n + i.setWidth 64
    if n = 31 then none else
      some ({ c with pc := c.pc + 4, wrote := fun a => a = here || c.wrote a },
        fun a => if a = here then (c.get t).setWidth 8 else m a)
  | .ldrb t n i =>
    if n = 31 then none else some ({ c.set t ((m (c.x n + i.setWidth 64)).setWidth 64) with pc := c.pc + 4 }, m)

/-- **Math:** loads(ldrb) = {x_n + i}, and ∅ for the others

**English:** the boxes that an instruction takes something from. -/
def loads (c : ArmCore) : Instr → Word → Prop
  | .ldrb _ n i, a => a = c.x n + i.setWidth 64
  | _, _ => False

/-- **Math:** stores(strb) = {x_n + i}, and ∅ for the others

**English:** the boxes that an instruction puts something in, also when the same byte was there before. -/
def stores (c : ArmCore) : Instr → Word → Prop
  | .strb _ n i, a => a = c.x n + i.setWidth 64
  | _, _ => False

end ArmCore

/-- The four bytes at an address, as one number. -/
def fetch (m : Mem) (a : Word) : BitVec 32 := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

theorem fetch_eq {m : Mem} {a : Word} {i : Instr} (h0 : m a = i.encode.extractLsb' 0 8)
    (h1 : m (a + 1) = i.encode.extractLsb' 8 8) (h2 : m (a + 2) = i.encode.extractLsb' 16 8)
    (h3 : m (a + 3) = i.encode.extractLsb' 24 8) : fetch m a = i.encode := by
  rw [fetch, h0, h1, h2, h3]; generalize i.encode = w
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [Instr.cat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega

/-- **English:** the core can run the instruction at `pc`: that's a multiple of 4, and the core hasn't written to any of the four
boxes there. -/
def ArmCore.Ready (c : ArmCore) : Prop :=
  c.pc.toNat % 4 = 0 ∧ c.wrote c.pc = false ∧ c.wrote (c.pc + 1) = false ∧ c.wrote (c.pc + 2) = false ∧ c.wrote (c.pc + 3) = false

instance (c : ArmCore) : Decidable c.Ready := by unfold ArmCore.Ready; infer_instance

/-- **Math:** step(c, m) = exec(c, m, decode(fetch(m, pc))), and undefined if the core isn't ready, the four bytes there aren't an
instruction, or the instruction has no meaning. It reads the four boxes at pc and whatever the instruction loads, and writes to whatever
the instruction stores to.

**English:** read the instruction that `pc` points at, and do it. The program sits in the same memory as everything else. None of
these instructions shows anything to the outside, so there are no events. -/
def arm : Hardware Empty where
  Core := ArmCore
  step := fun (c, m) =>
    if c.Ready then ((Instr.decode (fetch m c.pc)).bind (c.exec m)).map (·, []) else none
  reads := fun (c, m) a => row c.pc 4 a ∨ ∃ i, Instr.decode (fetch m c.pc) = some i ∧ c.loads i a
  writes := fun (c, m) a => ∃ i, Instr.decode (fetch m c.pc) = some i ∧ c.stores i a
  gives := nofun
  gets := nofun

/-- `writes` leaves nothing out: whatever a step changes is on that list. -/
theorem arm_writes_all {s t : arm.S} {es : List Empty} (step : arm.step s = some (t, es)) {a : Word} (changed : t.2 a ≠ s.2 a) :
    arm.writes s a := by
  obtain ⟨c, m⟩ := s
  simp only [arm] at step
  split at step
  · cases dec : Instr.decode (fetch m c.pc) with
    | none => simp [dec] at step
    | some i =>
      refine ⟨i, dec, ?_⟩
      rw [dec, Option.bind_some] at step
      cases i with
      | strb t n k =>
        simp only [ArmCore.exec] at step
        split at step
        · cases step
        · cases step; exact Classical.byContradiction fun ne => changed (ite_eq_right ne)
      | ldrb t n k =>
        simp only [ArmCore.exec] at step
        split at step <;> cases step; exact (changed rfl).elim
      | _ => cases step; exact (changed rfl).elim
  · cases step

end Leanlean
