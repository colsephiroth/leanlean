import Leanlean.Hardware

/-! # Layer 3: a 64-bit Arm core

Only the two instructions that a program has needed so far, written after the Arm Architecture Reference Manual (DDI 0487).
Anything else counts as an instruction without a meaning. The flags and the stack pointer aren't here yet, because neither
instruction reads or changes them.

This description is trusted. `scripts/compare.py` compares it with an emulator and an assembler that other people wrote.
-/

namespace Leanlean

/-- The number of a register, 0 to 31. Number 31 isn't a real one: here it always reads as zero. -/
abbrev Reg := BitVec 5

inductive Instr where
  /-- `add xd, xn, xm` -/
  | add (d n m : Reg)
  /-- `ret xn`: go on at the address in `xn`. -/
  | ret (n : Reg)
  deriving DecidableEq, Repr

namespace Instr

/-- The 32 bits of an instruction. -/
def encode : Instr → BitVec 32
  | .add d n m => 0b10001011000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .ret n => 0b1101011001011111000000#22 ++ n ++ 0b00000#5

/-- **English:** the instruction that has these 32 bits, if there is one. -/
def decode (w : BitVec 32) : Option Instr :=
  let add := .add (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5)
  let ret := .ret (w.extractLsb' 5 5)
  if encode add = w then some add else if encode ret = w then some ret else none

private theorem cat {a b : Nat} (x : BitVec a) (y : BitVec b) : (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt]
private theorem addNat (d n m : Reg) : (encode (.add d n m)).toNat =
    0b10001011000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat := by
  simp only [encode, cat, BitVec.toNat_ofNat]; omega
private theorem retNat (n : Reg) : (encode (.ret n)).toNat = 0b1101011001011111000000 * 2^10 + n.toNat * 2^5 := by
  simp only [encode, cat, BitVec.toNat_ofNat]; omega
/-- Every instruction survives being turned into bits and back. -/
theorem decode_encode (i : Instr) : decode (encode i) = some i := by
  cases i with
  | add d n m =>
    have hd := d.isLt; have hn := n.isLt; have hm := m.isLt
    have h1 : (encode (.add d n m)).extractLsb' 0 5 = d := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, addNat, Nat.shiftRight_eq_div_pow]; omega
    have h2 : (encode (.add d n m)).extractLsb' 5 5 = n := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, addNat, Nat.shiftRight_eq_div_pow]; omega
    have h3 : (encode (.add d n m)).extractLsb' 16 5 = m := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, addNat, Nat.shiftRight_eq_div_pow]; omega
    simp only [decode, h1, h2, h3, ite_true]
  | ret n =>
    have hn := n.isLt
    have h2 : (encode (.ret n)).extractLsb' 5 5 = n := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, retNat, Nat.shiftRight_eq_div_pow]; omega
    have ne (a b c : Reg) : encode (.add a b c) ≠ encode (.ret n) := by
      intro h; have := congrArg BitVec.toNat h; rw [addNat, retNat] at this
      have := a.isLt; have := b.isLt; have := c.isLt; omega
    simp only [decode, h2, ne, ite_false, ite_true]

/-- The four bytes of an instruction, lowest first. -/
def bytes (i : Instr) : List Byte :=
  [i.encode.extractLsb' 0 8, i.encode.extractLsb' 8 8, i.encode.extractLsb' 16 8, i.encode.extractLsb' 24 8]

end Instr

/-- The part of the state that isn't memory: the registers `x0` to `x30`, and the address of the next instruction. -/
structure ArmCore where
  x  : Reg → Word
  pc : Word

namespace ArmCore

/-- Register 31 reads as zero. -/
def get (c : ArmCore) (r : Reg) : Word := if r = 31 then 0 else c.x r

/-- Writing to register 31 does nothing. -/
def set (c : ArmCore) (r : Reg) (v : Word) : ArmCore :=
  if r = 31 then c else { c with x := fun q => if q = r then v else c.x q }

/-- **Math:** add: x_d := x_n + x_m mod 2⁶⁴, pc := pc + 4. ret: pc := x_n

**English:** what each instruction does. -/
def exec (c : ArmCore) : Instr → ArmCore
  | .add d n m => { c.set d (c.get n + c.get m) with pc := c.pc + 4 }
  | .ret n => { c with pc := c.get n }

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

/-- **Math:** step(c, m) = (exec(c, decode(fetch(m, pc))), m), and undefined if pc isn't a multiple of 4 or the four bytes there
aren't an instruction

**English:** read the instruction that `pc` points at, and do it. The program sits in the same memory as everything else. None of
these instructions shows anything to the outside, so there are no events. -/
def arm : Hardware Empty where
  Core := ArmCore
  step := fun (c, m) =>
    if c.pc.toNat % 4 = 0 then (Instr.decode (fetch m c.pc)).map fun i => ((c.exec i, m), []) else none
  gives := nofun
  gets := nofun
  touches := nofun

end Leanlean
