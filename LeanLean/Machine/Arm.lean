import LeanLean.Machine.Hardware

/-! # Layer 3: a 64-bit Arm core

Only the twenty-eight instructions that a program has needed so far, written after the Arm Architecture Reference Manual (DDI 0487).
Anything else counts as an instruction without a meaning.

It takes every address for plain memory, where eight bytes at once can start at any address. Real memory can also have pages that nobody may write to, and devices that do something when
they're written to. And with a program that runs without any operating system, all of memory can count as such a device until that program sets it up. Then a core refuses to load or
store eight bytes at an address that isn't a multiple of 8.

This description is trusted. `scripts/chips/compare_arm.py` compares it with a real chip or an emulator, and with an assembler that other people wrote.
-/

namespace LeanLean.Arm

/-- The number of a register, 0 to 31. Number 31 isn't a real one: most instructions read it as zero, and as an address it's the stack pointer. -/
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
  /-- `movk xd, #v, lsl #16`: change bits 16 to 31 of `xd` to `v`, and keep the others. -/
  | movk (d : Reg) (v : BitVec 16)
  /-- `sub xd, xn, xm` -/
  | sub (d n m : Reg)
  /-- `uxtb wd, wn`: keep the lowest byte of `xn`, and put zeros in front. -/
  | uxtb (d n : Reg)
  /-- `cmp xn, xm`: compare two registers. The answer is in the flags. -/
  | cmp (n m : Reg)
  /-- `b`: go on `4i` boxes after this instruction. `i` can be negative. -/
  | b (i : BitVec 26)
  /-- `bl`: the same, and put the address of the next instruction in `x30`. -/
  | bl (i : BitVec 26)
  /-- `b.ne`: go on `4i` boxes after this instruction, but only if the two numbers in the last `cmp` weren't equal. -/
  | bne (i : BitVec 19)
  /-- `b.hs`: the same, but only if the first number in the last `cmp` wasn't below the second one. -/
  | bhs (i : BitVec 19)
  /-- `str xt, [xn, #8i]`: store all eight bytes of `xt` from the address `xn + 8i` on, lowest first. -/
  | str (t n : Reg) (i : BitVec 12)
  /-- `ldr xt, [xn, #8i]`: load the eight bytes from the address `xn + 8i` on, as one number. -/
  | ldr (t n : Reg) (i : BitVec 12)
  /-- `sub xd, xn, #i`: take a number below 4096 away that's inside of the instruction. Here number 31 is the stack pointer, both times. -/
  | subNum (d n : Reg) (i : BitVec 12)
  /-- `add xd, xn, #i`: the same, but add it. -/
  | addNum (d n : Reg) (i : BitVec 12)
  /-- `mul xd, xn, xm`: multiply, and keep the lowest 64 bits. -/
  | mul (d n m : Reg)
  /-- `udiv xd, xn, xm`: divide `xn` by `xm`, without signs. Dividing by 0 gives 0. -/
  | udiv (d n m : Reg)
  /-- `msub xd, xn, xm, xa`: multiply `xn` by `xm`, and take that away from `xa`. After a division, that's what's left over. -/
  | msub (d n m a : Reg)
  /-- `and xd, xn, xm`: the bits that are in both. -/
  | and (d n m : Reg)
  /-- `orr xd, xn, xm`: the bits that are in either of them. -/
  | orr (d n m : Reg)
  /-- `eor xd, xn, xm`: the bits that are in exactly one of them. -/
  | eor (d n m : Reg)
  /-- `mvn xd, xm`: all the bits of `xm` turned around. -/
  | mvn (d m : Reg)
  /-- `lsl xd, xn, xm`: move the bits of `xn` to the left. How far is in the lowest six bits of `xm`. -/
  | lsl (d n m : Reg)
  /-- `lsr xd, xn, xm`: the same to the right, with zeros in front. -/
  | lsr (d n m : Reg)
  /-- `cmp xn, #i`: compare a register with a number below 4096. The answer is in the flags. Number 31 is the stack pointer. -/
  | cmpNum (n : Reg) (i : BitVec 12)
  /-- `ubfm xd, xn, #r, #s`: take only bits 0 to `s` of `xn`, with zeros in front. If `r ≤ s`, move them `r` places to the right, and otherwise `64 - r` places to the left. That's how Arm moves bits
  by a number that's inside of the instruction (`lsl`, `lsr`), and how it keeps only the lowest ones. -/
  | ubfm (d n : Reg) (r s : BitVec 6)
  deriving DecidableEq, Repr

namespace Instr

/-- `sub sp, sp, #i` -/
@[match_pattern] abbrev down (i : BitVec 12) : Instr := .subNum 31 31 i
/-- `add sp, sp, #i` -/
@[match_pattern] abbrev up (i : BitVec 12) : Instr := .addNum 31 31 i

/-- The 32 bits of an instruction. -/
def encode : Instr → BitVec 32
  | .add d n m => 0b10001011000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .ret n => 0b1101011001011111000000#22 ++ n ++ 0b00000#5
  | .mov d v => 0b11010010100#11 ++ v ++ d
  | .strb t n i => 0b0011100100#10 ++ i ++ n ++ t
  | .ldrb t n i => 0b0011100101#10 ++ i ++ n ++ t
  | .movk d v => 0b11110010101#11 ++ v ++ d
  | .sub d n m => 0b11001011000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .uxtb d n => 0b0101001100000000000111#22 ++ n ++ d
  | .cmp n m => 0b11101011000#11 ++ m ++ 0b000000#6 ++ n ++ 0b11111#5
  | .b i => 0b000101#6 ++ i
  | .bl i => 0b100101#6 ++ i
  | .bne i => 0b01010100#8 ++ i ++ 0b00001#5
  | .bhs i => 0b01010100#8 ++ i ++ 0b00010#5
  | .str t n i => 0b1111100100#10 ++ i ++ n ++ t
  | .ldr t n i => 0b1111100101#10 ++ i ++ n ++ t
  | .subNum d n i => 0b1101000100#10 ++ i ++ n ++ d
  | .addNum d n i => 0b1001000100#10 ++ i ++ n ++ d
  | .mul d n m => 0b10011011000#11 ++ m ++ 0b011111#6 ++ n ++ d
  | .udiv d n m => 0b10011010110#11 ++ m ++ 0b000010#6 ++ n ++ d
  | .msub d n m a => 0b10011011000#11 ++ m ++ 0b1#1 ++ a ++ n ++ d
  | .and d n m => 0b10001010000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .orr d n m => 0b10101010000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .eor d n m => 0b11001010000#11 ++ m ++ 0b000000#6 ++ n ++ d
  | .mvn d m => 0b10101010001#11 ++ m ++ 0b00000011111#11 ++ d
  | .lsl d n m => 0b10011010110#11 ++ m ++ 0b001000#6 ++ n ++ d
  | .lsr d n m => 0b10011010110#11 ++ m ++ 0b001001#6 ++ n ++ d
  | .cmpNum n i => 0b1111000100#10 ++ i ++ n ++ 0b11111#5
  | .ubfm d n r s => 0b1101001101#10 ++ r ++ s ++ n ++ d

/-- One instruction of each kind, with the numbers that these 32 bits would have for it. -/
def guesses (w : BitVec 32) : List Instr :=
  let d := w.extractLsb' 0 5
  let n := w.extractLsb' 5 5
  let m := w.extractLsb' 16 5
  let v := w.extractLsb' 5 16
  let i := w.extractLsb' 10 12
  [.add d n m, .ret n, .mov d v, .strb d n i, .ldrb d n i, .movk d v, .sub d n m, .uxtb d n, .cmp n m, .b (w.extractLsb' 0 26), .bl (w.extractLsb' 0 26),
    .bne (w.extractLsb' 5 19), .bhs (w.extractLsb' 5 19), .str d n i, .ldr d n i, .subNum d n i, .addNum d n i,
    .mul d n m, .udiv d n m, .msub d n m (w.extractLsb' 10 5), .and d n m, .orr d n m, .eor d n m, .mvn d m, .lsl d n m, .lsr d n m,
    .cmpNum n i, .ubfm d n (w.extractLsb' 16 6) (w.extractLsb' 10 6)]

/-- **English:** the instruction that has these 32 bits, if there is one. -/
def decode (w : BitVec 32) : Option Instr := (guesses w).find? (encode · = w)

private theorem cat {a b : Nat} (x : BitVec a) (y : BitVec b) : (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt]
/-- The 32 bits as a sum, which is what the arithmetic below needs. -/
private def number : Instr → Nat
  | .add d n m => 0b10001011000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .ret n => 0b1101011001011111000000 * 2^10 + n.toNat * 2^5
  | .mov d v => 0b11010010100 * 2^21 + v.toNat * 2^5 + d.toNat
  | .strb t n i => 0b0011100100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
  | .ldrb t n i => 0b0011100101 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
  | .movk d v => 0b11110010101 * 2^21 + v.toNat * 2^5 + d.toNat
  | .sub d n m => 0b11001011000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .uxtb d n => 0b0101001100000000000111 * 2^10 + n.toNat * 2^5 + d.toNat
  | .cmp n m => 0b11101011000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + 31
  | .b i => 0b000101 * 2^26 + i.toNat
  | .bl i => 0b100101 * 2^26 + i.toNat
  | .bne i => 0b01010100 * 2^24 + i.toNat * 2^5 + 1
  | .bhs i => 0b01010100 * 2^24 + i.toNat * 2^5 + 2
  | .str t n i => 0b1111100100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
  | .ldr t n i => 0b1111100101 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + t.toNat
  | .subNum d n i => 0b1101000100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + d.toNat
  | .addNum d n i => 0b1001000100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + d.toNat
  | .mul d n m => 0b10011011000 * 2^21 + m.toNat * 2^16 + 0b011111 * 2^10 + n.toNat * 2^5 + d.toNat
  | .udiv d n m => 0b10011010110 * 2^21 + m.toNat * 2^16 + 0b000010 * 2^10 + n.toNat * 2^5 + d.toNat
  | .msub d n m a => 0b10011011000 * 2^21 + m.toNat * 2^16 + 2^15 + a.toNat * 2^10 + n.toNat * 2^5 + d.toNat
  | .and d n m => 0b10001010000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .orr d n m => 0b10101010000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .eor d n m => 0b11001010000 * 2^21 + m.toNat * 2^16 + n.toNat * 2^5 + d.toNat
  | .mvn d m => 0b10101010001 * 2^21 + m.toNat * 2^16 + 31 * 2^5 + d.toNat
  | .lsl d n m => 0b10011010110 * 2^21 + m.toNat * 2^16 + 0b001000 * 2^10 + n.toNat * 2^5 + d.toNat
  | .lsr d n m => 0b10011010110 * 2^21 + m.toNat * 2^16 + 0b001001 * 2^10 + n.toNat * 2^5 + d.toNat
  | .cmpNum n i => 0b1111000100 * 2^22 + i.toNat * 2^10 + n.toNat * 2^5 + 31
  | .ubfm d n r s => 0b1101001101 * 2^22 + r.toNat * 2^16 + s.toNat * 2^10 + n.toNat * 2^5 + d.toNat
private theorem encode_number (i : Instr) : (encode i).toNat = number i := by
  cases i <;> simp only [encode, number, cat, BitVec.toNat_ofNat] <;> omega

/-- No two instructions have the same bits. -/
theorem encode_inj {i j : Instr} (h : encode i = encode j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [encode_number, encode_number] at this
  cases i <;> cases j <;> simp only [number] at this <;>
    simp only [reduceCtorEq, add.injEq, ret.injEq, mov.injEq, strb.injEq, ldrb.injEq, movk.injEq, sub.injEq, uxtb.injEq, cmp.injEq, cmpNum.injEq, ubfm.injEq, b.injEq, bl.injEq, bne.injEq, bhs.injEq,
      str.injEq, ldr.injEq, subNum.injEq, addNum.injEq, mul.injEq, udiv.injEq, msub.injEq, and.injEq, orr.injEq, eor.injEq, mvn.injEq, lsl.injEq, lsr.injEq, ← BitVec.toNat_inj] <;> omega

/-- Every instruction survives being turned into bits and back. -/
theorem decode_encode (i : Instr) : decode (encode i) = some i := by
  have here : i ∈ guesses (encode i) := by
    have e := encode_number i
    have same {n : Nat} {x y : BitVec n} (h : x.toNat = y.toNat) : x = y := BitVec.eq_of_toNat_eq h
    unfold guesses
    cases i <;> simp only [List.mem_cons, reduceCtorEq, add.injEq, ret.injEq, mov.injEq, strb.injEq, ldrb.injEq, movk.injEq, sub.injEq, uxtb.injEq, cmp.injEq, cmpNum.injEq, ubfm.injEq, b.injEq, bl.injEq,
      bne.injEq, bhs.injEq, str.injEq, ldr.injEq, subNum.injEq, addNum.injEq, mul.injEq, udiv.injEq, msub.injEq, and.injEq, orr.injEq, eor.injEq, mvn.injEq, lsl.injEq, lsr.injEq, List.not_mem_nil, false_or, or_false,
      ← BitVec.toNat_inj, BitVec.extractLsb'_toNat, e, number, Nat.shiftRight_eq_div_pow] <;> omega
  cases h : decode (encode i) with
  | none => exact absurd (by simp) (List.find?_eq_none.1 h i here)
  | some k => exact congrArg some (encode_inj (by simpa using List.find?_some h))

/-- The four bytes of an instruction, lowest first. -/
def bytes (i : Instr) : List Byte :=
  [i.encode.extractLsb' 0 8, i.encode.extractLsb' 8 8, i.encode.extractLsb' 16 8, i.encode.extractLsb' 24 8]

end Instr

/-- What `cmp` writes down about its answer. -/
structure Flags where
  /-- N: the highest bit of the difference, which says that a signed number is negative. -/
  negative : Bool
  /-- Z: the difference is 0. -/
  zero : Bool
  /-- C: the first number isn't below the second one. -/
  carry : Bool
  /-- V: with signed numbers, the difference didn't fit. -/
  over : Bool
  deriving DecidableEq

/-- The flags after a - b. -/
def Flags.ofSub (a b : Word) : Flags where
  negative := (a - b).toInt < 0
  zero := a = b
  carry := b.toNat ≤ a.toNat
  over := (a - b).toInt ≠ a.toInt - b.toInt

/-- **Math:** with y = x mod 2ˢ⁺¹, that's ⌊y / 2ʳ⌋ if r ≤ s, and y · 2⁶⁴⁻ʳ if not

**English:** bits 0 to `s` of a number, moved to the right by `r` places, or around the corner if there aren't that many. -/
def field (x : Word) (r s : BitVec 6) : Word :=
  let y := x.toNat % 2 ^ (s.toNat + 1)
  BitVec.ofNat 64 (if r.toNat ≤ s.toNat then y / 2 ^ r.toNat else y * 2 ^ (64 - r.toNat))

/-- The part of the state that isn't memory: the registers `x0` to `x30`, the stack pointer, the flags, the address of the next instruction, and which boxes
this core has written to.

No real core has a list like the last one. It's here because of something that real cores do: they read instructions ahead of
time and keep copies. So after a store, nobody knows whether the old or the new bytes run. There are instructions that settle it,
but they aren't described yet. Until then, running bytes that this core has written has no meaning. -/
structure Core where
  x     : Reg → Word
  sp    : Word
  flags : Flags
  pc    : Word
  wrote : Word → Bool

namespace Core

/-- Register 31 reads as zero. -/
def get (c : Core) (r : Reg) : Word := if r = 31 then 0 else c.x r

/-- Writing to register 31 does nothing. -/
def set (c : Core) (r : Reg) (v : Word) : Core :=
  if r = 31 then c else { c with x := fun q => if q = r then v else c.x q }

/-- An address in a register. There, number 31 is the stack pointer. -/
def base (c : Core) (r : Reg) : Word := if r = 31 then c.sp else c.x r

/-- The same for writing: there, number 31 is the stack pointer. -/
def setBase (c : Core) (r : Reg) (v : Word) : Core := if r = 31 then { c with sp := v } else c.set r v

-- Dividing by 0 gives 0 on an Arm chip, just as in Lean.
set_option linter.panic false in
/-- **Math:** each of these also does pc := pc + 4, except ret and the ones that jump.
- add: x_d := x_n + x_m mod 2⁶⁴
- ret: pc := x_n
- mov: x_d := v
- strb: m := m[x_n + i ↦ x_t mod 2⁸]
- ldrb: x_t := m(x_n + i)
- movk: x_d := x_d with bits 16 to 31 changed to v
- sub: x_d := x_n - x_m mod 2⁶⁴
- uxtb: x_d := x_n mod 2⁸
- cmp: flags := the flags of x_n - x_m
- b: pc := pc + 4i
- bl: x_30 := pc + 4, pc := pc + 4i
- bne: pc := pc + 4i if x_n ≠ x_m in the last cmp, and pc + 4 otherwise
- bhs: pc := pc + 4i if x_n ≥ x_m in the last cmp, and pc + 4 otherwise
- str: m := m[x_n + 8i + k ↦ byte k of x_t] for k from 0 to 7
- ldr: x_t := Σ m(x_n + 8i + k) · 2⁸ᵏ for k from 0 to 7
- subNum: x_d := x_n - i mod 2⁶⁴
- addNum: x_d := x_n + i mod 2⁶⁴
- mul: x_d := x_n · x_m mod 2⁶⁴
- udiv: x_d := ⌊x_n / x_m⌋, and 0 if x_m = 0
- msub: x_d := x_a - x_n · x_m mod 2⁶⁴
- and, orr, eor: x_d := the bits that are in both x_n and x_m, in either, or in exactly one of them
- mvn: x_d := 2⁶⁴ - 1 - x_m
- lsl: x_d := x_n · 2^(x_m mod 64) mod 2⁶⁴
- lsr: x_d := ⌊x_n / 2^(x_m mod 64)⌋
- cmpNum: flags := the flags of x_n - i
- ubfm: with y = x_n mod 2ˢ⁺¹, x_d := ⌊y / 2ʳ⌋ if r ≤ s, and y · 2⁶⁴⁻ʳ if not

**English:** what each instruction does. Number 31 means the stack pointer for the address in the ones that load or store, and in `subNum`, `addNum` and `cmpNum`. -/
def exec (c : Core) (m : Mem 64) : Instr → Core × Mem 64
  | .add d n k => ({ c.set d (c.get n + c.get k) with pc := c.pc + 4 }, m)
  | .ret n => ({ c with pc := c.get n }, m)
  | .mov d v => ({ c.set d (v.setWidth 64) with pc := c.pc + 4 }, m)
  | .strb t n i =>
    let here := c.base n + i.setWidth 64
    ({ c with pc := c.pc + 4, wrote := fun a => a = here || c.wrote a }, fun a => if a = here then (c.get t).setWidth 8 else m a)
  | .ldrb t n i => ({ c.set t ((m (c.base n + i.setWidth 64)).setWidth 64) with pc := c.pc + 4 }, m)
  | .movk d v => ({ c.set d ((c.get d).extractLsb' 32 32 ++ v ++ (c.get d).extractLsb' 0 16) with pc := c.pc + 4 }, m)
  | .sub d n k => ({ c.set d (c.get n - c.get k) with pc := c.pc + 4 }, m)
  | .uxtb d n => ({ c.set d (((c.get n).setWidth 8).setWidth 64) with pc := c.pc + 4 }, m)
  | .cmp n k => ({ c with flags := .ofSub (c.get n) (c.get k), pc := c.pc + 4 }, m)
  | .b i => ({ c with pc := c.pc + (i ++ 0#2).signExtend 64 }, m)
  | .bl i => ({ c.set 30 (c.pc + 4) with pc := c.pc + (i ++ 0#2).signExtend 64 }, m)
  | .bne i => ({ c with pc := if c.flags.zero then c.pc + 4 else c.pc + (i ++ 0#2).signExtend 64 }, m)
  | .bhs i => ({ c with pc := if c.flags.carry then c.pc + (i ++ 0#2).signExtend 64 else c.pc + 4 }, m)
  | .str t n i =>
    let here := c.base n + (i ++ 0#3).setWidth 64
    ({ c with pc := c.pc + 4, wrote := fun a => (a - here).toNat < 8 || c.wrote a }, putWord m here (c.get t))
  | .ldr t n i => ({ c.set t (wordAt m (c.base n + (i ++ 0#3).setWidth 64)) with pc := c.pc + 4 }, m)
  | .subNum d n i => ({ c.setBase d (c.base n - i.setWidth 64) with pc := c.pc + 4 }, m)
  | .addNum d n i => ({ c.setBase d (c.base n + i.setWidth 64) with pc := c.pc + 4 }, m)
  | .mul d n k => ({ c.set d (c.get n * c.get k) with pc := c.pc + 4 }, m)
  | .udiv d n k => ({ c.set d (c.get n / c.get k) with pc := c.pc + 4 }, m)
  | .msub d n k a => ({ c.set d (c.get a - c.get n * c.get k) with pc := c.pc + 4 }, m)
  | .and d n k => ({ c.set d (c.get n &&& c.get k) with pc := c.pc + 4 }, m)
  | .orr d n k => ({ c.set d (c.get n ||| c.get k) with pc := c.pc + 4 }, m)
  | .eor d n k => ({ c.set d (c.get n ^^^ c.get k) with pc := c.pc + 4 }, m)
  | .mvn d k => ({ c.set d (~~~ c.get k) with pc := c.pc + 4 }, m)
  | .lsl d n k => ({ c.set d (c.get n <<< ((c.get k).toNat % 64)) with pc := c.pc + 4 }, m)
  | .lsr d n k => ({ c.set d (c.get n >>> ((c.get k).toNat % 64)) with pc := c.pc + 4 }, m)
  | .cmpNum n i => ({ c with flags := .ofSub (c.base n) (i.setWidth 64), pc := c.pc + 4 }, m)
  | .ubfm d n r s => ({ c.set d (field (c.get n) r s) with pc := c.pc + 4 }, m)

/-- **Math:** loads(ldrb) = {x_n + i}, loads(ldr) = {x_n + 8i, …, x_n + 8i + 7}, and ∅ for the others

**English:** the boxes that an instruction takes something from. -/
def loads (c : Core) : Instr → Word → Prop
  | .ldrb _ n i, a => a = c.base n + i.setWidth 64
  | .ldr _ n i, a => row (c.base n + (i ++ 0#3).setWidth 64) 8 a
  | _, _ => False

/-- **Math:** stores(strb) = {x_n + i}, stores(str) = {x_n + 8i, …, x_n + 8i + 7}, and ∅ for the others

**English:** the boxes that an instruction puts something in, also when the same byte was there before. -/
def stores (c : Core) : Instr → Word → Prop
  | .strb _ n i, a => a = c.base n + i.setWidth 64
  | .str _ n i, a => row (c.base n + (i ++ 0#3).setWidth 64) 8 a
  | _, _ => False

/-- **English:** the core refuses to load or store at an address that's worked out from the stack pointer, unless the stack pointer is a multiple of 16. -/
def Level (c : Core) : Instr → Prop
  | .strb _ n _ | .ldrb _ n _ | .str _ n _ | .ldr _ n _ => n = 31 → c.sp.toNat % 16 = 0
  | _ => True

instance (c : Core) (i : Instr) : Decidable (c.Level i) := by cases i <;> unfold Level <;> infer_instance

end Core

/-- The four bytes at an address, as one number. -/
def fetch (m : Mem 64) (a : Word) : BitVec 32 := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

theorem fetch_eq {m : Mem 64} {a : Word} {i : Instr} (h0 : m a = i.encode.extractLsb' 0 8)
    (h1 : m (a + 1) = i.encode.extractLsb' 8 8) (h2 : m (a + 2) = i.encode.extractLsb' 16 8)
    (h3 : m (a + 3) = i.encode.extractLsb' 24 8) : fetch m a = i.encode := by
  rw [fetch, h0, h1, h2, h3]; generalize i.encode = w
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [Instr.cat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega

/-- **English:** the core can run the instruction at `pc`: that's a multiple of 4, and the core hasn't written to any of the four
boxes there. -/
def Core.Ready (c : Core) : Prop :=
  c.pc.toNat % 4 = 0 ∧ c.wrote c.pc = false ∧ c.wrote (c.pc + 1) = false ∧ c.wrote (c.pc + 2) = false ∧ c.wrote (c.pc + 3) = false

instance (c : Core) : Decidable c.Ready := by unfold Core.Ready; infer_instance

/-- The instruction at `pc`, if there is one that the core can run. -/
def here (c : Core) (m : Mem 64) : Option Instr := (Instr.decode (fetch m c.pc)).filter fun i => c.Ready ∧ c.Level i

theorem here_eq {c : Core} {m : Mem 64} {i : Instr} (is : fetch m c.pc = i.encode) (ready : c.Ready) (level : c.Level i) : here c m = some i := by
  rw [here, is, Instr.decode_encode]; simp [ready, level]

/-- **Math:** step(c, m) = exec(c, m, decode(fetch(m, pc))), and undefined if the core isn't ready, the four bytes there aren't an
instruction, or the stack pointer isn't a multiple of 16 where it has to be. It reads the four boxes at pc and whatever the instruction loads, and writes to whatever
the instruction stores to.

**English:** read the instruction that `pc` points at, and do it. The program sits in the same memory as everything else. None of
these instructions shows anything to the outside, so there are no events. -/
def chip : Hardware 64 Empty where
  Core := Core
  step := fun (c, m) => (here c m).map fun i => (c.exec m i, [])
  reads := fun (c, m) a => ∃ i, here c m = some i ∧ (row c.pc 4 a ∨ c.loads i a)
  writes := fun (c, m) a => ∃ i, here c m = some i ∧ c.stores i a
  gives := nofun
  gets := nofun

/-- An instruction changes nothing in memory but what's on the list. -/
theorem Core.exec_other {c : Core} {m : Mem 64} {i : Instr} {a : Word} (h : ¬ c.stores i a) : (c.exec m i).2 a = m a := by
  cases i <;> first
    | rfl
    | exact ite_eq_right h

/-- `writes` leaves nothing out: whatever a step changes is on that list. -/
theorem chip_writes_all {s t : chip.S} {es : List Empty} (step : chip.step s = some (t, es)) {a : Word} (changed : t.2 a ≠ s.2 a) :
    chip.writes s a := by
  obtain ⟨c, m⟩ := s
  obtain ⟨i, is, e⟩ := Option.map_eq_some_iff.1 step
  cases e
  exact ⟨i, is, Classical.byContradiction fun h => changed (Core.exec_other h)⟩

end LeanLean.Arm
