import LeanLean.Machine.Point

/-! # Layer 3: a 64-bit Intel or AMD core (x86-64)

Only the forty-nine instructions that a program has needed so far, written after Intel's Software Developer's Manual (volume 2). Anything
else counts as an instruction without a meaning.

It takes every address you hand over for plain memory that's really there.

This description is trusted. `scripts/chips/compare_x86.py` compares it with the chip of the computer it runs on, and with an assembler
that other people wrote.
-/

namespace LeanLean.X86

/-- The number of a register, 0 to 15. In order: `rax`, `rcx`, `rdx`, `rbx`, `rsp`, `rbp`, `rsi`, `rdi`, `r8` to `r15`. -/
abbrev Reg := BitVec 4

abbrev rax : Reg := 0
abbrev rcx : Reg := 1
abbrev rdx : Reg := 2
abbrev rbx : Reg := 3
/-- The stack pointer. -/
abbrev rsp : Reg := 4
abbrev rbp : Reg := 5
abbrev rsi : Reg := 6
abbrev rdi : Reg := 7
abbrev r8 : Reg := 8

inductive Instr where
  /-- `mov d, s`: copy a register. -/
  | mov (d s : Reg)
  /-- `mov d, v`: put a number below 2³² in a register. -/
  | num (d : Reg) (v : BitVec 32)
  /-- `add d, s`: add `s` to `d`. -/
  | add (d s : Reg)
  /-- `movzx d, byte [b + i]`: load the byte at the address `b + i`. `i` can be negative. -/
  | load (d b : Reg) (i : BitVec 32)
  /-- `mov byte [b + i], s`: store the lowest byte of `s` at the address `b + i`. -/
  | store (b : Reg) (i : BitVec 32) (s : Reg)
  /-- `mov d, qword [b + i]`: load the eight bytes from the address `b + i` on, as one number. -/
  | loadWord (d b : Reg) (i : BitVec 32)
  /-- `mov qword [b + i], s`: store all eight bytes of `s` from the address `b + i` on, lowest first. -/
  | storeWord (b : Reg) (i : BitVec 32) (s : Reg)
  /-- `ret`: take the address at the top of the stack, and go on there. -/
  | ret
  /-- `push s`: put a register on top of the stack. -/
  | push (s : Reg)
  /-- `pop d`: take what's on top of the stack, and put it in a register. -/
  | pop (d : Reg)
  /-- `call i`: put the address of the next instruction on top of the stack, and go on `i` boxes after that address. -/
  | call (i : BitVec 32)
  /-- `sub d, s`: take `s` away from `d`. -/
  | sub (d s : Reg)
  /-- `movzx d, s`, with the lowest byte of `s`: keep that byte, and put zeros in front. -/
  | low (d s : Reg)
  /-- `cmp a, b`: compare two registers. The answer is in the flags. -/
  | cmp (a b : Reg)
  /-- `jmp i`: go on `i` boxes after the next instruction. -/
  | jmp (i : BitVec 32)
  /-- `jne i`: the same, but only if the two numbers in the last `cmp` weren't equal. -/
  | jne (i : BitVec 32)
  /-- `jae i`: the same, but only if the first number in the last `cmp` wasn't below the second one. -/
  | jae (i : BitVec 32)
  /-- `imul d, s`: multiply `d` by `s`, and keep the lowest 64 bits. -/
  | mul (d s : Reg)
  /-- `div s`: `rdx` and `rax` together are one number of 128 bits, with `rdx` in front. Divide that by `s`, without signs. The answer goes to `rax`, and what's left over to `rdx`. -/
  | div (s : Reg)
  /-- `and d, s`: keep the bits of `d` that are also in `s`. -/
  | and (d s : Reg)
  /-- `or d, s`: add the bits of `s` to those of `d`. -/
  | or (d s : Reg)
  /-- `xor d, s`: turn those bits of `d` around that are in `s`. -/
  | xor (d s : Reg)
  /-- `not d`: turn all the bits of `d` around. -/
  | not (d : Reg)
  /-- `shl d, cl`: move the bits of `d` to the left. How far is in the lowest six bits of `rcx`. -/
  | shl (d : Reg)
  /-- `shr d, cl`: the same to the right, with zeros in front. -/
  | shr (d : Reg)
  /-- `cmovne d, s`: copy a register, but only if the two numbers in the last `cmp` weren't equal. -/
  | movne (d s : Reg)
  /-- `add d, v`: add a number that's inside of the instruction. It has 32 bits, and it can be negative: the chip puts copies of its highest bit in front. -/
  | addNum (d : Reg) (v : BitVec 32)
  /-- `sub d, v`: the same, but take it away. -/
  | subNum (d : Reg) (v : BitVec 32)
  /-- `and d, v`: the same, but keep the bits of `d` that are also in it. -/
  | andNum (d : Reg) (v : BitVec 32)
  /-- `or d, v`: the same, but add its bits to those of `d`. -/
  | orNum (d : Reg) (v : BitVec 32)
  /-- `cmp a, v`: compare a register with such a number. The answer is in the flags. -/
  | cmpNum (a : Reg) (v : BitVec 32)
  /-- `shl d, n`: move the bits of `d` to the left by a number below 64 that's inside of the instruction. -/
  | shlNum (d : Reg) (n : BitVec 6)
  /-- `shr d, n`: the same to the right, with zeros in front. -/
  | shrNum (d : Reg) (n : BitVec 6)
  /-- `mov d, s`, with the lowest four bytes of `s`: keep those, and put zeros in front. -/
  | low32 (d s : Reg)
  /-- `jmp s`: go on at the address in a register. -/
  | jmpReg (s : Reg)
  /-- `cmovp d, s`: copy a register, but only if parity is on. After `ucomisd` that means: one of the two isn't a number. -/
  | movp (d s : Reg)
  /-- `movq x, s`: copy the 64 bits of a register into one for numbers with a point. -/
  | toPoint (x s : Reg)
  /-- `movq d, x`: copy them back. -/
  | ofPoint (d x : Reg)
  /-- `addsd x, y`, `subsd x, y`, `mulsd x, y`, `divsd x, y` and `sqrtsd x, y`: calculate with two numbers with a point. The answer goes to `x`. -/
  | reckon (op : Point.Calc) (x y : Reg)
  /-- `cmpeqsd x, y`, `cmpltsd x, y` and `cmplesd x, y`: compare two of them. All 64 bits of `x` are on afterwards if it's true, and off if not. -/
  | ask (what : Point.Ask) (x y : Reg)
  /-- `ucomisd x, y`: compare two of them. The answer is in the flags. -/
  | order (x y : Reg)
  /-- `cvtsi2sd x, s`: turn a whole number with a sign into one with a point. -/
  | ofWhole (x s : Reg)
  /-- `cvttsd2si d, x`: turn one with a point into a whole number with a sign. What's behind the point gets cut off. -/
  | toWhole (d x : Reg)
  deriving DecidableEq, Repr

/-! ## Which bytes stand for which instruction -/

namespace Instr

/-- The byte in front. It says whether all 64 bits take part (`w`), and it has the highest bit of each register's number. -/
def front (w : Bool) (r b : Reg) : Byte := 0b0100#4 ++ BitVec.ofBool w ++ r.extractLsb' 3 1 ++ 0#1 ++ b.extractLsb' 3 1

/-- The byte that has the other three bits of each register's number. `how` is 3 if `b` itself is meant, and 2 if it's the memory
at `b` plus a 32-bit number. An instruction with only one register has a fixed number in the place of `r`, which says what to do. -/
def regs (how : BitVec 2) (r b : Reg) : Byte := how ++ r.extractLsb' 0 3 ++ b.extractLsb' 0 3

/-- For an address in `rsp` or `r12`, the chip wants one more byte. -/
def extra (b : Reg) : List Byte := if b.extractLsb' 0 3 = 4#3 then [0x24] else []

/-- The four bytes of a number, lowest first. -/
def four (v : BitVec 32) : List Byte := [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

/-- The byte that says which calculation it is. -/
def calcByte : Point.Calc → Byte
  | .add => 0x58 | .sub => 0x5c | .mul => 0x59 | .div => 0x5e | .sqrt => 0x51

/-- The byte that says what's asked. -/
def askByte : Point.Ask → Byte
  | .same => 0 | .below => 1 | .atMost => 2

/-- The bytes of an instruction. Instructions have different lengths here, from 1 byte to 9.

Many instructions can be written in more than one way. This is the only way that has a meaning here. -/
def bytes : Instr → List Byte
  | mov d s => [front true s d, 0x89, regs 3 s d]
  | num d v => [front false 0 d, 0b10111#5 ++ d.extractLsb' 0 3] ++ four v
  | add d s => [front true s d, 0x01, regs 3 s d]
  | load d b i => [front false d b, 0x0f, 0xb6, regs 2 d b] ++ extra b ++ four i
  | store b i s => [front false s b, 0x88, regs 2 s b] ++ extra b ++ four i
  | loadWord d b i => [front true d b, 0x8b, regs 2 d b] ++ extra b ++ four i
  | storeWord b i s => [front true s b, 0x89, regs 2 s b] ++ extra b ++ four i
  | ret => [0xc3]
  | push s => [front false 0 s, 0b01010#5 ++ s.extractLsb' 0 3]
  | pop d => [front false 0 d, 0b01011#5 ++ d.extractLsb' 0 3]
  | call i => 0xe8 :: four i
  | sub d s => [front true s d, 0x29, regs 3 s d]
  | low d s => [front false d s, 0x0f, 0xb6, regs 3 d s]
  | cmp a b => [front true b a, 0x39, regs 3 b a]
  | jmp i => 0xe9 :: four i
  | jne i => [0x0f, 0x85] ++ four i
  | jae i => [0x0f, 0x83] ++ four i
  | mul d s => [front true d s, 0x0f, 0xaf, regs 3 d s]
  | div s => [front true 0 s, 0xf7, regs 3 6 s]
  | and d s => [front true s d, 0x21, regs 3 s d]
  | or d s => [front true s d, 0x09, regs 3 s d]
  | xor d s => [front true s d, 0x31, regs 3 s d]
  | not d => [front true 0 d, 0xf7, regs 3 2 d]
  | shl d => [front true 0 d, 0xd3, regs 3 4 d]
  | shr d => [front true 0 d, 0xd3, regs 3 5 d]
  | movne d s => [front true d s, 0x0f, 0x45, regs 3 d s]
  | addNum d v => [front true 0 d, 0x81, regs 3 0 d] ++ four v
  | subNum d v => [front true 0 d, 0x81, regs 3 5 d] ++ four v
  | andNum d v => [front true 0 d, 0x81, regs 3 4 d] ++ four v
  | orNum d v => [front true 0 d, 0x81, regs 3 1 d] ++ four v
  | cmpNum a v => [front true 0 a, 0x81, regs 3 7 a] ++ four v
  | shlNum d n => [front true 0 d, 0xc1, regs 3 4 d, 0#2 ++ n]
  | shrNum d n => [front true 0 d, 0xc1, regs 3 5 d, 0#2 ++ n]
  | low32 d s => [front false s d, 0x89, regs 3 s d]
  | jmpReg s => [front false 0 s, 0xff, regs 3 4 s]
  | movp d s => [front true d s, 0x0f, 0x4a, regs 3 d s]
  | toPoint x s => [0x66, front true x s, 0x0f, 0x6e, regs 3 x s]
  | ofPoint d x => [0x66, front true x d, 0x0f, 0x7e, regs 3 x d]
  | reckon op x y => [0xf2, front false x y, 0x0f, calcByte op, regs 3 x y]
  | ask what x y => [0xf2, front false x y, 0x0f, 0xc2, regs 3 x y, askByte what]
  | order x y => [0x66, front false x y, 0x0f, 0x2e, regs 3 x y]
  | ofWhole x s => [0xf2, front true x s, 0x0f, 0x2a, regs 3 x s]
  | toWhole d x => [0xf2, front true d x, 0x0f, 0x2c, regs 3 d x]

/-- **Math:** f(k) = bytes(i)ₖ for every k < |bytes(i)|

**English:** the bytes of `i` are here. It doesn't matter what comes after them. -/
def Fits (f : Nat → Byte) (i : Instr) : Prop := ∀ k (h : k < i.bytes.length), f k = i.bytes[k]

instance (f : Nat → Byte) (i : Instr) : Decidable (Fits f i) := by unfold Fits; infer_instance

/-- The two register numbers, put together again from the front byte and the other one. -/
def reg₁ (x y : Byte) : Reg := x.extractLsb' 2 1 ++ y.extractLsb' 3 3
def reg₂ (x y : Byte) : Reg := x.extractLsb' 0 1 ++ y.extractLsb' 0 3

/-- Four bytes as one number, from the `k`th on. -/
def join (f : Nat → Byte) (k : Nat) : BitVec 32 := f (k + 3) ++ f (k + 2) ++ f (k + 1) ++ f k

/-- The only instruction for numbers with a point that these bytes could stand for. -/
def guessPoint (f : Nat → Byte) : Instr :=
  let x := reg₁ (f 1) (f 4)
  let y := reg₂ (f 1) (f 4)
  if f 3 = 0x6e#8 then toPoint x y
  else if f 3 = 0x7e#8 then ofPoint y x
  else if f 3 = 0x2e#8 then order x y
  else if f 3 = 0x2a#8 then ofWhole x y
  else if f 3 = 0x2c#8 then toWhole x y
  else if f 3 = 0xc2#8 then ask (if f 5 = 0 then .same else if f 5 = 1 then .below else .atMost) x y
  else reckon (if f 3 = 0x58#8 then .add else if f 3 = 0x5c#8 then .sub else if f 3 = 0x59#8 then .mul else if f 3 = 0x5e#8 then .div else .sqrt) x y

/-- The only other instruction that these bytes could stand for. -/
def guessPlain (f : Nat → Byte) : Instr :=
  let skip (y : Byte) := if y.extractLsb' 0 3 = 4#3 then 1 else 0
  if f 0 = 0xc3#8 then ret
  else if f 0 = 0xe8#8 then call (join f 1)
  else if f 0 = 0xe9#8 then jmp (join f 1)
  else if f 0 = 0x0f#8 then if f 1 = 0x85#8 then jne (join f 2) else jae (join f 2)
  else if f 1 = 0x89#8 then
    if (f 2).extractLsb' 6 2 = 3#2 then (if (f 0).extractLsb' 3 1 = 1#1 then mov else low32) (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2)) else storeWord (reg₂ (f 0) (f 2)) (join f (3 + skip (f 2))) (reg₁ (f 0) (f 2))
  else if f 1 = 0x8b#8 then loadWord (reg₁ (f 0) (f 2)) (reg₂ (f 0) (f 2)) (join f (3 + skip (f 2)))
  else if f 1 = 0x01#8 then add (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0x29#8 then sub (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0x39#8 then cmp (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0x21#8 then and (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0x09#8 then or (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0x31#8 then xor (reg₂ (f 0) (f 2)) (reg₁ (f 0) (f 2))
  else if f 1 = 0xf7#8 then if (f 2).extractLsb' 3 3 = 2#3 then not (reg₂ (f 0) (f 2)) else div (reg₂ (f 0) (f 2))
  else if f 1 = 0xd3#8 then if (f 2).extractLsb' 3 3 = 4#3 then shl (reg₂ (f 0) (f 2)) else shr (reg₂ (f 0) (f 2))
  else if f 1 = 0x0f#8 then if f 2 = 0xaf#8 then mul (reg₁ (f 0) (f 3)) (reg₂ (f 0) (f 3)) else if f 2 = 0x45#8 then movne (reg₁ (f 0) (f 3)) (reg₂ (f 0) (f 3)) else if f 2 = 0x4a#8 then movp (reg₁ (f 0) (f 3)) (reg₂ (f 0) (f 3)) else if (f 3).extractLsb' 6 2 = 3#2 then low (reg₁ (f 0) (f 3)) (reg₂ (f 0) (f 3)) else load (reg₁ (f 0) (f 3)) (reg₂ (f 0) (f 3)) (join f (4 + skip (f 3)))
  else if f 1 = 0x88#8 then store (reg₂ (f 0) (f 2)) (join f (3 + skip (f 2))) (reg₁ (f 0) (f 2))
  else if f 1 = 0x81#8 then
    (if (f 2).extractLsb' 3 3 = 0#3 then addNum else if (f 2).extractLsb' 3 3 = 5#3 then subNum else if (f 2).extractLsb' 3 3 = 4#3 then andNum
      else if (f 2).extractLsb' 3 3 = 1#3 then orNum else cmpNum) (reg₂ (f 0) (f 2)) (join f 3)
  else if f 1 = 0xc1#8 then (if (f 2).extractLsb' 3 3 = 4#3 then shlNum else shrNum) (reg₂ (f 0) (f 2)) ((f 3).extractLsb' 0 6)
  else if f 1 = 0xff#8 then jmpReg (reg₂ (f 0) (f 2))
  else if (f 1).extractLsb' 3 5 = 0b01010#5 then push (reg₂ (f 0) (f 1))
  else if (f 1).extractLsb' 3 5 = 0b01011#5 then pop (reg₂ (f 0) (f 1))
  else num (reg₂ (f 0) (f 1)) (join f 2)

/-- The only instruction that these bytes could stand for. -/
def guess (f : Nat → Byte) : Instr := if f 0 = 0xf2#8 ∨ f 0 = 0x66#8 then guessPoint f else guessPlain f

/-- **English:** the instruction whose bytes these are, if there is one. -/
def decode (f : Nat → Byte) : Option Instr := if Fits f (guess f) then some (guess f) else none

private theorem reg₁_eq : ∀ (w : Bool) (how : BitVec 2) (r b : Reg), reg₁ (front w r b) (regs how r b) = r := by decide +kernel
private theorem reg₂_eq : ∀ (w : Bool) (how : BitVec 2) (r b : Reg), reg₂ (front w r b) (regs how r b) = b := by decide +kernel
private theorem reg₂_num : ∀ (h : BitVec 5) (d : Reg), reg₂ (front false 0 d) (h ++ d.extractLsb' 0 3) = d := by decide +kernel
private theorem low_regs : ∀ (how : BitVec 2) (r b : Reg), (regs how r b).extractLsb' 0 3 = b.extractLsb' 0 3 := by decide +kernel
private theorem high_regs : ∀ (how : BitVec 2) (r b : Reg), (regs how r b).extractLsb' 6 2 = how := by decide +kernel
private theorem front_ne : ∀ (w : Bool) (r b : Reg), front w r b ≠ 0xc3#8 := by decide +kernel
private theorem front_ne' : ∀ (w : Bool) (r b : Reg), front w r b ≠ 0xe8#8 := by decide +kernel
private theorem front_ne₂ : ∀ (w : Bool) (r b : Reg), front w r b ≠ 0xe9#8 := by decide +kernel
private theorem front_ne₃ : ∀ (w : Bool) (r b : Reg), front w r b ≠ 0x0f#8 := by decide +kernel
private theorem wide_front : ∀ (w : Bool) (r b : Reg), (front w r b).extractLsb' 3 1 = BitVec.ofBool w := by decide +kernel
private theorem short_six : ∀ n : BitVec 6, (0#2 ++ n).extractLsb' 0 6 = n := by decide +kernel
private theorem what_regs : ∀ (how : BitVec 2) (r b : Reg), (regs how r b).extractLsb' 3 3 = r.extractLsb' 0 3 := by decide +kernel
private theorem reg₂_one : ∀ (how : BitVec 2) (r b : Reg), reg₂ (front true 0#4 b) (regs how r b) = b := by decide +kernel
private theorem reg₂_short : ∀ (how : BitVec 2) (r b : Reg), reg₂ (front false 0#4 b) (regs how r b) = b := by decide +kernel
private theorem num_ne : ∀ (h : BitVec 5) (d : BitVec 3), h = 0b10111#5 ∨ h = 0b01010#5 ∨ h = 0b01011#5 →
  h ++ d ≠ 0x89#8 ∧ h ++ d ≠ 0x8b#8 ∧ h ++ d ≠ 0x01#8 ∧ h ++ d ≠ 0x0f#8 ∧ h ++ d ≠ 0x88#8 ∧ h ++ d ≠ 0x29#8 ∧ h ++ d ≠ 0x39#8 ∧
  h ++ d ≠ 0x21#8 ∧ h ++ d ≠ 0x09#8 ∧ h ++ d ≠ 0x31#8 ∧ h ++ d ≠ 0xf7#8 ∧ h ++ d ≠ 0xd3#8 ∧ h ++ d ≠ 0x81#8 ∧ h ++ d ≠ 0xc1#8 ∧ h ++ d ≠ 0xff#8 := by decide +kernel
private theorem num_high : ∀ (h : BitVec 5) (d : BitVec 3), (h ++ d).extractLsb' 3 5 = h := by decide +kernel

private theorem join_four (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  have cat {a b : Nat} (x : BitVec a) (y : BitVec b) : (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt y.isLt]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [cat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega

/-- Is this one of the instructions that only numbers with a point need? They begin with a byte of their own. -/
private def marked : Instr → Bool
  | toPoint .. | ofPoint .. | reckon .. | ask .. | order .. | ofWhole .. | toWhole .. => true
  | _ => false

private theorem plain_eq {f : Nat → Byte} {i : Instr} (plain : marked i = false) (h : Fits f i) : guessPlain f = i := by
  cases i with
  | toPoint | ofPoint | reckon | ask | order | ofWhole | toWhole => cases plain
  | ret => exact ite_eq_left (h 0 (by decide))
  | mov d s | low32 d s | add d s | sub d s | cmp d s | and d s | or d s | xor d s =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h2 := h 2 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    simp [guessPlain, h0, h1, h2, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), high_regs, wide_front, reg₁_eq, reg₂_eq]
  | num d v =>
    have g (k : Nat) (hk : k < 6) := h k (by simpa [bytes, four] using hk)
    have h0 := g 0 (by decide); have h1 := g 1 (by decide); have h2 := g 2 (by decide); have h3 := g 3 (by decide)
    have h4 := g 4 (by decide); have h5 := g 5 (by decide)
    simp only [bytes, four, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5
    obtain ⟨n1, n7, n2, n3, n4, n5, n6, m1, m2, m3, m4, m5, m6, m7, m8⟩ := num_ne 0b10111#5 (d.extractLsb' 0 3) (.inl rfl)
    simp only [guessPlain, h0, h1, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _),
      ite_eq_right n1, ite_eq_right n7, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5, ite_eq_right m6, ite_eq_right m7, ite_eq_right m8, num_high, reg₂_num, join, h2, h3, h4, h5, join_four]
    rfl
  | push d =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    obtain ⟨n1, n7, n2, n3, n4, n5, n6, m1, m2, m3, m4, m5, m6, m7, m8⟩ := num_ne 0b01010#5 (d.extractLsb' 0 3) (.inr (.inl rfl))
    simp only [guessPlain, h0, h1, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _),
      ite_eq_right n1, ite_eq_right n7, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5, ite_eq_right m6, ite_eq_right m7, ite_eq_right m8, num_high, reg₂_num]
    rfl
  | pop d =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    obtain ⟨n1, n7, n2, n3, n4, n5, n6, m1, m2, m3, m4, m5, m6, m7, m8⟩ := num_ne 0b01011#5 (d.extractLsb' 0 3) (.inr (.inr rfl))
    simp only [guessPlain, h0, h1, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _),
      ite_eq_right n1, ite_eq_right n7, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5, ite_eq_right m6, ite_eq_right m7, ite_eq_right m8, num_high, reg₂_num]
    rfl
  | call v | jmp v =>
    have g (k : Nat) (hk : k < 5) := h k (by simpa [bytes, four] using hk)
    have h0 := g 0 (by decide); have h1 := g 1 (by decide); have h2 := g 2 (by decide); have h3 := g 3 (by decide); have h4 := g 4 (by decide)
    simp only [bytes, four, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
    simp only [guessPlain, h0, join, h1, h2, h3, h4, join_four]
    rfl
  | jne v | jae v =>
    have g (k : Nat) (hk : k < 6) := h k (by simpa [bytes, four] using hk)
    have h0 := g 0 (by decide); have h1 := g 1 (by decide); have h2 := g 2 (by decide); have h3 := g 3 (by decide)
    have h4 := g 4 (by decide); have h5 := g 5 (by decide)
    simp only [bytes, four, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5
    simp only [guessPlain, h0, h1, join, h2, h3, h4, h5, join_four]
    rfl
  | addNum d v | subNum d v | andNum d v | orNum d v | cmpNum d v =>
    have g (k : Nat) (hk : k < 7) := h k (by simpa [bytes, four] using hk)
    have h0 := g 0 (by decide); have h1 := g 1 (by decide); have h2 := g 2 (by decide); have h3 := g 3 (by decide)
    have h4 := g 4 (by decide); have h5 := g 5 (by decide); have h6 := g 6 (by decide)
    simp only [bytes, four, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6
    simp [guessPlain, h0, h1, h2, h3, h4, h5, h6, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), what_regs, reg₂_one, join, join_four]
  | shlNum d n | shrNum d n =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h2 := h 2 (by simp [bytes]); have h3 := h 3 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    simp [guessPlain, h0, h1, h2, h3, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), what_regs, reg₂_one, short_six]
  | not d | div d | shl d | shr d =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h2 := h 2 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    simp [guessPlain, h0, h1, h2, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), what_regs, reg₂_one]
  | jmpReg s =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h2 := h 2 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    simp [guessPlain, h0, h1, h2, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), reg₂_short]
  | mul d s | movne d s | movp d s =>
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h2 := h 2 (by simp [bytes]); have h3 := h 3 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    simp [guessPlain, h0, h1, h2, h3, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), reg₁_eq, reg₂_eq]
  | low d s =>
    have h2 := h 2 (by simp [bytes])
    have h0 := h 0 (by simp [bytes]); have h1 := h 1 (by simp [bytes]); have h3 := h 3 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    simp [guessPlain, h0, h1, h2, h3, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _),
      high_regs, reg₁_eq, reg₂_eq]
  | load d b i | store b i d | loadWord d b i | storeWord b i d =>
    simp only [Fits, bytes, extra, four] at h
    split at h <;> rename_i e
    all_goals
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
      have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
      have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
      try have h7 := h 7 (by decide)
      try have h8 := h 8 (by decide)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
      simp [guessPlain, *, ite_eq_right (front_ne _ _ _), ite_eq_right (front_ne' _ _ _), ite_eq_right (front_ne₂ _ _ _), ite_eq_right (front_ne₃ _ _ _), low_regs, high_regs, reg₁_eq, reg₂_eq, join, join_four]

private theorem point_eq {f : Nat → Byte} {i : Instr} (point : marked i = true) (h : Fits f i) : guessPoint f = i := by
  cases i with
  | toPoint x y | ofPoint x y | order x y | ofWhole x y | toWhole x y | reckon op x y =>
    have h1 := h 1 (by simp [bytes]); have h3 := h 3 (by simp [bytes]); have h4 := h 4 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h3 h4
    first | (cases op <;> simp [guessPoint, h1, h3, h4, reg₁_eq, reg₂_eq, calcByte]) | simp [guessPoint, h1, h3, h4, reg₁_eq, reg₂_eq]
  | ask what x y =>
    have h1 := h 1 (by simp [bytes]); have h3 := h 3 (by simp [bytes]); have h4 := h 4 (by simp [bytes]); have h5 := h 5 (by simp [bytes])
    simp only [bytes, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h3 h4 h5
    cases what <;> simp [guessPoint, h1, h3, h4, h5, reg₁_eq, reg₂_eq, askByte]
  | _ => cases point

private theorem front_ne₄ : ∀ (w : Bool) (r b : Reg), ¬ (front w r b = 0xf2#8 ∨ front w r b = 0x66#8) := by decide +kernel

private theorem guess_eq {f : Nat → Byte} {i : Instr} (h : Fits f i) : guess f = i := by
  have h0 := h 0 (by cases i <;> simp [bytes])
  cases e : marked i with
  | false =>
    refine (ite_eq_right ?_).trans (plain_eq e h)
    rw [h0]; cases i <;> first | (cases e; done) | (simp only [bytes, List.cons_append, List.getElem_cons_zero]; first | exact front_ne₄ _ _ _ | (simp; done))
  | true =>
    refine (ite_eq_left ?_).trans (point_eq e h)
    rw [h0]; cases i <;> first | cases e; done | exact .inl rfl | exact .inr rfl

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

/-! ## What the core does -/

/-- Six bits that calculating and comparing leave behind, about how it went. `jne` and `cmovne` look at `zero`, and `jae` looks at `carry`.

After some instructions, Intel's manual says of a few flags that they're undefined: they can be anything, and that depends on the model. Those are `none` here. An instruction that looks at
such a flag has no meaning. -/
structure Flags where
  /-- CF: it didn't fit in 64 bits. After taking away or comparing: the first number was below the second one. After moving bits: the last bit that fell out. -/
  carry : Option Bool
  /-- PF: the lowest byte of the answer has an even number of ones. -/
  parity : Option Bool
  /-- AF: the same as CF, but only for the lowest four bits. -/
  half : Option Bool
  /-- ZF: the answer is 0. -/
  zero : Option Bool
  /-- SF: the highest bit of the answer, which says that a signed number is negative. -/
  sign : Option Bool
  /-- OF: with signed numbers, it didn't fit. After moving bits by one: the highest bit changed. -/
  over : Option Bool
  deriving DecidableEq, Repr

/-- **Math:** 2 ∣ v₀ + v₁ + … + v₇, where vᵢ is bit i of v

**English:** does the lowest byte have an even number of ones? -/
def evenOnes (v : Word) : Bool := ((List.range 8).countP v.getLsbD) % 2 = 0

/-- The flags after a + b. -/
def Flags.ofAdd (a b : Word) : Flags where
  carry := some (2 ^ 64 ≤ a.toNat + b.toNat)
  parity := evenOnes (a + b)
  half := some (16 ≤ a.toNat % 16 + b.toNat % 16)
  zero := some (a + b = 0)
  sign := some ((a + b).toInt < 0)
  over := some ((a + b).toInt ≠ a.toInt + b.toInt)

/-- The flags after a - b. -/
def Flags.ofSub (a b : Word) : Flags where
  carry := some (a.toNat < b.toNat)
  parity := evenOnes (a - b)
  half := some (a.toNat % 16 < b.toNat % 16)
  zero := some (a = b)
  sign := some ((a - b).toInt < 0)
  over := some ((a - b).toInt ≠ a.toInt - b.toInt)

/-- **Math:** carry = over = (a · b, as a signed number, isn't what comes out), and the others are unknown

**English:** the flags after a · b. The manual says only whether it fits as a signed number. -/
def Flags.ofMul (a b : Word) : Flags where
  carry := some ((a * b).toInt ≠ a.toInt * b.toInt)
  parity := none
  half := none
  zero := none
  sign := none
  over := some ((a * b).toInt ≠ a.toInt * b.toInt)

/-- The flags after a division. The manual says nothing about them. -/
def Flags.unknown : Flags := ⟨none, none, none, none, none, none⟩

/-- **Math:** carry = over = 0, zero = (v = 0), sign = (v < 0), parity is that of v, and half is unknown

**English:** the flags after `and`, `or` and `xor`, if `v` came out. -/
def Flags.ofBits (v : Word) : Flags where
  carry := some false
  parity := evenOnes v
  half := none
  zero := some (v = 0)
  sign := some (v.toInt < 0)
  over := some false

/-- **Math:** for n = 0 the old ones. Otherwise carry = out, zero = (v = 0), sign = (v < 0), parity is that of v, half is unknown, and over = turned if n = 1 and unknown if not

**English:** the flags after moving bits by `n` places, if `v` came out. `out` is the last bit that fell out, and `turned` says if the highest bit changed. Moving by 0 leaves the flags as they were. -/
def Flags.ofShift (old : Flags) (n : Nat) (v : Word) (out turned : Bool) : Flags :=
  if n = 0 then old else
  { carry := out
    parity := evenOnes v
    half := none
    zero := some (v = 0)
    sign := some (v.toInt < 0)
    over := if n = 1 then some turned else none }

/-- **Math:** carry = NaN or a < b, zero = NaN or a = b, parity = NaN, and half = sign = over = 0, where NaN means that a or b isn't a number

**English:** the flags after `ucomisd`. -/
def Flags.ofOrder (a b : Word) : Flags :=
  let odd := decide (Point.NaN a ∨ Point.NaN b)
  { carry := some (odd || Point.Ask.below.lean (Point.model a) (Point.model b))
    parity := some odd
    half := some false
    zero := some (odd || Point.Ask.same.lean (Point.model a) (Point.model b))
    sign := some false
    over := some false }

/-- **Math:** quiet(a) if a is a NaN, else quiet(b) if b is one, else 0xfff8000000000000 if Lean says NaN, and else what Lean says. For the square root, a doesn't count.

**English:** the bits that come out of a calculation, from `a` in the first register and `b` in the second one. It's what Lean says, and only a NaN looks different: if one goes in, then it comes out again,
and if the numbers have no answer, it's the NaN with the sign on (Intel's manual, volume 1, table 4-7). -/
def calculated (op : Point.Calc) (a b : Word) : Word :=
  if op ≠ .sqrt ∧ Point.NaN a then Point.quiet a
  else if Point.NaN b then Point.quiet b
  else
    let f := op.lean (Point.model a) (Point.model b)
    if f.isNaN then 0xfff8000000000000#64 else Point.bits f

/-- **Math:** a without what's behind the point, and -2⁶³ for a NaN and for everything that isn't at least -2⁶³ and below 2⁶³

**English:** a number with a point as a whole number with a sign. If it doesn't fit, it's the smallest one. -/
def whole (a : Word) : Word :=
  let n := (Point.model a).unpack.toInt (-2 ^ 63) (2 ^ 63)
  if Point.NaN a ∨ 2 ^ 63 ≤ n ∨ n < -2 ^ 63 then 0x8000000000000000#64 else BitVec.ofInt 64 n

/-- The part of the state that isn't memory: the sixteen registers, the address of the next instruction, the flags, and which boxes this core
has written to, and the sixteen registers for numbers with a point.

Those are `xmm0` to `xmm15`. They have 128 bits: `x` has the lower 64, and `upper` the others. No instruction here looks at `upper`, and only `movq x, s` changes it. It's here because C that our code calls can count on it.

No real core has a list like the last one. It's here because Intel's manual doesn't promise what happens when a core runs bytes that it has just
written: that depends on the model, unless the program does something extra first (volume 3, "Handling self- and cross-modifying code"). That extra
isn't described yet. Until then, running bytes that this core has written has no meaning. It's the same for Arm. -/
structure Core where
  r     : Reg → Word
  pc    : Word
  flags : Flags
  wrote : Word → Bool
  x     : Reg → Word
  upper : Reg → Word

/-- **Math:** r[d ↦ v] -/
def Core.set (c : Core) (d : Reg) (v : Word) : Core := { c with r := fun q => if q = d then v else c.r q }

/-- **Math:** x[d ↦ v] -/
def Core.setPoint (c : Core) (d : Reg) (v : Word) : Core := { c with x := fun q => if q = d then v else c.x q }

/-- **Math:** upper[d ↦ 0] -/
def Core.clearUpper (c : Core) (d : Reg) : Core := { c with upper := fun q => if q = d then 0 else c.upper q }

/-- **Math:** rsp := rsp - 8, and wrote := wrote ∪ {rsp - 8, …, rsp - 1}

**English:** the core after it put something on top of the stack. The stack grows down. -/
def Core.pushed (c : Core) : Core :=
  { c.set rsp (c.r rsp - 8) with wrote := fun a => (a - (c.r rsp - 8)).toNat < 8 || c.wrote a }

-- `Able` leaves out a `div` that has no answer, and `ofShift` doesn't look at the bit if nothing moves.
set_option linter.panic false in
/-- **Math:** each of these also does pc := pc + the length of the instruction, except ret, call and jmpReg. Call that new pc `next`.
- mov: d := s
- num: d := v
- add: d := d + s mod 2⁶⁴, and the flags of that
- load: d := m(b + i)
- store: m := m[b + i ↦ s mod 2⁸]
- loadWord: d := the word at b + i
- storeWord: the word at b + i := s
- ret: pc := the word at rsp, rsp := rsp + 8
- push: rsp := rsp - 8, and the word there := s, as it was before
- pop: rsp := rsp + 8, and d := the word that was at the top
- call: rsp := rsp - 8, the word there := next, and pc := next + i
- sub: d := d - s mod 2⁶⁴, and the flags of that
- low: d := s mod 2⁸
- cmp: only the flags of a - b
- jmp: pc := next + i
- jne: pc := next + i if zero is off
- jae: pc := next + i if carry is off
- mul: d := d · s mod 2⁶⁴, and the flags of that
- div: with n = 2⁶⁴ · rdx + rax, rax := ⌊n / s⌋ and rdx := n mod s
- and, or, xor: d := the bits that are in both d and s, in either, or in exactly one of them, and the flags of that
- not: d := 2⁶⁴ - 1 - d
- shl: with n = rcx mod 64, d := d · 2ⁿ mod 2⁶⁴, and the flags of that
- shr: with n = rcx mod 64, d := ⌊d / 2ⁿ⌋, and the flags of that
- movne: d := s if zero is off
- addNum, subNum, andNum, orNum, cmpNum: like add, sub, and, or and cmp, with v in the place of s, as a signed number
- shlNum, shrNum: like shl and shr, with n in the instruction
- low32: d := s mod 2³²
- jmpReg: pc := s
- movp: d := s if parity is on
- toPoint: x := s, and upper(x) := 0
- ofPoint: d := x
- reckon: x := x + y, x - y, x · y, x / y or √y, rounded the way Lean does it, and with the chip's own NaN: see `calculated`
- ask: x := 2⁶⁴ - 1 if x = y, x < y or x ≤ y, and 0 if not
- order: only the flags, from x and y: see `Flags.ofOrder`
- ofWhole: x := s, as a signed number, rounded to the nearest `Float`
- toWhole: d := x without what's behind the point: see `whole`

**English:** what each instruction does. A load clears the rest of the register, and so does `movq x, s`. The others for numbers with a point leave the upper half as it is. -/
def Core.exec (c : Core) (m : Mem 64) (i : Instr) : Core × Mem 64 :=
  let c' := { c with pc := c.pc + BitVec.ofNat 64 i.bytes.length }
  match i with
  | .mov d s => (c'.set d (c.r s), m)
  | .num d v => (c'.set d (v.setWidth 64), m)
  | .add d s => ({ c'.set d (c.r d + c.r s) with flags := .ofAdd (c.r d) (c.r s) }, m)
  | .load d b i => (c'.set d ((m (c.r b + i.signExtend 64)).setWidth 64), m)
  | .store b i s => ({ c' with wrote := fun a => a = c.r b + i.signExtend 64 || c.wrote a }, fun a => if a = c.r b + i.signExtend 64 then (c.r s).setWidth 8 else m a)
  | .loadWord d b i => (c'.set d (wordAt m (c.r b + i.signExtend 64)), m)
  | .storeWord b i s => ({ c' with wrote := fun a => (a - (c.r b + i.signExtend 64)).toNat < 8 || c.wrote a }, putWord m (c.r b + i.signExtend 64) (c.r s))
  | .ret => ({ c.set rsp (c.r rsp + 8) with pc := wordAt m (c.r rsp) }, m)
  | .push s => (c'.pushed, putWord m (c.r rsp - 8) (c.r s))
  | .pop d => ((c'.set rsp (c.r rsp + 8)).set d (wordAt m (c.r rsp)), m)
  | .call i => ({ c'.pushed with pc := c'.pc + i.signExtend 64 }, putWord m (c.r rsp - 8) c'.pc)
  | .sub d s => ({ c'.set d (c.r d - c.r s) with flags := .ofSub (c.r d) (c.r s) }, m)
  | .low d s => (c'.set d (((c.r s).setWidth 8).setWidth 64), m)
  | .cmp a b => ({ c' with flags := .ofSub (c.r a) (c.r b) }, m)
  | .jmp i => ({ c' with pc := c'.pc + i.signExtend 64 }, m)
  | .jne i => (if c.flags.zero = some true then c' else { c' with pc := c'.pc + i.signExtend 64 }, m)
  | .jae i => (if c.flags.carry = some true then c' else { c' with pc := c'.pc + i.signExtend 64 }, m)
  | .mul d s => ({ c'.set d (c.r d * c.r s) with flags := .ofMul (c.r d) (c.r s) }, m)
  | .div s =>
    let n := 2 ^ 64 * (c.r rdx).toNat + (c.r rax).toNat
    ({ (c'.set rax (BitVec.ofNat 64 (n / (c.r s).toNat))).set rdx (BitVec.ofNat 64 (n % (c.r s).toNat)) with flags := .unknown }, m)
  | .and d s => ({ c'.set d (c.r d &&& c.r s) with flags := .ofBits (c.r d &&& c.r s) }, m)
  | .or d s => ({ c'.set d (c.r d ||| c.r s) with flags := .ofBits (c.r d ||| c.r s) }, m)
  | .xor d s => ({ c'.set d (c.r d ^^^ c.r s) with flags := .ofBits (c.r d ^^^ c.r s) }, m)
  | .not d => (c'.set d (~~~ c.r d), m)
  | .shl d =>
    let n := (c.r rcx).toNat % 64
    let v := c.r d <<< n
    ({ c'.set d v with flags := .ofShift c.flags n v ((c.r d).getLsbD (64 - n)) (v.msb != (c.r d).msb) }, m)
  | .shr d =>
    let n := (c.r rcx).toNat % 64
    let v := c.r d >>> n
    ({ c'.set d v with flags := .ofShift c.flags n v ((c.r d).getLsbD (n - 1)) (v.msb != (c.r d).msb) }, m)
  | .movne d s => (if c.flags.zero = some true then c' else c'.set d (c.r s), m)
  | .addNum d v => ({ c'.set d (c.r d + v.signExtend 64) with flags := .ofAdd (c.r d) (v.signExtend 64) }, m)
  | .subNum d v => ({ c'.set d (c.r d - v.signExtend 64) with flags := .ofSub (c.r d) (v.signExtend 64) }, m)
  | .andNum d v => ({ c'.set d (c.r d &&& v.signExtend 64) with flags := .ofBits (c.r d &&& v.signExtend 64) }, m)
  | .orNum d v => ({ c'.set d (c.r d ||| v.signExtend 64) with flags := .ofBits (c.r d ||| v.signExtend 64) }, m)
  | .cmpNum a v => ({ c' with flags := .ofSub (c.r a) (v.signExtend 64) }, m)
  | .shlNum d n =>
    let v := c.r d <<< n.toNat
    ({ c'.set d v with flags := .ofShift c.flags n.toNat v ((c.r d).getLsbD (64 - n.toNat)) (v.msb != (c.r d).msb) }, m)
  | .shrNum d n =>
    let v := c.r d >>> n.toNat
    ({ c'.set d v with flags := .ofShift c.flags n.toNat v ((c.r d).getLsbD (n.toNat - 1)) (v.msb != (c.r d).msb) }, m)
  | .low32 d s => (c'.set d (((c.r s).setWidth 32).setWidth 64), m)
  | .jmpReg s => ({ c with pc := c.r s }, m)
  | .movp d s => (if c.flags.parity = some true then c'.set d (c.r s) else c', m)
  | .toPoint x s => ((c'.setPoint x (c.r s)).clearUpper x, m)
  | .ofPoint d x => (c'.set d (c.x x), m)
  | .reckon op x y => (c'.setPoint x (calculated op (c.x x) (c.x y)), m)
  | .ask what x y => (c'.setPoint x (if what.lean (Point.model (c.x x)) (Point.model (c.x y)) then -1 else 0), m)
  | .order x y => ({ c' with flags := .ofOrder (c.x x) (c.x y) }, m)
  | .ofWhole x s => (c'.setPoint x (Point.bits (.ofInt (c.r s).toInt)), m)
  | .toWhole d x => (c'.set d (whole (c.x x)), m)

/-- **Math:** loads(load) = {b + i}, loads(loadWord) = {b + i, …, b + i + 7}, loads(ret) = loads(pop) = {rsp, …, rsp + 7}, and ∅ for the others

**English:** the boxes that an instruction takes something from. -/
def Core.loads (c : Core) : Instr → Word → Prop
  | .load _ b i, a => a = c.r b + i.signExtend 64
  | .loadWord _ b i, a => row (c.r b + i.signExtend 64) 8 a
  | .ret, a | .pop _, a => row (c.r rsp) 8 a
  | _, _ => False

/-- **Math:** stores(store) = {b + i}, stores(storeWord) = {b + i, …, b + i + 7}, stores(push) = stores(call) = {rsp - 8, …, rsp - 1}, and ∅ for the others

**English:** the boxes that an instruction puts something in, also when the same byte was there before. -/
def Core.stores (c : Core) : Instr → Word → Prop
  | .store b i _, a => a = c.r b + i.signExtend 64
  | .storeWord b i _, a => row (c.r b + i.signExtend 64) 8 a
  | .push _, a | .call _, a => row (c.r rsp - 8) 8 a
  | _, _ => False

/-- **English:** the core didn't write to any of the boxes that this instruction would be in. -/
def Core.Fresh (c : Core) (i : Instr) : Prop := ∀ k < i.bytes.length, c.wrote (c.pc + BitVec.ofNat 64 k) = false

instance (c : Core) (i : Instr) : Decidable (c.Fresh i) := by unfold Core.Fresh; infer_instance

/-- **Math:** able(div) means rdx < s, so that s ≠ 0 and ⌊(2⁶⁴ · rdx + rax) / s⌋ < 2⁶⁴. able(jne) = able(movne) means that zero is known, able(jae) that carry is, and able(movp) that parity is. The ones in `Point` never are, and the others always are.

**English:** some instructions have a meaning only in some states. If somebody divides by zero, or the answer doesn't fit in `rax`, the chip stops the program. And after some instructions
nobody knows what's in a flag, so nobody can say what an instruction does that looks at it. What comes out of a calculation with a point depends on a setting of the chip, and nothing here says what
that is. So those have no meaning by themselves. `Core.Can` is for a chip where it's known. -/
def Core.Able (c : Core) : Instr → Prop
  | .div s => (c.r rdx).toNat < (c.r s).toNat
  | .jne _ | .movne _ _ => c.flags.zero ≠ none
  | .jae _ => c.flags.carry ≠ none
  | .movp _ _ => c.flags.parity ≠ none
  | .reckon .. | .ask .. | .order .. | .ofWhole .. | .toWhole .. => False
  | _ => True

instance (c : Core) (i : Instr) : Decidable (c.Able i) := by cases i <;> unfold Core.Able <;> infer_instance

/-- The instructions that depend on the chip's setting for numbers with a point. Copying their bits doesn't. -/
def Instr.Point : Instr → Prop
  | .reckon .. | .ask .. | .order .. | .ofWhole .. | .toWhole .. => True
  | _ => False

instance (i : Instr) : Decidable i.Point := by cases i <;> unfold Instr.Point <;> infer_instance

/-- **English:** what the core can do if we know whether that setting is the usual one. It's in a register called MXCSR. The usual setting is the one that Linux starts every program with, and that
all functions have to leave as it is: round to the nearest number, let very small numbers be what they are, and don't stop the program for a NaN and the like. No instruction here changes the setting. The chip also
writes down there what happened in its calculations. We leave that out, and no instruction here looks at it. -/
def Core.Can (usual : Bool) (c : Core) (i : Instr) : Prop := c.Able i ∨ usual = true ∧ i.Point

instance (usual : Bool) (c : Core) (i : Instr) : Decidable (c.Can usual i) := by unfold Core.Can; infer_instance

/-- The instruction at `pc`, if there is one that the core can run. -/
def here (c : Core) (m : Mem 64) : Option Instr := (Instr.decode fun k => m (c.pc + BitVec.ofNat 64 k)).filter fun i => c.Fresh i ∧ c.Able i

theorem here_eq {c : Core} {m : Mem 64} {i : Instr} (is : Instr.decode (fun k => m (c.pc + BitVec.ofNat 64 k)) = some i)
    (fresh : c.Fresh i) (able : c.Able i) : here c m = some i := by
  rw [here, is]; simp [fresh, able]

/-- The same, if we know whether the setting for numbers with a point is the usual one. -/
def hereIn (usual : Bool) (c : Core) (m : Mem 64) : Option Instr := (Instr.decode fun k => m (c.pc + BitVec.ofNat 64 k)).filter fun i => c.Fresh i ∧ c.Can usual i

/-- **English:** knowing more about the setting takes nothing away. -/
theorem hereIn_of_here {c : Core} {m : Mem 64} {i : Instr} (usual : Bool) (h : here c m = some i) : hereIn usual c m = some i := by
  obtain ⟨dec, can⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨fresh, able⟩ := of_decide_eq_true can
  rw [hereIn, dec]; simp [fresh, Core.Can, able]

theorem hereIn_false (c : Core) (m : Mem 64) : hereIn false c m = here c m := by unfold hereIn here; congr 1; funext i; simp [Core.Can]

/-- **Math:** step(c, m) = exec(c, m, i) if the bytes of i are at pc, the core didn't write them, and i is able, and undefined if there's no such i. It reads the boxes that the
instruction is in and whatever it loads, and writes to whatever it stores to.

**English:** read the instruction that `pc` points at, and do it. The program sits in the same memory as everything else. None of
these instructions shows anything to the outside, so there are no events. -/
def chip : Hardware 64 Empty where
  Core := Core
  step := fun (c, m) => (here c m).map fun i => (c.exec m i, [])
  reads := fun (c, m) a => ∃ i, here c m = some i ∧ (row c.pc i.bytes.length a ∨ c.loads i a)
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

end LeanLean.X86
