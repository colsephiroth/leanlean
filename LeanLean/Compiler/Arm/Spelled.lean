import LeanLean.Machine.Arm

/-! How to write an instruction in words, `add x0, x0, x1`. No claim depends on it. It's for people who read machine code, and `scripts/chips/compare_arm.py` gives the same words to an assembler that other people wrote, to see if that makes the same
bytes out of them. -/

namespace LeanLean.Arm.Spelled

-- A wrong default could only make a wrong word, and the comparison would find it.
set_option linter.panic false

def name (r : Reg) (last := "xzr") : String := if r = 31 then last else s!"{last.take 1}{r.toNat}"
/-- For the instructions where number 31 is the stack pointer. -/
def orSp (r : Reg) : String := if r = 31 then "sp" else name r
def place (n : Reg) (i : Nat) : String := s!"[{orSp n}{if i = 0 then "" else s!", #{i}"}]"
/-- An instruction, the way that LLVM writes it. -/
def spelled : Instr → String
  | .add d n m => s!"add {name d}, {name n}, {name m}"
  | .ret n => if n = 30 then "ret" else s!"ret {name n}"
  | .mov d v => s!"mov {name d}, #{v.toNat}"
  | .strb t n i => s!"strb {name t "wzr"}, {place n i.toNat}"
  | .ldrb t n i => s!"ldrb {name t "wzr"}, {place n i.toNat}"
  | .movk d v => s!"movk {name d}, #{v.toNat}, lsl #16"
  | .sub d n m => if n = 31 then s!"neg {name d}, {name m}" else s!"sub {name d}, {name n}, {name m}"
  | .uxtb d n => s!"uxtb {name d "wzr"}, {name n "wzr"}"
  | .cmp n m => s!"cmp {name n}, {name m}"
  | .b i => s!"b #{4 * i.toInt}"
  | .bl i => s!"bl #{4 * i.toInt}"
  | .bne i => s!"b.ne #{4 * i.toInt}"
  | .bhs i => s!"b.hs #{4 * i.toInt}"
  | .str t n i => s!"str {name t}, {place n (8 * i.toNat)}"
  | .ldr t n i => s!"ldr {name t}, {place n (8 * i.toNat)}"
  | .subNum d n i => s!"sub {orSp d}, {orSp n}, #{i.toNat}"
  | .addNum d n i => if i = 0 ∧ (d = 31 ∨ n = 31) then s!"mov {orSp d}, {orSp n}" else s!"add {orSp d}, {orSp n}, #{i.toNat}"
  | .cmpNum n i => s!"cmp {orSp n}, #{i.toNat}"
  | .ubfm d n r s =>
    let (r, s) := (r.toNat, s.toNat)
    let from_ := s!"{name d}, {name n}"
    if s = 63 then s!"lsr {from_}, #{r}" else if r = s + 1 then s!"lsl {from_}, #{63 - s}"
    else if r ≤ s then s!"ubfx {from_}, #{r}, #{s + 1 - r}" else s!"ubfiz {from_}, #{64 - r}, #{s + 1}"
  | .mul d n m => s!"mul {name d}, {name n}, {name m}"
  | .udiv d n m => s!"udiv {name d}, {name n}, {name m}"
  | .msub d n m a => if a = 31 then s!"mneg {name d}, {name n}, {name m}" else s!"msub {name d}, {name n}, {name m}, {name a}"
  | .and d n m => s!"and {name d}, {name n}, {name m}"
  | .orr d n m => if n = 31 then s!"mov {name d}, {name m}" else s!"orr {name d}, {name n}, {name m}"
  | .eor d n m => s!"eor {name d}, {name n}, {name m}"
  | .mvn d m => s!"mvn {name d}, {name m}"
  | .lsl d n m => s!"lsl {name d}, {name n}, {name m}"
  | .lsr d n m => s!"lsr {name d}, {name n}, {name m}"

end LeanLean.Arm.Spelled
