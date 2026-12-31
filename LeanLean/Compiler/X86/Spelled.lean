import LeanLean.Machine.X86

/-! How to write an instruction in words, `mov rax, rdi`. No claim depends on it. It's for people who read machine code, and `scripts/chips/compare_x86.py` gives the same words to an assembler that other people wrote, to see if that makes the same
bytes out of them. -/

namespace LeanLean.X86.Spelled

-- A wrong default could only make a wrong word, and the comparison would find it.
set_option linter.panic false

def name (q : Reg) : String := #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][q.toNat]!
def nameX (q : Reg) : String := s!"xmm{q.toNat}"
def name32 (q : Reg) : String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"][q.toNat]!
def name8 (q : Reg) : String := #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"][q.toNat]!
def place (b : Reg) (i : BitVec 32) (much := "byte") : String :=
  s!"{much} ptr [{name b}{if i = 0 then "" else if i.toInt < 0 then s!" - {-i.toInt}" else s!" + {i.toInt}"}]"
/-- An instruction, the way that everybody else writes it. A jump has how far it goes from its own end, in bytes. -/
def spelled : Instr → String
  | .mov d s => s!"mov {name d}, {name s}"
  | .num d v => s!"mov {name32 d}, {v.toNat}"
  | .add d s => s!"add {name d}, {name s}"
  | .load d b i => s!"movzx {name32 d}, {place b i}"
  | .store b i s => s!"mov {place b i}, {name8 s}"
  | .ret => "ret"
  | .push s => s!"push {name s}"
  | .pop d => s!"pop {name d}"
  | .call i => s!"call {i.toInt}"
  | .sub d s => s!"sub {name d}, {name s}"
  | .low d s => s!"movzx {name32 d}, {name8 s}"
  | .cmp a b => s!"cmp {name a}, {name b}"
  | .jmp i => s!"jmp {i.toInt}"
  | .jne i => s!"jne {i.toInt}"
  | .jae i => s!"jae {i.toInt}"
  | .loadWord d b i => s!"mov {name d}, {place b i "qword"}"
  | .storeWord b i s => s!"mov {place b i "qword"}, {name s}"
  | .mul d s => s!"imul {name d}, {name s}"
  | .div s => s!"div {name s}"
  | .and d s => s!"and {name d}, {name s}"
  | .or d s => s!"or {name d}, {name s}"
  | .xor d s => s!"xor {name d}, {name s}"
  | .not d => s!"not {name d}"
  | .shl d => s!"shl {name d}, cl"
  | .shr d => s!"shr {name d}, cl"
  | .movne d s => s!"cmovne {name d}, {name s}"
  | .addNum d v => s!"add {name d}, {v.toInt}"
  | .subNum d v => s!"sub {name d}, {v.toInt}"
  | .andNum d v => s!"and {name d}, {v.toInt}"
  | .orNum d v => s!"or {name d}, {v.toInt}"
  | .cmpNum a v => s!"cmp {name a}, {v.toInt}"
  | .shlNum d n => s!"shl {name d}, {n.toNat}"
  | .shrNum d n => s!"shr {name d}, {n.toNat}"
  | .low32 d s => s!"mov {name32 d}, {name32 s}"
  | .jmpReg s => s!"jmp {name s}"
  | .movp d s => s!"cmovp {name d}, {name s}"
  | .toPoint x s => s!"movq {nameX x}, {name s}"
  | .ofPoint d x => s!"movq {name d}, {nameX x}"
  | .reckon op x y => s!"{match op with | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .sqrt => "sqrt"}sd {nameX x}, {nameX y}"
  | .ask what x y => s!"cmp{match what with | .same => "eq" | .below => "lt" | .atMost => "le"}sd {nameX x}, {nameX y}"
  | .order x y => s!"ucomisd {nameX x}, {nameX y}"
  | .ofWhole x s => s!"cvtsi2sd {nameX x}, {name s}"
  | .toWhole d x => s!"cvttsd2si {name d}, {nameX x}"

end LeanLean.X86.Spelled
