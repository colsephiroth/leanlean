import Tests.X86.CallsC

/-! Writes test cases for `compare_x86.py`: what our description of x86-64 says that one instruction does from a random state. Every
instruction is there with every choice of registers. Then come the bytes of the compiled functions, each with how much of the stack it says that
it needs, and of the C that some of them trust. One case per line. -/

open Leanlean X86 Tests Tests.X86

def below (n : Nat) : IO Nat := IO.rand 0 (n - 1)

/-- A random number, and often one where something special happens. -/
def number : IO Word := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 64 (← below (2 ^ 64))
  | 1 => return [0, 1, -1, 15, 16, 127, 128, 255, 256, BitVec.intMin 64, BitVec.intMax 64][← below 11]!
  | 2 => return BitVec.ofNat 64 (← below 300)
  | _ => return - BitVec.ofNat 64 (← below 300)

/-- The script puts a page of memory at each of these places, and nothing right after it. -/
def codePages : List Nat := [0x10000, 0xfffff000, 0x700000000000]
def dataPages : List Nat := [0x20000, 0xffffb000, 0x710000000000]

/-- Room for `n` bytes, often right up against the end of a page. -/
def room (pages : List Nat) (n : Nat) : IO Word := do
  let at_ ← if (← below 2) = 0 then pure (4096 - n) else below (4097 - n)
  return BitVec.ofNat 64 (pages[← below pages.length]! + at_)

def numbers (l : List Nat) : String := " ".intercalate (l.map toString)
def flags (f : Flags) : List Nat := [f.carry, f.parity, f.half, f.zero, f.sign, f.over].map Bool.toNat
def core (c : Core) : String := numbers (c.pc.toNat :: flags c.flags ++ (List.range 16).map fun q => (c.r (BitVec.ofNat 4 q)).toNat)

def name (q : Reg) : String := #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][q.toNat]!
def name32 (q : Reg) : String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"][q.toNat]!
def name8 (q : Reg) : String := #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"][q.toNat]!
def place (b : Reg) (i : BitVec 32) : String :=
  s!"byte ptr [{name b}{if i = 0 then "" else if i.toInt < 0 then s!" - {-i.toInt}" else s!" + {i.toInt}"}]"
/-- The way that everybody else writes it. -/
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

open Lean Elab Term Meta in
/-- For every function that has code, how much of the stack its claim says that it needs. For C, that's what the condition says. -/
elab "all_claims" : term => do
  let known := (callees.getState (← getEnv)).toList.map fun (f, c) => (f, c.stack)
  return toExpr known
def claims : List (Lean.Name × Nat) := all_claims

def tryOne (i : Instr) : IO Unit := do
  let regs ← (List.range 16).mapM fun _ => number
  let pc ← room codePages i.bytes.length
  -- What has to be in memory, and where: one byte for a load, eight for the stack.
  let (regs, spot, there) ← match i with
    | .load _ b k | .store b k _ => do
      let a ← room dataPages 1
      pure (regs.set b.toNat (a - k.signExtend 64), a, [← below 256])
    | .ret => do
      let a ← room dataPages 8
      -- An address that a program may jump to.
      let back ← below (2 ^ 47)
      pure (regs.set 4 a, a, (List.range 8).map fun k => back / 256 ^ k % 256)
    | .pop _ => do
      let a ← room dataPages 8
      pure (regs.set 4 a, a, ← (List.range 8).mapM fun _ => below 256)
    | .push _ | .call _ => do
      let a ← room dataPages 8
      pure (regs.set 4 (a + 8), a, ← (List.range 8).mapM fun _ => below 256)
    | _ => pure (regs, 0, [])
  let bit := return (← below 2) = 0
  let c : Core := ⟨fun q => regs[q.toNat]!, pc, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun _ => false⟩
  let m : Mem := fun a =>
    if (a - pc).toNat < i.bytes.length then i.bytes[(a - pc).toNat]! else BitVec.ofNat 8 (there[(a - spot).toNat]?.getD 0xcc)
  let some ((c', m'), _) := chip.step (c, m) | throw (.userError s!"stuck: {repr i}")
  let after := (List.range there.length).map fun k => (m' (spot + BitVec.ofNat 64 k)).toNat
  IO.println s!"step;{spelled i};{numbers (i.bytes.map (·.toNat))};{core c};{core c'};{spot.toNat};{numbers there};{numbers after}"

def main : IO Unit := do
  IO.setRandSeed 1
  let regs := (List.range 16).map (BitVec.ofNat 4)
  let far : IO (BitVec 32) := do
    match ← below 3 with
    | 0 => return BitVec.ofNat 32 (← below (2 ^ 32))
    | 1 => return BitVec.ofNat 32 (← below 5000)
    | _ => return - BitVec.ofNat 32 (← below 5000)
  for _ in [0:6] do
    for a in regs do
      for _ in [0:16] do tryOne (.num a (← far))
      for b in regs do
        tryOne (.mov a b)
        for _ in [0:4] do tryOne (.add a b)
        tryOne (.load a b (← far))
        tryOne (.store a (← far) b)
      for _ in [0:4] do
        tryOne (.push a)
        tryOne (.pop a)
    for _ in [0:200] do
      tryOne .ret
      tryOne (.call (← far))
  let stack (f : Lean.Name) : IO Nat := match claims.lookup f with | some n => return n | none => throw (.userError s!"{f} has no claim")
  for (name, f, code) in [("double", ``double, double.code), ("quadruple", ``quadruple, quadruple.code), ("plusTen", ``plusTen, plusTen.code),
      ("plusMany", ``plusMany, plusMany.code), ("good", ``good, good.code), ("four", ``four, four.code), ("same", ``same, same.code),
      ("raise", ``Flag.raise, Flag.raise.code), ("first", ``first, first.code), ("sumOfThree", ``sumOfThree, sumOfThree.code),
      ("lengthOf", ``lengthOf, lengthOf.code), ("lendsThenWrites", ``lendsThenWrites, lendsThenWrites.code), ("swapTwo", ``swapTwo, swapTwo.code),
      ("countUp", ``countUp, countUp.code), ("isRaised", ``Flag.isRaised, Flag.isRaised.code), ("tripled", ``tripled, tripled.code),
      ("nineTimes", ``nineTimes, nineTimes.code), ("thirteenTimes", ``thirteenTimes, thirteenTimes.code),
      ("eightyOneTimes", ``eightyOneTimes, eightyOneTimes.code), ("lendsInBetween", ``lendsInBetween, lendsInBetween.code),
      ("lendsItOn", ``lendsItOn, lendsItOn.code), ("polynomial", ``polynomial, polynomial.code), ("polynomialTwice", ``polynomialTwice, polynomialTwice.code),
      ("stamp", ``stamp, stamp.code), ("square", ``square, square.code), ("checksum", ``checksum, checksum.code)] do
    IO.println s!"code;{name};{← stack f};{numbers (code.map (·.toNat))}"
