import Leanlean
import Tests.Compiled

/-! Writes test cases for `compare.py`: what our description of Arm says that one instruction does from a random state, which
instructions our decoder sees in random words, and the bytes of `double`. One case per line. -/

open Leanlean

def word64 : IO Word := return BitVec.ofNat 64 (← IO.rand 0 (2 ^ 64 - 1))
def reg : IO Reg := return BitVec.ofNat 5 (← IO.rand 0 31)
def instr : IO Instr := do
  if (← IO.rand 0 3) = 0 then return .ret (← reg) else return .add (← reg) (← reg) (← reg)

def line (parts : List Nat) : String := " ".intercalate (parts.map toString)

def main : IO Unit := do
  IO.setRandSeed 1
  for _ in [0:2000] do
    let i ← instr
    -- A `ret` needs an address that the emulator can go to: a multiple of 4, below 2^39.
    let mask : Word := if i matches .ret _ then 0x7ffffffffc else -1
    let xs ← (List.range 31).mapM fun _ => return (← word64) &&& mask
    let pc : Word := BitVec.ofNat 64 (0x10000 + 4 * (← IO.rand 0 1000))
    let mem : Mem := fun a => i.bytes[(a - pc).toNat]?.getD 0
    let some ((t, _), _) := arm.step ((⟨fun r => xs[r.toNat]?.getD 0, pc⟩ : ArmCore), mem) | throw (.userError "stuck")
    IO.println s!"step {line (i.encode.toNat :: pc.toNat :: xs.map BitVec.toNat)} {line
      (t.pc.toNat :: (List.range 31).map fun r => (t.x (BitVec.ofNat 5 r)).toNat)}"
  for _ in [0:300] do
    let w := (← instr).encode
    for bit in [0:32] do
      let w := w ^^^ (1#32 <<< bit)
      match Instr.decode w with
      | some (.add d n m) => IO.println s!"word {w.toNat} add {d.toNat} {n.toNat} {m.toNat}"
      | some (.ret n) => IO.println s!"word {w.toNat} ret {n.toNat}"
      | none => IO.println s!"word {w.toNat} none"
  IO.println s!"double {line (Tests.double.code.map BitVec.toNat)}"
