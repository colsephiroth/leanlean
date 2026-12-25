import Leanlean
import Tests.Compiled

/-! Writes test cases for `compare.py`: what our description of Arm says that one instruction does from a random state, which
instructions our decoder sees in random words, and the bytes of some compiled functions. One case per line. -/

open Leanlean

def word64 : IO Word := return BitVec.ofNat 64 (← IO.rand 0 (2 ^ 64 - 1))
def bits (n : Nat) : IO (BitVec n) := return BitVec.ofNat n (← IO.rand 0 (2 ^ n - 1))
def instr : IO Instr := do
  match ← IO.rand 0 3 with
  | 0 => return .ret (← bits 5)
  | 1 => return .add (← bits 5) (← bits 5) (← bits 5)
  | 2 => return .mov (← bits 5) (← bits 16)
  | _ => return .strb (← bits 5) (← bits 5) (← bits 12)

def line (parts : List Nat) : String := " ".intercalate (parts.map toString)

def main : IO Unit := do
  IO.setRandSeed 1
  let mut stuck := 0
  for k in [0:3000] do
    let i ← instr
    -- A `ret` needs an address that the emulator can go to: a multiple of 4, below 2^39.
    let mask : Word := if i matches .ret _ then 0x7ffffffffc else -1
    let mut xs ← (List.range 31).mapM fun _ => return (← word64) &&& mask
    -- A store needs an address where there's memory.
    if let .strb _ n k := i then
      xs := xs.set n.toNat (BitVec.ofNat 64 (0x200000 + (← IO.rand 0 0xfff)) - k.setWidth 64)
    let pc : Word := BitVec.ofNat 64 (0x10000 + 4 * k)   -- each at its own place, so they can all be there from the start
    let mem : Mem := fun a => i.bytes[(a - pc).toNat]?.getD 0
    match arm.step ((⟨fun r => xs[r.toNat]?.getD 0, pc, fun _ => false⟩ : ArmCore), mem) with
    | none =>
      let .strb _ 31 _ := i | throw (.userError s!"stuck: {repr i}")
      stuck := stuck + 1
    | some ((t, m), _) =>
      -- What was stored where. An address that isn't in memory stands for nothing.
      let (place, byte) := match i with
        | .strb _ n k => let a := xs[n.toNat]?.getD 0 + k.setWidth 64; (a.toNat, (m a).toNat)
        | _ => (0, 0)
      IO.println s!"step {line (i.encode.toNat :: pc.toNat :: xs.map BitVec.toNat)} {line
        (t.pc.toNat :: (List.range 31).map fun r => (t.x (BitVec.ofNat 5 r)).toNat)} {place} {byte}"
  if stuck = 0 then throw (.userError "nothing was stored at the stack pointer")
  for _ in [0:300] do
    let w := (← instr).encode
    for bit in [0:32] do
      let w := w ^^^ (1#32 <<< bit)
      let what := match Instr.decode w with
        | some (.add d n m) => s!"add {d.toNat} {n.toNat} {m.toNat}"
        | some (.ret n) => s!"ret {n.toNat}"
        | some (.mov d v) => s!"mov {d.toNat} {v.toNat}"
        | some (.strb t n i) => s!"strb {t.toNat} {n.toNat} {i.toNat}"
        | none => "none"
      IO.println s!"word {w.toNat} {what}"
  for (name, code) in [("double", Tests.double.code), ("good", Tests.good.code), ("four", Tests.four.code)] do
    IO.println s!"code {name} {line (code.map BitVec.toNat)}"
