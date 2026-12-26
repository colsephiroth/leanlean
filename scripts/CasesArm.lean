import Leanlean
import Tests.Arm.Lending

/-! Writes test cases for `compare_arm.py`: what our description of Arm says that one instruction does from a random state, which
instructions our decoder sees in random words, and the bytes of some compiled functions. One case per line. -/

open Leanlean Arm

def word64 : IO Word := return BitVec.ofNat 64 (← IO.rand 0 (2 ^ 64 - 1))
def bits (n : Nat) : IO (BitVec n) := return BitVec.ofNat n (← IO.rand 0 (2 ^ n - 1))
def instr : IO Instr := do
  match ← IO.rand 0 4 with
  | 0 => return .ret (← bits 5)
  | 1 => return .add (← bits 5) (← bits 5) (← bits 5)
  | 2 => return .mov (← bits 5) (← bits 16)
  | 3 => return .strb (← bits 5) (← bits 5) (← bits 12)
  | _ => return .ldrb (← bits 5) (← bits 5) (← bits 12)

def line (parts : List Nat) : String := " ".intercalate (parts.map toString)

def main : IO Unit := do
  IO.setRandSeed 1
  let mut stuck := 0
  for k in [0:3000] do
    let i ← instr
    -- A `ret` needs an address that the emulator can go to: a multiple of 4, below 2^39.
    let mask : Word := if i matches .ret _ then 0x7ffffffffc else -1
    let mut xs ← (List.range 31).mapM fun _ => return (← word64) &&& mask
    -- A load or a store needs an address where there's memory. What's there at the start is a random byte.
    let there : Word := BitVec.ofNat 64 (0x200000 + (← IO.rand 0 0xfff))
    let byte ← bits 8
    let far? := match i with | .strb _ n k | .ldrb _ n k => some (n, k) | _ => none
    if let some (n, k) := far? then xs := xs.set n.toNat (there - k.setWidth 64)
    let pc : Word := BitVec.ofNat 64 (0x10000 + 4 * k)   -- each at its own place, so they can all be there from the start
    let mem : Mem 64 := fun a => if a = there then byte else i.bytes[(a - pc).toNat]?.getD 0
    match chip.step ((⟨fun r => xs[r.toNat]?.getD 0, pc, fun _ => false⟩ : Core), mem) with
    | none =>
      unless far?.any (·.1 = 31) do throw (.userError s!"stuck: {repr i}")
      stuck := stuck + 1
    | some ((t, m), _) =>
      -- Which byte this is about, and what's there before and after. An address that isn't in memory stands for nothing.
      let about := if far?.isSome then [there.toNat, byte.toNat, (m there).toNat] else [0, 0, 0]
      IO.println s!"step {line (i.encode.toNat :: pc.toNat :: xs.map BitVec.toNat)} {line
        (t.pc.toNat :: (List.range 31).map fun r => (t.x (BitVec.ofNat 5 r)).toNat)} {line about}"
  if stuck = 0 then throw (.userError "nothing was loaded or stored at the stack pointer")
  for _ in [0:300] do
    let w := (← instr).encode
    for bit in [0:32] do
      let w := w ^^^ (1#32 <<< bit)
      let what := match Instr.decode w with
        | some (.add d n m) => s!"add {d.toNat} {n.toNat} {m.toNat}"
        | some (.ret n) => s!"ret {n.toNat}"
        | some (.mov d v) => s!"mov {d.toNat} {v.toNat}"
        | some (.strb t n i) => s!"strb {t.toNat} {n.toNat} {i.toNat}"
        | some (.ldrb t n i) => s!"ldrb {t.toNat} {n.toNat} {i.toNat}"
        | none => "none"
      IO.println s!"word {w.toNat} {what}"
  for (name, code) in [("double", Tests.double.arm.code), ("good", Tests.good.arm.code), ("four", Tests.four.arm.code),
      ("first", Tests.first.arm.code), ("sumOfThree", Tests.sumOfThree.arm.code), ("swapTwo", Tests.swapTwo.arm.code),
      ("countUp", Tests.countUp.arm.code), ("lendsThenWrites", Tests.lendsThenWrites.arm.code), ("addEight", Tests.addEight.arm.code), ("byteAt", Tests.byteAt.arm.code)] do
    IO.println s!"code {name} {line (code.map BitVec.toNat)}"
